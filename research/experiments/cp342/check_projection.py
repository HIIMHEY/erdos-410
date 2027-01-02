"""Integer checks for the quadratic projection and the two actual updates."""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path


def projection(ell, p):
    """Compute the product as a cyclic polynomial in zeta, then in the Gauss basis."""
    squares = {i*i % ell for i in range(1, ell)}
    c = [1] + [0]*(ell-1)
    for a in sorted(squares):
        c = [p*c[j] - c[j-a] for j in range(ell)]
    r, = {c[j] for j in squares}
    n, = {c[j] for j in range(1, ell) if j not in squares}
    # Sum of roots in the square class is (-1 + sqrt(D))/2.
    u, v = 2*c[0]-r-n, r-n
    d = ell if ell % 4 == 1 else -ell
    val = (p**ell-1)//(p-1)
    assert (u-v) % 2 == 0 and u*u-d*v*v == 4*val
    assert v and gcd(gcd(u, v), val) == 1
    return u, v, val


def check_projections():
    count = Counter()
    for ell in range(3, 128, 2):
        if any(ell % j == 0 for j in range(2, isqrt(ell)+1)):
            continue
        for p in [*range(2, 103), ell*ell+1, 2**61-1]:
            u, v, val = projection(ell, p)
            count["real" if ell % 4 == 1 else "imaginary"] += 1
            if val % ell == 0:
                assert val % (ell*ell) != 0
                count["ramified"] += 1
            if p > ell*ell:
                # Compare |beta/beta' - 1| with sqrt(ell)/p without floating point.
                # Here |u| >= 2 |v| sqrt(ell), and |u| is on scale 2p |v|.
                assert u*u >= 4*ell*v*v and abs(v)*p <= abs(u) <= 4*abs(v)*p
                count["large base"] += 1
    print("Quadratic projections", dict(count))


def mul(a, b, d):
    x, y = a
    z, w = b
    return x*z+d*y*w, x*w+y*z


def cube(a, d):
    return mul(mul(a, a, d), a, d)


def check_nonprincipal():
    # In Q(sqrt(-23)), 47 is split but its degree-one ideals are not principal.
    assert all(4*47 - 23*y*y != isqrt(4*47-23*y*y)**2
               for y in range(isqrt(4*47//23)+1))
    u, v, val = projection(23, 2)
    assert val == 47*178481 and (abs(u), abs(v)) == (320, 1206)
    assert all(178481 % j for j in range(2, isqrt(178481)+1))
    a = u//2, v//2
    for sign in (-1, 1):
        b = 24, sign*67
        assert mul(b, (24, -sign*67), -23) == (47**3, 0)
        both = mul(cube(a, -23), (24, -sign*67), -23)
        if all(x % (47**3) == 0 for x in both):
            c = tuple(x//(47**3) for x in both)
            assert mul(b, c, -23) == cube(a, -23)
            assert mul(c, (c[0], -c[1]), -23) == (178481**3, 0)
            print("D=-23. Cubing clears the index 3:", a, b, c)
            return
    raise AssertionError("missing ideal orientation")


def check_real():
    # Use beta(3) of norm 121 and a generator of norm 11.
    u, v, val = projection(5, 3)
    assert val == 121
    beta = Fraction(u, 2), Fraction(v, 2)
    unit = Fraction(1, 2), Fraction(1, 2)
    inv_unit = -unit[0], unit[1]
    assert mul(unit, inv_unit, 5) == (1, 0)
    matches = []
    for sign in (-1, 1):
        b = (4, sign)
        assert mul(b, (4, -sign), 5) == (11, 0)
        for i in range(-10, 11):
            t = mul(b, b, 5)
            for _ in range(abs(i)):
                t = mul(t, unit if i > 0 else inv_unit, 5)
            if t == beta:
                matches.append((sign, i))
    assert len(matches) == 1 and matches[0][1] != 0
    print("D=5. Orientation and required unit exponent at p=3:", matches[0])


def check_updates():
    loader = run_path(str(Path(__file__).resolve().parents[1]/"cp335/check_net_returns.py"))
    rows, packets = loader["orbit"]()
    geom = loader["geom"]
    iv = loader["integer_value"]
    stats = Counter()
    for i in range(len(packets)):
        for j in range(i+1, min(i+9, len(packets))):
            for p in rows[i].keys() & rows[j].keys() - {2}:
                f, g = rows[i][p], rows[j][p]
                a, b = iv(packets[i][p]), iv(packets[j][p])
                assert gcd(a, b) == geom(p, gcd(f+1, g+1)-1)
                if f == g:
                    assert packets[i][p] == packets[j][p]
                    stats["same length"] += 1
                else:
                    assert gcd(a, b) < p**abs(f-g)
                    stats["changed length"] += 1
        if i+1 >= len(packets):
            continue
        start, middle, end = rows[i:i+3]
        for cap in (3, 13, 101, 1009):
            first = {p: e for p, e in start.items() if p <= cap}
            last = {p: e for p, e in end.items() if p <= cap}
            # Choose sources by different integer mass cutoffs at both dates.
            for threshold in (2, 8, 125, 4096):
                kept = [(p, e) for row in (first, middle)
                        for p, e in row.items() if p**e >= threshold]
                if not kept:
                    continue
                omitted = [(p, e) for row in (start, middle)
                           for p, e in row.items()
                           if p**e < threshold or (row is start and p > cap)]
                ratio = Fraction(iv(last), iv(first))
                tail = Fraction(iv(end)//iv(last), iv(start)//iv(first))
                size = max(tail.numerator, tail.denominator)
                for p, e in omitted:
                    tail *= Fraction(p**e, geom(p, e))
                    size *= geom(p, e)
                for p, e in kept:
                    tail *= Fraction(p-1, p)
                    size *= p
                direct = prod(1 - Fraction(1, p**(e+1)) for p, e in kept)
                assert 0 < direct < 1 and direct == ratio*tail
                assert max(tail.numerator, tail.denominator) <= size
                stats["corrected ratios"] += 1
                stats["binary kept"] += any(p == 2 for p, e in kept)
                stats["changed endpoint sets"] += first.keys() != last.keys()
    print("Full packet gcd and actual two-update checks", dict(stats))


if __name__ == "__main__":
    check_projections()
    check_nonprincipal()
    check_real()
    check_updates()
