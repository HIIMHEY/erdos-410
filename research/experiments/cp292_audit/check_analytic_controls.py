"""Exact finite controls for the paper audit of cp289 through cp291."""

import json
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent


def primes(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


def packet(p, e):
    return sum(p**j for j in range(e + 1))


def solve(matrix, rhs):
    """Exact Gauss-Jordan elimination, with no Selberg weight formula as input."""
    rows = [list(row) + [value] for row, value in zip(matrix, rhs)]
    for k in range(len(rows)):
        j = next(j for j in range(k, len(rows)) if rows[j][k])
        rows[k], rows[j] = rows[j], rows[k]
        pivot = rows[k][k]
        rows[k] = [x / pivot for x in rows[k]]
        for j, row in enumerate(rows):
            if j != k and row[k]:
                rows[j] = [x - row[k] * y for x, y in zip(row, rows[k])]
    return [row[-1] for row in rows]


def sieve_controls():
    results = []
    for ell, z, y in [(3, 19, 7), (3, 25, 17), (5, 26, 17), (7, 32, 29), (11, 31, 29)]:
        ps = primes(z)
        forbidden = {p: {a for a in range(p) if a == 0 or (p <= y and packet(a, ell - 1) % p == 0)}
                     for p in ps}
        squares = [p*p for p in ps]
        divisors = [d for d in range(1, z + 1) if all(d % k for k in squares)]

        def g(d):
            return prod(Q(len(forbidden[p]), p) for p in ps if d % p == 0)

        gram = [[g(lcm(u, v)) for v in divisors] for u in divisors]
        inv_first_col = solve(gram, [Q(1)] + [Q(0)] * (len(divisors) - 1))
        weights = [u / inv_first_col[0] for u in inv_first_col]
        G = sum(prod(Q(len(forbidden[p]), p - len(forbidden[p])) for p in ps if d % p == 0)
                for d in divisors)
        assert inv_first_col[0] == G and max(map(abs, weights)) == 1

        # Test the majorization directly using all integers in a finite box.
        X = 1000
        psi = [tuple(p for p in ps if d % p == 0) for d in divisors]
        s = 0
        second_moment = Q(0)
        for n in range(1, X + 1):
            hit = {p for p in ps if n % p in forbidden[p]}
            if not hit:
                s += 1
            second_moment += sum(w for w, factors in zip(weights, psi)
                                 if all(p in hit for p in factors)) ** 2
        err = sum(prod(len(forbidden[p]) for p in factors) for factors in psi) ** 2
        assert s <= second_moment <= X / G + err
        results.append({"ell": ell, "z": z, "Y": y, "divisors": len(divisors), "G": str(G),
                        "sifted": s, "X": X})
    return results


def factor(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                e += 1
                n //= d
            yield d, e
        d += 1
    if n > 1:
        yield n, 1


def log_near_one(x, terms=25):
    assert 1 <= x <= 2
    u = (x - 1) / (x + 1)
    partial = sum(2 * u**(2*j + 1) / (2*j + 1) for j in range(terms))
    tail = 2 * u**(2*terms + 1) / ((2*terms + 1) * (1 - u*u))
    return partial, partial + tail


def log_bounds(x):
    assert x >= 1
    x = Q(x)
    k = 0
    while x > 2:
        x /= 2
        k += 1
    lo, hi = log_near_one(x)
    a, b = log_near_one(Q(2))
    return lo + k*a, hi + k*b


def gain_controls():
    cases = nonempty = 0
    seen = []
    c_denom_upper = 2 * log_bounds(Q(3, 2))[1]
    for n in (2, 11, 25, 27, 49, 77):
        a = n
        for _ in range(12):
            factors = tuple(factor(a))
            nxt = prod(packet(p, e) for p, e in factors)
            L_lower = log_bounds(a)[0]
            g_lower = log_bounds(Q(nxt, a))[0]
            for C in (1, 3, 5, 20, 50):
                cap = a**C
                occupied = prod(p**e for p, e in factors
                                if p*e < cap.bit_length() and p**(p*e) <= cap)
                # Exactly identify the cutoff in integers. Bound its logarithm
                # and the gain with rational series and explicit positive tails.
                x_upper = log_bounds(occupied)[1]
                assert c_denom_upper * x_upper <= C * L_lower * g_lower
                cases += 1
                nonempty += occupied > 1
            a = nxt
        seen.append({"seed": n, "a_12": a})
    return {"cases": cases, "nonempty": nonempty, "orbits": seen}


def countercontrols():
    p = 13
    # The base exceeds 9, but the common target prime 3 does not.
    phi3, phi9 = packet(p, 2), packet(p**3, 2)
    assert p > 9 and phi3 * phi9 == packet(p, 8) and gcd(phi3, phi9) == 3
    assert (p % 3, phi3 % 3, phi9 % 3) == (1, 0, 0)
    cases = []
    for beta, gamma, bound in [(Q(1), Q(-1), Q(1)), (Q(1, 2), Q(1, 416), Q(1))]:
        if beta == 1:
            delta = beta/104 - 2*gamma - bound
            stewart_c = Q(1, 104) - delta / (8*beta)
        else:
            delta = bound - (2*gamma - Q(1, 208))
            stewart_c = Q(1, 104) - delta/4
        assert delta > 0 and stewart_c < 0
        cases.append({"beta": str(beta), "gamma": str(gamma), "sigma_or_tau": str(bound),
                      "c_prime_in_submission": str(stewart_c)})
    return {"p": p, "e": 8, "phi3": phi3, "phi9": phi9, "gcd": gcd(phi3, phi9),
            "cp291_parameter_witnesses": cases}


def main():
    report = {"sieve": sieve_controls(), "gain": gain_controls(), "countercontrols": countercontrols()}
    data = json.dumps(report, indent=2) + "\n"
    (HERE / "ANALYTIC_CONTROLS.json").write_text(data, encoding="utf-8")
    print(data, end="")


if __name__ == "__main__":
    main()
