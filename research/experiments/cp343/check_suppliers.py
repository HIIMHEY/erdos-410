"""Finite integer controls for supplier lists, selected centers and time neighborhoods."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
from pathlib import Path
from runpy import run_path


def factor(n):
    ans = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            ans[d] += 1
            n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        ans[n] += 1
    return ans


def order(p, q, d):
    assert p != q and pow(p, d, q) == 1
    return next(i for i in range(1, d+1) if pow(p, i, q) == 1)


def vp(a, q):
    e = 0
    while a % q == 0:
        a //= q
        e += 1
    return e


def controls():
    records = Counter()
    roots = defaultdict(set)
    centers = defaultdict(set)
    hits = Counter()
    for z in range(1, 2001):
        for n in (z*z, 2*z*z):
            if n == 1:
                continue
            f = factor(n)
            b = 1
            selected = []
            for p, e in f.items():
                d = e+1
                val = (p**d-1)//(p-1)
                b *= val
                choices = []
                for q, power in factor(val).items():
                    h = order(p, q, d)
                    assert d % h == 0
                    nu = vp(p**h-1, q) if h > 1 else 0
                    assert power == nu + vp(d, q)
                    records["lifting"] += 1
                    if nu:
                        roots[q, nu].add(p)
                    if p != 2 and q**(3*nu) >= p**(2*e):
                        assert h == d and nu == power
                        choices.append((q, h))
                if p != 2 and p**e >= 81:
                    selected.append((p, e, choices))
            assert b % 2 == 1
            records["odd sums"] += 1
            if not selected or not all(c for p, e, c in selected):
                continue
            chosen = [(p, e, c[0][0], c[0][1]) for p, e, c in selected]
            label = prod(set(q for p, e, q, h in chosen))
            center = prod(p**(h-1) for p, e, q, h in chosen)
            assert n % center == 0 and label == prod(factor(label)) and b % label == 0
            assert center <= b and b <= center*(n//center)*n.bit_length()*2
            centers[label].add(center)
            hits[label, center] += 1
            records["covered"] += 1
            records["multiple heavy sources"] += len(chosen) > 1
    print("Odd divisor sums and selected full powers", dict(records))
    print("Distinct label sets", len(centers), "centers", len(hits),
          "max inputs for one label and center", max(hits.values()))
    records.clear()
    for (q, v), ps in roots.items():
        modulus = q**v
        for cap in (3, 7, 31, 113):
            bases = sorted(p for p in ps if p <= cap)
            if not bases:
                continue
            assert all(pow(p, q-1, modulus) == 1 for p in bases)
            for bound in range(1, 6):
                if prod(bases)**bound >= modulus:
                    break
                products = {1}
                for p in bases:
                    products = {x*p**i for x in products for i in range(bound+1)}
                assert len(products) == (bound+1)**len(bases) <= q-1
                assert all(x < modulus and pow(x, q-1, modulus) == 1 for x in products)
                records["product boxes"] += 1
                records["multiple bases"] += len(bases) > 1
    print("Static products", dict(records))


def intervals():
    loader = run_path(str(Path(__file__).resolve().parents[1]/"cp335/check_net_returns.py"))
    rows, _ = loader["orbit"]()
    a = [loader["integer_value"](row) for row in rows]
    gains = [Fraction(v, u) for u, v in zip(a, a[1:])]
    gmax = max(gains)
    totals = Counter()
    for stride in (2, 5, 11, 27):
        for width in (2, 11, 67):
            centers = a[:-1:stride]
            marks = {i for i in range(len(gains)) if any(c <= a[i] <= width*c for c in centers)}
            for radius in (0, 1, 3, 6):
                near = {i for i in range(len(gains)) if any(abs(i-j) <= radius for j in marks)}
                enlarged = [(c/gmax**radius, c*width*gmax**(radius+1)) for c in centers]
                assert all(any(x <= a[i] < a[i+1] <= y for x, y in enlarged) for i in near)
                assert prod(gains[i] for i in near) <= prod(y/x for x, y in enlarged)
                for small in (3, 7, 13):
                    bad = {i for i in near if min(rows[i]) <= small}
                    charged = {j for j in marks if any(abs(i-j) <= radius for i in bad)}
                    assert all(gains[i] >= Fraction(small+1, small) for i in bad)
                    assert len(charged) <= (2*radius+1)*len(bad)
                    totals["neighborhoods"] += 1
    print("Exact interval and gain controls", dict(totals))


if __name__ == "__main__":
    controls()
    intervals()
