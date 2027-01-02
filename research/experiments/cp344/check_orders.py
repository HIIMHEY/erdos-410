"""Exact order, cofactor, product box and partial correction checks."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import lcm, prod
from pathlib import Path
from runpy import run_path

EXPT = Path(__file__).resolve().parents[1]
factor = run_path(str(EXPT/"cp343/check_suppliers.py"))["factor"]


def geom(p, d):
    return (p**d-1)//(p-1)


def rectangle(p, q, modulus):
    n = 1
    while p**(2*n) < modulus:
        n += 1
    m = 1
    while q**(2*m) < modulus:
        m += 1
    terms = {p**i*q**j for i in range(n) for j in range(m)}
    assert len(terms) == m*n and max(terms) < modulus
    return terms


def orders():
    stats = Counter()
    groups = defaultdict(list)
    for r in range(3, 1000, 2):
        if factor(r) != {r: 1}:
            continue
        for p in range(3, 202, 2):
            if p == r or factor(p) != {p: 1}:
                continue
            d = next(i for i in range(1, r) if pow(p, i, r) == 1)
            if d == 1 or d % 2 == 0 or d > 101:
                continue
            power = r
            packet = geom(p, d)
            assert packet % power == 0
            while packet % (power*r) == 0:
                power *= r
            assert next(i for i in range(1, d+1) if pow(p, i, power) == 1) == d
            spill = packet//power
            groups[r].append((p, d, power))
            stats["exact orders"] += 1
            if power > r:
                stats["multiple copies"] += 1
            least = min(factor(d))
            if d != least:
                assert spill % geom(p, d//least) == 0
                assert (d//least-1)**2 * 4 >= d-1
                assert spill >= p**(d//least-1)
                stats["composite orders"] += 1
    for r, group in groups.items():
        for (p, d, a), (q, h, b) in combinations(group, 2):
            modulus, size = min(a, b), lcm(d, h)
            terms = rectangle(p, q, modulus)
            assert len(terms) <= size and (r-1) % size == 0
            assert all(pow(z, size, modulus) == 1 for z in terms)
            stats["rectangles"] += 1
            stats["nontrivial in both directions"] += p in terms and q in terms
            if d == h:
                stats["equal orders"] += 1
                if min(a, b)**10 >= min(p, q)**(9*(d-1)):
                    assert max(p, q)**12 >= min(p, q)**d
                    stats["spacing premise"] += 1
    print("Orders and root products", dict(stats))


def corrections():
    orbit = run_path(str(EXPT/"cp335/check_net_returns.py"))
    rows, packets = orbit["orbit"]()
    value = orbit["integer_value"]
    stats = Counter()
    for t in range(len(rows)-3):
        start, mid, pen, end = rows[t:t+4]
        p0, r = max(start, key=lambda p: p**start[p]), max(end, key=lambda p: p**end[p])
        q = max(pen, key=lambda p: p**pen[p])
        omitted = prod(value(f)//q**f.get(q, 0) for f in packets[t+1].values())
        assert omitted == value(pen)//q**pen[q]
        assert value(packets[t+2][q]) % (q-1) == (pen[q]+1) % (q-1)
        all_rows = sorted([(p**e, p, e) for row in (start, mid, pen)
                           for p, e in row.items()], reverse=True)
        boundary = F(value(end), value(start))
        ratio = F(r**end[r], p0**start[p0])
        tail = boundary/ratio
        for mass, p, e in all_rows:
            tail *= F(mass, geom(p, e+1))
        assert tail*ratio == 1
        direct = F(1)
        for i, (mass, p, e) in enumerate(all_rows, 1):
            tail *= F(geom(p, e+1)*(p-1), mass*p)
            direct *= F(mass*p-1, mass*p)
            current = ratio*tail
            assert 0 < current == direct < 1
            assert F(1, current.denominator) <= 1-current <= F(i, mass)
            stats["partial products"] += 1
            stats["same endpoint"] += p0 == r
        stats["triples of steps"] += 1
    print("Successive corrections", dict(stats))


def parameters():
    tested = 0
    for i in range(75, 120):
        rho = F(i, 300)
        v = 2*(1-rho)/3
        u = 1-v
        for j in range(201):
            x = F(j, 300)
            eta = rho + 3*(x-v)/2
            if x < v or eta >= v:
                continue
            w = (1+2*(u+eta))/3
            assert x+2*u < 2 and 2*v > u and eta < F(1, 2)
            kappa = (1-w)/3
            assert max(w+2*kappa, u+eta, 2*eta) < 1
            tested += 1
    assert (1+2*(F(8, 15)+F(7, 20)))/3 == F(83, 90)
    assert F(83, 90)+2*F(1, 30) < 1
    print("Admissible parameter pairs", tested)


if __name__ == "__main__":
    orders()
    corrections()
    parameters()
