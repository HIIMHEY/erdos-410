"""Exact finite controls for OUTPUT_CUTOFF.md. Write JSON to stdout."""
from fractions import Fraction as F
from math import prod
import json
from sympy import factorint, primerange

a = F(1, 104)
star = F(5, 519)
assert star > a and 2*star == F(10, 519)
tests = 0
old = []
for beta, gamma, r in [(F(1), F(-1), F(-1)), (F(1, 2), F(1, 416), F(1))]:
    delta = r - (2*gamma-a*beta)
    old.append(str(a - (delta / (8*beta) if beta > F(1, 2) else delta / 4)))
assert old == ["-97/832", "-25/104"]
for i in range(50, 101):
    beta = F(i, 100)
    for gamma in (F(-10**9), F(-1), F(0), beta*a/2, F(1,416), F(100)):
        for delta in (F(1,10**100), a*beta/2, a*beta, a*beta*2, F(1000)):
            r = 2*gamma - a*beta + delta
            d = min(a/2, delta/(2*beta))
            c, cp, eta = a-d, a-d/2, d/4
            assert 0 < c < cp < cp + eta < a
            assert beta*(cp-c) == beta*d/2 > 0
            assert 2*gamma-beta*c <= r-delta/2
            assert 2*gamma-star*beta < r-delta
            tests += 1


def val(n, q):
    assert n > 0
    k = 0
    while n % q == 0:
        n //= q
        k += 1
    return k


packets = orders = twos = lifting = one = 0
for p in primerange(2, 54):
    for d in range(2, 19):
        n = sum(p**i for i in range(d))
        f = {int(q): int(k) for q, k in factorint(n).items()}
        assert prod(q**k for q, k in f.items()) == n
        intrinsic = {}
        for q, k in f.items():
            assert p != q
            h = next(i for i in range(1, d+1) if pow(p, i, q) == 1)
            assert d % h == 0 and (q-1) % h == 0
            if q == 2:
                assert p % 2 and d % 2 == 0 and k == val(d, 2)+val(p+1, 2)-1
                twos += 1
            elif h == 1:
                assert k == val(d, q)
                one += 1
            else:
                v = val(p**h-1, q)
                assert k == v+val(d, q)
                intrinsic[h] = intrinsic.get(h, 1)*q**v
                lifting += int(k > v)
                orders += 1
        for h, part in intrinsic.items():
            assert (p**h-1) % part == 0
        packets += 1
assert lifting and one and twos
print(json.dumps(dict(parameter_grid=tests, bad_old_choices=old, packets=packets,
                      intrinsic_pairs=orders, intrinsic_with_lift=lifting,
                      binary=twos, odd_order_one=one), indent=2))
