"""Exact controls for CP326. Run with the project's Python 3.12.13, assertions enabled."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod
from sys import version_info


def primes_through(n):
    live = bytearray(b"\x01") * (n + 1)
    for i in range(2, isqrt(n) + 1):
        if live[i]:
            live[i * i::i] = bytes(1 + (n - i * i) // i)
    return [i for i in range(2, n + 1) if live[i]]


cap = 10**11
primes = primes_through(isqrt(cap))


def factor(n):
    assert 0 < n <= cap
    ans = {}
    for p in primes:
        if p*p > n:
            break
        while n % p == 0:
            n //= p
            ans[p] = ans.get(p, 0) + 1
    if n > 1:
        ans[n] = 1
    return ans


def packet(p, d):
    return (p**d - 1) // (p - 1)


def order(p, q, d):
    for j in range(1, d+1):
        if pow(p, j, q) == 1:
            return j
    raise AssertionError((p, q, d))


def integer_controls():
    count = edges = binary = lifted = divided = 0
    below = 0
    for p in primes_through(101):
        for d in range(2, 41):
            u = packet(p, d)
            if u > cap:
                break
            count += 1
            factors = factor(u)
            assert prod(q**m for q, m in factors.items()) == u
            orders = {q: order(p, q, d) for q in factors}
            if 2 in factors:
                binary += 1
                assert d % 2 == 0
                assert factors[2] == factor(p+1)[2] + factor(d)[2] - 1
            for ell, n in factor(d).items():
                for j in range(1, n+1):
                    k = d // ell**j
                    part = prod(q**m for q, m in factors.items() if q != 2 and k % orders[q] == 0)
                    assert (p**k - 1)*ell**j % part == 0
                    divided += 1
            base_sum = F(0)
            for q, m in factors.items():
                edges += 1
                h = orders[q]
                assert d % h == 0 and (q-1) % h == 0
                if q != 2 and d % q == 0:
                    lifted += 1
                assert prod(ell**sum(1 for j in range(1, n+1)
                                     if (d // ell**j) % h == 0)
                            for ell, n in factor(d).items()) == d // h
                assert F(d, h)**2 * max(1, F(h*h, q*m)) >= max(1, F(d*d, q*m))
                if q*m < h*h:
                    below += 1
                    i = (q - 1)//h
                    assert 1 <= i < h
                    base_sum += m * F(h*h, q*m)
            # Progression sum before using log q <= 2 log d and the harmonic upper bound.
            bound = sum(h * sum((F(1, j) for j in range(1, h)), F(0))
                        for h in range(1, d+1) if d % h == 0)
            assert base_sum <= bound
    assert packet(3, 5) == 11**2 and 11*2 < 5**2
    print("p <= 101, 2 <= d <= 40, U <= 10^11:", count, "packets,", edges, "prime incidences")
    print("binary cases", binary, "odd incidences with q dividing d", lifted,
          "prime-power divisor checks", divided, "incidences q*m < h^2", below)


def completions():
    # R supplies missing columns only. There is no assertion that R is itself a divisor sum.
    qset = [p for p in primes_through(3000) if p % 6 == 5 and p > 5]
    f = {p: factor(packet(p, 3)) for p in qset}
    for p, factors in f.items():
        assert all(q % 3 == 1 for q in factors)
        if max(factors) <= p:
            assert min(factors)**3 < (p+1)**2 and sum(factors.values()) >= 3
    sel = [p for p in qset if max(f[p]) > p]
    assert len(set(max(f[p]) for p in sel)) == len(sel)
    # Include a true same-date overlap, for example 11^2 and 11867^2 at 19.
    source2 = [11, 17, 23, 29, 41, 47, 113, 653, 11867]
    source4 = [7, 13, 19, 37, 43, 73, 103, 197]
    rows = {p: factor(packet(p, 3 if p in source2 else 5)) for p in source2 + source4}
    assert 19 in rows[11] and 19 in rows[11867]
    assert max(rows[113]) == 991 and 991 in rows[197]
    for p in source4:
        assert all(q % 5 == 1 for q in rows[p])
    total = overlaps = cofed = forced_six = 0
    for k in range(1, 6):
        for chosen in combinations(rows, k):
            copies = {}
            for p in chosen:
                for q, m in rows[p].items():
                    copies[q] = copies.get(q, 0) + m
            assert all(q > 5 for q in copies)
            heights = {}
            for q, m in copies.items():
                h = max(2, m + m % 2)
                while packet(q, h+1) % 3 == 0 or packet(q, h+1) % 5 == 0:
                    h += 2
                heights[q] = h
            b = prod(q**h for q, h in heights.items())
            assert isqrt(b)**2 == b
            rising = {p: max(rows[p]) for p in chosen if p in source2 and max(rows[p]) > p}
            assert len(set(rising.values())) == len(rising)
            assert all(rows[p][q] == 1 and heights[q] >= 4 for p, q in rising.items())
            quartic_out = prod(packet(p, 5) for p in chosen if p in source4)
            b4 = prod(q**4 for q, h in heights.items() if h == 4)
            u = prod(q for q in rising.values() if heights[q] == 4)
            v = prod(q for q in rising.values() if heights[q] >= 6)
            assert prod(p**2 for p in rising) <= (u*v)**2
            assert b4 % (u**4) == 0 and (b//b4) % (v**6) == 0
            assert b % (quartic_out*b4*v) == 0
            total += 1
            overlaps += any(copies[q] > 1 for q in rising.values())
            cofed += any(quartic_out % q == 0 for q in rising.values())
            forced_six += v > 1
    print("quadratic bases through 3000:", len(qset), "rising", len(sel), "other", len(qset)-len(sel))
    print("square completions", total, "rising overlaps", overlaps, "also quartic", cofed,
          "higher receiving exponent on selected prime", forced_six)
    assert min(overlaps, cofed, forced_six) > 0


def linear_controls():
    # Variables w,n,b,v. z = 1-w-n-b. Check all vertices of the rational relaxation.
    systems = [(-1,0,0,0,0), (0,-1,0,0,0), (0,0,-1,0,0), (0,0,0,-1,0),
               (2,0,-1,-4,0), (1,1,1,6,1), (0,0,2,1,1)]
    vertices = set()
    for subset in combinations(systems, 4):
        a = [list(map(F, r)) for r in subset]
        for j in range(4):
            i = next((i for i in range(j, 4) if a[i][j]), None)
            if i is None:
                break
            a[i], a[j] = a[j], a[i]
            a[j] = [x/a[j][j] for x in a[j]]
            for i in range(4):
                if i != j:
                    a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[j])]
        else:
            vtx = tuple(row[4] for row in a)
            if all(sum(x*y for x, y in zip(row, vtx)) <= row[4] for row in systems):
                vertices.add(vtx)
    assert max(w for w, n, b, v in vertices) == F(9, 29)
    assert max(29*w + 7*n for w, n, b, v in vertices) == 9
    assert min(n + F(29,24)*(1-w-n-b) for w, n, b, v in vertices) == F(1,4)
    print("scalar vertices", len(vertices), "max w 9/29, max 29w+7n 9, min n+29z/24 1/4")


if __name__ == "__main__":
    assert __debug__
    print("Python", ".".join(map(str, version_info[:3])))
    integer_controls()
    completions()
    linear_controls()
    print("CP326 finite integer and rational controls passed")
