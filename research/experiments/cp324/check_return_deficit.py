"""Exact controls for CP324, using only integers and fractions."""

from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import gcd, prod


def packet(p, exponent):
    return (p ** (exponent + 1) - 1) // (p - 1)


def check_batch(rows):
    m = prod(p**e for p, e in rows)
    s = prod(packet(p, e) for p, e in rows)
    common = gcd(m, s)
    i, o = m // common, s // common
    a, b = prod(p for p, _ in rows), prod(p - 1 for p, _ in rows)
    d = gcd(a, b)
    y = [p ** (e + 1) for p, e in rows]
    exact_error = 1 - prod(Fraction(value - 1, value) for value in y)
    upper_error = sum(Fraction(1, value) for value in y)
    gap = a * i - b * o
    assert gap >= d and gap % d == 0
    assert gap == a * i * exact_error
    assert 0 < exact_error <= upper_error
    assert a * i * upper_error >= d
    assert a * i * len(rows) >= d * min(y)
    return d > 1


def order(p, q):
    residue = 1
    for h in range(1, q):
        residue = residue * p % q
        if residue == 1:
            return h
    raise AssertionError((p, q))


def valuation(n, q):
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


def check_cycles():
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
    orders = {(p, q): order(p, q) for p in primes for q in primes if p != q}
    counts = {}
    examples = {}
    for k in range(2, 5):
        counts[k] = 0
        for vertices in permutations(primes, k):
            if vertices[0] != min(vertices):
                continue
            targets = vertices[1:] + vertices[:1]
            exponents = tuple(orders[edge] - 1 for edge in zip(vertices, targets))
            if any(e < 2 or e % 2 for e in exponents):
                continue
            rows = tuple(zip(vertices, exponents))
            packets = tuple(packet(p, e) for p, e in rows)
            incoming = tuple(valuation(s, q) for s, q in zip(packets, targets))
            if any(v > e for v, e in zip(incoming, exponents[1:] + exponents[:1])):
                continue
            carried = prod(q**v for q, v in zip(targets, incoming))
            m = prod(p**e for p, e in rows)
            s = prod(packets)
            a, b = prod(vertices), prod(p - 1 for p in vertices)
            d = gcd(a, b)
            assert m % carried == 0 and s % carried == 0
            spill = s // carried
            assert spill * (a // d) * k >= min(p ** (e + 1) for p, e in rows)
            check_batch(rows)
            counts[k] += 1
            examples.setdefault(k, (vertices, exponents, incoming))
    for k, count in counts.items():
        assert count > 0
        print(f"compatible odd-order cycles of length {k}: {count}, example={examples[k]}")


def check_abstract_dilution():
    # Each vertex has stock one. Its row has a small positive gain, sends
    # 1-1/k to the next cycle vertex and spills the rest. An external input
    # of 1/k per column restores stock. This checks only the flow relaxation.
    for k in range(2, 257):
        gain = Fraction(1, k**3)
        imported = Fraction(1, k)
        designated = 1 - imported
        spill = 1 + gain - designated
        assert designated + imported == 1
        assert k * spill >= 1
        assert spill <= 2 * imported
    print("abstract dilution: exact flow balances and whole-lap debit, k=2..256")


def main():
    types = tuple((p, e) for p in (2, 3, 5, 7) for e in range(1, 5))
    batches = 0
    nontrivial_d = 0
    for size in range(1, 5):
        for rows in combinations_with_replacement(types, size):
            nontrivial_d += check_batch(rows)
            batches += 1
    print(f"unordered row batches of sizes 1..4: {batches}, with gcd(A,B)>1: {nontrivial_d}")
    check_cycles()
    check_abstract_dilution()
    print("all exact CP324 controls passed")


if __name__ == "__main__":
    main()
