"""Exact cofactor and cyclotomic spill controls for CP339."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path
from runpy import run_path


COUNTS = Counter()
ORBIT_UTIL = Path(__file__).resolve().parents[1] / "cp335" / "check_net_returns.py"


def valuation(n, q):
    result = 0
    while n % q == 0:
        result += 1
        n //= q
    return result


@cache
def cyclotomic_value(p, d):
    proper = prod(cyclotomic_value(p, h) for h in range(1, d) if d % h == 0)
    value, remainder = divmod(p**d - 1, proper)
    assert remainder == 0 and value > 0
    return value


def split_packet(factors, targets):
    kept = prod(q**f for q, f in factors.items() if q in targets)
    spill = prod(q**f for q, f in factors.items() if q not in targets)
    return kept, spill


def check_row(p, e, factors, targets):
    kept, spill = split_packet(factors, targets)
    assert p**(e + 1) == (p - 1) * spill * kept + 1
    assert Fraction(p**(e + 1), (p - 1) * spill * kept) == 1 + Fraction(1, p**(e + 1) - 1)
    COUNTS["nonzero row-form controls"] += 1
    COUNTS["zero spill controls"] += spill == 1
    for d in range(3, min(31, e + 1) + 1, 2):
        if (e + 1) % d:
            continue
        factor = cyclotomic_value(p, d)
        assert kept * spill % factor == 0
        retained = prod(q**valuation(factor, q) for q in targets)
        assert factor % retained == 0
        assert kept % retained == 0 and spill % (factor // retained) == 0
        COUNTS["cyclotomic spill divisibility controls"] += 1
    return spill


def check_orbit(rows, packets):
    for before, after, transition in zip(rows, rows[1:], packets):
        targets = [set(q for q in after if 2 < q <= bound) for bound in (13, 257, 4096)]
        targets.append(set(sorted(after.keys() - {2}, reverse=True)[:3]))
        for selected in targets:
            terminal_spill = prod(q**f for q, f in after.items() if q not in selected)
            for cutoff in (19, 101, 809):
                spill = prod(check_row(p, e, transition[p], selected)
                             for p, e in before.items()
                             if p <= cutoff and p != 2 and e % 2 == 0)
                assert terminal_spill % spill == 0
                COUNTS["whole-column spill comparisons"] += 1


if __name__ == "__main__":
    rows, packets = run_path(str(ORBIT_UTIL))["orbit"]()
    check_orbit(rows, packets)
    assert check_row(3, 4, {11: 2}, {11}) == 1
    assert cyclotomic_value(3, 5) == 11**2
    assert check_row(13, 2, {3: 1, 61: 1}, {61}) == 3
    for label, count in sorted(COUNTS.items()):
        print(f"{label}: {count}")
    print("81 -> 121 has a zero-spill choice on this finite scale.")
    print("The quadratic packet on 13 spills exactly a factor 3 when retaining 61.")
