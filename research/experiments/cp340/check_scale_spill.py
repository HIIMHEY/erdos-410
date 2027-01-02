"""Exact tests for the deterministic large-base split and the smaller bridge."""

from collections import Counter
from fractions import Fraction
from math import prod
from pathlib import Path
from runpy import run_path


COUNTS = Counter()
EXPERIMENTS = Path(__file__).resolve().parents[1]
DESCENDANT_UTIL = run_path(str(EXPERIMENTS / "cp337" / "check_descendant_budget.py"))


def audit_split(rows, edges, start, finish, cutoff, extra):
    value, sends = DESCENDANT_UTIL["value"], DESCENDANT_UTIL["sends"]
    a0, a1, a2 = rows
    first, second = edges
    original = sends(first, start)
    initial_residual = sends(first, set(a0) - start)
    if value(initial_residual) > cutoff:
        return None
    high = {p for p in original if p > cutoff}
    low = set(a1) - high
    c = value(original, original.keys() - high)
    d = value(original, high)
    assert all(a1[p] == original[p] for p in high)
    assert value(a1, high) == d
    assert value(a1, low) == c * value(initial_residual)
    assert value(a1) == c * d * value(initial_residual)

    high_output = sends(second, high)
    low_output = sends(second, low)
    j = value(low_output, finish & low_output.keys())
    k = value(high_output, high_output.keys() - finish)
    m0, m2 = value(a0, start), value(a2, finish)
    assert value(high_output, finish & high_output.keys()) * j == m2
    assert value(low_output) % j == 0
    assert value(a2) // m2 == k * (value(low_output) // j)
    first_gain = Fraction(value(original), m0)
    second_gain = Fraction(value(high_output), d)
    assert first_gain * second_gain == Fraction(m2 * c * k, m0 * j)

    all_labels = start | finish | extra
    c_selected = value(original, (p for p in original if p <= cutoff and p in all_labels))
    c_other, remainder = divmod(c, c_selected)
    assert remainder == 0
    correction = prod(Fraction(p - 1, p) for p in start)
    endpoint_part = Fraction(m2 * c_selected, m0 * j)
    om = endpoint_part * c_other * k * correction
    assert om == first_gain * second_gain * correction
    assert om.denominator % 2 == 1 and om.numerator % 2 == 0
    COUNTS["corrected residual exchange identities"] += 1
    COUNTS["deterministic splits with a nonempty high part"] += bool(high)
    COUNTS["deterministic splits with outside initial input"] += bool(initial_residual)
    COUNTS["positive smaller-base contribution at the terminal bundle"] += j > 1

    lower = max(3, value(initial_residual))
    above = {p for p in low if p > lower}
    assert all(a1[p] == original[p] for p in above)
    smaller_supplies = sends(second, above)
    assert j % value(smaller_supplies, finish & smaller_supplies.keys()) == 0
    for p in above:
        if not second[p].keys() & finish:
            continue
        copies, supplier = max((first[q].get(p, 0), q) for q in start)
        assert copies * len(start) >= a1[p]
        length = a0[supplier] + 1
        if p > length:
            assert supplier % p != 1 and pow(supplier, length, p**copies) == 1
            assert pow(supplier, length, p**(copies + 1)) != 1
            COUNTS["intrinsic selected contributor checks"] += 1
    COUNTS["smaller-base interval supplies with no other initial donor"] += bool(above)
    return c, j, k


def finite_controls(rows, edges):
    for t in range(len(edges) - 1):
        a0, _, a2 = rows[t:t + 3]
        start = set(a0) - {2}
        finish = set(sorted(a2.keys() - {2}, reverse=True)[:2])
        if not start or not finish:
            continue
        for cutoff in (17, 257, 65537):
            extra = {p for p in set(a0) | set(a2) if p <= 13}
            audit_split(rows[t:t + 3], edges[t:t + 2], start, finish, cutoff, extra)


def odd_square_middle():
    factor = DESCENDANT_UTIL["factor"]
    rows = [Counter({2: 1, 13: 2, 2819: 2})]
    edges = []
    for _ in range(2):
        edge = {p: factor(sum(p**j for j in range(e + 1))) for p, e in rows[-1].items()}
        after = Counter()
        for packet in edge.values():
            after.update(packet)
        rows.append(after)
        edges.append(edge)
    c, j, k = audit_split(rows, edges, {13, 2819}, {13}, 5, {2, 3, 5})
    assert (c, j, k) == (3, 13, 40030251)
    assert prod(p**e for p, e in rows[2].items()) == 6765112419
    assert rows[2][13] == 2
    print("Finite square middle: C = 3, J = 13; the original and outside rows supply one 3 each.")


if __name__ == "__main__":
    rows, edges = run_path(str(EXPERIMENTS / "cp335" / "check_net_returns.py"))["orbit"]()
    finite_controls(rows, edges)
    odd_square_middle()
    for label, count in sorted(COUNTS.items()):
        print(f"{label}: {count}")
