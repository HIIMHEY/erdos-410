"""Exact checks for traffic counts and the inventory partition."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
from runpy import run_path


COUNTS = Counter()
ORBIT_UTIL = Path(__file__).resolve().parents[1] / "cp335" / "check_net_returns.py"
DESCENDANT_UTIL = Path(__file__).resolve().parents[1] / "cp337" / "check_descendant_budget.py"


def valuation(n, q):
    power = 0
    while n % q == 0:
        power += 1
        n //= q
    return power


def descendants(edge, source):
    return set().union(*(edge[p].keys() for p in source))


def weighted_traffic(traffic, b):
    width_sum = 0
    factor = 0
    for amount in traffic:
        factor = 1 + b * factor
        width_sum += amount * factor
    return width_sum


def backward_width(rows, edges, corridor, cutoff, m, keep_small_at_end):
    """Test width accounting with exact packet support and depth order."""
    selected = {p for p in corridor[-1] if keep_small_at_end or p > cutoff}
    final_small = sum(p <= cutoff for p in selected)
    traffic = []
    count = 0
    for j in range(len(edges) - 1, 0, -1):
        before, edge = rows[j], edges[j]
        large = {q for q in corridor[j + 1] if q > cutoff}
        small = {p for p in corridor[j] if p <= cutoff}
        possible = {p for p in small if edge[p].keys() & large}
        traffic.append(len(possible))
        joined = {p for p in possible if edge[p].keys() & selected & large}
        picks = set(joined)
        for q in selected:
            if q > cutoff or q == 2:
                continue
            depths = []
            for p in small - joined:
                f = edge[p].get(q, 0)
                if f and before[p] >= 2:
                    d = before[p] + 1
                    intrinsic = f - valuation(d, q)
                    if intrinsic > 0:
                        assert p % q != 1 and pow(p, q - 1, q**intrinsic) == 1
                        depths.append((-intrinsic, p))
            picks.update(p for _, p in sorted(depths)[:m - 1])
        assert len(picks) <= len(possible) + (m - 1) * sum(q <= cutoff for q in selected)
        count += len(picks)
        selected = picks | (corridor[j] - small)
    start_width = final_small * sum((m - 1)**j for j in range(1, len(traffic) + 1))
    limit = weighted_traffic(reversed(traffic), m - 1) + start_width
    assert count <= limit
    COUNTS["exact backward traffic bounds"] += 1
    COUNTS["strict improvements over all-date traffic"] += (
        len(traffic) > 1 and limit < (
            start_width + weighted_traffic([max(traffic)] * len(traffic), m - 1)
        )
    )


def check_actual_corridors(rows, edges):
    for start in range(len(rows) - 2):
        stop = min(start + 13, len(rows))
        window = rows[start:stop]
        packets = edges[start:stop - 1]
        for seed in (set(window[0]), {max(window[0])}):
            corridor = [seed]
            for edge in packets:
                corridor.append(descendants(edge, corridor[-1]))
            for cutoff in (13, 101, 1009):
                if not any(p > cutoff for p in corridor[-1]):
                    continue
                for m in (2, 3):
                    backward_width(window, packets, corridor, cutoff, m, False)
                    backward_width(window, packets, corridor, cutoff, m, True)


def full_value(factors, primes):
    result = 1
    for p in primes:
        result *= p**factors[p]
    return result


def check_inventory_partition(rows):
    n = len(rows) - 1
    for cutoff in (7, 19, 101):
        inventories = defaultdict(list)
        for t, row in enumerate(rows):
            large = tuple(sorted((p, row[p]) for p in row if p > cutoff))
            if large and full_value(row, (p for p in row if p <= cutoff)) <= 100000:
                inventories[large].append(t)
        for maximum_length in (3, 8, 13):
            for inventory, dates in inventories.items():
                gaps = list(zip(dates, dates[1:]))
                long_gaps = [(u, v) for u, v in gaps if v - u > maximum_length]
                short_gaps = [(u, v) for u, v in gaps if v - u <= maximum_length]
                assert len(dates) == 1 + len(long_gaps) + len(short_gaps)
                assert len(long_gaps) * maximum_length <= n
                parity_witnesses = set()
                for u, v in short_gaps:
                    assert all(rows[u][p] == rows[v][p] == e for p, e in inventory)
                    bad = next((t for t in range(u + 1, v)
                                if 2 in rows[t] or any(e % 2 for e in rows[t].values())), None)
                    if bad is not None:
                        even_date = bad if 2 in rows[bad] else bad + 1
                        assert 2 in rows[even_date] and u < even_date <= v
                        assert even_date not in parity_witnesses
                        parity_witnesses.add(even_date)
                COUNTS["short intervals for repeated actual inventories"] += len(short_gaps)
                COUNTS["distinct even witnesses within inventory classes"] += len(parity_witnesses)


def check_losses_of_dominant_powers(rows):
    stocks = [full_value(row, row) for row in rows]
    seen = {}
    for t, row in enumerate(rows):
        candidates = [p for p, e in row.items() if p > 2 and p**e >= 17]
        if not candidates:
            continue
        p = max(candidates, key=lambda q: q**row[q])
        end = p**row[p]
        if p in seen:
            u, start = seen[p]
            assert u < t and stocks[u] <= stocks[t]
            original_loss = start // gcd(start, end)
            terminal_residual = stocks[t] // end
            assert original_loss <= terminal_residual
            COUNTS["loss bound with a repeated dominant label"] += 1
            COUNTS["strictly decreasing dominant exponents"] += start > end
        seen[p] = t, end


def check_endpoint_factors(rows, edges):
    audit_selection = run_path(str(DESCENDANT_UTIL))["audit_selection"]
    for t in range(len(edges) - 1):
        before, middle, after = rows[t:t + 3]
        odd_before = set(before) - {2}
        odd_after = set(after) - {2}
        if not odd_before or not odd_after:
            continue
        p = max(odd_before, key=lambda q: q**before[q])
        q = max(odd_after, key=lambda q: q**after[q])
        selected = [{p}, set(middle) - {2}, {q}]
        imported, spilled, gains = audit_selection(
            [before, middle, after], edges[t:t + 2], selected
        )
        endpoint = Fraction(q**after[q], p**before[p])
        factor = prod(Fraction(z - 1, z) for date in selected[:-1] for z in date)
        cofactor = Fraction(prod(spilled), prod(imported)) * factor
        corrected = endpoint * cofactor
        direct = prod(1 - Fraction(1, z**(row[z] + 1))
                      for row, date in zip((before, middle), selected)
                      for z in date)
        assert corrected == gains * factor == direct
        assert 0 < corrected < 1
        assert corrected.denominator % 2 == 1 and corrected.numerator % 2 == 0
        dropped = full_value(after, set(after) - {q})
        assert max(Fraction(1), 1 / endpoint) <= dropped
        COUNTS["expanded corrected endpoint forms"] += 1
        COUNTS["forms with a change of endpoint label"] += p != q


if __name__ == "__main__":
    rows, edges = run_path(str(ORBIT_UTIL))["orbit"]()
    check_actual_corridors(rows, edges)
    check_inventory_partition(rows)
    check_losses_of_dominant_powers(rows)
    check_endpoint_factors(rows, edges)
    assert weighted_traffic([0] * 7 + [3], 1) == 24
    assert weighted_traffic([3] * 8, 1) == 108
    for label, count in sorted(COUNTS.items()):
        print(f"{label}: {count}")
    print("With one preferred donor and eight interior dates:")
    print("three final entrants give width sum 24; three entrants at every step give 108.")
