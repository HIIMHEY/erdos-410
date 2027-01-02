"""Exact stock identities, nested trimming and descendant budgets for CP337."""

from collections import Counter
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
from runpy import run_path


COUNTS = Counter()
ORBIT_UTIL = Path(__file__).resolve().parents[1] / "cp335" / "check_net_returns.py"


def value(factors, selected=None):
    labels = factors if selected is None else selected
    return prod(p**factors[p] for p in labels)


def packet(p, exponent):
    return sum(p**j for j in range(exponent + 1))


def sends(edge, selected):
    factors = Counter()
    for p in selected:
        factors.update(edge[p])
    return factors


def audit_selection(rows, edges, selection):
    imports = []
    spills = []
    gains = Fraction(1)
    for before, after, edge, into, out in zip(
        rows, rows[1:], edges, selection, selection[1:]
    ):
        output = sends(edge, into)
        omitted = sends(edge, set(before) - into)
        kept = value(output, out & output.keys())
        column_stock = value(after, out)
        imported = value(omitted, out & omitted.keys())
        spill = value(output, output.keys() - out)
        assert kept * imported == column_stock
        imports.append(imported)
        spills.append(spill)
        gains *= Fraction(value(output), value(before, into))
    first = value(rows[0], selection[0])
    last = value(rows[-1], selection[-1])
    assert gains == Fraction(last * prod(spills), first * prod(imports))
    COUNTS["exact selected stock identities"] += 1
    return imports, spills, gains


def check_trim(rows, edges, full, retained, original=None):
    assert all(kept <= old for old, kept in zip(full, retained))
    old_in, old_out, _ = original or audit_selection(rows, edges, full)
    new_in, new_out, gains = audit_selection(rows, edges, retained)
    new_in_factor = []
    new_out_factor = []
    for j, (old, kept) in enumerate(zip(full, retained)):
        omitted = old - kept
        if j < len(edges):
            new_in_factor.append(value(sends(edges[j], omitted)))
        if j > 0:
            new_out_factor.append(value(rows[j], omitted))
    assert prod(old_in + new_in_factor) % prod(new_in) == 0
    assert prod(old_out + new_out_factor) % prod(new_out) == 0
    COUNTS["exact nested trimming bounds"] += 1
    return new_in, new_out, gains


def trace_descendants(rows, edges, initial):
    selection = [initial]
    imported = 1
    start_stock = value(rows[0], initial)
    for edge, after in zip(edges, rows[1:]):
        output = sends(edge, selection[-1])
        reached = set(output)
        stock = value(after, reached)
        contribution, remainder = divmod(stock, value(output))
        assert remainder == 0
        imported *= contribution
        assert stock >= start_stock * imported
        selection.append(reached)
        COUNTS["descendant prefix budgets"] += 1
    account = audit_selection(rows, edges, selection)
    assert prod(account[0]) == imported and prod(account[1]) == 1
    return selection, account


def check_orbit(rows, edges):
    for t, before in enumerate(rows[:-1]):
        stop = min(len(rows), t + 8)
        segment = rows[t:stop]
        packets = edges[t:stop - 1]
        for p in before:
            tracked, _ = trace_descendants(segment, packets, {p})
            for i in range(len(segment) - 1):
                for j in range(i + 1, len(segment)):
                    bundle = {q for q in tracked[i] & tracked[j]
                              if segment[j][q] >= segment[i][q]}
                    if not bundle:
                        continue
                    local_rows, local_packets = segment[i:j + 1], packets[i:j]
                    full = tracked[i:j + 1]
                    retained = [bundle, *full[1:-1], bundle]
                    original = audit_selection(local_rows, local_packets, full)
                    new_in, _, _ = check_trim(
                        local_rows, local_packets, full, retained, original
                    )
                    omitted_packet = value(sends(local_packets[0], full[0] - bundle))
                    assert prod(new_in) <= prod(original[0]) * omitted_packet
                    COUNTS["reunion blocks with both endpoints trimmed"] += 1

            retained = [date if j in (0, len(tracked) - 1) else
                        set(sorted(date, reverse=True)[:2])
                        for j, date in enumerate(tracked)]
            check_trim(segment, packets, tracked, retained)


def factor(n):
    factors = Counter()
    for p in range(2, isqrt(n) + 1):
        if p * p > n:
            break
        while n % p == 0:
            factors[p] += 1
            n //= p
    if n > 1:
        factors[n] += 1
    return factors


def odd_square_middle_control():
    rows = [Counter({2: 1, 13: 2, 2819: 2})]
    assert all(factor(p) == {p: 1} for p in rows[0])
    edges = []
    for _ in range(2):
        edge = {p: factor(packet(p, e)) for p, e in rows[-1].items()}
        edges.append(edge)
        rows.append(sends(edge, set(edge)))
    assert list(map(value, rows)) == [2686005218, 4364319969, 6765112419]
    assert rows[1] == {3: 2, 19: 4, 61: 2}
    assert rows[0][13] == rows[2][13] == 2
    descendant, account = trace_descendants(rows, edges, {13})
    selection = [{13}, descendant[1], {13}]
    imported, spill, gain = check_trim(rows, edges, descendant, selection, account)
    assert selection[1] == {3, 61}
    assert imported == [183, 1] and spill == [1, 291]
    correction = prod(Fraction(p - 1, p) for p in selection[1])
    corrected = Fraction(prod(spill), prod(imported)) * correction
    assert gain * correction == corrected == Fraction(3880, 3721)
    direct = Fraction(packet(13, 2), 13**2)
    direct *= prod(1 - Fraction(1, p**(rows[1][p] + 1)) for p in selection[1])
    assert direct == corrected and corrected.denominator % 2 == 1
    assert corrected.numerator % 2 == 0


if __name__ == "__main__":
    rows, edges = run_path(str(ORBIT_UTIL))["orbit"]()
    check_orbit(rows, edges)
    odd_square_middle_control()
    for name, count in sorted(COUNTS.items()):
        print(f"{name}: {count}")
    print("Exact triple 2686005218 -> 4364319969 -> 6765112419 returns 13^2.")
    print("The middle square supplies it through 3^2 and 61^2, with outside input 183.")
    print("The last spill is 291 and the corrected rational is 3880/3721.")
