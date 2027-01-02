"""Exact checks for the reduced boundary and the two date congruence."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from platform import python_version


ROOT = Path(__file__).resolve().parents[3]
ARCHIVE = ROOT / "research/notes/cp026-submission/extracted/Erdos410_Research_Round3"


def geom(base, exponent):
    return (base ** (exponent + 1) - 1) // (base - 1)


def integer_value(factors):
    return prod(p**e for p, e in factors.items())


def factor_through(value, primes):
    factors = {}
    for p in primes:
        while value % p == 0:
            value //= p
            factors[p] = factors.get(p, 0) + 1
    assert value == 1
    return factors


def orbit():
    certificate_file = ARCHIVE / "round2/outputs/deep_orbit_pratt_certificates.json"
    certificates = json.loads(certificate_file.read_bytes())["certificates"]
    certified = {2}
    for p in sorted(map(int, certificates)):
        if p == 2:
            continue
        certificate = certificates[str(p)]
        factors = {int(q): e for q, e in certificate["factors"].items()}
        assert all(q in certified and e > 0 for q, e in factors.items())
        assert integer_value(factors) == p - 1
        base = certificate["base"]
        assert pow(base, p - 1, p) == 1
        assert all(gcd(pow(base, (p - 1) // q, p) - 1, p) == 1 for q in factors)
        certified.add(p)

    orbit_file = ARCHIVE / "outputs/deep_orbit_2/orbit_records.jsonl"
    rows, values = [], [2]
    for idx, line in enumerate(orbit_file.read_text(encoding="utf-8").splitlines()):
        record = json.loads(line)
        factors = {int(p): e for p, e in record["factorization"].items()}
        assert all(p in certified and e > 0 for p, e in factors.items())
        assert record["k"] == idx
        assert integer_value(factors) == int(record["a"]) == values[-1]
        values.append(prod(geom(p, e) for p, e in factors.items()))
        assert values[-1] == int(record["next"])
        rows.append(factors)

    packets = []
    for before, after in zip(rows, rows[1:]):
        step = {p: factor_through(geom(p, e), after) for p, e in before.items()}
        recombined = Counter()
        for packet in step.values():
            recombined.update(packet)
        assert recombined == after
        packets.append(step)

    print(f"Python {python_version()}. Certified {len(certified)} primes and {len(rows)} seed-2 steps.")
    print(f"Full packet factorizations checked on {len(packets)} edges with both endpoints factored.")
    return rows, packets


def check_boundary(rows, packets, dated_sets):
    selected_powers = [
        integer_value({p: rows[t][p] for p in primes}) for t, primes in dated_sets
    ]
    numerator, denominator = selected_powers[-1], selected_powers[0]
    direct_gain = Fraction(1)
    signed = Counter()
    upper_gain = Fraction(1)
    for (t, sources), (_, targets), next_power in zip(
        dated_sets, dated_sets[1:], selected_powers[1:]
    ):
        stock = Counter()
        for p in sources:
            exponent = rows[t][p]
            packet = packets[t][p]
            stock.update(packet)
            signed.update(packet)
            signed[p] -= exponent
            direct_gain *= Fraction(geom(p, exponent), p**exponent)
            upper_gain *= Fraction(p, p - 1)
        kept = integer_value({q: f for q, f in stock.items() if q in targets})
        spill, rest = divmod(integer_value(stock), kept)
        imported, missing = divmod(next_power, kept)
        assert rest == missing == 0
        numerator *= spill
        denominator *= imported

    boundary = Fraction(numerator, denominator)
    independently_reduced = Fraction(
        prod(p**v for p, v in signed.items() if v > 0),
        prod(p**-v for p, v in signed.items() if v < 0),
    )
    assert boundary == direct_gain == independently_reduced
    assert boundary <= upper_gain
    if any(primes for _, primes in dated_sets[:-1]):
        assert 1 < boundary < upper_gain
        if boundary < 2:
            assert boundary.denominator > 1
    if 1 < boundary and boundary.denominator == 1:
        assert boundary >= 2
    return boundary, gcd(numerator, denominator), selected_powers[0] == selected_powers[-1]


def check_blocks(rows, packets):
    counts = Counter()
    witness = None
    for start in range(len(rows) - 1):
        for stop in range(start + 1, min(start + 6, len(rows) - 1) + 1):
            selections = [
                [(t, tuple(rows[t])) for t in range(start, stop + 1)],
                [(t, tuple(sorted(rows[t], reverse=True)[:2])) for t in range(start, stop + 1)],
                [(t, tuple(p for p in rows[t] if p > 31)) for t in range(start, stop + 1)],
                [
                    (t, tuple(p for p in rows[t] if p % 2) if t % 2 == 0 else ())
                    for t in range(start, stop + 1)
                ],
            ]
            for p, e in rows[start].items():
                if p < 7 or rows[stop].get(p) != e:
                    continue
                # Choose the actual interior ancestors of this terminal label.
                path = [(stop, (p,))]
                reached = {p}
                for t in range(stop - 1, start, -1):
                    reached = {q for q, factors in packets[t].items() if reached.intersection(factors)}
                    path.append((t, tuple(sorted(reached))))
                path.append((start, (p,)))
                selections.append(list(reversed(path)))

            for selection in selections:
                boundary, cancelled, returns = check_boundary(rows, packets, selection)
                counts["selections"] += 1
                if returns and 1 < boundary < 2:
                    counts["positive exact returns below doubling"] += 1
                    if cancelled > 1:
                        counts["those returns with cancellation"] += 1
                        if witness is None:
                            witness = (selection, boundary, cancelled)
    print(f"Reduced boundary checks: {dict(counts)}")
    print(f"First exact return with cancellation and gain below doubling: {witness}")
    assert witness is not None


def v2(number):
    return (number & -number).bit_length() - 1


def check_corrections(rows, packets):
    signs = Counter()
    negative = None
    positive = None
    for start in range(len(rows) - 3):
        dated_sets = [
            (t, tuple(p for p in rows[t] if p % 2 == 1))
            for t in range(start, start + 4)
        ]
        selected = [(t, p) for t, ps in dated_sets[:-1] for p in ps]
        if not selected:
            continue
        boundary, _, _ = check_boundary(rows, packets, dated_sets)
        for adjusted in (set(selected), {min(selected, key=lambda item: item[1])}, set()):
            correction = prod(Fraction(p - 1, p) for _, p in adjusted)
            expected = Fraction(1)
            for t, p in selected:
                e = rows[t][p]
                expected *= (
                    1 - Fraction(1, p ** (e + 1))
                    if (t, p) in adjusted
                    else Fraction(geom(p, e), p**e)
                )
            combined = boundary * correction
            assert combined == expected and combined != 1
            actual_v2 = v2(combined.numerator) - v2(combined.denominator)
            assert actual_v2 == (
                sum(v2(geom(p, rows[t][p])) for t, p in selected)
                + sum(v2(p - 1) for _, p in adjusted)
            )
            signs["below 1" if combined < 1 else "above 1"] += 1
            if adjusted and combined < 1:
                negative = combined
            if adjusted and combined > 1:
                positive = combined
    assert negative is not None and positive is not None
    paired = negative**2 * positive**3
    assert v2(paired.numerator) - v2(paired.denominator) > 0
    print(f"Corrected boundary controls on odd-base rows: {dict(signs)}.")
    print("Positive integer powers of one corrected ratio of each real sign still give a nontrivial product.")


def power_at_least(base, exponent, threshold):
    """Compare an integer power with a threshold, capping intermediate products."""
    value = 1
    while exponent:
        if exponent % 2:
            value = min(threshold, value * base)
        exponent //= 2
        base = min(threshold, base * base)
    return value >= threshold


def check_two_dates(p, e, k, packet, exponents, next_packets):
    output = geom(p, e)
    assert output == integer_value(packet)
    returns = {q: next_packets[q][p] for q in packet if p in next_packets[q]}
    assert sum(returns.values()) <= k
    cofactor = integer_value({q: u for q, u in packet.items() if q not in returns})
    imported = integer_value({q: exponents[q] - packet[q] for q in returns})
    length_lcm = lcm(*(exponents[q] + 1 for q in returns))
    assert pow(cofactor, length_lcm, p) == 1
    if cofactor > 1:
        assert power_at_least(cofactor, length_lcm, p + 1)
    if all(v >= 2 for v in returns.values()) and length_lcm % p:
        assert cofactor > 1

    square_middle = all(q % 2 and f % 2 == 0 for q, f in exponents.items())
    if square_middle and isqrt(output)**2 != output:
        f_max = max((exponents[q] for q in returns), default=1)
        assert power_at_least(cofactor * imported, (f_max + 1)**k, (p + 1) // 2)
        if cofactor == 1:
            assert imported > 1 and power_at_least(imported, f_max, (p + 1) // 2)
    return cofactor, imported, returns, square_middle


def check_two_date_orbit(rows, packets):
    counts = Counter()
    for t in range(len(rows) - 2):
        for p, e in rows[t].items():
            if p == 2 or p not in rows[t + 2]:
                continue
            cofactor, imported, returns, square_middle = check_two_dates(
                p, e, rows[t + 2][p], packets[t][p], rows[t + 1], packets[t + 1]
            )
            counts["all repeated odd labels"] += 1
            counts["with related immediate supplier"] += bool(returns)
            counts["all original factors return"] += cofactor == 1
            counts["odd square middle"] += square_middle
            counts["nonempty outside supply at returning recipients"] += imported > 1
    print(f"Two date return checks on seed 2: {dict(counts)}")

    # This control specifies actual full middle powers and their next update.
    # It does not assert a predecessor for the middle integer.
    p, e, k = 13, 2, 2
    middle = {3: 2, 61: 2}
    packets_next = {3: {13: 1}, 61: {3: 1, 13: 1, 97: 1}}
    assert all(integer_value(packets_next[q]) == geom(q, f) for q, f in middle.items())
    cofactor, imported, returns, square_middle = check_two_dates(
        p, e, k, {3: 1, 61: 1}, middle, packets_next
    )
    assert (cofactor, imported, returns, square_middle) == (1, 183, {3: 1, 61: 1}, True)
    print("Odd square middle control 183^2: all original copies enter returning rows, with outside product 183.")


def determinant(rows):
    size = len(rows)
    answer = 0
    for perm in permutations(range(size)):
        parity = sum(perm[i] > perm[j] for i in range(size) for j in range(i + 1, size))
        answer += (-1)**parity * prod(rows[i][perm[i]] for i in range(size))
    return answer


def check_weighted_relation(rows, packets):
    matrix = [[2, 0, -1], [0, 3, -1], [1, 1, 1]]
    denominator = determinant(matrix)
    weights = [
        determinant([[int(i == 2) if j == index else a for j, a in enumerate(row)]
                     for i, row in enumerate(matrix)])
        for index in range(3)
    ]
    assert denominator == sum(weights) == 11
    assert weights == [3, 2, 6] and all(sum(a * b for a, b in zip(row, weights)) == 0 for row in matrix[:2])
    assert sum(weights) <= 3 * 3**2

    # These are the actual selected ratios on the first two seed-2 edges.
    g1, _, _ = check_boundary(rows, packets, [(0, (2,)), (1, (3,))])
    g2, _, _ = check_boundary(rows, packets, [(1, (3,)), (2, (2,))])
    assert g1 == Fraction(3, 2) and g2 == Fraction(4, 3)
    assert g1 * g2 == 2
    print("Exact Cramer weights (3, 2, 6). The two initial binary/ternary ratios cancel at label 3 and give 2.")


if __name__ == "__main__":
    factor_rows, row_packets = orbit()
    check_blocks(factor_rows, row_packets)
    check_corrections(factor_rows, row_packets)
    check_two_date_orbit(factor_rows, row_packets)
    check_weighted_relation(factor_rows, row_packets)
