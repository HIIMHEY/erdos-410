"""Finite root-product and full-column checks for CP336."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, isqrt, prod
from pathlib import Path
from runpy import run_path


COUNTS = Counter()
ORBIT_UTIL = Path(__file__).resolve().parents[1] / "cp335" / "check_net_returns.py"


def packet(p, e):
    return sum(p**i for i in range(e + 1))


def valuation(n, q):
    exponent = 0
    while n % q == 0:
        n //= q
        exponent += 1
    return exponent


def intrinsic_depths(before, q, full):
    intrinsic = {}
    for p, e in before.items():
        f = full.get(p, 0)
        d = e + 1
        if p == q or pow(p, d, q) != 1:
            assert f == 0
            continue
        lifting = valuation(d, q)
        if p % q == 1:
            assert f == lifting
            COUNTS["order-one rows"] += 1
        else:
            depth = f - lifting
            assert depth > 0
            modulus = q**depth
            assert pow(p, q - 1, modulus) == 1
            assert pow(p, q - 1, modulus * q) != 1
            intrinsic[p] = depth
            COUNTS["positive depths"] += 1
        COUNTS["positive lifting terms"] += lifting > 0
    return intrinsic


def floor_root(n, degree):
    if degree == 2:
        return isqrt(n)
    low, high = 1, 1 << ((n.bit_length() + degree - 1) // degree)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**degree <= n:
            low = mid
        else:
            high = mid
    return low


def check_root_products(q, intrinsic):
    by_depth = sorted(intrinsic, key=lambda p: (-intrinsic[p], p))
    for rank in (2, 3, 4):
        if len(by_depth) < rank:
            continue
        first = by_depth[:rank]
        power = rank * floor_root(q - 1, rank)
        limit = q ** intrinsic[first[-1]]
        assert power >= limit.bit_length() or limit <= max(first)**power
        COUNTS["rank bounds"] += 1

    for k in (1, 2, 3, 5):
        bins = defaultdict(list)
        for p, depth in intrinsic.items():
            if q**depth > p ** (2 * k):
                # 2**(2**j) <= p < 2**(2**(j+1)).
                j = (p.bit_length() - 1).bit_length() - 1
                bins[j].append(p)
        for primes in bins.values():
            n = len(primes)
            size = comb(n + k, k)
            assert size <= q - 1
            COUNTS["dyadic root counts"] += 1
            if size > 120:
                continue
            modulus = q ** min(intrinsic[p] for p in primes)
            products = {
                prod(factors)
                for j in range(k + 1)
                for factors in combinations_with_replacement(primes, j)
            }
            assert len(products) == size
            assert all(0 < value < modulus and pow(value, q - 1, modulus) == 1
                       for value in products)
            COUNTS["distinct checked products"] += size


def psi(value, cutoff):
    """exp((log(value) - log(cutoff))_+), kept as a rational."""
    return max(Fraction(1), Fraction(value, cutoff))


def check_column(q, full, depths, eligible, tracked, cutoff):
    preferred = min((p for p in depths if p in eligible),
                    key=lambda p: (-depths[p], p), default=None)
    y = full.get(preferred, 0)
    v = sum(f for p, f in full.items() if p in eligible and p != preferred)
    z = sum(f for p, f in full.items() if p not in eligible)
    assert y + v + z == sum(full.values())
    entire = psi(q ** (y + v + z), cutoff)
    incoming = psi(q**y, cutoff)
    delta = entire / incoming
    assert delta == min(q ** (v + z), entire)
    outside = preferred not in tracked
    charge = min(q**z, delta) * (incoming if outside else 1)
    retained = incoming if not outside else Fraction(1)
    assert entire / retained <= q**v * charge
    COUNTS["exact column bounds"] += 1
    COUNTS["active light preferred edges outside the selection"] += (
        entire > 1 and incoming == 1 and outside and preferred is not None
    )
    return retained, charge * q**v, preferred


def check_saved_orbit(rows, packets):
    for before, after, edge in zip(rows, rows[1:], packets):
        columns = {
            q: {p: fac[q] for p, fac in edge.items() if q in fac}
            for q in after if q != 2
        }
        depths = {q: intrinsic_depths(before, q, full) for q, full in columns.items()}
        for q in columns:
            check_root_products(q, depths[q])
        for bound, cutoff, min_exponent in ((31, 49, 1), (101, 625, 2), (257, 1024, 4)):
            tracked = {p for p in before.keys() | after.keys() if 2 < p <= bound}
            eligible = {p for p, e in before.items() if p <= 257 and e >= min_exponent}
            source = {p: psi(prod(q**f for q, f in edge[p].items()), cutoff)
                      for p in before if p in tracked}
            outgoing = defaultdict(lambda: Fraction(1))
            charge = Fraction(1)
            for q in columns.keys() & tracked:
                kept, cost, preferred = check_column(
                    q, columns[q], depths[q], eligible, tracked, cutoff
                )
                outgoing[preferred] *= kept
                charge *= cost
            assert all(amount >= outgoing[p] for p, amount in source.items())
            before_value = prod(p**e for p, e in before.items())
            after_value = prod(q**f for q, f in after.items())
            stock_in = prod(psi(p**e, cutoff) for p, e in before.items() if p in tracked)
            stock_out = prod(psi(q**f, cutoff) for q, f in after.items() if q in tracked)
            row_loss = prod(amount / outgoing[p] for p, amount in source.items())
            assert row_loss <= stock_in / stock_out * Fraction(after_value, before_value) * charge
            COUNTS["rational potential balances"] += 1


def check_synthetic_columns():
    primes = [p for p in range(3, 2200, 2)
              if all(p % i for i in range(2, isqrt(p) + 1))]
    for q in (7, 13, 19, 31):
        length = 3 * q if q < 19 else 9
        before = {p: length - 1 for p in primes if pow(p, 3, q) == 1}
        # Alternate exact full lengths within the subgroup.
        for p in list(before)[::3]:
            before[p] = 2
        outputs = {p: packet(p, e) for p, e in before.items()}
        full = {p: valuation(value, q) for p, value in outputs.items()}
        depths = intrinsic_depths(before, q, full)
        check_root_products(q, depths)
        eligible = {p for p, e in before.items() if e > 2}
        preferred = min((p for p in eligible if p in depths),
                        key=lambda p: (-depths[p], p))
        cutoff = outputs[preferred]
        _, _, selected = check_column(q, full, depths, eligible, {q}, cutoff)
        assert selected == preferred
        assert q**full[preferred] <= outputs[preferred] == cutoff < q**sum(full.values())
        assert prod(outputs.values()) % q**sum(full.values()) == 0
        COUNTS["full preferred packet at cutoff with a larger merged power"] += 1

    # The full exponent cannot be replaced by an incoming exponent.
    a0 = (11 * 23) ** 2
    a1 = packet(11, 2) * packet(23, 2)
    assert a1 == 7**2 * 19 * 79 and a0 == 64009
    assert valuation(packet(11, 2), 7) == valuation(packet(23, 2), 7) == 1
    assert psi(7, 7) == 1 and psi(7**2, 7) == 7
    a2 = packet(7, 2) * packet(19, 1) * packet(79, 1)
    assert packet(7, 2) == 3 * 19 and valuation(a2, 19) == 1


if __name__ == "__main__":
    rows, packets = run_path(str(ORBIT_UTIL))["orbit"]()
    check_saved_orbit(rows, packets)
    check_synthetic_columns()
    for item, count in sorted(COUNTS.items()):
        print(f"{item}: {count}")
    print("The actual triple from 64009 pairs one copy of 7 from each source.")
    print("The merged 7^2 supplies 19 at the next update. Neither incoming singleton does.")
