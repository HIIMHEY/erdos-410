"""Exact controls for CP345's height margins, shared packets and root count."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from pathlib import Path
from runpy import run_path


EXPERIMENTS = Path(__file__).resolve().parents[1]


def unit_sum(base, length):
    return (base**length - 1) // (base - 1)


def valuation(value, prime):
    count = 0
    while value % prime == 0:
        value //= prime
        count += 1
    return count


def parameter_margins():
    tested = 0
    for rho_num in range(75, 120):
        rho = Fraction(rho_num, 300)
        v = 2*(1-rho)/3
        u = 1-v
        for x_num in range(201):
            x = Fraction(x_num, 300)
            eta = rho + Fraction(3, 2)*(x-v)
            if x < v or eta >= v:
                continue
            assert v*v - 2*(v-rho)/3 == (v-1)*(v-Fraction(2, 3)) > 0
            assert u+x/v < 2 and eta < Fraction(1, 2)
            tau = (eta + Fraction(1, 2))/2
            w = (1+2*(u+eta))/3
            kappa = (1-w)/4
            assert max(2*eta, w+2*kappa, u+eta, Fraction(1, 2)+tau) < 1
            tested += 1
    print(f"Exact cross-height and mass margins on {tested} parameter pairs.")


def changed_packets(rows, packets, value):
    # Use the complete initial packet and the separately recomputed product
    # from all other original rows. Record actual common later prime powers.
    recorded = defaultdict(list)
    retained = Counter()
    for time in range(len(packets)-1):
        start, middle = rows[time:time+2]
        base = max(start, key=lambda p: p**start[p])
        length = start[base]+1
        exact_packet = unit_sum(base, length)
        other = prod(value(fs) for p, fs in packets[time].items() if p != base)
        assert value(middle) == exact_packet*other
        for prime, first_power in packets[time][base].items():
            for q, transfer in packets[time+1][prime].items():
                # The calculation includes full powers and distinguishes them
                # from the valuations the initial source supplies.
                if prime == 2:
                    continue
                assert middle[prime] == first_power + valuation(other, prime)
                assert q**transfer <= unit_sum(prime, middle[prime]+1)
                recorded[base, prime, q].append((length, exact_packet, other, first_power))
                retained["linked supplier incidences"] += 1

    for (base, prime, _), records in recorded.items():
        for (length, first, s, j), (next_length, second, t, k) in combinations(records, 2):
            common = gcd(first, second)
            assert common == unit_sum(base, gcd(length, next_length))
            assert common % prime**min(j, k) == 0
            assert (common*s*t) % gcd(first*s, second*t) == 0
            if length == next_length:
                assert first == second and j == k
                retained["same length"] += 1
            else:
                assert common < base**abs(length-next_length)
                retained["changed length"] += 1
    print("Actual first packets and linked repeats", dict(retained))


def fixed_packet_example(factor):
    # Both are genuine two-update segments. Their middle squares have the
    # same full power 11**2, coming from 3**4 with a different residual.
    full_powers = []
    next_powers = []
    for root in (1, 38423):
        initial = 81*root*root
        row = factor(initial)
        assert row[3] == 4
        middle = prod(unit_sum(p, e+1) for p, e in row.items())
        factors = factor(middle)
        assert all(p % 2 == 1 and e % 2 == 0 for p, e in factors.items())
        assert factors[11] == 2
        assert unit_sum(3, 5) == 11**2
        assert pow(11, 3, 19) == 1 and 11 % 19 != 1
        outgoing = prod(unit_sum(p, e+1) for p, e in factors.items())
        full_powers.append(factors[11])
        next_powers.append(valuation(outgoing, 19))
    assert full_powers == [2, 2] and next_powers == [1, 2]
    print("Repeated 3^4 gives fixed 11^2 in two middle squares, "
          "with final total valuation of 19 changing from 1 to 2.")


def product_boxes(factor):
    hits = defaultdict(dict)
    for q in range(3, 302, 2):
        if factor(q) != {q: 1}:
            continue
        for r in (2, 3, 5, 7, 11, 13, 17, 19):
            if q == r:
                continue
            for d in range(3, 79):
                if pow(r, d, q) != 1:
                    continue
                j = valuation(unit_sum(r, d), q)
                for divisor in (3, 5, 7, 11):
                    if j and d % divisor == 0:
                        # Keep one full packet per base and divisor at each q.
                        hits[q, divisor].setdefault(r, (d, j))

    counts = Counter()
    for (q, divisor), candidates in sorted(hits.items()):
        for size in (2, 3, 4):
            for group in combinations(candidates.items(), size):
                modulus = q**min(j for _, (_, j) in group)
                bases = [r for r, _ in group]
                product = prod(bases)
                if product >= modulus:
                    continue
                bound = 1
                while bound < 4 and product**(bound+1) < modulus:
                    bound += 1
                lengths = [d for _, (d, _) in group]
                common_length = lcm(*lengths)
                assert common_length <= divisor*prod(d//divisor for d in lengths)
                terms = {1}
                for base in bases:
                    terms = {n*base**b for n in terms for b in range(bound+1)}
                assert max(terms) < modulus
                assert len(terms) == (bound+1)**size
                assert all(pow(n, common_length, modulus) == 1 for n in terms)
                assert len(terms) <= gcd(common_length, (modulus//q)*(q-1))
                counts[size] += 1
    assert counts[2] and counts[3]
    print("Exact common-divisor boxes by number of distinct bases", dict(counts))


if __name__ == "__main__":
    factor = run_path(str(EXPERIMENTS/"cp343/check_suppliers.py"))["factor"]
    orbit = run_path(str(EXPERIMENTS/"cp335/check_net_returns.py"))
    parameter_margins()
    fixed_packet_example(factor)
    product_boxes(factor)
    rows, packets = orbit["orbit"]()
    changed_packets(rows, packets, orbit["integer_value"])
