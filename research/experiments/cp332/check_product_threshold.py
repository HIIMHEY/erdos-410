"""Integer checks for the CP332 simultaneous prime-power threshold."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd, prod
from platform import python_version


def valuation(n, q):
    count = 0
    while n % q == 0:
        n //= q
        count += 1
    return count


def trim(capacities, total):
    result = []
    for capacity in capacities:
        amount = min(capacity, total)
        result.append(amount)
        total -= amount
    assert total == 0
    return tuple(result)


def quantized_product(primes, values, step, total):
    choices = []
    for q, f in zip(primes, values):
        max_power = pow(q, f * step.denominator)
        choices.append(
            max(j for j in range(total + 1) if (1 << (j * step.numerator)) <= max_power)
        )
    levels = trim(choices, total)
    exponents = []
    for q, f, level in zip(primes, values, levels):
        boundary = 1 << (level * step.numerator)
        exponents.append(
            next(i for i in range(f + 1) if pow(q, i * step.denominator) >= boundary)
        )
    modulus = prod(q**j for q, j in zip(primes, exponents))
    return levels, modulus


def check_root_counts():
    count = 0
    for q, j, d in product((3, 5, 7, 11, 13), range(1, 5), range(2, 15)):
        modulus = q**j
        roots = sum(pow(u, d, modulus) == 1 for u in range(1, modulus))
        assert roots == gcd(d, (q - 1) * q ** (j - 1)) <= d
        count += 1
    print(f"Exhaustive unit-root counts passed for {count} prime-power and length pairs.")


def check_shells():
    selected_sets = ((7,), (11,), (3, 61), (3, 7, 13), (7, 13, 19, 31))
    checked = exceptional = groups = 0
    for primes, eta, log_base in product(
        selected_sets, (Fraction(1, 4), Fraction(1, 8)), (1, 2, 3, 4, 6, 8)
    ):
        s = len(primes)
        end = (1 + eta) * log_base
        step = eta * log_base / (2 * s)
        total = end // step + 1
        threshold = 1 << end.numerator
        for d in range(2, 14):
            seen = Counter()
            for p in range(1 << log_base, (1 << (end.numerator // end.denominator + 1)) + 1):
                if pow(p, end.denominator) >= threshold:
                    break
                packet = (pow(p, d) - 1) // (p - 1)
                values = tuple(valuation(packet, q) for q in primes)
                part = prod(q**f for q, f in zip(primes, values))
                checked += 1
                if pow(part, eta.denominator) <= pow(p, eta.denominator + 2 * eta.numerator):
                    continue
                exceptional += 1
                levels, modulus = quantized_product(primes, values, step, total)
                assert pow(modulus, end.denominator) > threshold
                assert packet % modulus == 0
                assert pow(p, d, modulus) == 1
                seen[levels] += 1
            assert len(seen) <= comb(total + s - 1, s - 1)
            assert all(count <= d**s for count in seen.values())
            groups += len(seen)
    assert exceptional > 0
    print(f"Source cases: {checked}. Exceptional cases: {exceptional}. Nonempty level groups: {groups}.")


if __name__ == "__main__":
    print("Python", python_version())
    check_root_counts()
    check_shells()
