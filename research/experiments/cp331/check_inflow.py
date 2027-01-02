"""Exact controls for the CP331 interpolation, column charge, and CRT example."""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt
from platform import python_version


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def quadratic(n):
    return n * n + n + 1


def crt(pairs):
    a, modulus = 0, 1
    for residue, factor in pairs:
        assert gcd(modulus, factor) == 1
        a += modulus * ((residue - a) * pow(modulus, -1, factor) % factor)
        modulus *= factor
    assert 0 <= a < modulus
    assert all(a % factor == residue % factor for residue, factor in pairs)
    return a, modulus


def choose_nonroot_lift(q, exponent):
    root = next(r for r in range(1, q) if quadratic(r) % q == 0)
    for j in range(1, exponent):
        modulus = q**j
        lifts = [root + u * modulus for u in range(q)]
        roots = [r for r in lifts if quadratic(r) % (q * modulus) == 0]
        assert len(roots) == 1
        root = roots[0]
    modulus = q**exponent
    lifts = [root + u * modulus for u in range(q)]
    assert sum(quadratic(r) % (q * modulus) == 0 for r in lifts) == 1
    return next(r for r in lifts if quadratic(r) % (q * modulus) != 0)


def check_interpolation():
    # Coordinates are the exponents of (H, s, Q, X, D).
    residue_count = (0, 1, -1, 1, 1)
    discrepancy_1 = tuple(map(Fraction, ("1/2", "1/2", "1/2", "0", "-1/2")))
    discrepancy_2 = tuple(map(Fraction, ("1/2", "3/8", "1/8", "1/4", "-1/4")))
    wanted_1 = tuple(map(Fraction, ("1/3", "2/3", "0", "1/3", "0")))
    wanted_2 = tuple(map(Fraction, ("2/5", "1/2", "-1/10", "2/5", "0")))
    for weight, discrepancy, wanted in (
        (Fraction(1, 3), discrepancy_1, wanted_1),
        (Fraction(1, 5), discrepancy_2, wanted_2),
    ):
        actual = tuple(
            weight * i + (1 - weight) * j for i, j in zip(residue_count, discrepancy)
        )
        assert actual == wanted

    alpha, omega, x, beta = map(Fraction, ("13/20", "9/8", "9/8", "3/5"))
    errors = (
        -alpha,
        omega / 2 - beta,
        (x - alpha - beta) / 2,
        (x - 2 * beta) / 3,
        (4 * x - 1 - 5 * beta - alpha) / 10,
    )
    assert max(errors) == -Fraction(3, 200)
    print("Interpolation identities passed. Powers before losses:", *errors)


def check_charge():
    count = 0
    for u, w, z, cutoff in product(range(21), repeat=4):
        m = u + w + z
        above = lambda value: max(0, value - cutoff)
        assert above(m) - above(u + z) <= (w if m > cutoff else 0)
        assert above(u + z) - above(u) <= min(z, above(m))
        count += 1
    print(f"Column charge length checked on {count} integer cases.")


def check_crt():
    count = 0
    for q in range(7, 100):
        if not prime(q) or q % 3 != 1:
            continue
        for exponent in range(2, 9):
            r = choose_nonroot_lift(q, exponent)
            assert pow(r, 3, q) == 1 and r % q != 1
            assert quadratic(r) % q**exponent == 0
            assert quadratic(r) % q ** (exponent + 1) != 0
            count += 1
    print(f"Exact valuation classes checked: {count}")

    q, exponent, cutoff = 7, 2, 11
    binary = 1 << (4 * q**exponent).bit_length()
    pairs = [(-1, binary), (choose_nonroot_lift(q, exponent), q ** (exponent + 1))]
    pairs.extend(
        (-1 if r == 3 else 1, r)
        for r in range(3, cutoff + 1)
        if prime(r) and r != q
    )
    residue, modulus = crt(pairs)
    assert gcd(residue, modulus) == 1
    donor = next(p for k in range(100) if prime(p := residue + k * modulus))
    successor = quadratic(donor)
    assert donor > 2 * q**exponent
    assert successor % q**exponent == 0 and successor % q ** (exponent + 1) != 0
    assert all(
        successor % r != 0
        for r in range(2, cutoff + 1)
        if prime(r) and r != q
    )
    marked_packet = sum(q**i for i in range(exponent + 1))
    assert marked_packet < donor and successor % q**exponent == 0
    print(f"Trial-divided donor p={donor}, CRT modulus={modulus}, successor={successor}.")
    print(f"Exact q-adic exponent {exponent} at q={q}, next marked packet={marked_packet}.")


if __name__ == "__main__":
    print("Python", python_version())
    check_interpolation()
    check_charge()
    check_crt()
