"""Exact cyclotomic and chronological identities used by CP334."""

from fractions import Fraction
from itertools import product
from math import prod
from platform import python_version

from flint import fmpz


def multiply(a, b):
    d = len(a) + 1
    coefficients = [0] * d
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            coefficients[(i + j) % d] += x * y
    return tuple(x - coefficients[-1] for x in coefficients[:-1])


def conjugate(a):
    d = len(a) + 1
    coefficients = [0] * d
    for i, x in enumerate(a):
        coefficients[-i % d] = x
    return tuple(x - coefficients[-1] for x in coefficients[:-1])


def one(d):
    return (1,) + (0,) * (d - 2)


def power(a, exponent):
    value = one(len(a) + 1)
    while exponent:
        if exponent % 2:
            value = multiply(value, a)
        a = multiply(a, a)
        exponent //= 2
    return value


def matrix(a):
    columns = [multiply(a, tuple(int(i == j) for i in range(len(a)))) for j in range(len(a))]
    return [list(map(Fraction, row)) for row in zip(*columns)]


def norm(a):
    rows = matrix(a)
    value = Fraction(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[pivot], rows[j] = rows[j], rows[pivot]
            value *= -1
        value *= rows[j][j]
        for i in range(j + 1, len(rows)):
            ratio = rows[i][j] / rows[j][j]
            rows[i] = [x - ratio * y for x, y in zip(rows[i], rows[j])]
    assert value.denominator == 1
    return value.numerator


def divide(a, b):
    rows = matrix(b)
    for row, x in zip(rows, a):
        row.append(Fraction(x))
    for j in range(len(rows)):
        pivot = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[pivot], rows[j] = rows[j], rows[pivot]
        scale = rows[j][j]
        rows[j] = [x / scale for x in rows[j]]
        for i in range(len(rows)):
            if i != j:
                ratio = rows[i][j]
                rows[i] = [x - ratio * y for x, y in zip(rows[i], rows[j])]
    assert all(row[-1].denominator == 1 for row in rows)
    quotient = tuple(row[-1].numerator for row in rows)
    assert multiply(b, quotient) == a
    return quotient


def geom(base, length):
    return (base**length - 1) // (base - 1)


def root_and_generator(d, q):
    root = next(a for a in range(2, q) if pow(a, d, q) == 1)
    for radius in range(1, 4):
        for row in product(range(-radius, radius + 1), repeat=d - 1):
            if sum(a * root**i for i, a in enumerate(row)) % q == 0 and norm(row) == q:
                return root, row
    raise AssertionError((d, q))


def exact_class(d, q, root, exponent):
    for j in range(1, exponent + 1):
        modulus = q**j
        value = geom(root, d)
        assert value % modulus == 0
        derivative = sum(i * root ** (i - 1) for i in range(1, d))
        desired = int(j == exponent)
        offset = (desired - value // modulus) * pow(derivative, -1, q) % q
        root += offset * modulus
    assert geom(root, d) % q ** (exponent + 1) == q**exponent
    return root


def check_cyclotomic_parts():
    count = 0
    for d, pool in ((3, (7, 13, 19)), (5, (11, 31, 41))):
        data = {q: root_and_generator(d, q) for q in pool}
        for size, exponent in product(range(1, 4), (1, 2, 6, 24, 60)):
            base, modulus, selected = 0, 1, one(d)
            output_power = 1
            for q in pool[:size]:
                root, generator = data[q]
                f = exponent
                residue = exact_class(d, q, root, f)
                factor = q ** (f + 1)
                base += modulus * ((residue - base) * pow(modulus, -1, factor) % factor)
                modulus *= factor
                selected = multiply(selected, power(generator, f))
                output_power *= q**f
            p = base + modulus
            beta = (p, -1) + (0,) * (d - 3)
            cofactor = divide(beta, selected)
            assert norm(beta) == geom(p, d)
            assert norm(selected) == output_power
            assert norm(cofactor) * output_power == geom(p, d)
            assert conjugate(beta) == multiply(conjugate(selected), conjugate(cofactor))
            assert beta != conjugate(beta)
            count += 1
    print(f"Exact generator, norm and residual checks for {count} packets in degrees 2 and 4.")


def check_ramified_copies():
    count = 0
    for p in range(2, 61):
        values = {}
        for d in range(1, 62):
            divisor = prod(v for j, v in values.items() if d % j == 0)
            value, remainder = divmod(p**d - 1, divisor)
            assert remainder == 0
            values[d] = value
            if d > 1 and d % 2:
                for q, _ in fmpz(d).factor():
                    assert value % (q * q) != 0
                    count += 1
    print(f"Exact bound of one ramified copy checked on {count} base, index and prime triples.")


def selected_part(number, primes):
    part = 1
    for p in primes:
        while number % p == 0:
            number //= p
            part *= p
    return part


def actual_steps(start, steps):
    dated_rows = []
    n = start
    for _ in range(steps + 1):
        factors = {int(p): int(e) for p, e in fmpz(n).factor()}
        assert prod(p**e for p, e in factors.items()) == n
        assert all(fmpz(p).is_prime() for p in factors)
        dated_rows.append(factors)
        n = prod(geom(p, e + 1) for p, e in factors.items())
    return dated_rows


def check_batch_identity(rows, vertices):
    ell = len(vertices) - 1
    retained, spills, imports, gains = [], [], [], []
    for j in range(ell):
        base_mass = prod(p ** rows[j][p] for p in vertices[j])
        packets = prod(geom(p, rows[j][p] + 1) for p in vertices[j])
        kept = selected_part(packets, vertices[j + 1])
        retained.append(kept)
        spills.append(packets // kept)
        gains.append(Fraction(packets, base_mass))
        if j > 0:
            assert base_mass % retained[j - 1] == 0
            imports.append(base_mass // retained[j - 1])
    initial = prod(r ** (rows[0][r] + 1) for r in vertices[0])
    denominator = prod(r - 1 for r in vertices[0])
    numerator = initial * prod(imports)
    denominator *= retained[-1] * prod(spills)
    assert numerator % 2 == 1 and denominator % 2 == 0
    correction = prod(
        1 - Fraction(1, r ** (rows[0][r] + 1)) for r in vertices[0]
    )
    assert Fraction(numerator, denominator) * correction * prod(gains[1:]) == 1
    return all(x > 1 for x in (prod(imports), prod(spills)))


def check_segments():
    instances = mixed = 0
    for start, ell in product((9, 25, 81, 3**2 * 5**2 * 25073**2), (2, 3, 4)):
        rows = actual_steps(start, ell)
        for mode in (0, 1, -1):
            intermediate = [tuple(p for p in row if p != 2) for row in rows[1:-1]]
            if any(not seq for seq in intermediate):
                continue
            if mode:
                intermediate = [(seq[0 if mode > 0 else -1],) for seq in intermediate]
            suppliers = tuple(
                r for r, e in rows[0].items()
                if any(geom(r, e + 1) % p == 0 for p in intermediate[0])
            )
            if not suppliers:
                continue
            targets = tuple(rows[-1])
            for initial, final in product((suppliers, suppliers[:1]), (targets, targets[:1], ())):
                mixed += check_batch_identity(rows, (initial, *intermediate, final))
                instances += 1
    assert mixed > 0
    print(f"Exact genuine packet identities for {instances} selections, {mixed} with spill and imports.")


if __name__ == "__main__":
    print("Python", python_version())
    check_cyclotomic_parts()
    check_ramified_copies()
    check_segments()
