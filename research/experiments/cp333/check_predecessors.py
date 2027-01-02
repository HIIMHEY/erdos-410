"""Integer witnesses for local squares and for the restricted predecessor gate."""

from math import gcd, lcm, prod
from platform import python_version

from flint import fmpz


def packet(base, length):
    return (base**length - 1) // (base - 1)


def derivative(base, length):
    return sum(i * base ** (i - 1) for i in range(1, length))


def lift(root, prime, exponent, length, digit):
    modulus = prime**exponent
    value = packet(root, length)
    assert value % modulus == 0
    offset = (digit - value // modulus) * pow(derivative(root, length), -1, prime) % prime
    root += modulus * offset
    assert packet(root, length) % (prime * modulus) == digit * modulus
    return root


def reduced_class(pairs):
    base, modulus = 0, 1
    for residue, factor in pairs:
        assert gcd(modulus, factor) == 1
        base += modulus * ((residue - base) * pow(modulus, -1, factor) % factor)
        modulus *= factor
    assert 0 <= base < modulus and gcd(base, modulus) == 1
    return base, modulus


def check_local_square():
    p, q, f = 1451, 7, 2
    assert all(fmpz(value).is_prime() for value in (p, q))
    assert packet(p, 3) % q**f == 0 and packet(p, 3) % q ** (f + 1) != 0
    root = next(x for x in range(2, p) if pow(x, 5, p) == 1)
    root = lift(lift(root, p, 1, 5, 0), p, 2, 5, 1)
    local_modulus = lcm(*range(1, 12))
    base, modulus = reduced_class(((-1, local_modulus), (root, p**3)))
    r = next(x for k in range(200) if fmpz(x := base + k * modulus).is_prime())
    a = packet(r, 5)
    upper_root = r * r + (r + 1) // 2
    assert a % local_modulus == 1
    assert a % p**3 == p**2
    assert (upper_root - 1) ** 2 < a < upper_root**2
    print(f"Local-square witness r={r}, p={p}, q={q}, f={f}.")
    print(f"Middle packet U_5(r)={a}; congruent to 1 modulo {local_modulus}.")
    print("Marked square unit at p verified, and middle packet lies strictly between squares.")


def check_no_predecessor():
    q, f, cutoff = 7, 2, 9
    root = next(x for x in range(2, q) if packet(x, 3) % q == 0)
    root = lift(lift(root, q, 1, 3, 0), q, 2, 3, 1)
    binary = 1 << (4 * q**f).bit_length()
    base, modulus = reduced_class(((-1, binary), (-1, 3), (-1, 5), (root, q**3)))
    for k in range(300):
        p = base + k * modulus
        if not fmpz(p).is_prime():
            continue
        assert p > (p * p).bit_length() and p % 4 == 3
        assert all((p - 1) % s for s in (3, 5, 7))
        assert packet(p, 3) % q ** (f + 1) == q**f
        # Any contributing prime has order greater than cutoff, by the
        # order gate: the only possible smaller nontrivial order is 2.
        # This is impossible at an odd donor and at 2 since p > 3.
        r = 2
        candidates = 0
        while r**cutoff <= p * p:
            if fmpz(r).is_prime():
                e = cutoff
                while r**e <= p * p:
                    if r == 2 or e % 2 == 0:
                        candidates += 1
                        if packet(r, e + 1) % p == 0:
                            break
                    e += 1
                else:
                    r += 1
                    continue
                break
            r += 1
        else:
            print(f"No-predecessor witness p={p}, q={q}, f={f}, cutoff={cutoff}.")
            print(f"Exact candidate packets divisibility-checked: {candidates}.")
            return
    raise AssertionError("Finite witness search failed")


if __name__ == "__main__":
    print("Python", python_version())
    check_local_square()
    check_no_predecessor()
