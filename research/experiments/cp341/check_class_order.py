"""Exact finite trace enumeration and small imaginary quadratic controls."""

from math import gcd, isqrt


def trace(a, norm, exponent):
    low, high = 2, a
    for _ in range(exponent - 1):
        low, high = high, a * high - norm * low
    return high


def trace_solutions():
    solutions = []
    examined = 0
    for exponent in range(3, 16, 2):
        for a in (1, 2):
            for target in (-2, 2):
                constant = abs(a**exponent - target)
                for norm in range(3, constant + 1, 2):
                    if constant % norm == 0 and gcd(a, norm) == 1:
                        examined += 1
                        if trace(a, norm, exponent) == target:
                            solutions.append((exponent, a, norm, target))
    return examined, solutions


def squarefree_kernel(n):
    kernel = 1
    for p in range(2, isqrt(n) + 1):
        if p * p > n:
            break
        parity = 0
        while n % p == 0:
            n //= p
            parity ^= 1
        if parity:
            kernel *= p
    return kernel * n


def reduced_class_count(discriminant):
    count = 0
    for a in range(1, isqrt((-discriminant) // 3) + 1):
        for b in range(-a, a + 1):
            c, remainder = divmod(b*b - discriminant, 4*a)
            if remainder or c < a or gcd(gcd(a, b), c) != 1:
                continue
            if b < 0 and (abs(b) == a or a == c):
                continue
            count += 1
    return count


def represents_one_prime_side(q, j, b):
    """Look for an integer of norm q**j which is not divisible by q."""
    norm = q**j
    for v in range(isqrt(4 * norm // b) + 1):
        target = 4 * norm - b * v*v
        u = isqrt(target)
        if u*u != target:
            continue
        if b % 4 == 3:
            integral = (u - v) % 2 == 0
        else:
            integral = u % 2 == v % 2 == 0
        if integral and not (u % q == v % q == 0):
            return True
    return False


def small_controls():
    tested = 0
    exceptions = []
    for q in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        for d in range(3, 16, 2):
            if q**d > 40_000_000:
                break
            b = squarefree_kernel(q**d - 1)
            discriminant = -b if b % 4 == 3 else -4*b
            if abs(discriminant) > 300_000:
                continue
            order = next(j for j in range(1, d + 1) if d % j == 0
                         and represents_one_prime_side(q, j, b))
            h = reduced_class_count(discriminant)
            assert h % order == 0
            if order != d:
                exceptions.append((q, d, b, order, h))
            tested += 1
    return tested, exceptions


if __name__ == "__main__":
    examined, solutions = trace_solutions()
    assert solutions == [(5, 2, 3, 2)]
    print(f"Trace candidates examined: {examined}; sole solution (j,a,Q,V_j) = {solutions[0]}")
    tested, exceptions = small_controls()
    assert exceptions == [(3, 5, 2, 1, 1)]
    print(f"Small discriminants checked by norm representation and reduced forms: {tested}")
    print(f"Sole exceptional row (q,d,b,order,class number): {exceptions[0]}")
    assert sum(3**i for i in range(5)) == 121
    print("The exception gives the actual odd-square transition 81 -> 121.")
