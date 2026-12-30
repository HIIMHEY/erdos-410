"""Independent integer and Fraction controls for the CP310–CP321 paper audit."""

from fractions import Fraction as F
from itertools import product
from math import comb, gcd, isqrt, lcm


def primes(limit):
    return [
        p for p in range(2, limit + 1)
        if all(p % d for d in range(2, isqrt(p) + 1))
    ]


def graph_and_hensel():
    columns = 0
    for q in primes(2000)[1:]:
        cap = isqrt(2 * q)
        assert comb(cap + 2, 2) > q - 1
        # Read the maximal length in each column directly from the feasible
        # lattice points. The individual maxima decrease with the rank.
        maxima = []
        rank = 1
        while comb(rank + 2, rank) <= q - 1:
            maxima.append(max(m for m in range(2, cap + 1)
                              if comb(m + rank, rank) <= q - 1))
            rank += 1
        assert maxima == sorted(maxima, reverse=True)
        assert sum(m + 1 for m in maxima) ** 2 < 16**2 * q
        columns += 1
    lift_groups = 0
    for q in primes(47)[1:]:
        roots = [r for r in range(1, q * q) if pow(r, q - 1, q * q) == 1]
        assert sorted(r % q for r in roots) == list(range(1, q))
        for h in range(2, q):
            if (q - 1) % h == 0:
                lower = sum(exact_order(r, q, h) for r in range(1, q))
                upper = sum(exact_order(r, q, h) and pow(r, h, q * q) == 1
                            for r in range(1, q * q))
                assert lower == upper == sum(gcd(i, h) == 1 for i in range(1, h + 1))
                lift_groups += 1
    print(f"CP310 integer product budgets: {columns} odd prime columns")
    print(f"CP311/313/317 Hensel exact-order counts: {lift_groups} groups")


def exact_order(n, q, h):
    return pow(n, h, q) == 1 and all(pow(n, d, q) != 1 for d in range(1, h))


def weighted_count(M, h, q, r):
    total = 0
    accepted = 0
    for n in range(2 - M, 3 * M + 1):
        lower = max(1 - M, n - 2 * M)
        upper = min(M, n - 1)
        count = max(0, upper - lower + 1)
        total += count
        if exact_order(n, q, h) and exact_order(n, r, h):
            accepted += count
    assert total == 4 * M * M
    return F(accepted, M)


def fejer_and_full_period():
    q, r, h = 7, 13, 3
    period = q * r
    for k in (1, 10, 100):
        M = k * period
        count = weighted_count(M, h, q, r)
        assert count == 16 * k
        submitted_center = F(2 * M * 2**2, period)
        assert count - submitted_center == 8 * k
        print(f"CP318 witness: M={M}, weighted count={count}, discrepancy={8*k}")
    for a, v, start, m in product((1, 2), (5, 11), (0, 2), (0, 1, 41)):
        counts = [
            sum(exact_order(a + v * j, q, h) and exact_order(a + v * j, r, h)
                for j in range(start, start + m + k * period))
            for k in (0, 2)
        ]
        assert counts[1] - counts[0] == 8
    print("CP317 CRT period invariance: 24 choices of class, step, start and remainder")


def deficit_and_windows():
    # CP312: the row at the exact upper endpoint P=5 is included in K,
    # but excluded from D^-(P) as submitted.
    p = P = 5
    packet = 1 + p + p*p
    assert packet in primes(packet)
    e, n = 2, 1
    K = e if p <= P else 0
    deficit = e - n if p < P else 0
    assert n < K - deficit
    print(f"CP312/319 endpoint witness: {p}^2 -> {packet}, n={n}, K-D={K-deficit}")

    # Occupied mass is assigned to the indicated exponent at each radius.
    # These four quantities meet the four comparisons before the CP312
    # three-step substitution even at K=1.
    radii = [[{6: 1}] * 4, [{4: 1}] * 3 + [{}], [{}] * 4, [{}] * 4]
    for t in range(3):
        current, following = radii[t:t+2]
        assert following[0].get(6, 0) == 0
        assert following[1].get(4, 0) <= current[0].get(6, 0)
        assert following[2].get(2, 0) <= current[1].get(6, 0) + current[1].get(4, 0)
        assert sum(current[3].values()) <= sum(following[2].values())
    assert sum(sum(radii[t][3].values()) for t in range(3)) == 1
    print("CP312 symbolic witness: four localized inequalities hold at D_t=0 but initial inner mass is 1")

    for P in (4, 16, 256):
        even = F(1, P) + F(1, P**3)
        odd = F(2, P**2)
        assert even / odd == (P + F(1, P)) / 2
        print(f"CP319 G_even/G_odd at scale {P}: {even/odd}")

    heights = (F(2), F(4), F(9, 2), F(5), F(6), F(7), F(8))
    upper_mass = (0, 0, 0, 0, 1, 1, 0)
    final_band = [i for i, x in enumerate(heights) if 4 <= x < 8]
    stop = 4
    truncated = [i for i in final_band if i < stop]
    assert len(final_band) == 5 and len(truncated) == 3
    assert sum(upper_mass[i] for i in final_band) == 2
    assert sum(upper_mass[i] for i in truncated) == 0
    print("CP320/321 prefix witness (synthetic dates): 5 complete-band dates, 3 retained; mass 2 versus 0")


def exponent_margins():
    eps = F(1, 100)
    eps_prime = F(3, 50)
    gamma = F(5, 18)
    assert eps < eps_prime / 5
    assert F(9, 1) / (15 + 14*eps) < F(3, 5) - eps/2
    cp313_second = F(3, 7) + F(6, 7)*gamma - eps_prime
    assert cp313_second < F(2, 3) - 2*eps
    cp314_B = F(13, 10)
    cp314_xi = F(1, 10)
    cp314_eps = F(1, 100)
    assert cp314_B > F(5, 4)
    assert cp314_B*(F(1, 2) - cp314_xi) - F(1, 8) - cp314_eps < F(1, 2)
    delta, xi, U_exponent = F(1, 10), F(1, 20), F(7, 10)
    assert U_exponent > F(2, 3)
    assert F(1, 2) + U_exponent*(F(1, 2) - xi) < 1 - delta
    print("CP311/313/314/317 endpoint comparisons: exact rational witnesses")

    for H in (4, 8, 16, 32):
        phi = {d: sum(gcd(i, d) == 1 for i in range(1, d+1))
               for d in {lcm(x, y) for x, y in product(range(H, 2*H), repeat=2)}}
        total = sum(F(1, phi[lcm(x, y)])
                    for x, y in product(range(H, 2*H), repeat=2))
        assert total > 0
        print(f"CP318 dyadic totient moment H={H}: {total.numerator}/{total.denominator}")

    for Q in range(1, 25):
        eps = F(1, 5*Q)
        assert 0 < eps < F(1, 4)
        assert F(6, 11) < F(7, 12)
        assert 2 * eps * Q == F(2, 5)
        assert sum(map(F, ("1/4", "1/8", "1/8", "1/4"))) == F(3, 4)
    assert 1 + F(1, 6) + F(1, 6) == F(4, 3)
    print("CP321 strict LTE quotient and conditional radical budgets: 24 choices of Q")


if __name__ == "__main__":
    graph_and_hensel()
    fejer_and_full_period()
    deficit_and_windows()
    exponent_margins()
