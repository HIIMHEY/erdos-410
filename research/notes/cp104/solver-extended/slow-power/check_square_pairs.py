"""Verify two exact odd-square divisor-sum transitions using Python integers."""
from functools import cache
from math import gcd, isqrt, prod
import json

CERT = {
    47116128896261596331524418282573: (2, {2: 2, 6299: 1, 9701563: 1, 192750846182877882539: 1}),
    9701563: (5, {2: 1, 3: 1, 13: 1, 61: 1, 2039: 1}),
    192750846182877882539: (2, {2: 1, 17: 2, 27779: 1, 12004714807399: 1}),
    12004714807399: (6, {2: 1, 3: 2, 666928600411: 1}),
    666928600411: (13, {2: 1, 3: 1, 5: 1, 23: 1, 966563189: 1}),
    966563189: (2, {2: 2, 139: 1, 1738423: 1}),
    1738423: (5, {2: 1, 3: 5, 7: 2, 73: 1}),
    12353161: (11, {2: 3, 3: 1, 5: 1, 113: 1, 911: 1}),
    3416683: (2, {2: 1, 3: 1, 569447: 1}),
    569447: (5, {2: 1, 284723: 1}),
    284723: (2, {2: 1, 29: 1, 4909: 1}),
    1401752363863729: (7, {2: 4, 3: 1, 37: 1, 107: 1, 7376401679: 1}),
    7376401679: (11, {2: 1, 3688200839: 1}),
    3688200839: (7, {2: 1, 7: 1, 41: 1, 137: 1, 46901: 1}),
}


def packet(p, d):
    return (p**d - 1) // (p - 1)


def factor_small(n):
    result = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


@cache
def certify(p):
    assert p >= 2
    if p not in CERT:
        assert factor_small(p) == {p: 1}
        return True
    witness, factors = CERT[p]
    assert all(q < p and e >= 1 and certify(q) for q, e in factors.items())
    assert prod(q**e for q, e in factors.items()) == p - 1
    assert pow(witness, p - 1, p) == 1
    assert all(gcd(pow(witness, (p - 1) // q, p) - 1, p) == 1 for q in factors)
    return True


def edge_record(p, q, root_factors):
    assert p != q and certify(p) and certify(q)
    assert all(certify(r) for r in root_factors)
    n0 = (p * q)**2
    n1 = packet(p, 3) * packet(q, 3)
    root = prod(r**e for r, e in root_factors.items())
    assert n1 == root**2
    n2 = prod(packet(r, 2*e+1) for r, e in root_factors.items())
    assert n2 % 2 == 1 and isqrt(n2)**2 != n2
    return {
        "source_primes": [p, q],
        "square_successor_root_factors": root_factors,
        "actual_word": [n0, n1, n2],
        "square_membership": [True, True, False],
        "modulo_3": [n % 3 for n in (n0, n1, n2)],
        "ratio_first_as_fraction": [n1, n0],
    }


def polynomial_pair():
    p = 37
    assert (2*p + 1) % 3 == 0
    w = (2*p + 1)//3
    y = 432*w**5 + 180*w**3 + 15*w
    k = 144*w**4 + 36*w**2 + 1
    assert y*y + 3 == ((2*p+1)**2 + 3)*k*k
    q = (y - 1)//2
    assert q == 2110781437 and k == 56272501
    result = edge_record(p, q, {3: 1, 7: 1, 67: 1, k: 1})
    higher_clocks = {}
    for d in (5, 7, 9, 11, 13):
        successor = packet(p, d) * packet(q, d)
        higher_clocks[d] = isqrt(successor)**2 == successor
    assert not any(higher_clocks.values())
    result["replace_both_clocks_by_d_and_check_square"] = higher_clocks
    return result


def pell_pair():
    x, y = 5, 2
    chosen = []
    for j in range(14):
        assert x*x - 7*y*y == -3
        if j in (1, 13):
            assert x % 2 == 1 and y % 2 == 0
            chosen.append(((x - 1)//2, y//2))
        x, y = 127*x + 336*y, 48*x + 127*y
    (p, u), (q, v) = chosen
    assert p == 653 and q == 47116128896261596331524418282573
    assert p % 3 == q % 3 == 2
    assert packet(p, 3) == 7*u*u and packet(q, 3) == 7*v*v
    assert u == 247 == 13*19
    assert v == prod((7, 43, 12353161, 3416683, 1401752363863729))
    result = edge_record(p, q, {7: 2, 13: 1, 19: 1, 43: 1, 12353161: 1,
                                3416683: 1, 1401752363863729: 1})
    assert result["modulo_3"] == [1, 1, 0]
    result["squarefree_kernel_of_both_packets"] = 7
    result["pell_unit_steps"] = [1, 13]
    return result


if __name__ == "__main__":
    record = {
        "status": "PASS",
        "polynomial_pair": polynomial_pair(),
        "non_polynomial_pell_pair": pell_pair(),
        "lucas_certificates_verified": len(CERT),
        "scope": "Two actual words and a named higher-clock test. Trial division and recursive exact Lucas witnesses.",
    }
    print(json.dumps(record, indent=2))
