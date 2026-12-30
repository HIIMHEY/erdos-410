"""Independent finite checks for the separation, valuation, and exponent estimates."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import json
from math import comb, prod
from pathlib import Path


def schedule(level, m):
    if level == 0:
        return [0] * m
    return [step for j in range(m - 1, -1, -1)
            for step in (level, *schedule(level - 1, j))]


def rows(dimension, level):
    kernel = ((7, 1, 0, 0), (1, 3, 4, 0), (0, 4, 3, 1), (0, 0, 1, 7))
    if level == 0:
        return [{i: 7, i ^ 1: 1} for i in range(1 << dimension)]
    bit = 1 << (level - 1)
    mask = 3 * bit
    return [{(i & ~mask) | (a * bit): entry for a, entry in enumerate(kernel[(i & mask) // bit])
             if entry} for i in range(1 << dimension)]


def check_cascade():
    matrix_checks = 0
    for dimension in range(1, 7):
        vertices = range(1 << dimension)
        for level in range(dimension):
            matrix = rows(dimension, level)
            assert all(sum(row.values()) == 8 and any(m % 2 for m in row.values()) for row in matrix)
            assert all(sum(row.get(j, 0) for row in matrix) == 8 for j in vertices)
            assert all(len(row) >= 2 and i in row for i, row in enumerate(matrix))
            for j in range(dimension):
                sign = [(-1) ** ((i >> j) & 1) for i in vertices]
                scaled = [sum(m * sign[i] for i, m in row.items()) for row in matrix]
                transform = [sum(scaled[i] * (-1) ** ((i & b).bit_count() % 2) for i in vertices)
                             for b in range(1 << dimension)]
                assert all(coefficient == 0 for b, coefficient in enumerate(transform) if b.bit_count() != 1)
                if level == 0 and j == 0:
                    assert transform[1] == 6 * len(vertices)
                elif level > 0 and j in (level, level - 1):
                    assert transform[1 << level] == 4 * len(vertices)
                    assert transform[1 << (level - 1)] == (4 if j == level else 2) * len(vertices)
                else:
                    assert transform[1 << j] == 8 * len(vertices)
                matrix_checks += 1

    for k in range(6):
        for m in range(13):
            steps = schedule(k, m)
            assert len(steps) == (m if k == 0 else comb(m + 1, k + 1) + sum(comb(m, j) for j in range(1, k)))
            for j in range(k + 1):
                assert steps.count(j) == comb(m, k - j + 1)
    example = schedule(1, 4)
    assert example.count(0) == 6 > example.count(1) == 4
    bridge_at_2 = rows(3, 2)
    component = {0}
    while True:
        enlarged = component | {j for i in component for j in bridge_at_2[i]}
        if enlarged == component:
            break
        component = enlarged
    assert component == {0, 2, 4, 6} and all(i ^ 1 not in component for i in component)

    for slots in range(1, 1200):
        lam = Q(1, slots)
        k = (1 / (16 * lam)).__floor__()
        assert (k + 1) * lam > Q(1, 16)
        exponent = max(0, (slots // 16).bit_length())
        if slots >= 16:
            assert exponent == 1 + (slots // 32).bit_length()
    assert [(Q(1, 35) / (Q(16, 35) - Q(1, 10**k))) > Q(1, 16) for k in range(2, 9)] == [True] * 7
    assert 2 * Q(1, 35) < Q(1, 16) < 3 * Q(1, 35)
    return {'exact_walsh_basis_checks': matrix_checks, 'schedules_checked': 78,
            'base_pairs_at_k1_m4': example.count(0), 'global_bridges_at_k1_m4': example.count(1),
            'level_2_component_without_a_base_pair': sorted(component)}


def valuation(n, p):
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def check_packets():
    primes = [p for p in range(2, 60) if all(p % d for d in range(2, 1 + int(p**0.5)))]
    counts = Counter()
    for p in primes:
        for d in range(2, 34):
            packet = (p**d - 1) // (p - 1)
            for q in primes:
                actual = valuation(packet, q)
                if q == p:
                    expected, branch = 0, 'own_prime'
                elif q == 2:
                    if d % 2:
                        expected, branch = 0, 'binary_odd_length'
                    elif p % 4 == 1:
                        expected, branch = valuation(d, q), 'binary_base_1_mod_4'
                    else:
                        expected, branch = valuation(d, q) + valuation(p + 1, 2) - 1, 'binary_base_3_mod_4'
                elif p % q == 1:
                    expected, branch = valuation(d, q), 'order_one'
                else:
                    h = next(i for i in range(2, q) if pow(p, i, q) == 1)
                    expected = valuation(p**h - 1, q) + valuation(d, q) if d % h == 0 else 0
                    branch = 'nontrivial_order'
                assert actual == expected, (p, d, q, branch)
                counts[branch] += 1
    assert valuation((68581**21 - 1) // 68580, 7) == 6
    return counts


def check_identities():
    beta = Q(96, 59)
    assert 8 - Q(59, 12) * beta == 0
    assert 11 - Q(27, 4) * beta == Q(1, 59)
    assert 32 - Q(315, 16) * Q(13, 8) == Q(1, 128)
    assert all(Q(c, 8)**c * 7**(8-c) > Q(231, 200)**c for c in range(1, 8))
    for j in range(1, 12):
        theta = Q(j, 12)
        assert (2 - theta) / 104 - Q(1, 52) == -theta / 104
        assert Q(1, 52) - Q(1, 53) == Q(1, 2756)
    assert Q(1, 1000) - Q(1, 1200) == Q(1, 6000)
    assert Q(1, 104) / 4 == Q(1, 416)
    assert 2 * (Q(1, 5) + Q(1, 375)) > Q(2, 5)
    for B in (Q(1), Q(11, 10), Q(2), Q(101)):
        a = (B - 1) / (2 * B)
        assert a / (1 + a) == (B - 1) / (3 * B - 1)
        assert (1 - a) / (1 + a) == (B + 1) / (3 * B - 1)
    for K in range(1, 5):
        for S in range(7):
            assert sum(comb(S + K - 1 - j, K - 1) for j in range(S + 1)) == comb(S + K, K)

    triples = [f for f in combinations_with_replacement((2, 3, 4), 3) if prod(f) % 5 == 3]
    assert triples == [(2, 2, 2), (2, 3, 3), (3, 4, 4)]
    tie_counts = []
    for a in range(3):
        for b in range(3):
            pair = a, b
            count = 0
            for _ in range(3):
                x, y = pair
                count += x == y
                pair = (2 - x - 2 * y) % 3, (-2 * x - 4 * y) % 3
            tie_counts.append(count)
    assert tie_counts == [1] * 9
    return {'beta': str(beta), 'mod_5_triples': triples, 'tied_counts_mod_3': tie_counts}


def compare_replays():
    base = Path('research/experiments')
    pairs = {'cp276_draft/TIED.json': 'CP276_TIED_REPLAY.json',
             'cp279_audit/AUDIT_RESULT.json': 'CP279_REPLAY.json',
             'cp280/RESULT.json': 'CP280_REPLAY.json',
             'cp281/RESULT.json': 'CP281_REPLAY.json',
             'cp282/RESULT.json': 'CP282_REPLAY.json',
             'cp283/RESULT.json': 'replay_cp283/RESULT.json'}
    results = {}
    for original, replay in pairs.items():
        a = json.loads((base / original).read_text(encoding='utf-8'))
        b = json.loads((base / 'cp284_audit' / replay).read_text(encoding='utf-8'))
        results[original] = a == b
        if a != b and isinstance(a, dict) and isinstance(b, dict):
            results[original] = {'different_top_level_keys': [k for k in sorted(set(a) | set(b)) if a.get(k) != b.get(k)]}
    return results


if __name__ == '__main__':
    print(json.dumps({'cascade': check_cascade(), 'packets': check_packets(),
                      'identities': check_identities(), 'replay_comparisons': compare_replays()}, indent=2))
