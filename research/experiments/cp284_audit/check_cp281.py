"""Independently reconstruct the LP constraints and check cp281's supplied witnesses."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import json
from math import prod
from pathlib import Path
import sys


def check_lp(record):
    d, w = record['grid']
    high_weights = [59, 61, 64, 72] if (d, w) == (59, 96) else range(d, 3 * w // 4 + 1)
    states = [(h, r) for h in high_weights for r in (2, 3, 4)]
    low_types = set()
    for length in (2, 3):
        for factors in combinations_with_replacement(states, length):
            weight = sum(h for h, _ in factors)
            if weight % 2 == 0 and 2 * d <= weight <= 2 * w:
                if prod(r for _, r in factors) % 5 == 3:
                    low_types.add(('B', weight // 2, *factors))
    buckets = sorted({(column[1], len(column) - 2) for column in low_types})
    high_types = {('A', total // 4, *triple)
                  for triple in combinations_with_replacement(buckets, 3)
                  if (total := sum(q for q, _ in triple)) % 4 == 0
                  and total // 4 in high_weights}
    columns = [tuple(tuple(field) if isinstance(field, list) else field for field in column)
               for column in record['columns']]
    expected = {('H', h, r) for h, r in states} | high_types | low_types
    assert len(columns) == len(expected) and set(columns) == expected

    eq, le = defaultdict(Counter), defaultdict(Counter)
    objective = []
    for j, (kind, weight, *outs) in enumerate(columns):
        objective.append(int(kind == 'A' and sum(deg for _, deg in outs) < 8))
        if kind == 'H':
            residue = outs[0]
            eq['norm'][j] = 1
            eq['high_rows', weight][j] = 1
            eq['high_in', weight, residue][j] = -4
            le['far', weight, residue][j] = -1
            le['near', weight, residue][j] = -1
            if residue in (2, 4):
                le['rising', weight][j] = -1
        elif kind == 'A':
            eq['high_rows', weight][j] = -1
            for bucket in outs:
                eq['low_in', *bucket][j] += 1
        else:
            eq['low_in', weight, len(outs)][j] = -2
            for state in outs:
                eq['high_in', *state][j] += 1
            if len(outs) == 2:
                (a, r), (b, s) = outs
                le['rising', b][j] = 1
                if a < b:
                    le['far', b, s][j] = 1
                else:
                    le['near', a, r][j] = 1
                    le['near', b, s][j] = 1

    submitted_eq = [dict((j, Q(v)) for j, v in row) for row in record['equations']]
    submitted_le = [dict((j, Q(v)) for j, v in row) for row in record['upper_bounds']]
    rhs_eq = list(map(Q, record['eq_rhs']))
    rhs_le = list(map(Q, record['le_rhs']))

    def signature(row, rhs):
        return tuple(sorted(row.items())), rhs

    assert Counter(signature(row, rhs) for row, rhs in zip(submitted_eq, rhs_eq, strict=True)) == \
        Counter(signature(row, int(key == 'norm')) for key, row in eq.items())
    assert Counter(signature(row, rhs) for row, rhs in zip(submitted_le, rhs_le, strict=True)) == \
        Counter(signature(row, 0) for row in le.values() if max(row.values()) > 0)
    assert list(map(Q, record['objective'])) == objective

    all_rows = submitted_eq + submitted_le
    all_rhs = rhs_eq + rhs_le

    def upper_certificate(dual):
        assert len(dual) == len(all_rows)
        assert all(y >= 0 for y in dual[len(submitted_eq):])
        weighted = [Q(0)] * len(columns)
        for lam, row in zip(dual, all_rows, strict=True):
            for j, val in row.items():
                weighted[j] += lam * val
        return weighted, sum(lam * rhs for lam, rhs in zip(dual, all_rhs, strict=True))

    if record['status'] == 'infeasible':
        dual = list(map(Q, record['farkas_eq'] + record['farkas_le']))
        weighted, bound = upper_certificate(dual)
        assert all(v >= 0 for v in weighted) and bound == Q(record['farkas_rhs']) < 0
        return {'grid': [d, w], 'columns': len(columns), 'farkas_bound': str(bound)}

    assert record['status'] == 'optimal' and record['claimed_dual_ok']
    primal = list(map(Q, record['primal']))
    assert len(primal) == len(columns) and min(primal) >= 0
    values = [sum(primal[j] * v for j, v in row.items()) for row in all_rows]
    assert values[:len(submitted_eq)] == rhs_eq
    assert all(v <= rhs for v, rhs in zip(values[len(submitted_eq):], rhs_le, strict=True))
    weighted, bound = upper_certificate(list(map(Q, record['upper_dual'])))
    assert all(value >= c for value, c in zip(weighted, objective, strict=True))
    assert bound == sum(c * x for c, x in zip(objective, primal, strict=True)) == Q(record['value'])
    return {'grid': [d, w], 'columns': len(columns), 'optimum': str(bound)}


def dp_checks(exponents, edges, weights, high_count):
    minimum, maximum = min(weights), max(weights)
    role = [Q(w, minimum) for w in weights]
    beta = Q(maximum, minimum)
    assert all(sum(role[j] for j in row) == e * role[i]
               for i, (e, row) in enumerate(zip(exponents, edges, strict=True)))
    reverse = defaultdict(list)
    for i, row in enumerate(edges):
        for j in row:
            reverse[j].append(i)
    hops = {i: 0 for i, w in enumerate(weights) if w == maximum}
    queue = deque(hops)
    while queue:
        j = queue.popleft()
        for i in reverse[j]:
            if i not in hops:
                hops[i] = hops[j] + 1
                queue.append(i)
    assert len(hops) == len(weights)

    def advance(v, phase, cap, delta):
        return {i: min(cap, sum(v[j] for j in edges[i]) / exponents[i] - delta) for i in phase}

    high = range(high_count)
    low = range(high_count, len(weights))
    stop, slack_guarantee = [], []
    cap = beta + Q(1, 1000)
    for power in (4, 6, 8):
        delta = Q(1, 10**power)
        ceiling = {i: beta for i in high}
        for returns in range(1, 200):
            mid = advance(ceiling, low, beta, delta)
            ceiling = advance(mid, high, beta, delta)
            if min(*mid.values(), *ceiling.values()) < 1:
                break
        else:
            raise AssertionError('the canonical DP did not stop')
        stop.append(returns)
        # Verify the scalar subsolution for the relaxed cap, including one full return.
        scalar = cap / beta
        initial = {i: scalar * role[i] for i in high}
        for phase in (low, high):
            initial = advance(initial, phase, cap, delta)
            scalar -= delta
            assert all(initial[i] >= scalar * role[i] for i in phase)
        slack_guarantee.append(int((cap / beta - 1) / (2 * delta)))
    return {'max_steps_to_ceiling': max(hops.values()), 'stop_returns': stop,
            'guaranteed_returns_at_slack_0.001': slack_guarantee}


def check_graph(label, witness):
    high_meta, low_weights, to_low, to_high = witness
    high_count, low_count = len(high_meta), len(low_weights)
    weights = [w for w, _, _ in high_meta] + low_weights
    beta = Q(max(weights), min(weights))
    assert beta == Q(label)
    residues = {3: [1] * high_count + [2] * low_count,
                4: [r4 for _, _, r4 in high_meta] + [1] * low_count,
                5: [r5 for _, r5, _ in high_meta] + [1] * low_count}
    all_edges = [[high_count + j for j in row] for row in to_low] + to_high
    exponents = [4] * high_count + [2] * low_count
    assert Counter(j for row in all_edges for j in row) == Counter(dict(enumerate(exponents)))
    for i, (e, row) in enumerate(zip(exponents, all_edges, strict=True)):
        assert len(row) == len(set(row))
        assert all(exponents[j] == 6 - e for j in row)
        assert sum(weights[j] for j in row) == e * weights[i]
        for mod, res in residues.items():
            assert sum(pow(res[i], a, mod) for a in range(e + 1)) % mod == prod(res[j] for j in row) % mod
    near, rise = Counter(), Counter()
    for q, row in zip(low_weights, to_high, strict=True):
        if len(row) == 3:
            assert all(weights[j] < q for j in row)
            continue
        i, j = row
        if weights[i] == weights[j]:
            assert weights[i] == q
            near.update(row)
            rise[i if label == '96/59' else j] += 1
        else:
            assert weights[i] < q < weights[j]
            rise[j] += 1
    assert max(near.values()) == max(rise.values()) == 1
    assert Counter(j for row in to_low for q in row for j in to_high[q]) == Counter({j: 8 for j in range(high_count)})
    counts = Counter(sum(len(to_high[q]) for q in row) for row in to_low)
    assert counts == ({7: 16, 8: 24, 9: 16} if label == '96/59' else {7: 8, 8: 8, 9: 8})

    def duplicate_pairs(rows):
        return [[i, j] for i in range(len(rows)) for j in range(i + 1, len(rows))
                if set(rows[i]) == set(rows[j])]

    return {'counts': dict(counts), 'duplicate_high_rows': duplicate_pairs(to_low),
            'duplicate_low_rows': duplicate_pairs(to_high),
            'dp': dp_checks(exponents, all_edges, weights, high_count)}


if __name__ == '__main__':
    data = json.loads(Path(sys.argv[1]).read_text(encoding='utf-8'))
    result = {'lp': [check_lp(row) for row in data['lp_witnesses']],
              'graphs': {key: check_graph(key, graph) for key, graph in data['graphs'].items()}}
    result['cp270_role_dp'] = dp_checks([4, 4, 4, 2, 2, 2, 2],
                                      [[4, 4, 5], [3, 5, 5], [6, 5, 5],
                                       [0, 1], [1, 2], [0, 1, 2], [0, 0, 2]],
                                      [42, 46, 52, 44, 49, 70, 68], 3)
    print(json.dumps(result, indent=2))
