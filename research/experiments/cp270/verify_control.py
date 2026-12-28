"""Verify the explicit two-phase symbolic transfer graph in cp270."""

import collections
import json
from fractions import Fraction


def remaining_copies(targets, used):
    counts = collections.Counter(used)
    return [target for target in targets for _ in range(4 - counts[target])]


def construct():
    a, b, c = [[f"{role}{i}" for i in range(8)] for role in ("A", "B", "C")]
    l, d, h, t = [[f"{role}{i}" for i in range(n)]
                  for role, n in (("L", 4), ("D", 8), ("H", 20), ("T", 4))]
    groups = ((a, 42, 4), (b, 46, 4), (c, 52, 4),
              (l, 44, 2), (d, 49, 2), (h, 70, 2), (t, 68, 2))
    weight = {p: w for ps, w, _ in groups for p in ps}
    exponent = {p: e for ps, _, e in groups for p in ps}
    residue5 = {p: 2 if e == 4 else 1 for p, e in exponent.items()}
    for p in a[:1] + b[:2]:
        residue5[p] = 4
    residue3 = {p: 1 if e == 4 else 2 for p, e in exponent.items()}

    edges = {p: [] for p in weight}
    for i in range(8):
        edges[a[i]].extend((d[i], d[(i + 1) % 8]))
        edges[b[i]].append(l[i // 2])
        edges[c[i]].append(t[i // 2])
    high_quad_supply = a + b + b + c + c
    for i, q in enumerate(h):
        edges[high_quad_supply[i]].append(q)
        edges[high_quad_supply[i + 20]].append(q)

    for i, q in enumerate(l):
        edges[q].extend((a[0], b[i + 2]))
    for i, q in enumerate(d):
        edges[q].extend((b[i // 4], c[i]))
    for i, q in enumerate(t):
        edges[q].extend((a[1 + 2 * i % 7], a[1 + (2 * i + 1) % 7], c[i]))
    occupied = [r for q in l + d + t for r in edges[q]]
    pool = [remaining_copies(role, occupied) for role in (a, b, c)]
    assert all(len(copies) == len(h) for copies in pool)
    for q, factors in zip(h, zip(*pool)):
        edges[q].extend(factors)
    return a + b + c, l + d + h + t, weight, exponent, residue3, residue5, edges


def verify():
    high, quadratic, weight, exponent, residue3, residue5, edges = construct()
    incoming = collections.Counter(r for factors in edges.values() for r in factors)
    rising = collections.Counter()
    counted = collections.Counter()
    for p, factors in edges.items():
        assert incoming[p] == exponent[p]
        assert len(set(factors)) == len(factors)
        assert all(exponent[r] == 6 - exponent[p] for r in factors)
        assert sum(weight[r] for r in factors) == exponent[p] * weight[p]
        for modulus, residue in ((3, residue3), (5, residue5)):
            packet = sum(residue[p]**k for k in range(exponent[p] + 1)) % modulus
            product = 1
            for r in factors:
                product = product * residue[r] % modulus
            assert packet == product
        if p in quadratic:
            if len(factors) == 2:
                below, above = sorted(factors, key=weight.__getitem__)
                assert weight[below] < weight[p] < weight[above]
                rising[above] += 1
            else:
                assert len(factors) == 3
                assert all(weight[r] < weight[p] for r in factors)
        else:
            assert len(factors) == 3
            counted[sum(len(edges[q]) for q in factors)] += 1

    assert max(rising.values()) == 1
    assert all(any(r in edges[q] and weight[q] > weight[r] for q in quadratic) for r in high)
    two_step = collections.Counter(r for p in high for q in edges[p] for r in edges[q])
    assert two_step == collections.Counter({r: 8 for r in high})
    assert counted == {7: 8, 8: 8, 9: 8}
    assert Fraction(max(weight.values()), min(weight.values())) == Fraction(5, 3)
    assert max(weight[r] for r in high) <= 2 * max(weight[q] for q in quadratic) - 2 * min(weight.values())
    assert sum(exponent[p] * weight[p] for p in high) == sum(exponent[q] * weight[q] for q in quadratic) == 4480
    leaks = sum(r.startswith("C") for p in high if p.startswith("B") for q in edges[p] for r in edges[q])
    assert leaks == 16
    return {"verification": "exact symbolic graph only", "high_vertices": len(high),
            "quadratic_vertices": len(quadratic), "max_rising_indegree": max(rising.values()),
            "counts": dict(sorted(counted.items())), "count_8_to_9_copies": leaks,
            "far_two_factor_rows": sum(len(edges[q]) == 2 for q in quadratic),
            "log_scale_span": "5/3", "symbolic_log_mass_units": 4480}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
