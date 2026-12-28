"""Exact search of the three-high-role control described in the cp270 notes."""

import itertools
import json
from fractions import Fraction


def sum_rows(*rows):
    return tuple(map(sum, zip(*rows)))


def compositions(total):
    return [(a, b, total - a - b) for a in range(total + 1) for b in range(total - a + 1)]


def determinant(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            + a[1] * (b[2] * c[0] - b[0] * c[2])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def search():
    triples = compositions(3)
    doubles = ((1, 1, 0), (1, 0, 1), (0, 1, 1))
    hits = []
    for ab_pairs, b_pair, q, tu, vwz in itertools.product(
            itertools.combinations_with_replacement(doubles, 2), doubles,
            triples, itertools.combinations_with_replacement(triples, 2),
            itertools.combinations_with_replacement(triples, 3)):
        # Endpoint multiplicities for a deficit, neutral, and surplus row.
        a = sum_rows(*ab_pairs, q)
        b = sum_rows(b_pair, *tu)
        c = sum_rows(*vwz)
        aa, ab, ac = a[0] - 8, a[1], a[2]
        ba, bb, bc = b[0], b[1] - 8, b[2]
        ca, cb, cc = c[0], c[1], c[2] - 8
        if determinant((aa, ab, ac), (ba, bb, bc), (ca, cb, cc)):
            continue
        den = ab * bc - ac * bb
        if not den:
            continue
        y = Fraction(ac * ba - aa * bc, den)
        z = Fraction(aa * bb - ab * ba, den)
        if not 1 < y < z <= Fraction(4, 3):
            continue
        weight = (1, y, z)
        largest = max(sum(x * w for x, w in zip(r, weight)) / 2
                      for r in (*ab_pairs, b_pair, q, *tu, *vwz))
        if largest >= Fraction(5, 3) or z > 2 * largest - 2:
            continue
        ratio = Fraction(8 - a[0] - c[0], b[0])
        if ratio <= 0:
            continue
        assert all(a[i] + ratio * b[i] + c[i] == 8 * v
                   for i, v in enumerate((1, ratio, 1)))
        rises = [max(i for i, count in enumerate(d) if count) for d in (*ab_pairs, b_pair)]
        if any(sum(v == i for v in rises[:2]) + ratio * (rises[2] == i) > 2 * capacity
               for i, capacity in enumerate((1, ratio, 1))):
            continue
        hits.append({"height_weights": list(map(str, weight)), "middle_count": str(ratio),
                     "prime_scale_span": str(largest), "doubles": [ab_pairs, b_pair],
                     "triples": [q, tu, vwz]})
    return hits


if __name__ == "__main__":
    print(json.dumps(search(), indent=2))
