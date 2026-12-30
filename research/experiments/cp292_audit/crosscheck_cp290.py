"""Cross-check the cp290 matrix enumerators at the disputed boundaries.

Real weights: enumerate rows afresh and compare entire canonical orbit sets.
This shares the submitted completed-matrix arithmetic predicate, whose
necessity is checked on paper. Integer weights: use the independently ordered
column traversal already included in the submission, also at S=20.
"""

import hashlib
import itertools
import json
import math
import runpy
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "cp290"


def prime_divisors(n):
    return tuple(p for p in range(2, n + 1) if n % p == 0
                 and all(p % q for q in range(2, math.isqrt(p) + 1)))


def permits(e, f):
    return any((f + 1) % p for p in prime_divisors(e + 1))


@lru_cache(None)
def row_pool(e, b, sa):
    bound = e + 16 - sa
    min_mass = e if sum(b) == 16 else 1
    out = []

    def extend(i, row, mass):
        if i == len(b):
            if (mass >= min_mass and math.gcd(e, *row) == 1
                    and (mass == 1 or sum(map(bool, row)) >= 2)):
                out.append(row)
            return
        mx = min(b[i], bound - mass) if permits(e, b[i]) else 0
        for m in range(mx + 1):
            extend(i + 1, row + (m,), mass + m)

    extend(0, (), 0)
    return tuple(out)


@lru_cache(None)
def blocks(shape):
    return tuple(tuple(group) for _, group in itertools.groupby(
        range(len(shape)), key=shape.__getitem__))


@lru_cache(None)
def row_reorderings(shape):
    return tuple(tuple(itertools.chain.from_iterable(seq)) for seq in
                 itertools.product(*(itertools.permutations(block) for block in blocks(shape))))


def canonical_real(a, b, rows):
    # Fix a row permutation. Lexicographic sorting within each column type
    # minimizes its contribution to the row-major tuple. Minimize over rows.
    best = None
    for rp in row_reorderings(a):
        columns = [[tuple(rows[i][j] for i in rp) for j in block] for block in blocks(b)]
        candidate = tuple(zip(*itertools.chain.from_iterable(sorted(blk) for blk in columns)))
        if best is None or candidate < best:
            best = candidate
    return best


def source_boundary_ok(column, exponents, target_boundary):
    positive = [(e, m) for e, m in zip(exponents, column) if m]
    counts = Counter(e for e, _ in positive)
    if counts[2] > 1 or (target_boundary and any(r >= e for e, r in counts.items())):
        return False
    for e, k in set(positive):
        r = sum(f == e and m >= k for f, m in positive)
        if r >= 2 and math.comb(k + r, r) > e + 1:
            return False
    return True


def real_orbits(a, b, edge_ok):
    sa, sb = sum(a), sum(b)
    if sb <= 14 and 8 in a:
        return set()
    pools = [row_pool(e, b, sa) for e in a]
    if not all(pools):
        return set()
    suffix_supply = [(0,) * len(b)]
    for pool in reversed(pools):
        suffix_supply.append(tuple(x + max(col) for x, col in zip(suffix_supply[-1], zip(*pool))))
    suffix_supply.reverse()
    if any(need > mx for need, mx in zip(b, suffix_supply[0])):
        return set()

    initial_ties = tuple(j for j in range(1, len(b)) if b[j - 1] == b[j])
    orbits = set()

    def visit(rows, remaining, ties):
        i = len(rows)
        if i == len(a):
            assert not any(remaining)
            if edge_ok(a, b, rows):
                orbits.add(canonical_real(a, b, rows))
            return
        same = i > 0 and a[i - 1] == a[i]
        for row in pools[i]:
            if same and row <= rows[-1]:
                continue
            if any(row[j - 1] > row[j] for j in ties):
                continue
            left = tuple(x - m for x, m in zip(remaining, row))
            if any(not 0 <= x <= mx for x, mx in zip(left, suffix_supply[i + 1])):
                continue
            nxt = rows + (row,)
            if sa == 16:
                if any(m and not source_boundary_ok([r[j] for r in nxt], a[:i + 1], sb == 16)
                       for j, m in enumerate(row)):
                    continue
            visit(nxt, left, tuple(j for j in ties if row[j - 1] == row[j]))

    visit((), b, initial_ties)
    return orbits


def orbit_digest(edges):
    return hashlib.sha256(json.dumps(sorted(edges), separators=(",", ":")).encode()).hexdigest()


def check_real():
    cp = runpy.run_path(str(SOURCE / "verify_real_lambda16.py"))
    shapes = tuple(s for s in itertools.chain.from_iterable(
        itertools.combinations_with_replacement(range(2, 17, 2), k) for k in range(2, 9))
        if sum(s) <= 16)
    independently_traversed = {(a, b, rows) for a in shapes for b in shapes
                               for rows in real_orbits(a, b, cp["edge_ok_real16"])}
    print(f"real: independent row traversal found {len(independently_traversed)} orbits", flush=True)
    submitted_shapes, submitted_edges = cp["generate_real16_edges"]()
    assert set(shapes) == set(submitted_shapes)
    submitted_edges = set(submitted_edges)
    missing = sorted(submitted_edges - independently_traversed)
    extra = sorted(independently_traversed - submitted_edges)
    result = {"shapes": len(shapes), "row_orbits": len(independently_traversed),
              "submitted_orbits": len(submitted_edges), "missing": len(missing), "extra": len(extra),
              "first_missing": missing[:3], "first_extra": extra[:3],
              "row_orbit_sha256": orbit_digest(independently_traversed),
              "submitted_orbit_sha256": orbit_digest(submitted_edges)}
    return result, not missing and not extra


def check_integer():
    cp = runpy.run_path(str(SOURCE / "verify_integer_s18_s20.py"))
    shapes = cp["all_shapes"](20)
    column = {(a, b, rows) for a in shapes for b in shapes for rows in cp["enumerate_matrices"](a, b)}
    print(f"integer S=20: column traversal found {len(column)} orbits", flush=True)
    row = {(a, b, rows) for a in shapes for b in shapes for rows in cp["enumerate_matrices_row_based"](a, b)}
    result = {"shapes": len(shapes), "row_orbits": len(row), "column_orbits": len(column),
              "row_only": len(row - column), "column_only": len(column - row),
              "row_orbit_sha256": orbit_digest(row), "column_orbit_sha256": orbit_digest(column)}
    return result, row == column


def main():
    mode = sys.argv[1]
    result, passed = {"real": check_real, "integer": check_integer}[mode]()
    encoded = json.dumps(result, indent=2) + "\n"
    (HERE / f"CROSSCHECK_{mode.upper()}.json").write_text(encoded, encoding="utf-8")
    print(encoded, end="")
    if not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
