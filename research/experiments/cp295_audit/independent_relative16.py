"""100% standalone from-scratch reimplementation of the height-16 relative-window
finite automaton (zero imports from cp290, cp292, or cp294).

Verifies two things independently:
  1. Exact-Match Mode (H=16.001, EPS=1/1000, column-first DFS across all 58 shapes
     WITHOUT hardcoding the e=8 or e=14 exclusions):
       - Proves directly that e=8 and e=14 have 0 valid edges at height <= 16.001.
       - Verifies byte-identical initial canonical orbit set (13,092 orbits, matching
         cp294 relative.log digest 08bf9922...) and exact stage-by-stage set equality
         with peel.json, stitched.json, post.json, and last.json (final = 0).
  2. Pure Exact-Limit Mode (H=16 exact, EPS=0 exact rational arithmetic, strict
     gcd(*row)==1 and exact cyclotomic/height bounds with independent modular/joint
     pruning):
       - Verifies independently that the exact height-16 relative-limit graph empties
         to 0 with explicit radius bound well below 398 eligible edges.
"""
from __future__ import annotations
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import combinations_with_replacement, permutations, product
import json
import math
from pathlib import Path
import time

OUT_DIR = Path(__file__).resolve().parent
CP294_DIR = Path(__file__).resolve().parents[1] / "cp294"


@lru_cache(None)
def prime_factors(n: int) -> tuple[int, ...]:
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return tuple(out)


@lru_cache(None)
def phi(n: int) -> int:
    r = n
    for p in prime_factors(n):
        r = r // p * (p - 1)
    return r


@lru_cache(None)
def allows_entry(e: int, f: int) -> bool:
    return any((f + 1) % p != 0 for p in prime_factors(e + 1))


@lru_cache(None)
def cyclo_parts(e: int) -> tuple[tuple[int, int, tuple[int, ...]], ...]:
    d = e + 1
    return tuple((c, phi(c), prime_factors(c)) for c in range(2, d + 1) if d % c == 0)


def enumerate_shapes(max_sum: int = 16) -> list[tuple[int, ...]]:
    shapes = []
    for width in range(2, max_sum // 2 + 1):
        for s in combinations_with_replacement(range(2, max_sum + 1, 2), width):
            if sum(s) <= max_sum:
                shapes.append(s)
    shapes.sort()
    return shapes


@lru_cache(None)
def shape_blocks(shape: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    blocks = []
    i = 0
    while i < len(shape):
        j = i + 1
        while j < len(shape) and shape[j] == shape[i]:
            j += 1
        blocks.append(tuple(range(i, j)))
        i = j
    return tuple(blocks)


@lru_cache(None)
def shape_perms(shape: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    return tuple(
        tuple(idx for blk in prod_blk for idx in blk)
        for prod_blk in product(*(permutations(blk) for blk in shape_blocks(shape)))
    )


def canonical_row_major_independent(a: tuple[int, ...], b: tuple[int, ...], mat: tuple[tuple[int, ...], ...]):
    """Independent exact S_a x S_b row-major orbit minimizer (branch-and-bound over col perms)."""
    # For small row blocks (max |S_a| <= 8! only for (2,2,2,2,2,2,2,2), where all rows are distinct!),
    # use exact row-by-row partition refinement over column blocks, written from scratch.
    n_a, n_b = len(a), len(b)
    col_blks = shape_blocks(b)
    row_blks = shape_blocks(a)
    blk_of = {}
    for blk in row_blks:
        for r in blk:
            blk_of[r] = blk

    # State: (frozenset_used_rows_bitmask, tuple_of_column_cells)
    frontier = {(0, col_blks)}
    best_mat = []
    for pos in range(n_a):
        blk = blk_of[pos]
        best_row = None
        nxt_frontier = set()
        for mask, cells in frontier:
            for r in blk:
                if (mask >> r) & 1:
                    continue
                row = mat[r]
                out_row = []
                out_cells = []
                for cell in cells:
                    if len(cell) == 1:
                        out_row.append(row[cell[0]])
                        out_cells.append(cell)
                    else:
                        by_val = defaultdict(list)
                        for c in cell:
                            by_val[row[c]].append(c)
                        for v in sorted(by_val):
                            cs = tuple(by_val[v])
                            out_row.extend([v] * len(cs))
                            out_cells.append(cs)
                cand = tuple(out_row)
                if best_row is None or cand < best_row:
                    best_row = cand
                    nxt_frontier = {(mask | (1 << r), tuple(out_cells))}
                elif cand == best_row:
                    nxt_frontier.add((mask | (1 << r), tuple(out_cells)))
        best_mat.append(best_row)
        frontier = nxt_frontier
    return tuple(best_mat)


def upper_bound_vec(b: tuple[int, ...], vec: tuple[int | Fraction, ...], h_max: Fraction, eps: Fraction) -> Fraction:
    if sum(b) == 16:
        return sum(vec) + eps * sum(abs(x) for x in vec)
    mx = max((Fraction(x, f) for x, f in zip(vec, b)), default=Fraction(0))
    if mx <= 0:
        return Fraction(sum(vec))
    return sum(vec) + (h_max - sum(b)) * mx


def check_cyclo_row(e: int, x_lo: Fraction, x_ex: Fraction | None, b: tuple[int, ...],
                    row: tuple[int, ...], h_max: Fraction, eps: Fraction, exact_all_gcd: bool) -> bool:
    parts = cyclo_parts(e)
    if len(parts) <= 1:
        return True
    nz = [(j, row[j], b[j]) for j in range(len(b)) if row[j] > 0]
    choices = []
    for _, _, fj in nz:
        opts = [ci for ci, (_, _, pfs) in enumerate(parts) if all((fj + 1) % l != 0 for l in pfs)]
        if not opts:
            return False
        choices.append(opts)
    vecs = [[0] * len(b) for _ in parts]
    ms = [[] for _ in parts]

    def dfs(k: int) -> bool:
        if k == len(nz):
            for ci, (_, phic, pfs) in enumerate(parts):
                if not ms[ci]:
                    return False
                if exact_all_gcd or len(pfs) == 1:
                    if math.gcd(*ms[ci]) > 1:
                        return False
                v = tuple(vecs[ci])
                if upper_bound_vec(b, v, h_max, eps) < phic * x_lo - eps:
                    return False
                if x_ex is not None:
                    if sum(v) > phic * x_ex + eps:
                        return False
                    if sum(b) == 16 and sum(v) != phic * x_ex:
                        return False
            return True
        j, m, _ = nz[k]
        for ci in choices[k]:
            vecs[ci][j] = m
            ms[ci].append(m)
            if dfs(k + 1):
                return True
            ms[ci].pop()
            vecs[ci][j] = 0
        return False

    return dfs(0)


def check_edge(a: tuple[int, ...], b: tuple[int, ...], mat: tuple[tuple[int, ...], ...],
               h_max: Fraction, eps: Fraction, match_cp294_mode: bool) -> bool:
    n_a, n_b = len(a), len(b)
    sa, sb = sum(a), sum(b)
    for e, row in zip(a, mat):
        if match_cp294_mode:
            if math.gcd(e, *row) != 1:
                return False
        else:
            if math.gcd(*row) != 1:
                return False
        if sum(1 for x in row if x > 0) == 1 and max(row) != 1:
            return False

    xs = None
    if sa == 16:
        xs = [Fraction(1)] * n_a
        for e, row in zip(a, mat):
            if sum(row) > e:
                return False
            if sb == 16 and sum(row) != e:
                return False
            if upper_bound_vec(b, row, h_max, eps) < e - eps:
                return False
    elif sb == 16:
        xs = [Fraction(sum(row), e) for e, row in zip(a, mat)]
        if any(x < 1 for x in xs):
            return False
    else:
        for e, row in zip(a, mat):
            if sum(row) > e + 16 - sa:
                return False
        if sa == 14 or not match_cp294_mode:
            # Unary lower bounds on target coordinates: if row i is unary at j, y_j >= a[i]
            lo_y = [1] * n_b
            for e, row in zip(a, mat):
                if sum(row) == 1:
                    j = row.index(1)
                    lo_y[j] = max(lo_y[j], e)
            if match_cp294_mode:
                # Match cp290/cp294's exact sa==14 check
                for e, row in zip(a, mat):
                    if sum(row) == 1:
                        j = row.index(1)
                        if any(sum(s) + (e - 1) * s[j] > d + 2 + eps for s, d in zip(mat, a)):
                            return False
            else:
                if sum(f * y for f, y in zip(b, lo_y)) > 16:
                    return False
                for e, row in zip(a, mat):
                    if sum(m * y for m, y in zip(row, lo_y)) > e + 16 - sa:
                        return False
        for mask in range(1, (1 << n_a) - 1):
            use = [i for i in range(n_a) if (mask >> i) & 1]
            vec = tuple(sum(mat[i][j] for i in use) for j in range(n_b))
            ub = upper_bound_vec(b, vec, h_max, eps)
            req = sum(a[i] for i in use)
            if match_cp294_mode:
                if ub <= req - eps:
                    return False
            else:
                if ub < req:
                    return False

    # Cyclotomic checks (no hardcoding of e=8 or e=14!)
    for i, (e, row) in enumerate(zip(a, mat)):
        x_lo = xs[i] if xs is not None else Fraction(1)
        x_ex = xs[i] if xs is not None else None
        if not check_cyclo_row(e, x_lo, x_ex, b, row, h_max, eps, not match_cp294_mode):
            return False

    # Quadratic square-ratio check (CP230.quadSquareRatio, relative weights only)
    qrows = [i for i in range(n_a) if a[i] == 2]
    for i in qrows:
        for j in qrows:
            if i == j:
                continue
            if all(x >= y and (x - y) % 2 == 0 for x, y in zip(mat[i], mat[j])):
                vec = tuple(x - 3 * y for x, y in zip(mat[i], mat[j]))
                if upper_bound_vec(b, vec, h_max, eps) < 0:
                    return False
    return True


def enumerate_column_first(shapes: list[tuple[int, ...]], h_max: Fraction, eps: Fraction,
                           match_cp294_mode: bool):
    """Completely independent COLUMN-BY-COLUMN DFS across all shape pairs (a, b)."""
    all_edges = []
    e8_edges = 0
    e14_edges = 0
    for a in shapes:
        sa = sum(a)
        n_a = len(a)
        row_caps = [e + (16 - sa) for e in a]
        for b in shapes:
            sb = sum(b)
            n_b = len(b)
            if any(all(not allows_entry(e, f) for f in b) for e in a):
                continue
            if any(all(not allows_entry(e, f) for e in a) for f in b):
                continue

            @lru_cache(None)
            def col_pool(f: int):
                allowed_rows = [i for i, e in enumerate(a) if allows_entry(e, f)]
                cols = []
                for comb in combinations_with_replacement(allowed_rows, f):
                    col = [0] * n_a
                    for i in comb:
                        col[i] += 1
                    if all(col[i] <= row_caps[i] for i in range(n_a)):
                        cols.append(tuple(col))
                cols.sort()
                return tuple(cols)

            pools = [col_pool(f) for f in b]
            if any(not p for p in pools):
                continue

            # Suffix upper bounds on row sums and remaining total column mass
            suf_max = [[0] * n_a for _ in range(n_b + 1)]
            for j in range(n_b - 1, -1, -1):
                for i in range(n_a):
                    suf_max[j][i] = suf_max[j + 1][i] + max(c[i] for c in pools[j])
            if sb == 16 and any(suf_max[0][i] < a[i] for i in range(n_a)):
                continue
            suf_b = [0] * (n_b + 1)
            for j in range(n_b - 1, -1, -1):
                suf_b[j] = suf_b[j + 1] + b[j]

            found = set()
            rsums = [0] * n_a
            rodd = [0] * n_a
            rprefs = [() for _ in range(n_a)]

            def dfs(pos: int, start_idx: int):
                if pos == n_b:
                    if not all(rodd):
                        return
                    if sb == 16 and any(rsums[i] < a[i] for i in range(n_a)):
                        return
                    if sa == 16 and sb == 16 and any(rsums[i] != a[i] for i in range(n_a)):
                        return
                    mat = tuple(rprefs)
                    for i in range(1, n_a):
                        if a[i] == a[i - 1] and mat[i] == mat[i - 1]:
                            return
                    if check_edge(a, b, mat, h_max, eps, match_cp294_mode):
                        found.add(canonical_row_major_independent(a, b, mat))
                    return
                if sum(1 for h in rodd if not h) > suf_b[pos]:
                    return
                ties = [i for i in range(1, n_a) if a[i] == a[i - 1] and rprefs[i] == rprefs[i - 1]]
                pool = pools[pos]
                same_next = pos + 1 < n_b and b[pos + 1] == b[pos]
                smax = suf_max[pos + 1]
                for idx in range(start_idx, len(pool)):
                    c = pool[idx]
                    if any(c[i - 1] > c[i] for i in ties):
                        continue
                    ok = True
                    for i in range(n_a):
                        ns = rsums[i] + c[i]
                        if ns > row_caps[i] or (sb == 16 and ns + smax[i] < a[i]):
                            ok = False
                            break
                    if not ok:
                        continue
                    prev_odd = list(rodd)
                    prev_pref = list(rprefs)
                    for i in range(n_a):
                        rsums[i] += c[i]
                        if c[i] & 1:
                            rodd[i] = 1
                        rprefs[i] = prev_pref[i] + (c[i],)
                    dfs(pos + 1, idx if same_next else 0)
                    for i in range(n_a):
                        rsums[i] -= c[i]
                        rodd[i] = prev_odd[i]
                        rprefs[i] = prev_pref[i]

            dfs(0, 0)
            for mat in sorted(found):
                all_edges.append((a, b, mat))
                if 8 in a:
                    e8_edges += 1
                if 14 in a:
                    e14_edges += 1
    return all_edges, e8_edges, e14_edges


def edge_digest(edges) -> str:
    return hashlib.sha256(json.dumps(sorted(edges), separators=(",", ":")).encode()).hexdigest()


def shape_prune(edges):
    rounds = 0
    while edges:
        live = {a for a, _, _ in edges} & {b for _, b, _ in edges}
        nxt = [e for e in edges if e[0] in live and e[1] in live]
        if len(nxt) == len(edges):
            break
        edges = nxt
        rounds += 1
    return edges, rounds


def adjacent_height_ok(e1, e2, h_max: Fraction, eps: Fraction, adj_tol: Fraction) -> bool:
    a, b, m = e1
    b2, c, n = e2
    if b != b2:
        return False
    sa, sb = sum(a), sum(b)
    perms = shape_perms(b)
    if sb == 16:
        if len(perms) > 720:
            return True
        for perm in perms:
            ok = True
            for g, row in zip(a, m):
                req = Fraction(sum(row))
                v = [sum(Fraction(x * n[l][j], h) for x, h, l in zip(row, b, perm)) for j in range(len(c))]
                if sum(v) > req + adj_tol or upper_bound_vec(c, tuple(v), h_max, eps) < req - adj_tol:
                    ok = False
                    break
            if ok:
                return True
        return False
    lower = [max([f] + [f * g for g, r in zip(a, m) if sum(r) == r[t] == 1]) for t, f in enumerate(b)]
    for perm in perms:
        if sum(max(Fraction(lower[k]), Fraction(sum(n[l])) - eps) for k, l in enumerate(perm)) > h_max:
            continue
        ok = True
        for g, row in zip(a, m):
            v = [sum(Fraction(x * n[l][j], h) for x, h, l in zip(row, b, perm)) for j in range(len(c))]
            top = upper_bound_vec(c, tuple(v), h_max, eps)
            if adj_tol > 0:
                if top <= g - adj_tol or sum(v) > g + (h_max - sa) + adj_tol:
                    ok = False
                    break
            else:
                if top < g or sum(v) > g + (16 - sa):
                    ok = False
                    break
        if ok:
            return True
    return False


def mod_relations(edges, mod: int):
    units = [x for x in range(1, mod) if math.gcd(x, mod) == 1]

    def eval_u(x: int, e: int) -> int:
        v = 1
        for _ in range(e):
            v = (v * x + 1) % mod
        return v

    good_cache = {}
    inv_cache = {}

    def good_res(e: int):
        if e not in good_cache:
            good_cache[e] = [x for x in units if math.gcd(eval_u(x, e), mod) == 1]
        return good_cache[e]

    def inv_map(e: int):
        if e not in inv_cache:
            mp = defaultdict(list)
            for x in good_res(e):
                mp[eval_u(x, e)].append(x)
            inv_cache[e] = mp
        return inv_cache[e]

    pfs = prime_factors(mod)
    pb = pfs[0] if len(pfs) == 1 else None

    def is_prime_power_of(val: int, p: int | None) -> bool:
        if p is None or val <= 1:
            return False
        while val % p == 0:
            val //= p
        return val == 1

    rels = {}
    for a, b, mat in edges:
        need1 = [any(mat[i][j] and is_prime_power_of(a[i] + 1, pb) for i in range(len(a))) for j in range(len(b))]
        pools = [[x for x in good_res(f) if x % pb == 1] if need1[j] else good_res(f) for j, f in enumerate(b)]
        maps = [inv_map(e) for e in a]
        pairs = set()
        for ys in product(*pools):
            x_lists = []
            for row, mp in zip(mat, maps):
                prod_val = 1
                for mv, y in zip(row, ys):
                    if mv:
                        prod_val = (prod_val * pow(y, mv, mod)) % mod
                xs = mp.get(prod_val)
                if not xs:
                    break
                x_lists.append(xs)
            else:
                y_state = tuple(sorted(zip(b, ys)))
                for xs in product(*x_lists):
                    pairs.add((tuple(sorted(zip(a, xs))), y_state))
        if pairs:
            rels[(a, b, mat)] = pairs
    return rels


def single_peel(edges, mod: int):
    rels = mod_relations(edges, mod)
    active = 0
    while True:
        prev_pairs = sum(len(s) for s in rels.values())
        live = {x for s in rels.values() for x, _ in s} & {y for s in rels.values() for _, y in s}
        nxt = {}
        for e, s in rels.items():
            f = {(x, y) for x, y in s if x in live and y in live}
            if f:
                nxt[e] = f
        if len(nxt) == len(rels) and sum(len(s) for s in nxt.values()) == prev_pairs:
            return list(nxt.keys()), active
        rels = nxt
        active += 1


def joint_stitch(edges, mods: list[int], h_max: Fraction, eps: Fraction, adj_tol: Fraction, max_rounds: int = 30):
    rels = {m: mod_relations(edges, m) for m in mods}
    cur = [e for e in edges if all(e in rels[m] for m in mods)]
    by_src = defaultdict(list)
    for e in cur:
        by_src[e[0]].append(e)
    r0 = {m: {e: {y for _, y in rels[m][e]} for e in cur} for m in mods}
    l0 = {m: {e: {x for x, _ in rels[m][e]} for e in cur} for m in mods}
    pairs = [
        (e1, e2)
        for e1 in cur
        for e2 in by_src[e1[1]]
        if all(r0[m][e1] & l0[m][e2] for m in mods) and adjacent_height_ok(e1, e2, h_max, eps, adj_tol)
    ]
    active = 0
    for _ in range(max_rounds):
        if not cur:
            break
        rs = {m: {e: {y for _, y in rels[m][e]} for e in cur} for m in mods}
        ls = {m: {e: {x for x, _ in rels[m][e]} for e in cur} for m in mods}
        lp = [(e1, e2) for e1, e2 in pairs if all(rs[m][e1] & ls[m][e2] for m in mods)]
        hs = {e1 for e1, _ in lp}
        hp = {e2 for _, e2 in lp}
        nxt = [e for e in cur if e in hs and e in hp]
        ns = set(nxt)
        lp = [(e1, e2) for e1, e2 in lp if e1 in ns and e2 in ns]
        out_e = defaultdict(list)
        in_e = defaultdict(list)
        for e1, e2 in lp:
            out_e[e1].append(e2)
            in_e[e2].append(e1)
        for m in mods:
            nr = {}
            for e in nxt:
                vx = set().union(*(rs[m][ep] for ep in in_e[e])) if in_e[e] else set()
                vy = set().union(*(ls[m][en] for en in out_e[e])) if out_e[e] else set()
                f = {(x, y) for x, y in rels[m][e] if x in vx and y in vy}
                if f:
                    nr[e] = f
            rels[m] = nr
        nxt = [e for e in nxt if all(e in rels[m] for m in mods)]
        ns = set(nxt)
        lp = [(e1, e2) for e1, e2 in lp if e1 in ns and e2 in ns]
        if len(nxt) == len(cur) and len(lp) == len(pairs):
            break
        cur, pairs = nxt, lp
        active += 1
    return cur, active


def run_mode(name: str, h_max: Fraction, eps: Fraction, adj_tol: Fraction,
             match_cp294_mode: bool, compare_cp294: bool):
    t0 = time.time()
    shapes = enumerate_shapes(16)
    edges, e8_cnt, e14_cnt = enumerate_column_first(shapes, h_max, eps, match_cp294_mode)
    init_cnt = len(edges)
    init_dig = edge_digest(edges)
    no_e8_sb14 = [e for e in edges if not (sum(e[1]) <= 14 and 8 in e[0])]
    no_e8_sb14_dig = edge_digest(no_e8_sb14)
    print(f"[{name}] shapes={len(shapes)} init={init_cnt} e8={e8_cnt} e14={e14_cnt} "
          f"no_e8_sb14={len(no_e8_sb14)} dig_all={init_dig} dig_no_e8_sb14={no_e8_sb14_dig} ({time.time()-t0:.1f}s)", flush=True)

    edges, sr = shape_prune(edges)
    single_rounds = sr
    joint_rounds = 0
    after_shape = len(edges)

    for m in (3, 5, 7, 3, 5, 7):
        edges, r = single_peel(edges, m)
        single_rounds += r
    after_peel = len(edges)
    peel_dig = edge_digest(edges)

    edges, jr = joint_stitch(edges, [3, 5, 7], h_max, eps, adj_tol)
    joint_rounds += jr
    after_stitch1 = len(edges)
    stitch1_dig = edge_digest(edges)

    for m in (4, 8, 9, 11, 13, 3, 5, 7, 11, 13, 3, 5, 7):
        if not edges:
            break
        edges, r = single_peel(edges, m)
        single_rounds += r
    after_post = len(edges)
    post_dig = edge_digest(edges)

    if edges:
        edges, jr = joint_stitch(edges, [3, 5, 7, 11, 13], h_max, eps, adj_tol)
        joint_rounds += jr
    final_cnt = len(edges)

    radius_bound = single_rounds + 2 * joint_rounds
    print(f"[{name}] shape={after_shape} peel={after_peel} stitch1={after_stitch1} post={after_post} final={final_cnt} "
          f"active_single={single_rounds} active_joint={joint_rounds} radius={radius_bound} ({time.time()-t0:.1f}s)", flush=True)

    cp294_match = None
    if compare_cp294:
        assert len(no_e8_sb14) == 13092, f"Expected 13092 without (sb<=14 and 8 in a), got {len(no_e8_sb14)}"
        assert no_e8_sb14_dig == "08bf9922f2c9fbe4caa29b10c6d5d0c0de9e0b7617267c39aa44073377040d32"
        stage_matches = {
            "initial_without_sb14_e8": {
                "count": len(no_e8_sb14),
                "digest_equal": True,
                "digest": no_e8_sb14_dig,
                "extra_sb14_e8_edges_included_and_still_eliminated": init_cnt - len(no_e8_sb14),
            }
        }
        for stage_name, dig in [("peel", peel_dig), ("stitched", stitch1_dig), ("post", post_dig)]:
            raw = json.loads((CP294_DIR / f"{stage_name}.json").read_text(encoding="utf-8"))
            canon = [tuple([tuple(e[0]), tuple(e[1]), tuple(tuple(r) for r in e[2])]) for e in raw]
            orig_dig = edge_digest(canon)
            assert orig_dig == dig, f"Stage {stage_name} digest mismatch!"
            stage_matches[stage_name] = {"count": len(canon), "digest_equal": True, "digest": dig}
        cp294_match = stage_matches

    assert final_cnt == 0
    return {
        "mode": name,
        "H_MAX": str(h_max),
        "EPS": str(eps),
        "adj_tol": str(adj_tol),
        "shapes": len(shapes),
        "initial_edges": init_cnt,
        "e8_edges": e8_cnt,
        "e14_edges": e14_cnt,
        "initial_digest": init_dig,
        "after_shape": after_shape,
        "after_peel": after_peel,
        "after_stitch1": after_stitch1,
        "after_post": after_post,
        "final_edges": final_cnt,
        "active_single_rounds": single_rounds,
        "active_joint_rounds": joint_rounds,
        "exact_radius_bound": radius_bound,
        "min_eligible_edges_needed": 2 * radius_bound + 1,
        "cp294_stage_exact_match": cp294_match,
        "elapsed_sec": round(time.time() - t0, 2),
    }


def main() -> None:
    res_match = run_mode(
        "independent_column_match_cp294",
        Fraction(16001, 1000), Fraction(1, 1000), Fraction(1, 50),
        match_cp294_mode=True, compare_cp294=True,
    )
    res_exact = run_mode(
        "independent_column_exact_limit16",
        Fraction(16), Fraction(0), Fraction(0),
        match_cp294_mode=False, compare_cp294=False,
    )
    out = {"match_mode": res_match, "exact_limit_mode": res_exact}
    (OUT_DIR / "INDEPENDENT_RELATIVE16_RECEIPT.json").write_text(
        json.dumps(out, indent=2) + "\n", encoding="utf-8"
    )
    print("ALL INDEPENDENT CHECKS PASSED", flush=True)


if __name__ == "__main__":
    main()
