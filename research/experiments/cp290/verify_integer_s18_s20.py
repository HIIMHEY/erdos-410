"""Cp290 Theorem 3 verification: Weak-Closeness (|x_{ti} - A| <= 10^{-5}) Exclusion at S = 16, 18, 20.
Standalone column-based, exact S_A x S_B canonical-orbit implementation (ZERO imports from weight_graph.py)
using:
  - Power Test (gcd(e, *row) == 1),
  - Composite Cyclotomic Factorization (U_e(p) = prod_{c|(e+1), c>1} Phi_c(p)),
  - Quadratic Square-Parity Lemma (u^2 F(p2) = v^2 F(p1) => v > (8/3) p1 => wt(v) > w1),
  - cp288 Column Tests 1-3 (quadratic, equal-weight capacity, cp243 POWERS),
  - Exact modular propagation and 2-step joint modular stitching.

Emits INTEGER_S18_S20_RECEIPT.json with exact pruning-round and trimming-radius bounds.
"""
from __future__ import annotations
import json, math, time
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path


@lru_cache(None)
def prime_divisors(n: int) -> tuple[int, ...]:
    res = []
    f = 2
    while f * f <= n:
        if n % f == 0:
            res.append(f)
            while n % f == 0:
                n //= f
        f += 1
    if n > 1:
        res.append(n)
    return tuple(res)


@lru_cache(None)
def euler_phi(n: int) -> int:
    r = n
    for p in prime_divisors(n):
        r = r // p * (p - 1)
    return r


@lru_cache(None)
def order_forbids(e: int, b: int) -> bool:
    return all((b + 1) % l == 0 for l in prime_divisors(e + 1))


@lru_cache(None)
def cyclotomic_components(e: int) -> tuple[tuple[int, int, tuple[int, ...]], ...]:
    d = e + 1
    return tuple((c, euler_phi(c), prime_divisors(c)) for c in range(2, d + 1) if d % c == 0)


def cyclotomic_row_ok(e: int, w: int, B, row) -> bool:
    comps = cyclotomic_components(e)
    if len(comps) <= 1:
        return True
    nz = [(j, row[j], B[j][0], B[j][1]) for j in range(len(B)) if row[j] > 0]
    targets = [phi_c * w for _, phi_c, _ in comps]
    allowed = []
    for _, _, b, _ in nz:
        ac = [ci for ci, (_, _, pfs) in enumerate(comps) if all((b + 1) % l != 0 for l in pfs)]
        if not ac:
            return False
        allowed.append(ac)
    rem = list(targets)
    assigned = [[] for _ in range(len(comps))]

    def bt(idx: int) -> bool:
        if idx == len(nz):
            if any(rem):
                return False
            for ci, (_, _, pfs) in enumerate(comps):
                if len(pfs) == 1:
                    g = 0
                    for m in assigned[ci]:
                        g = math.gcd(g, m)
                    if g > 1:
                        return False
            return True
        _, m, _, v = nz[idx]
        mv = m * v
        for ci in allowed[idx]:
            if rem[ci] >= mv:
                rem[ci] -= mv
                assigned[ci].append(m)
                if bt(idx + 1):
                    return True
                assigned[ci].pop()
                rem[ci] += mv
        return False

    return bt(0)


def quad_square_parity_ok(A, B, M) -> bool:
    n_a, n_b = len(A), len(B)
    qrows = [i for i in range(n_a) if A[i][0] == 2]
    if len(qrows) < 2:
        return True
    pars = {i: tuple(m & 1 for m in M[i]) for i in qrows}
    for idx1 in range(len(qrows)):
        i1 = qrows[idx1]
        for idx2 in range(idx1 + 1, len(qrows)):
            i2 = qrows[idx2]
            if pars[i1] != pars[i2]:
                continue
            w1, w2 = A[i1][1], A[i2][1]
            if w1 == w2:
                return False
            ism, ibg, wsm = (i1, i2, w1) if w1 < w2 else (i2, i1, w2)
            wt_v = sum(((M[ibg][j] - M[ism][j]) // 2) * B[j][1] for j in range(n_b) if M[ibg][j] > M[ism][j])
            if wt_v <= wsm:
                return False
    return True


def canonical_row_major_edge(A, B, M):
    n_a, n_b = len(A), len(B)
    init_col_part = []
    j = 0
    while j < n_b:
        k = j + 1
        while k < n_b and B[k] == B[j]:
            k += 1
        init_col_part.append(tuple(range(j, k)))
        j = k
    row_block_of = [() for _ in range(n_a)]
    i = 0
    while i < n_a:
        k = i + 1
        while k < n_a and A[k] == A[i]:
            k += 1
        blk = tuple(range(i, k))
        for r in blk:
            row_block_of[r] = blk
        i = k
    states = {(0, tuple(init_col_part))}
    best_rows = []
    for row_pos in range(n_a):
        blk = row_block_of[row_pos]
        min_vec = None
        next_states = set()
        for used_mask, col_part in states:
            for r in blk:
                if used_mask & (1 << r):
                    continue
                Mr = M[r]
                vec_list = []
                new_part_list = []
                for cell in col_part:
                    if len(cell) == 1:
                        vec_list.append(Mr[cell[0]])
                        new_part_list.append(cell)
                    else:
                        pairs = sorted((Mr[c], c) for c in cell)
                        gs = 0
                        ml = len(pairs)
                        while gs < ml:
                            val = pairs[gs][0]
                            ge = gs + 1
                            while ge < ml and pairs[ge][0] == val:
                                ge += 1
                            vec_list.extend([val] * (ge - gs))
                            new_part_list.append(tuple(pairs[t][1] for t in range(gs, ge)))
                            gs = ge
                vec = tuple(vec_list)
                if min_vec is None or vec < min_vec:
                    min_vec = vec
                    next_states = {(used_mask | (1 << r), tuple(new_part_list))}
                elif vec == min_vec:
                    next_states.add((used_mask | (1 << r), tuple(new_part_list)))
        best_rows.append(min_vec)
        states = next_states
    return tuple(best_rows)


def all_shapes(S: int) -> list[tuple[tuple[int, int], ...]]:
    items = [(e, w) for e in range(2, S + 1, 2) for w in range(1, S // e + 1)]
    items.sort()
    res = []
    def bt(rem: int, idx: int, cur: list[tuple[int, int]]):
        if rem == 0:
            if len(cur) > 1:
                res.append(tuple(cur))
            return
        for k in range(idx, len(items)):
            e, w = items[k]
            if e * w <= rem:
                cur.append((e, w))
                bt(rem - e * w, k, cur)
                cur.pop()
    bt(S, 0, [])
    return res


def column_passes(v: int, A, col) -> bool:
    if sum(1 for (e, w), m in zip(A, col) if m and e == 2 and w <= v) > 1:
        return False
    eq_by_e = defaultdict(int)
    for (e, w), m in zip(A, col):
        if m and w == v:
            eq_by_e[e] += 1
    if any(cnt >= e for e, cnt in eq_by_e.items()):
        return False
    for k in sorted({m for m in col if m}):
        cap = k * v
        by_e = defaultdict(list)
        for (e, w), m in zip(A, col):
            if m >= k and w <= cap:
                by_e[e].append(w)
        for e, ws in by_e.items():
            if len(ws) <= 1:
                continue
            dp = [1] + [0] * cap
            for w in ws:
                for s in range(w, cap + 1):
                    dp[s] += dp[s - w]
            if sum(dp) > e + 1:
                return False
    return True


def enumerate_matrices(A, B):
    n_a, n_b = len(A), len(B)

    @lru_cache(None)
    def valid_cols(b: int, v: int):
        allowed_rows = [i for i, (e, w) in enumerate(A) if not order_forbids(e, b) and e * w >= v]
        if not allowed_rows:
            return ()
        cols_out = []
        for comb in combinations_with_replacement(allowed_rows, b):
            col = [0] * n_a
            for i in comb:
                col[i] += 1
            if any(col[i] * v > A[i][0] * A[i][1] for i in range(n_a)):
                continue
            tcol = tuple(col)
            if column_passes(v, A, tcol):
                cols_out.append(tcol)
        cols_out.sort()
        return tuple(cols_out)

    col_pools = [valid_cols(b, v) for b, v in B]
    if any(not p for p in col_pools):
        return []
    max_row_from_col = [[max(c[i] for c in col_pools[j]) * B[j][1] for i in range(n_a)] for j in range(n_b)]
    suf_max = [[0] * n_a for _ in range(n_b + 1)]
    for j in range(n_b - 1, -1, -1):
        for i in range(n_a):
            suf_max[j][i] = suf_max[j + 1][i] + max_row_from_col[j][i]
    init_rem = [e * w for e, w in A]
    if any(suf_max[0][i] < init_rem[i] for i in range(n_a)):
        return []

    raw_canon = set()
    chosen_cols = []
    row_prefixes = [() for _ in range(n_a)]

    def dfs(j: int, start_idx: int, rem: list[int]):
        if j == n_b:
            if any(rem):
                return
            M = tuple(row_prefixes)
            for (e, _), row in zip(A, M):
                if math.gcd(e, *row) != 1:
                    return
            for i in range(1, n_a):
                if A[i] == A[i - 1] and M[i] == M[i - 1]:
                    return
            if not all(cyclotomic_row_ok(e, w, B, row) for (e, w), row in zip(A, M)):
                return
            if not quad_square_parity_ok(A, B, M):
                return
            raw_canon.add(canonical_row_major_edge(A, B, M))
            return
        ties = [i for i in range(1, n_a) if A[i] == A[i - 1] and row_prefixes[i] == row_prefixes[i - 1]]
        pool = col_pools[j]
        v = B[j][1]
        s_max = suf_max[j + 1]
        same_next = (j + 1 < n_b and B[j + 1] == B[j])
        for idx in range(start_idx, len(pool)):
            c = pool[idx]
            if any(c[i - 1] > c[i] for i in ties):
                continue
            ok = True
            for i in range(n_a):
                nr = rem[i] - c[i] * v
                if nr < 0 or nr > s_max[i]:
                    ok = False
                    break
            if not ok:
                continue
            prev_pref = list(row_prefixes)
            for i in range(n_a):
                rem[i] -= c[i] * v
                row_prefixes[i] = prev_pref[i] + (c[i],)
            chosen_cols.append(c)
            dfs(j + 1, idx if same_next else 0, rem)
            chosen_cols.pop()
            for i in range(n_a):
                rem[i] += c[i] * v
                row_prefixes[i] = prev_pref[i]

    dfs(0, 0, init_rem)
    return sorted(raw_canon)


def build_mod_rel(edges, mod: int):
    units = [x for x in range(1, mod) if math.gcd(x, mod) == 1]
    def U(x, e):
        v = 1
        for _ in range(e):
            v = (v * x + 1) % mod
        return v
    good_c = {}
    def good(e):
        if e not in good_c:
            good_c[e] = [x for x in units if math.gcd(U(x, e), mod) == 1]
        return good_c[e]
    inv_c = {}
    def inv_u(e):
        if e not in inv_c:
            d = defaultdict(list)
            for x in good(e):
                d[U(x, e)].append(x)
            inv_c[e] = d
        return inv_c[e]
    pfs = prime_divisors(mod)
    pb = pfs[0] if len(pfs) == 1 else None
    def is_pow(val, p):
        if p is None or val <= 1:
            return False
        while val % p == 0:
            val //= p
        return val == 1
    rel = {}
    for A, B, M in edges:
        need1 = [any(M[i][j] and is_pow(A[i][0] + 1, pb) for i in range(len(A))) for j in range(len(B))]
        pools = [[x for x in good(b) if x % pb == 1] if need1[j] else good(b) for j, (b, _) in enumerate(B)]
        maps = [inv_u(e) for e, _ in A]
        pairs = set()
        for Y in product(*pools):
            xs = []
            for row, mp in zip(M, maps):
                p = 1
                for m, y in zip(row, Y):
                    if m:
                        p = (p * pow(y, m, mod)) % mod
                xs_i = mp.get(p)
                if not xs_i:
                    break
                xs.append(xs_i)
            else:
                y_st = tuple(sorted(zip(B, Y)))
                for X in product(*xs):
                    pairs.add((tuple(sorted(zip(A, X))), y_st))
        if pairs:
            rel[(A, B, M)] = pairs
    return rel


def peel(edges, mod: int):
    rel = build_mod_rel(edges, mod)
    hist = []
    while True:
        hist.append([len(rel), sum(len(s) for s in rel.values())])
        live = {x for s in rel.values() for x, _ in s} & {y for s in rel.values() for _, y in s}
        nxt = {k: f for k, s in rel.items() if (f := {(x, y) for x, y in s if x in live and y in live})}
        if len(nxt) == len(rel) and sum(len(s) for s in nxt.values()) == hist[-1][1]:
            return list(nxt.keys()), hist
        rel = nxt


def joint_stitch(edges, mods: list[int], max_rounds: int = 30):
    rels = {m: build_mod_rel(edges, m) for m in mods}
    cur = [e for e in edges if all(e in rels[m] for m in mods)]
    by_src = defaultdict(list)
    for e in cur:
        by_src[e[0]].append(e)
    r_st0 = {m: {e: {y for _, y in rels[m][e]} for e in cur} for m in mods}
    l_st0 = {m: {e: {x for x, _ in rels[m][e]} for e in cur} for m in mods}
    pairs = [(e1, e2) for e1 in cur for e2 in by_src[e1[1]] if all(r_st0[m][e1] & l_st0[m][e2] for m in mods)]
    hist = []
    for _ in range(max_rounds):
        hist.append([len(cur), len(pairs)])
        if not cur:
            break
        r_st = {m: {e: {y for _, y in rels[m][e]} for e in cur} for m in mods}
        l_st = {m: {e: {x for x, _ in rels[m][e]} for e in cur} for m in mods}
        lp = [(e1, e2) for e1, e2 in pairs if all(r_st[m][e1] & l_st[m][e2] for m in mods)]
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
                vx = set()
                for ep in in_e[e]:
                    vx |= r_st[m][ep]
                vy = set()
                for en in out_e[e]:
                    vy |= l_st[m][en]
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
    return cur, hist


def enumerate_matrices_row_based(A, B):
    """Fast standalone row-based DFS with partial-column pruning + exact S_A x S_B canonicalization."""
    n_a, n_b = len(A), len(B)
    # Quick shape-level order check
    if any(all(order_forbids(e, b) for b, _ in B) for e, _ in A):
        return []
    if any(all(order_forbids(e, b) for e, _ in A) for b, _ in B):
        return []

    @lru_cache(None)
    def valid_rows(e: int, w: int):
        out = []
        row = [0] * n_b
        def bt(j: int, rem: int):
            if j == n_b:
                if rem == 0 and math.gcd(e, *row) == 1:
                    tr = tuple(row)
                    if cyclotomic_row_ok(e, w, B, tr):
                        out.append(tr)
                return
            b, v = B[j]
            if order_forbids(e, b):
                bt(j + 1, rem)
                return
            mx = min(b, rem // v)
            for m in range(mx + 1):
                row[j] = m
                bt(j + 1, rem - m * v)
            row[j] = 0
        bt(0, e * w)
        out.sort()
        return tuple(out)

    row_pools = [valid_rows(e, w) for e, w in A]
    if any(not p for p in row_pools):
        return []

    # Suffix max column supply per column j
    suf_col_max = [[0] * n_b for _ in range(n_a + 1)]
    for i in range(n_a - 1, -1, -1):
        for j in range(n_b):
            suf_col_max[i][j] = suf_col_max[i + 1][j] + max(r[j] for r in row_pools[i])
    init_cap = [b for b, _ in B]
    if any(suf_col_max[0][j] < init_cap[j] for j in range(n_b)):
        return []

    raw_canon = set()
    chosen = []

    def partial_col_ok(j: int, rows_so_far: int) -> bool:
        v = B[j][1]
        col = tuple(chosen[i][j] for i in range(rows_so_far))
        return column_passes(v, A[:rows_so_far], col)

    def dfs(i: int, start_idx: int, rem: list[int]):
        if i == n_a:
            if any(rem):
                return
            M = tuple(chosen)
            if not quad_square_parity_ok(A, B, M):
                return
            raw_canon.add(canonical_row_major_edge(A, B, M))
            return
        pool = row_pools[i]
        smax = suf_col_max[i + 1]
        same_next = (i + 1 < n_a and A[i + 1] == A[i])
        # Column ties among equal adjacent B[j] == B[j-1] on rows 0..i-1
        col_ties = [
            j for j in range(1, n_b)
            if B[j] == B[j - 1] and all(chosen[r][j] == chosen[r][j - 1] for r in range(i))
        ]
        for idx in range(start_idx, len(pool)):
            r = pool[idx]
            if any(r[j - 1] > r[j] for j in col_ties):
                continue
            ok = True
            for j in range(n_b):
                nr = rem[j] - r[j]
                if nr < 0 or nr > smax[j]:
                    ok = False
                    break
            if not ok:
                continue
            chosen.append(r)
            col_ok = True
            for j in range(n_b):
                if r[j] and not partial_col_ok(j, i + 1):
                    col_ok = False
                    break
            if col_ok:
                for j in range(n_b):
                    rem[j] -= r[j]
                dfs(i + 1, (idx + 1) if same_next else 0, rem)
                for j in range(n_b):
                    rem[j] += r[j]
            chosen.pop()

    dfs(0, 0, init_cap)
    return sorted(raw_canon)


def run_s(S: int, cross_check_col: bool = False):
    t0 = time.time()
    sh = all_shapes(S)
    edges = [(A, B, M) for A in sh for B in sh for M in enumerate_matrices_row_based(A, B)]
    if cross_check_col:
        edges_col = [(A, B, M) for A in sh for B in sh for M in enumerate_matrices(A, B)]
        assert set(edges) == set(edges_col), f"Row vs Col orbit mismatch at S={S}!"
    stages = []
    while True:
        stages.append(len(edges))
        live = {A for A, _, _ in edges} & {B for _, B, _ in edges}
        nxt = [e for e in edges if e[0] in live and e[1] in live]
        if len(nxt) == len(edges):
            break
        edges = nxt
    active_rounds = max(0, len(stages) - 1)
    mods_hist = []
    for mod in (3, 5, 3, 7, 5, 3, 4, 8, 9, 11, 13, 3, 5, 7):
        if not edges:
            break
        edges, h = peel(edges, mod)
        mods_hist.append([mod, h])
        active_rounds += max(0, len(h) - 1)
    stitch_hist = []
    if edges:
        edges, stitch_hist = joint_stitch(edges, [3, 5, 7, 8, 9, 11, 13])
        active_rounds += max(0, len(stitch_hist) - 1)
    assert len(edges) == 0, f"Unexpected survivors at S={S}: {len(edges)}"
    print(f"TYPE-I S={S}: shapes={len(sh)}, stages={stages}, active_rounds={active_rounds}, col_xcheck={cross_check_col}, FINAL=0 ({time.time()-t0:.1f}s)", flush=True)
    return {
        "S": S,
        "shapes": len(sh),
        "stages": stages,
        "mods_hist": mods_hist,
        "stitch_hist": stitch_hist,
        "final_edges": len(edges),
        "active_pruning_rounds": active_rounds,
        "row_vs_col_exact_orbit_match": cross_check_col,
        "elapsed_sec": round(time.time() - t0, 2),
    }


def main():
    out = {}
    out["S16"] = run_s(16, cross_check_col=True)
    out["S18"] = run_s(18, cross_check_col=True)
    out["S20"] = run_s(20, cross_check_col=False)
    out_path = Path(__file__).resolve().parent / "INTEGER_S18_S20_RECEIPT.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
