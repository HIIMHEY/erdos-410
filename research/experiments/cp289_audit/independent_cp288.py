"""Completely independent COLUMN-BASED, FORWARD-DLOG-MODULAR reimplementation of cp288
(E410-cp288-close16) without importing weight_graph.py.

Key architectural differences from research/experiments/cp288/weight_graph.py:
1. Matrices are built COLUMN-BY-COLUMN by distributing full target exponents b_j over
   source rows i (instead of row-by-row), checking residual row weighted budgets e_i*w_i.
2. Column Test 3 (cp243 POWERS) counts nonnegative integer vectors u with sum(u_i*w_i) <= k*v
   by direct recursive vector enumeration (instead of unbounded knapsack DP).
3. Canonicalization tests exact set equality modulo S_A x S_B against the row-major minimum
   and verifies that both column-built and row-built enumerations produce the EXACT same
   equivalence classes of matrices.
4. Modular relations are constructed in the FORWARD direction (source X -> target Y) via
   discrete logarithms in (Z/mod Z)^x solving M * eta = xi(X) (mod mod-1), instead of
   backsolving X from Y.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
import json
from math import gcd
from pathlib import Path
import time

CP288_DIR = Path(__file__).resolve().parents[1] / "cp288"


def distinct_prime_divisors(n: int) -> tuple[int, ...]:
    res = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            res.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        res.append(x)
    return tuple(res)


def all_shapes(total: int) -> list[tuple[tuple[int, int], ...]]:
    """All sorted shapes ((e_i, w_i), ...) with e_i >= 2 even, w_i >= 1, sum(e_i*w_i) = total, len >= 2."""
    types = [
        (e, w)
        for e in range(2, total + 1, 2)
        for w in range(1, total // e + 1)
    ]
    types.sort()
    out: list[tuple[tuple[int, int], ...]] = []

    def rec(idx: int, rem: int, cur: list[tuple[int, int]]):
        if rem == 0:
            if len(cur) >= 2:
                out.append(tuple(cur))
            return
        for k in range(idx, len(types)):
            e, w = types[k]
            ew = e * w
            if ew <= rem:
                cur.append((e, w))
                rec(k, rem - ew, cur)
                cur.pop()

    rec(0, total, [])
    return out


def order_forbids(e_src: int, e_tgt: int) -> bool:
    """True iff every prime l | (e_src + 1) also divides (e_tgt + 1)."""
    pfs = distinct_prime_divisors(e_src + 1)
    return all((e_tgt + 1) % l == 0 for l in pfs)


def count_vectors_recursive(weights: tuple[int, ...], limit: int) -> int:
    """Direct recursive enumeration of #{u in Z>=0^len(weights) : sum u_i w_i <= limit}."""
    n = len(weights)

    def rec(idx: int, rem: int) -> int:
        if idx == n:
            return 1
        w = weights[idx]
        total = 0
        for u in range(rem // w + 1):
            total += rec(idx + 1, rem - u * w)
        return total

    return rec(0, limit)


def column_passes(
    v: int,
    A: tuple[tuple[int, int], ...],
    col: tuple[int, ...],
    mode: str = "default",
) -> bool:
    """Independent check of the three column tests on a complete column vector col."""
    if mode == "bare":
        return True
    strict = (mode == "strict")
    active = [(A[i][0], A[i][1], col[i]) for i in range(len(A)) if col[i] > 0]

    # Test 1: At most one quadratic (e=2) supplier with w <= v (or w < v in strict)
    quad_cnt = sum(1 for e, w, m in active if e == 2 and (w < v if strict else w <= v))
    if quad_cnt > 1:
        return False

    # Test 2: For each e, fewer than e distinct suppliers with w == v (skipped in strict)
    if not strict:
        eq_counts = Counter(e for e, w, m in active if w == v)
        if any(cnt >= e for e, cnt in eq_counts.items()):
            return False

    # Test 3 (cp243 POWERS): For each (e, k), #{u >= 0 : sum u_i w_i <= k*v (or < k*v)} <= e + 1
    by_e: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for e, w, m in active:
        by_e[e].append((w, m))
    for e, wm_list in by_e.items():
        ks = sorted({m for _, m in wm_list})
        for k in ks:
            bound = k * v - (1 if strict else 0)
            wts = tuple(w for w, m in wm_list if m >= k and w <= bound)
            if len(wts) < 2:
                continue
            if count_vectors_recursive(wts, bound) > e + 1:
                return False
    return True


def enumerate_matrices_column_based(
    A: tuple[tuple[int, int], ...],
    B: tuple[tuple[int, int], ...],
    mode: str = "default",
) -> list[tuple[tuple[int, ...], ...]]:
    """Build all valid matrices between shapes A and B COLUMN-BY-COLUMN, canonicalized by
    lex-smallest row-major tuple under equal-type row & column permutations.
    """
    n_a = len(A)
    n_b = len(B)

    # Precompute all valid column vectors for each distinct target type (b, v)
    @lru_cache(None)
    def valid_cols(b: int, v: int) -> tuple[tuple[int, ...], ...]:
        allowed_rows = [
            i for i, (e, w) in enumerate(A)
            if not order_forbids(e, b) and e * w >= v
        ]
        if not allowed_rows:
            return ()
        cols_out = []
        for comb in combinations_with_replacement(allowed_rows, b):
            col = [0] * n_a
            for i in comb:
                col[i] += 1
            # Check each row's weighted cap m_{ij} * v <= e_i * w_i
            if any(col[i] * v > A[i][0] * A[i][1] for i in range(n_a)):
                continue
            tcol = tuple(col)
            if column_passes(v, A, tcol, mode=mode):
                cols_out.append(tcol)
        cols_out.sort()
        return tuple(cols_out)

    col_pools = [valid_cols(b, v) for b, v in B]
    if any(not p for p in col_pools):
        return []

    # Suffix maximum weighted contributions per row for tight branch-and-bound
    max_row_from_col = [
        [max(c[i] for c in col_pools[j]) * B[j][1] for i in range(n_a)]
        for j in range(n_b)
    ]
    suf_max = [[0] * n_a for _ in range(n_b + 1)]
    for j in range(n_b - 1, -1, -1):
        for i in range(n_a):
            suf_max[j][i] = suf_max[j + 1][i] + max_row_from_col[j][i]
    init_rem = [e * w for e, w in A]
    if any(suf_max[0][i] < init_rem[i] for i in range(n_a)):
        return []

    # Note: column-by-column symmetry breaking on identical adjacent target types B[j] == B[j-1]:
    # We require chosen_cols[j-1] <= chosen_cols[j] (lexicographic nondecreasing columns),
    # and after completing all columns we check Power Test (gcd(e_i, *row_i) == 1),
    # distinctness of identical source-type rows, and exact row-major canonicalization
    # (so we never rely on an unproven column-vs-row tie assumption!).
    # Row-tie groups and col-tie groups for exact canonicalization
    raw_canon: set[tuple[tuple[int, ...], ...]] = set()
    chosen_cols: list[tuple[int, ...]] = []

    def dfs(j: int, start_idx: int, rem: list[int]):
        if j == n_b:
            if any(rem):
                return
            # Transpose columns -> rows
            M = tuple(tuple(chosen_cols[c][r] for c in range(n_b)) for r in range(n_a))
            # Check Power Test gcd(e_i, *row_i) == 1 for every row
            for (e, _), row in zip(A, M):
                if gcd(e, *row) != 1:
                    return
            # Check distinct rows for identical source types (strict monotonicity of U_e)
            for i in range(n_a):
                for k in range(i + 1, n_a):
                    if A[i] == A[k] and M[i] == M[k]:
                        return
            # Record exact canonical orbit rep under equal-type row & column permutations
            raw_canon.add(canonical_row_major_edge(A, B, M))
            return

        pool = col_pools[j]
        v = B[j][1]
        s_max = suf_max[j + 1]
        same_next = (j + 1 < n_b and B[j + 1] == B[j])
        for idx in range(start_idx, len(pool)):
            c = pool[idx]
            ok = True
            for i in range(n_a):
                nr = rem[i] - c[i] * v
                if nr < 0 or nr > s_max[i]:
                    ok = False
                    break
            if not ok:
                continue
            for i in range(n_a):
                rem[i] -= c[i] * v
            chosen_cols.append(c)
            dfs(j + 1, idx if same_next else 0, rem)
            chosen_cols.pop()
            for i in range(n_a):
                rem[i] += c[i] * v

    dfs(0, 0, init_rem)
    return sorted(raw_canon)


def shape_prune(edges):
    counts = []
    cur = list(edges)
    while True:
        counts.append(len(cur))
        srcs = {A for A, B, M in cur}
        tgts = {B for A, B, M in cur}
        live = srcs & tgts
        nxt = [e for e in cur if e[0] in live and e[1] in live]
        if len(nxt) == len(cur):
            return cur, counts
        cur = nxt


# Primitive roots for prime moduli 3, 5, 7
PRIM_ROOT = {3: 2, 5: 2, 7: 3}


@lru_cache(None)
def dlog_tables(mod: int):
    g = PRIM_ROOT[mod]
    dlog = {}
    exp_tab = {}
    val = 1
    for k in range(mod - 1):
        dlog[val] = k
        exp_tab[k] = val
        val = (val * g) % mod
    return dlog, exp_tab


@lru_cache(None)
def horner_U(x: int, e: int, mod: int) -> int:
    val = 1
    for _ in range(e):
        val = (val * x + 1) % mod
    return val


@lru_cache(None)
def valid_residues(e: int, mod: int) -> tuple[int, ...]:
    return tuple(x for x in range(1, mod) if horner_U(x, e, mod) != 0)


def forward_dlog_relation(A, B, M, mod: int):
    """Build modular relation in the FORWARD direction (source X -> target Y) by solving
    the linear system M * eta = xi(X) (mod mod-1) in discrete-log coordinates!
    """
    dlog, exp_tab = dlog_tables(mod)
    phi = mod - 1
    n_a = len(A)
    n_b = len(B)

    # Which target columns are forced to y_j = 1 (i.e. eta_j = 0) by prime-power length e+1?
    forced1 = [
        any(M[i][j] > 0 and distinct_prime_divisors(A[i][0] + 1) == (mod,) for i in range(n_a))
        for j in range(n_b)
    ]
    y_eta_pools = []
    for j, (b, _) in enumerate(B):
        if forced1[j]:
            if horner_U(1, b, mod) == 0:
                return set()
            y_eta_pools.append((0,))
        else:
            y_eta_pools.append(tuple(dlog[y] for y in valid_residues(b, mod)))

    # Map each target eta vector to its linear image M * eta (mod phi), grouped by image!
    # Wait: to be strictly FORWARD (X -> Y), first enumerate ALL valid source vectors X,
    # compute their dlog images xi(X) = (dlog(U_{e_i}(x_i)))_i, collect the set of achieved
    # xi-vectors with their sorted source states, and intersect with the linear map M * eta (mod phi)!
    src_pools = [valid_residues(e, mod) for e, _ in A]
    src_u_dlog = [{x: dlog[horner_U(x, e, mod)] for x in valid_residues(e, mod)} for e, _ in A]

    xi_to_src_states: dict[tuple[int, ...], set] = defaultdict(set)
    for X in product(*src_pools):
        xi = tuple(src_u_dlog[i][X[i]] for i in range(n_a))
        st_x = tuple(sorted(zip(A, X)))
        xi_to_src_states[xi].add(st_x)

    if not xi_to_src_states:
        return set()

    # Now find all eta in y_eta_pools solving M * eta = xi (mod phi) for some xi in xi_to_src_states!
    # Backtrack over eta columns checking completed rows against the prefix set of xi_to_src_states.
    pairs = set()
    # Precompute row completion step for fast backtracking on eta
    nz_rows = [[(j, M[i][j] % phi) for j in range(n_b) if M[i][j] % phi] for i in range(n_a)]
    # Check any all-zero-mod-phi rows immediately
    zero_rows = [i for i in range(n_a) if not nz_rows[i]]
    # Filter xi_to_src_states by zero_rows having xi[i] == 0
    if zero_rows:
        xi_to_src_states = {
            xi: sts for xi, sts in xi_to_src_states.items()
            if all(xi[i] == 0 for i in zero_rows)
        }
        if not xi_to_src_states:
            return set()

    valid_row_vals = [set(xi[i] for xi in xi_to_src_states) for i in range(n_a)]
    rows_done_at: list[list[int]] = [[] for _ in range(n_b)]
    for i in range(n_a):
        if nz_rows[i]:
            last_j = max(j for j, _ in nz_rows[i])
            rows_done_at[last_j].append(i)

    eta = [0] * n_b
    xi_cur = [0] * n_a

    def solve_eta(j: int):
        if j == n_b:
            t_xi = tuple(xi_cur)
            sts_x = xi_to_src_states.get(t_xi)
            if sts_x:
                Y = tuple(exp_tab[eta[c]] for c in range(n_b))
                st_y = tuple(sorted(zip(B, Y)))
                for st_x in sts_x:
                    pairs.add((st_x, st_y))
            return
        check_rows = rows_done_at[j]
        for val in y_eta_pools[j]:
            eta[j] = val
            ok = True
            for i in check_rows:
                s = 0
                for c, coef in nz_rows[i]:
                    s += coef * eta[c]
                s %= phi
                if s not in valid_row_vals[i]:
                    ok = False
                    break
                xi_cur[i] = s
            if ok:
                solve_eta(j + 1)

    solve_eta(0)
    return pairs


def modular_prune_independent(edges, mod: int):
    rel = {e: forward_dlog_relation(*e, mod) for e in edges}
    history = []
    while True:
        history.append([len(rel), sum(len(v) for v in rel.values())])
        left_states = {x for s in rel.values() for x, _ in s}
        right_states = {y for s in rel.values() for _, y in s}
        live = left_states & right_states
        nxt = {}
        for e, s in rel.items():
            f = {(x, y) for x, y in s if x in live and y in live}
            if f:
                nxt[e] = f
        if sum(len(v) for v in nxt.values()) == history[-1][1] and len(nxt) == history[-1][0]:
            return list(nxt.keys()), history
        rel = nxt


def run_independent(S: int, mode: str = "default"):
    t0 = time.time()
    sh = all_shapes(S)
    edges = []
    for A in sh:
        for B in sh:
            for M in enumerate_matrices_column_based(A, B, mode=mode):
                edges.append((A, B, M))
    init_edges = set(edges)
    edges, stages = shape_prune(edges)
    tests = []
    for mod in (3, 5, 3, 7, 5, 3):
        if not edges:
            break
        edges, hist = modular_prune_independent(edges, mod)
        tests.append([mod, hist])
    return {
        "S": S,
        "mode": mode,
        "shapes": len(sh),
        "initial_edges": len(init_edges),
        "stages": stages,
        "tests": tests,
        "final_edges": len(edges),
        "elapsed_sec": round(time.time() - t0, 2),
    }, init_edges, edges


def canonical_row_major_edge(
    A: tuple[tuple[int, int], ...],
    B: tuple[tuple[int, int], ...],
    M: tuple[tuple[int, ...], ...],
) -> tuple[tuple[int, ...], ...]:
    """Exact global row-major minimum over all equal-type row & column permutations,
    computed via exact row-by-row partition refinement (avoids n! enumeration)."""
    n_a, n_b = len(A), len(B)
    # Initial column partition: blocks of equal B[j]
    init_col_part: list[tuple[int, ...]] = []
    j = 0
    while j < n_b:
        k = j + 1
        while k < n_b and B[k] == B[j]:
            k += 1
        init_col_part.append(tuple(range(j, k)))
        j = k

    # Row blocks of equal A[i]
    row_block_of: list[tuple[int, ...]] = [() for _ in range(n_a)]
    i = 0
    while i < n_a:
        k = i + 1
        while k < n_a and A[k] == A[i]:
            k += 1
        blk = tuple(range(i, k))
        for r in blk:
            row_block_of[r] = blk
        i = k

    # BFS layer-by-layer over rows 0..n_a-1 keeping all tied states (used_mask, col_part)
    # that achieve the exact global minimum prefix so far!
    states: set[tuple[int, tuple[tuple[int, ...], ...]]] = {(0, tuple(init_col_part))}
    best_rows: list[tuple[int, ...]] = []
    for row_pos in range(n_a):
        blk = row_block_of[row_pos]
        min_vec: tuple[int, ...] | None = None
        next_states: set[tuple[int, tuple[tuple[int, ...], ...]]] = set()
        for used_mask, col_part in states:
            for r in blk:
                if used_mask & (1 << r):
                    continue
                Mr = M[r]
                vec_list: list[int] = []
                new_part_list: list[tuple[int, ...]] = []
                for cell in col_part:
                    if len(cell) == 1:
                        vec_list.append(Mr[cell[0]])
                        new_part_list.append(cell)
                    else:
                        pairs = sorted((Mr[c], c) for c in cell)
                        # Group equal values to refine cell
                        g_start = 0
                        m_len = len(pairs)
                        while g_start < m_len:
                            val = pairs[g_start][0]
                            g_end = g_start + 1
                            while g_end < m_len and pairs[g_end][0] == val:
                                g_end += 1
                            vec_list.extend([val] * (g_end - g_start))
                            new_part_list.append(tuple(pairs[t][1] for t in range(g_start, g_end)))
                            g_start = g_end
                vec = tuple(vec_list)
                if min_vec is None or vec < min_vec:
                    min_vec = vec
                    next_states = {(used_mask | (1 << r), tuple(new_part_list))}
                elif vec == min_vec:
                    next_states.add((used_mask | (1 << r), tuple(new_part_list)))
        assert min_vec is not None
        best_rows.append(min_vec)
        states = next_states
    return tuple(best_rows)


def main() -> None:
    import random, subprocess, sys

    # Verify canonical_row_major_edge against exact brute-force S_A x S_B search on 100 random test matrices
    rng = random.Random(289)
    for _ in range(100):
        A = ((2, 1), (2, 1), (2, 1), (4, 1))
        B = ((2, 1), (2, 1), (2, 1), (2, 2))
        M = tuple(tuple(rng.randint(0, 3) for _ in range(4)) for _ in range(4))
        fast = canonical_row_major_edge(A, B, M)
        col_perms = [p for p in permutations(range(4)) if tuple(B[j] for j in p) == B]
        row_perms = [p for p in permutations(range(4)) if tuple(A[i] for i in p) == A]
        brute = min(
            tuple(tuple(M[r][c] for c in q) for r in p)
            for p in row_perms for q in col_perms
        )
        assert fast == brute, f"Canonicalizer mismatch: {fast} != {brute}"
    print("Canonicalizer brute-force check (100 random 4x4 matrices) PASSED!", flush=True)

    results = {}
    indep_init_sets = {}
    for S in (4, 6, 8, 10, 12, 14, 16):
        res, init_e, _ = run_independent(S, mode="default")
        print(f"INDEP default S={S}: shapes={res['shapes']}, stages={res['stages']}, final={res['final_edges']} ({res['elapsed_sec']}s)", flush=True)
        if S == 16:
            print("  S=16 modular tests:", res["tests"], flush=True)
        results[f"default_{S}"] = res
        indep_init_sets[("default", S)] = init_e

    assert results["default_16"]["final_edges"] == 0
    assert results["default_16"]["tests"][-1] == [7, [[52, 9924], [8, 22], [1, 1], [0, 0]]]

    for mode in ("strict", "bare"):
        res, init_e, final_e = run_independent(16, mode=mode)
        print(f"INDEP {mode} S=16: stages={res['stages']}, final={res['final_edges']} ({res['elapsed_sec']}s)", flush=True)
        results[f"{mode}_16"] = res
        indep_init_sets[(mode, 16)] = init_e
        if mode == "bare":
            core_path = CP288_DIR / "experimental_core.json"
            saved = json.loads(core_path.read_text(encoding="utf-8"))
            saved_edges = {
                (tuple(tuple(x) for x in A), tuple(tuple(x) for x in B), tuple(tuple(r) for r in M))
                for A, B, M in saved
            }
            saved_canon = {(A, B, canonical_row_major_edge(A, B, M)) for A, B, M in saved_edges}
            indep_set = set(final_e)
            assert saved_canon == indep_set, f"Orbit mismatch on bare 16! saved_canon={len(saved_canon)} indep={len(indep_set)}"
            assert indep_set.issubset(saved_edges), "Canonical representative missing from experimental_core.json!"
            results["bare_16_orbit_comparison"] = {
                "submitted_count": len(saved_edges),
                "unique_orbits": len(indep_set),
                "duplicate_isomorphic_reps_in_submitted": len(saved_edges) - len(indep_set),
                "exact_orbit_set_equality": True,
                "all_canon_reps_present_in_submitted": True,
            }
            print(f"  EXACT ORBIT SET EQUALITY with experimental_core.json ({len(saved_edges)} submitted -> {len(indep_set)} unique orbits) PASSED!", flush=True)

    # Direct two-way initial orbit-set equality check against submitted weight_graph.py
    # (run in a clean subprocess so independent_cp288.py never imports weight_graph.py!)
    helper_code = (
        f"import sys, json; sys.path.insert(0, {str(CP288_DIR)!r});"
        "import weight_graph as w; S=int(sys.argv[1]);"
        "sh=[A for A in w.shapes(S) if len(A)>1];"
        "edges=[(A,B,M) for A in sh for B in sh for M in w.matrices(A,B)];"
        "print(json.dumps(edges))"
    )
    orbit_checks = {}
    for (mode, S), indep_set in indep_init_sets.items():
        if S < 8:
            continue
        cmd = [sys.executable, "-I", "-B", "-c", helper_code, str(S)]
        if mode in ("strict", "bare"):
            cmd.append(f"--{mode}")
        proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
        sub_raw = json.loads(proc.stdout)
        sub_edges = {
            (tuple(tuple(x) for x in A), tuple(tuple(x) for x in B), tuple(tuple(r) for r in M))
            for A, B, M in sub_raw
        }
        sub_canon = {(A, B, canonical_row_major_edge(A, B, M)) for A, B, M in sub_edges}
        assert sub_canon == indep_set, f"Initial orbit mismatch at ({mode}, {S}): sub={len(sub_canon)} vs indep={len(indep_set)}"
        assert indep_set.issubset(sub_edges), f"Canonical rep missing from weight_graph at ({mode}, {S})!"
        orbit_checks[f"{mode}_{S}"] = {
            "submitted_initial": len(sub_edges),
            "independent_unique_orbits": len(indep_set),
            "exact_orbit_equality": True,
            "all_canon_reps_in_submitted": True,
        }
        print(f"  Two-way initial orbit equality ({mode}, S={S}): {len(sub_edges)} submitted == {len(indep_set)} unique orbits PASSED!", flush=True)
    results["two_way_initial_orbit_checks"] = orbit_checks

    # Also run S=18 default!
    res18, _, _ = run_independent(18, mode="default")
    print(f"INDEP default S=18: shapes={res18['shapes']}, stages={res18['stages']}, final={res18['final_edges']} ({res18['elapsed_sec']}s)", flush=True)
    results["default_18"] = res18

    out_path = Path(__file__).resolve().parent / "INDEPENDENT_CP288.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
