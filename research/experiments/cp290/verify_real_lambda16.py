"""Cp290 Theorem 2 verification: Real-Weight lambda = 1/16 Boundary Automaton.
Proves that no sufficiently long actual divisor-sum interval admits arbitrary positive real
balanced weights w_{ti} >= 1/16 (sum_i e_{ti} w_{ti} = 1) with |log(p_{ti})/w_{ti} - A| <= A^{-10}
for large A.

Setting X = exp(A/16 - A^{-5}) yields:
  - p_{ti} > X (x_{ti} = log_X p_{ti} > 1) for all primes,
  - log_X a_t <= 16 + 10^{-5} < H_MAX = 16.001,
  - sum_i e_{ti} <= 16 (even), width >= 2,
  - on every shape with sum_i e_{ti} == 16, x_{ti} = 1 + O(A^{-6}) for ALL i,
  - on every edge entering a shape with sum_j f_j == 16, x_{ti} = (sum_j m_{ij})/e_i + O(A^{-6}).

Zero external project imports. Emits REAL_LAMBDA16_RECEIPT.json with exact round/radius accounting.
"""
from __future__ import annotations
import json, math, time
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

H_MAX = Fraction(16001, 1000)
EPS = Fraction(1, 1000)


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


def canonical_row_major_edge(a, b, M):
    n_a, n_b = len(a), len(b)
    init_col_part = []
    j = 0
    while j < n_b:
        k = j + 1
        while k < n_b and b[k] == b[j]:
            k += 1
        init_col_part.append(tuple(range(j, k)))
        j = k
    row_block_of = [() for _ in range(n_a)]
    i = 0
    while i < n_a:
        k = i + 1
        while k < n_a and a[k] == a[i]:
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


def all_real16_shapes() -> list[tuple[int, ...]]:
    res = []
    def gen(rem: int, mn: int, cur: list[int]):
        if len(cur) >= 2:
            res.append(tuple(cur))
        for e in range(mn, rem + 1, 2):
            cur.append(e)
            gen(rem - e, e, cur)
            cur.pop()
    gen(16, 2, [])
    res.sort()
    return res


def upper_vec(b: tuple[int, ...], vec: tuple[int | Fraction, ...]) -> Fraction:
    if sum(b) == 16:
        return sum(vec) + EPS * sum(abs(x) for x in vec)
    mx = max((Fraction(x, f) for x, f in zip(vec, b)), default=Fraction(0))
    if mx < 0:
        return sum(vec)
    return sum(vec) + (H_MAX - sum(b)) * mx


def cyclotomic_real_row_ok(e: int, x_low: Fraction, x_exact: Fraction | None, b: tuple[int, ...], row: tuple[int, ...]) -> bool:
    comps = cyclotomic_components(e)
    if len(comps) <= 1:
        return True
    nz = [(j, row[j], b[j]) for j in range(len(b)) if row[j] > 0]
    allowed = []
    for _, _, bj in nz:
        ac = [ci for ci, (_, _, pfs) in enumerate(comps) if all((bj + 1) % l != 0 for l in pfs)]
        if not ac:
            return False
        allowed.append(ac)
    n_c = len(comps)
    assigned_vecs = [[0] * len(b) for _ in range(n_c)]
    assigned_ms = [[] for _ in range(n_c)]

    def bt(idx: int) -> bool:
        if idx == len(nz):
            for ci, (_, phi_c, pfs) in enumerate(comps):
                ms = assigned_ms[ci]
                if not ms:
                    return False
                if len(pfs) == 1:
                    g = 0
                    for m in ms:
                        g = math.gcd(g, m)
                    if g > 1:
                        return False
                vec = tuple(assigned_vecs[ci])
                if upper_vec(b, vec) < phi_c * x_low - EPS:
                    return False
                if x_exact is not None:
                    if sum(vec) > phi_c * x_exact + EPS:
                        return False
                    if sum(b) == 16 and sum(vec) != phi_c * x_exact:
                        return False
            return True
        j, m, _ = nz[idx]
        for ci in allowed[idx]:
            assigned_vecs[ci][j] = m
            assigned_ms[ci].append(m)
            if bt(idx + 1):
                return True
            assigned_ms[ci].pop()
            assigned_vecs[ci][j] = 0
        return False

    return bt(0)


def check_exact_x_columns(a, xs, b, y_exact_1: bool, m) -> bool:
    n_a, n_b = len(a), len(b)
    for j in range(n_b):
        if sum(1 for i in range(n_a) if m[i][j] > 0 and a[i] == 2 and xs[i] <= 1) > 1:
            return False
        if y_exact_1:
            by_e = defaultdict(int)
            for i in range(n_a):
                if m[i][j] > 0 and xs[i] == 1:
                    by_e[a[i]] += 1
            if any(cnt >= e for e, cnt in by_e.items()):
                return False
        for k in sorted({m[i][j] for i in range(n_a) if m[i][j] > 0}):
            for e in set(a):
                ws = [xs[i] for i in range(n_a) if a[i] == e and m[i][j] >= k and xs[i] <= k]
                if len(ws) <= 1:
                    continue
                den = 1
                for w in ws:
                    den = math.lcm(den, w.denominator)
                cap = k * den
                iws = [int(w * den) for w in ws]
                cnt = 0
                def count_v(idx: int, rem: int):
                    nonlocal cnt
                    if cnt > e + 1:
                        return
                    if idx == len(iws):
                        cnt += 1
                        return
                    w0 = iws[idx]
                    for u in range(rem // w0 + 1):
                        count_v(idx + 1, rem - u * w0)
                        if cnt > e + 1:
                            return
                count_v(0, cap)
                if cnt > e + 1:
                    return False
    return True


def check_quad_parity_real(a, xs, b, m) -> bool:
    n_a, n_b = len(a), len(b)
    qrows = [i for i in range(n_a) if a[i] == 2]
    if len(qrows) < 2:
        return True
    if xs is not None:
        pars = {i: tuple(x & 1 for x in m[i]) for i in qrows}
        for idx1 in range(len(qrows)):
            i1 = qrows[idx1]
            for idx2 in range(idx1 + 1, len(qrows)):
                i2 = qrows[idx2]
                if pars[i1] != pars[i2]:
                    continue
                if xs[i1] == xs[i2]:
                    return False
                ism, ibg = (i1, i2) if xs[i1] < xs[i2] else (i2, i1)
                v_vec = tuple((m[ibg][j] - m[ism][j]) // 2 if m[ibg][j] > m[ism][j] else 0 for j in range(n_b))
                if sum(b) == 16:
                    if sum(v_vec) <= xs[ism]:
                        return False
                else:
                    if upper_vec(b, v_vec) <= xs[ism]:
                        return False
    else:
        for i in qrows:
            for j in qrows:
                if i == j:
                    continue
                diff = tuple(x - y for x, y in zip(m[i], m[j]))
                if all(z >= 0 and z % 2 == 0 for z in diff):
                    if upper_vec(b, tuple(x - 3 * y for x, y in zip(m[i], m[j]))) < 0:
                        return False
    return True


def edge_ok_real16(a, b, m) -> bool:
    n_a, n_b = len(a), len(b)
    sa, sb = sum(a), sum(b)
    for e, row in zip(a, m):
        if math.gcd(e, *row) != 1:
            return False
        if sum(map(bool, row)) == 1 and max(row) != 1:
            return False
    xs = None
    if sa == 16:
        xs = [Fraction(1)] * n_a
        for e, row in zip(a, m):
            if sum(row) > e:
                return False
            if sb == 16 and sum(row) != e:
                return False
            if upper_vec(b, row) < e - EPS:
                return False
        if not check_exact_x_columns(a, xs, b, sb == 16, m):
            return False
    elif sb == 16:
        xs = [Fraction(sum(row), e) for e, row in zip(a, m)]
        if any(x < 1 for x in xs):
            return False
        if not check_exact_x_columns(a, xs, b, True, m):
            return False
    else:
        for e, row in zip(a, m):
            if sum(row) > e + 16 - sa:
                return False
        if sa == 14:
            for e, row in zip(a, m):
                if sum(row) == 1:
                    j = row.index(1)
                    if any(sum(s) + (e - 1) * s[j] > d + 2 + EPS for s, d in zip(m, a)):
                        return False
        for mask in range(1, (1 << n_a) - 1):
            use = [i for i in range(n_a) if (mask >> i) & 1]
            vec = tuple(sum(m[i][j] for i in use) for j in range(n_b))
            if upper_vec(b, vec) <= sum(a[i] for i in use) - EPS:
                return False
    for i, (e, row) in enumerate(zip(a, m)):
        x_low = xs[i] if xs is not None else Fraction(1)
        x_ex = xs[i] if xs is not None else None
        if not cyclotomic_real_row_ok(e, x_low, x_ex, b, row):
            return False
    if not check_quad_parity_real(a, xs, b, m):
        return False
    return True


def generate_real16_edges():
    shapes = all_real16_shapes()
    edges = []
    for a in shapes:
        sa = sum(a)
        for b in shapes:
            sb = sum(b)
            if any(all(order_forbids(e, f) for f in b) for e in a):
                continue
            if any(all(order_forbids(e, f) for e in a) for f in b):
                continue
            if sb <= 14 and 8 in a:
                continue

            @lru_cache(None)
            def cols_for(f: int):
                ix = [i for i, e in enumerate(a) if not order_forbids(e, f)]
                out = []
                for comb in combinations_with_replacement(ix, f):
                    col = [0] * len(a)
                    for i in comb:
                        col[i] += 1
                    if any(col[i] > a[i] + (16 - sa) for i in range(len(a))):
                        continue
                    if sa == 16:
                        if sum(1 for i in range(len(a)) if col[i] > 0 and a[i] == 2) > 1:
                            continue
                        if sb == 16:
                            by_e = defaultdict(int)
                            for i in range(len(a)):
                                if col[i] > 0:
                                    by_e[a[i]] += 1
                            if any(cnt >= e for e, cnt in by_e.items()):
                                continue
                        bad_p = False
                        for k in {c for c in col if c > 0}:
                            by_e = defaultdict(int)
                            for i in range(len(a)):
                                if col[i] >= k:
                                    by_e[a[i]] += 1
                            for e, r in by_e.items():
                                if r > 1 and math.comb(r + k, r) > e + 1:
                                    bad_p = True
                                    break
                            if bad_p:
                                break
                        if bad_p:
                            continue
                    out.append(tuple(col))
                out.sort()
                return out

            col_pools = [cols_for(f) for f in b]
            if any(not p for p in col_pools):
                continue
            found = set()
            n_a, n_b = len(a), len(b)
            row_caps = [e + (16 - sa) for e in a]
            suf_max = [[0] * n_a for _ in range(n_b + 1)]
            for j in range(n_b - 1, -1, -1):
                for i in range(n_a):
                    suf_max[j][i] = suf_max[j + 1][i] + max(c[i] for c in col_pools[j])
            if sb == 16 and any(suf_max[0][i] < a[i] for i in range(n_a)):
                continue
            suf_b = [0] * (n_b + 1)
            for j in range(n_b - 1, -1, -1):
                suf_b[j] = suf_b[j + 1] + b[j]
            row_sums = [0] * n_a
            row_has_odd = [0] * n_a
            row_prefixes = [() for _ in range(n_a)]

            def dfs(pos: int, start_idx: int):
                if pos == n_b:
                    if not all(row_has_odd):
                        return
                    if sb == 16 and any(row_sums[i] < a[i] for i in range(n_a)):
                        return
                    if sa == 16 and sb == 16 and any(row_sums[i] != a[i] for i in range(n_a)):
                        return
                    M = tuple(row_prefixes)
                    for i in range(1, n_a):
                        if a[i] == a[i - 1] and M[i] == M[i - 1]:
                            return
                    if edge_ok_real16(a, b, M):
                        found.add(canonical_row_major_edge(a, b, M))
                    return
                if sum(1 for h in row_has_odd if not h) > suf_b[pos]:
                    return
                ties = [i for i in range(1, n_a) if a[i] == a[i - 1] and row_prefixes[i] == row_prefixes[i - 1]]
                pool = col_pools[pos]
                same_next = (pos + 1 < n_b and b[pos + 1] == b[pos])
                smax = suf_max[pos + 1]
                for idx in range(start_idx, len(pool)):
                    c = pool[idx]
                    if any(c[i - 1] > c[i] for i in ties):
                        continue
                    ok = True
                    for i in range(n_a):
                        ns = row_sums[i] + c[i]
                        if ns > row_caps[i] or (sb == 16 and ns + smax[i] < a[i]):
                            ok = False
                            break
                    if not ok:
                        continue
                    prev_odd = list(row_has_odd)
                    prev_pref = list(row_prefixes)
                    for i in range(n_a):
                        row_sums[i] += c[i]
                        if c[i] & 1:
                            row_has_odd[i] = 1
                        row_prefixes[i] = prev_pref[i] + (c[i],)
                    dfs(pos + 1, idx if same_next else 0)
                    for i in range(n_a):
                        row_sums[i] -= c[i]
                        row_has_odd[i] = prev_odd[i]
                        row_prefixes[i] = prev_pref[i]

            dfs(0, 0)
            for M in sorted(found):
                edges.append((a, b, M))
    return shapes, edges


@lru_cache(None)
def reorder_exp(b: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    blocks = []
    i = 0
    while i < len(b):
        k = i + 1
        while k < len(b) and b[k] == b[i]:
            k += 1
        blocks.append(list(permutations(range(i, k))))
        i = k
    return tuple(tuple(idx for blk in prod_blk for idx in blk) for prod_blk in product(*blocks))


def adjacent_real16(e1, e2) -> bool:
    a, b, m = e1
    b2, c, n = e2
    if b != b2:
        return False
    sa, sb = sum(a), sum(b)
    if sb == 16:
        perms = reorder_exp(b)
        if len(perms) > 720:
            return True
        for perm in perms:
            ok = True
            for g, row in zip(a, m):
                req = Fraction(sum(row))
                v = [sum(Fraction(x * n[l][j], h) for x, h, l in zip(row, b, perm)) for j in range(len(c))]
                if sum(v) > req + Fraction(1, 50) or upper_vec(c, tuple(v)) < req - Fraction(1, 50):
                    ok = False
                    break
            if ok:
                return True
        return False
    lower = [max([j] + [j * g for g, r in zip(a, m) if sum(r) == r[t] == 1]) for t, j in enumerate(b)]
    for perm in reorder_exp(b):
        if sum(max(Fraction(lower[k]), Fraction(sum(n[l])) - EPS) for k, l in enumerate(perm)) > H_MAX:
            continue
        ok = True
        for g, row in zip(a, m):
            v = [sum(Fraction(x * n[l][j], h) for x, h, l in zip(row, b, perm)) for j in range(len(c))]
            top = upper_vec(c, tuple(v))
            if top <= g - Fraction(1, 50) or sum(v) > g + (H_MAX - sa) + Fraction(1, 50):
                ok = False
                break
        if ok:
            return True
    return False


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
    for a, b, M in edges:
        need1 = [any(M[i][j] and is_pow(a[i] + 1, pb) for i in range(len(a))) for j in range(len(b))]
        pools = [[x for x in good(f) if x % pb == 1] if need1[j] else good(f) for j, f in enumerate(b)]
        maps = [inv_u(e) for e in a]
        pairs = set()
        for Y in product(*pools):
            xs = []
            for row, mp in zip(M, maps):
                p = 1
                for mv, y in zip(row, Y):
                    if mv:
                        p = (p * pow(y, mv, mod)) % mod
                xs_i = mp.get(p)
                if not xs_i:
                    break
                xs.append(xs_i)
            else:
                y_st = tuple(sorted(zip(b, Y)))
                for X in product(*xs):
                    pairs.add((tuple(sorted(zip(a, X))), y_st))
        if pairs:
            rel[(a, b, M)] = pairs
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


def stitch(edges, mods: list[int], max_rounds: int = 30):
    rels = {m: build_mod_rel(edges, m) for m in mods}
    cur = [e for e in edges if all(e in rels[m] for m in mods)]
    by_src = defaultdict(list)
    for e in cur:
        by_src[e[0]].append(e)
    r_st0 = {m: {e: {y for _, y in rels[m][e]} for e in cur} for m in mods}
    l_st0 = {m: {e: {x for x, _ in rels[m][e]} for e in cur} for m in mods}
    pairs = [
        (e1, e2) for e1 in cur for e2 in by_src[e1[1]]
        if all(r_st0[m][e1] & l_st0[m][e2] for m in mods) and adjacent_real16(e1, e2)
    ]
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


def main():
    t0 = time.time()
    shapes, edges = generate_real16_edges()
    init_count = len(edges)
    shape_stages = []
    while True:
        shape_stages.append(len(edges))
        live = {a for a, _, _ in edges} & {b for _, b, _ in edges}
        nxt = [e for e in edges if e[0] in live and e[1] in live]
        if len(nxt) == len(edges):
            break
        edges = nxt
    print(f"Real-16 shapes={len(shapes)}, init={init_count}, shape_stages={shape_stages} ({time.time()-t0:.1f}s)", flush=True)

    active_rounds = max(0, len(shape_stages) - 1)
    pre_mods = []
    for mod in (3, 5, 7, 3, 5, 7):
        edges, h = peel(edges, mod)
        pre_mods.append([mod, h])
        active_rounds += max(0, len(h) - 1)
    print(f"After (3,5,7,3,5,7): {len(edges)} edges ({time.time()-t0:.1f}s)", flush=True)

    edges, stitch1 = stitch(edges, [3, 5, 7])
    active_rounds += max(0, len(stitch1) - 1)
    print(f"After stitch1: {stitch1} ({time.time()-t0:.1f}s)", flush=True)

    post_mods = []
    for mod in (4, 8, 9, 11, 13, 3, 5, 7, 11, 13, 3, 5, 7):
        if not edges:
            break
        edges, h = peel(edges, mod)
        post_mods.append([mod, h])
        active_rounds += max(0, len(h) - 1)

    stitch2 = []
    if edges:
        edges, stitch2 = stitch(edges, [3, 5, 7, 11, 13])
        active_rounds += max(0, len(stitch2) - 1)

    assert len(edges) == 0, f"Unexpected survivors: {len(edges)}"
    print(f"REAL-WEIGHT LAMBDA=1/16 FINAL=0, active_pruning_rounds={active_rounds}, safe_window_K0={2 * active_rounds + 10} ({time.time()-t0:.1f}s)", flush=True)

    receipt = {
        "H_MAX": str(H_MAX),
        "EPS": str(EPS),
        "shapes_total": len(shapes),
        "shapes_sum16": sum(1 for s in shapes if sum(s) == 16),
        "initial_edges": init_count,
        "shape_stages": shape_stages,
        "pre_stitch_mods": pre_mods,
        "stitch1": stitch1,
        "post_stitch_mods": post_mods,
        "stitch2": stitch2,
        "final_edges": len(edges),
        "active_pruning_rounds": active_rounds,
        "trimming_radius_bound": active_rounds,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out_path = Path(__file__).resolve().parent / "REAL_LAMBDA16_RECEIPT.json"
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
