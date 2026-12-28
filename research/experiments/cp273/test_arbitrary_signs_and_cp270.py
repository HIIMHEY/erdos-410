"""Fast tests (<5s) for three structural questions:
1. Completely ARBITRARY sheet-varying signs (NO descent to base!) + arbitrary
   non-translation permutations on M=2,3,4,5 covers of cp256:
   - What is rank_3(S_lift)? (If 8M, ker_Z(S^T) mod 3 == ker_{F_3}(S^T)!)
   - What is the probability that 3 returns are ALREADY INCONSISTENT at l=3?!
2. VARYING base sign tables S_1, S_2, S_3, S_4 from the 1_12-in-im(S) family on
   arbitrary M-sheet non-translation covers:
   - Does Hensel rigidity (rank_3(D_3) == 8M - 3) hold across varying sign tables?!
3. cp270/CONTROL (24 high, 36 low):
   - For all-positive S = B_270: does ker_Z(B_270^T) contain a 4-term relation
     killing M=1 immediately, and what is the rank of the second-order D_roles
     operator on M=1 and M=2 covers?
   - For random sign tables on cp270/CONTROL (M=1, 2): does JOINT at l=3 kill
     them in 2-3 returns?!
"""

import json
import random
import flint

A_rows = [
    (8, 9, 10), (8, 12, 13), (9, 14, 15), (10, 16, 17),
    (11, 18, 19), (11, 12, 14), (13, 15, 16), (17, 18, 19)
]
B_rows = [
    (0, 1), (0, 2), (0, 3), (0, 4),
    (1, 2, 6), (2, 3, 6), (3, 4, 6), (4, 5, 6),
    (5, 1, 7), (1, 5, 7), (2, 4, 7), (3, 5, 7)
]


def rand_perm(M, rng):
    p = list(range(M))
    rng.shuffle(p)
    return p


def left_kernel_Z_mod_p(S_int, p):
    m, n = len(S_int), len(S_int[0])
    Sp = flint.nmod_mat([[x % p for x in row] for row in S_int], p)
    if Sp.rank() == n:
        ns, nul = Sp.transpose().nullspace()
        return flint.nmod_mat([[int(ns[r, c]) for r in range(m)] for c in range(nul)], p), True
    Sf = flint.fmpz_mat(S_int)
    ns_z, nul = Sf.transpose().nullspace()
    R = [[int(ns_z[r, c]) for r in range(m)] for c in range(nul)]
    while True:
        Rp = flint.nmod_mat([[x % p for x in row] for row in R], p)
        dep, dn = Rp.transpose().nullspace()
        if dn == 0:
            return Rp, False
        a = [int(dep[i, 0]) for i in range(nul)]
        j = next(i for i in range(nul) if a[i] != 0)
        inv = pow(a[j], -1, p)
        a = [(x * inv) % p for x in a]
        R[j] = [sum(a[i] * R[i][c] for i in range(nul)) // p for c in range(m)]


# --- Test 1: Completely arbitrary sheet-varying signs + random permutations on cp256 ---
def test_arbitrary_sheet_signs():
    rng = random.Random(27310)
    out = {}
    for M in (1, 2, 3, 4, 5):
        trials = 20
        full_rk_cnt = 0
        incons_by_s = {1: 0, 2: 0, 3: 0, 4: 0, "none": 0}
        for _ in range(trials):
            As, Bs, Ks, fulls = [], [], [], []
            for _ in range(4):
                Al = [[0]*(12*M) for _ in range(8*M)]
                for h, row in enumerate(A_rows):
                    for q in row:
                        i = q - 8
                        for s, t in enumerate(rand_perm(M, rng)):
                            Al[h*M + s][i*M + t] = 1
                Bl = [[0]*(8*M) for _ in range(12*M)]
                Sl = [[0]*(8*M) for _ in range(12*M)]
                for i, row in enumerate(B_rows):
                    for j in row:
                        for s, t in enumerate(rand_perm(M, rng)):
                            Bl[i*M + s][j*M + t] = 1
                            Sl[i*M + s][j*M + t] = rng.choice((-1, 1))
                Kp, is_full = left_kernel_Z_mod_p(Sl, 3)
                As.append(flint.nmod_mat(Al, 3))
                Bs.append(flint.nmod_mat(Bl, 3))
                Ks.append(Kp)
                fulls.append(is_full)
            if all(fulls):
                full_rk_cnt += 1
            Lam = flint.nmod_mat([[-1 if i == j else 0 for j in range(8*M)] for i in range(8*M)], 3)
            d3 = flint.nmod_mat([[1] if i < 4*M else [0] for i in range(12*M)], 3)
            curM = Bs[0]
            curo = flint.nmod_mat(12*M, 1, 3)
            L_rows, aug_rows = [], []
            hit = "none"
            for s in range(4):
                KM = Ks[s] * curM
                Ko = Ks[s] * curo
                for r in range(KM.nrows()):
                    rl = [int(KM[r, c]) for c in range(8*M)]
                    L_rows.append(rl)
                    aug_rows.append(rl + [int(Ko[r, 0])])
                rh = flint.nmod_mat(L_rows, 3).rank()
                ra = flint.nmod_mat(aug_rows, 3).rank()
                if ra > rh:
                    hit = s + 1
                    break
                if s < 3:
                    curM = Bs[s + 1] * Lam * As[s + 1] * curM
                    curo = Bs[s + 1] * Lam * As[s + 1] * curo + d3
            incons_by_s[hit] += 1
        out[f"M={M}"] = {
            "all_4_S_full_col_rank_mod3": f"{full_rk_cnt}/{trials}",
            "first_inconsistency_step_mod3": incons_by_s
        }
    return out


# --- Test 2: Varying base signs from the 1_12-in-im(S) family on arbitrary M-sheet covers ---
def test_varying_hensel_signs():
    # Take 4 DISTINCT sign tables from the task-863 samples (all have 1_12 in im(S), rh3=5)
    sample_tables = [
        ["++","++","+-","+-","+++","++-","-+-","---","+++","+--","---","---"],
        ["+-","+-","++","++","+++","++-","-+-","---","+++","+--","---","---"],
        ["++","+-","+-","+-","+++","-++","-++","---","+++","+--","---","---"],
        ["+-","+-","++","+-","-++","+++","-+-","-+-","+++","+--","---","---"],
    ]
    rng = random.Random(27311)
    out = {}
    for M in (1, 2, 3, 4, 5):
        trials = 10
        exact_8M_minus_3 = 0
        nullities = []
        for _ in range(trials):
            As, Bs, Ks = [], [], []
            for s in range(4):
                sg = sample_tables[s]
                Al = [[0]*(12*M) for _ in range(8*M)]
                for h, row in enumerate(A_rows):
                    for q in row:
                        i = q - 8
                        for sh, th in enumerate(rand_perm(M, rng)):
                            Al[h*M + sh][i*M + th] = 1
                Bl = [[0]*(8*M) for _ in range(12*M)]
                Sl = [[0]*(8*M) for _ in range(12*M)]
                for i, (row, rs) in enumerate(zip(B_rows, sg)):
                    for j, ch in zip(row, rs):
                        val = 1 if ch == "+" else -1
                        for sh, th in enumerate(rand_perm(M, rng)):
                            Bl[i*M + sh][j*M + th] = 1
                            Sl[i*M + sh][j*M + th] = val
                Kp, _ = left_kernel_Z_mod_p(Sl, 3)
                As.append(flint.nmod_mat(Al, 3))
                Bs.append(flint.nmod_mat(Bl, 3))
                Ks.append(Kp)
            Lam = flint.nmod_mat([[-1 if i == j else 0 for j in range(8*M)] for i in range(8*M)], 3)
            curM = Bs[0]
            L_rows = []
            for s in range(4):
                KM = Ks[s] * curM
                for r in range(KM.nrows()):
                    L_rows.append([int(KM[r, c]) for c in range(8*M)])
                if s < 3:
                    curM = Bs[s + 1] * Lam * As[s + 1] * curM
            rk = flint.nmod_mat(L_rows, 3).rank()
            nul = 8*M - rk
            nullities.append(nul)
            if nul == 3:
                exact_8M_minus_3 += 1
        out[f"M={M}"] = {
            "exact_hensel_rigidity_rank_8M_minus_3": f"{exact_8M_minus_3}/{trials}",
            "nullities_observed": nullities
        }
    return out


# --- Test 3: cp270/CONTROL graph (24 high, 36 low) ---
def test_cp270():
    a = [f"A{i}" for i in range(8)]
    b = [f"B{i}" for i in range(8)]
    c = [f"C{i}" for i in range(8)]
    l = [f"L{i}" for i in range(4)]
    d = [f"D{i}" for i in range(8)]
    h = [f"H{i}" for i in range(20)]
    t = [f"T{i}" for i in range(4)]
    high = a + b + c
    low = l + d + h + t
    h_idx = {v: i for i, v in enumerate(high)}
    l_idx = {v: i for i, v in enumerate(low)}
    edges = {v: [] for v in high + low}
    for i in range(8):
        edges[a[i]].extend([d[i], d[(i + 1) % 8]])
        edges[b[i]].append(l[i // 2])
        edges[c[i]].append(t[i // 2])
    h_sup = a + b + b + c + c
    for i, q in enumerate(h):
        edges[h_sup[i]].append(q)
        edges[h_sup[i + 20]].append(q)
    for i, q in enumerate(l):
        edges[q].extend([a[0], b[i + 2]])
    for i, q in enumerate(d):
        edges[q].extend([b[i // 4], c[i]])
    for i, q in enumerate(t):
        edges[q].extend([a[1 + (2 * i) % 7], a[1 + (2 * i + 1) % 7], c[i]])
    occ = [r for q in l + d + t for r in edges[q]]
    rem = lambda grp: [v for v in grp for _ in range(4 - occ.count(v))]
    for q, triple in zip(h, zip(rem(a), rem(b), rem(c))):
        edges[q].extend(triple)

    A270 = [[0]*36 for _ in range(24)]
    for v in high:
        for q in edges[v]:
            A270[h_idx[v]][l_idx[q]] += 1
    B270 = [[0]*24 for _ in range(36)]
    for q in low:
        for v in edges[q]:
            B270[l_idx[q]][h_idx[v]] += 1

    # Check if ker_Z(B270^T) has a 4-term (or 2-term) relation killing S=B270 on M=1!
    # Look for pairs of rows of B270 with identical or simple sum differences:
    row_tuples = [tuple(B270[i]) for i in range(36)]
    dup_rows = [(i, j) for i in range(36) for j in range(i+1, 36) if row_tuples[i] == row_tuples[j]]
    # Check 4-term relations: B[i] + B[j] == B[k] + B[m]
    pair_sums = {}
    four_terms = []
    for i in range(36):
        for j in range(i + 1, 36):
            key = tuple(B270[i][c] + B270[j][c] for c in range(24))
            if key in pair_sums:
                i0, j0 = pair_sums[key]
                if len({i0, j0, i, j}) == 4:
                    four_terms.append((low[i0], low[j0], low[i], low[j]))
            else:
                pair_sums[key] = (i, j)

    # Check random sign tables on cp270/CONTROL at l=3 (for 3 returns!)
    rng = random.Random(27312)
    incons_270 = {1: 0, 2: 0, 3: 0, "none": 0}
    A270_m = flint.nmod_mat(A270, 3)
    B270_m = flint.nmod_mat(B270, 3)
    Lam = flint.nmod_mat([[-1 if i == j else 0 for j in range(24)] for i in range(24)], 3)
    # d3 = -B270 * 1 mod 3: rows L, D have sum 2 -> -2=1 mod 3; rows H, T have sum 3 -> 0 mod 3!
    d3_270 = flint.nmod_mat([[(-sum(B270[i])) % 3] for i in range(36)], 3)
    for _ in range(20):
        Ks = []
        for _ in range(3):
            S_int = [[B270[i][j] * rng.choice((-1, 1)) if B270[i][j] else 0 for j in range(24)] for i in range(36)]
            Kp, _ = left_kernel_Z_mod_p(S_int, 3)
            Ks.append(Kp)
        curM = B270_m
        curo = flint.nmod_mat(36, 1, 3)
        L_rows, aug_rows = [], []
        hit = "none"
        for s in range(3):
            KM = Ks[s] * curM
            Ko = Ks[s] * curo
            for r in range(KM.nrows()):
                rl = [int(KM[r, c]) for c in range(24)]
                L_rows.append(rl)
                aug_rows.append(rl + [int(Ko[r, 0])])
            rh = flint.nmod_mat(L_rows, 3).rank()
            ra = flint.nmod_mat(aug_rows, 3).rank()
            if ra > rh:
                hit = s + 1
                break
            if s < 2:
                curM = B270_m * Lam * A270_m * curM
                curo = B270_m * Lam * A270_m * curo + d3_270
        incons_270[hit] += 1

    # Also check all-positive second-order D_L (weight 44 mask on L) rank on cp270/CONTROL!
    KB270, _ = left_kernel_Z_mod_p(B270, 3)
    D_L = flint.nmod_mat([[1 if (i == j and i < 4) else 0 for j in range(36)] for i in range(36)], 3)
    D_D = flint.nmod_mat([[1 if (i == j and 4 <= i < 12) else 0 for j in range(36)] for i in range(36)], 3)
    D_T = flint.nmod_mat([[1 if (i == j and 32 <= i < 36) else 0 for j in range(36)] for i in range(36)], 3)
    curM = B270_m
    rows_2nd = []
    nuls_2nd = []
    for s in range(4):
        for Dmask in (D_L, D_D, D_T):
            blk = KB270 * Dmask * curM
            for r in range(blk.nrows()):
                rows_2nd.append([int(blk[r, c]) for c in range(24)])
        nuls_2nd.append(24 - flint.nmod_mat(rows_2nd, 3).rank())
        curM = B270_m * Lam * A270_m * curM

    return {
        "duplicate_rows_in_B270": len(dup_rows),
        "four_term_relations_in_B270_count": len(four_terms),
        "four_term_samples": four_terms[:5],
        "random_signs_cp270_first_incons_mod3": incons_270,
        "all_pos_second_order_nullities_s1_to_4": nuls_2nd,
    }


def main():
    out = {
        "arbitrary_sheet_signs_cp256": test_arbitrary_sheet_signs(),
        "varying_hensel_signs_cp256": test_varying_hensel_signs(),
        "cp270_control": test_cp270(),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
