"""Test the new p-adic sheet-collapse linear operator K_B^lift * D_{P,Q} * B_lift
for all-positive S_lift = B_lift on M-sheet covers of cp256 (both cyclic
translation covers and random non-translation permutation covers)!

Also check:
1. On base M=1: rank of stacking K_B * D_{P,Q} * B over s = 1, 2, 3, 4 returns mod 3 and mod 5.
2. On M-sheet covers (M=2,3,4,5,6): does stacking K_B^lift * D_{P,Q} * B_lift over
   s = 2, 3, 4 returns force EVERY perturbation to be sheet-constant (nullity <= 3,
   or even <= 1)?!
3. Check whether on M=2 covers, the NONLINEAR quadratic equation sum c_i y_i^2 == 0 mod 3
   already forces sheet-constancy (or what its exact solution space is)!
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


def perm_mat(M, perm):
    mat = [[0]*M for _ in range(M)]
    for i, j in enumerate(perm):
        mat[i][j] = 1
    return mat


def build_lift(M, mode, rng):
    def get_perm():
        if mode == "cyclic":
            sh = rng.randrange(M)
            return [(s + sh) % M for s in range(M)]
        else:
            p = list(range(M))
            rng.shuffle(p)
            return p

    A_l = [[0]*(12*M) for _ in range(8*M)]
    for h, row in enumerate(A_rows):
        for q in row:
            i = q - 8
            perm = get_perm()
            for s, t in enumerate(perm):
                A_l[h*M + s][i*M + t] = 1

    B_l = [[0]*(8*M) for _ in range(12*M)]
    for i, row in enumerate(B_rows):
        for j in row:
            perm = get_perm()
            for s, t in enumerate(perm):
                B_l[i*M + s][j*M + t] = 1
    return A_l, B_l


def left_kernel_Z_mod_p(B_rows_int, p):
    """Compute exact (ker_Z(B^T)) mod p as flint nmod_mat!"""
    Bf = flint.fmpz_mat(B_rows_int)
    ns_z, nullity = Bf.transpose().nullspace()
    m = Bf.nrows()
    R = [[int(ns_z[r, c]) for r in range(m)] for c in range(nullity)]
    # Saturate R at prime p
    while True:
        Rp = flint.nmod_mat([[x % p for x in row] for row in R], p)
        dep, dn = Rp.transpose().nullspace()
        if dn == 0:
            return Rp, nullity
        a = [int(dep[i, 0]) for i in range(nullity)]
        j = next(i for i in range(nullity) if a[i] != 0)
        inv = pow(a[j], -1, p)
        a = [(x * inv) % p for x in a]
        R[j] = [sum(a[i] * R[i][c] for i in range(nullity)) // p for c in range(m)]


def test_collapse_ranks():
    rng = random.Random(27302)
    results = {}

    for p in (3, 5):
        for mode in ("base", "cyclic", "random"):
            Ms = [1] if mode == "base" else [2, 3, 4, 5, 6]
            for M in Ms:
                # Build 5 consecutive returns (with intervening A)
                As, Bs, Ks = [], [], []
                for step in range(5):
                    Al, Bl = build_lift(M, mode if M > 1 else "cyclic", rng)
                    As.append(flint.nmod_mat(Al, p))
                    Bs.append(flint.nmod_mat(Bl, p))
                    Kp, nullity = left_kernel_Z_mod_p(Bl, p)
                    Ks.append(Kp)

                # Diagonal mask D_{P,Q}: 1 on first 4M rows, 0 on last 8M rows
                D_PQ = flint.nmod_mat(
                    [[1 if (i == j and i < 4*M) else 0 for j in range(12*M)] for i in range(12*M)], p
                )
                if p == 3:
                    Lam = flint.nmod_mat([[-1 if i == j else 0 for j in range(8*M)] for i in range(8*M)], p)
                else:
                    diag_v = [3]*M + [2]*(7*M)
                    Lam = flint.nmod_mat([[diag_v[i] if i == j else 0 for j in range(8*M)] for i in range(8*M)], p)

                # Stack K_r * D_{P,Q} * P_r for r = 0, 1, 2, 3, 4 (going backwards!)
                # y_0 = B_0 x_0
                # y_1 = B_1 * Lam * A_1 * y_0
                # ...
                cur_M = Bs[0]
                stacked_rows = []
                ranks_by_s = []
                nullities_by_s = []
                for s in range(5):
                    blk = Ks[s] * D_PQ * cur_M
                    for r in range(blk.nrows()):
                        stacked_rows.append([int(blk[r, c]) for c in range(8*M)])
                    rk = flint.nmod_mat(stacked_rows, p).rank()
                    ranks_by_s.append(rk)
                    nullities_by_s.append(8*M - rk)
                    if s < 4:
                        cur_M = Bs[s + 1] * Lam * As[s + 1] * cur_M

                # Check if the surviving nullspace at s=5 is purely sheet-constant!
                L_final = flint.nmod_mat(stacked_rows, p)
                ns_final, nul_final = L_final.nullspace()
                all_sheet_const = True
                basis_vecs = []
                for c in range(nul_final):
                    vec = [int(ns_final[r, c]) for r in range(8*M)]
                    basis_vecs.append(vec)
                    for typ in range(8):
                        if len(set(vec[typ*M:(typ+1)*M])) > 1:
                            all_sheet_const = False

                key = f"p={p}_{mode}_M={M}"
                results[key] = {
                    "8M": 8*M,
                    "ranks_s1_to_5": ranks_by_s,
                    "nullities_s1_to_5": nullities_by_s,
                    "all_nullspace_sheet_const_at_s5": all_sheet_const,
                }
                if M <= 2:
                    results[key]["basis_at_s5"] = basis_vecs

    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    test_collapse_ranks()
