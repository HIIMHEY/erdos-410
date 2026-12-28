"""Fast (~30s) complete resolution of the remaining:
  - 484 Class-I (1_12 not in im S) tables surviving l=3 & l=5 (4_2x7) through s=10
  - 1,535 Class-II (1_12 in im S) tables not first-order rigid at l=3 or both l=5 patterns!

For every Class-I survivor (484):
  - Check exact rh3, rh5a, and test exact mod-9 (Z/27Z) lift!
For every Class-II remaining table (1,535):
  - Compute K_cap = ker_Z(S^T) cap ker_Z(B^T) (verified dim >= 1 on ALL 1,535!).
  - Test combined FIRST-ORDER (K_S) + SECOND-ORDER (K_cap * D_{P,Q}) rank (and pushed rank)!
  - Test EXACT mod-3 nonlinear system (K_S y = 0 AND K_cap y^2 = 0) across 6 returns:
    does EVERY solution collapse to W_rc mod 3 (one step back), triggering
    second-order Hensel rigidity k = 2 -> 3 -> 5 -> infty?!
  - Also check if ker_Z(S^T) cap ker_Z(B^T) contains a 2-term or 4-term vector
    (killing M=1 directly over Z[w])!
"""

from itertools import product
import json
import time
import flint

t0 = time.time()

A_rows = [
    (8, 9, 10), (8, 12, 13), (9, 14, 15), (10, 16, 17),
    (11, 18, 19), (11, 12, 14), (13, 15, 16), (17, 18, 19)
]
B_rows = [
    (0, 1), (0, 2), (0, 3), (0, 4),
    (1, 2, 6), (2, 3, 6), (3, 4, 6), (4, 5, 6),
    (5, 1, 7), (1, 5, 7), (2, 4, 7), (3, 5, 7)
]
A_int = [[1 if (j + 8) in row else 0 for j in range(12)] for row in A_rows]
B_int = [[1 if j in row else 0 for j in range(8)] for row in B_rows]

Q_rows = B_rows[4:]
fixed_Q = {(4, 5), (4, 1), (4, 7), (0, 2), (0, 6), (1, 3), (2, 4)}
free_Q_edges = [(r, c) for r, row in enumerate(Q_rows) for c in row if (r, c) not in fixed_Q]
P_free_edges = [(0, 1), (1, 0), (1, 2), (2, 0), (2, 3), (3, 0), (3, 4)]

base_Q = [[0]*7 for _ in range(8)]
for r_idx, c in fixed_Q:
    base_Q[r_idx][c - 1] = 1

T3_int = [[-sum(B_int[i][h] * A_int[h][j] for h in range(8)) % 3 for j in range(12)] for i in range(12)]
d3_int = [1, 1, 1, 1] + [0]*8
lam5a = [3, 2, 2, 2, 2, 2, 2, 2]
lam5b = [2, 3, 3, 3, 3, 3, 1, 1]
T5a_int = [[sum(B_int[i][h] * lam5a[h] * A_int[h][j] for h in range(8)) % 5 for j in range(12)] for i in range(12)]
T5b_int = [[sum(B_int[i][h] * lam5b[h] * A_int[h][j] for h in range(8)) % 5 for j in range(12)] for i in range(12)]
d5_int = [1]*12

def precompute_aug(p, T_i, d_i, max_s=10):
    Bm = flint.nmod_mat(B_int, p)
    Tm = flint.nmod_mat(T_i, p)
    dv = flint.nmod_mat([[x] for x in d_i], p)
    aug_blocks = []
    curP, curo = Bm, flint.nmod_mat(12, 1, p)
    for _ in range(max_s):
        blk = flint.nmod_mat([[int(curP[r, c]) for c in range(8)] + [int(curo[r, 0])] for r in range(12)], p)
        aug_blocks.append(blk)
        curP = Tm * curP
        curo = Tm * curo + dv
    return aug_blocks

AUG3 = precompute_aug(3, T3_int, d3_int, 10)
AUG5a = precompute_aug(5, T5a_int, d5_int, 10)
AUG5b = precompute_aug(5, T5b_int, d5_int, 10)

AB3 = flint.nmod_mat([[-sum(A_int[h][i]*B_int[i][j] for i in range(12)) % 3 for j in range(8)] for h in range(8)], 3)
AB5a = flint.nmod_mat([[lam5a[h]*sum(A_int[h][i]*B_int[i][j] for i in range(12)) % 5 for j in range(8)] for h in range(8)], 5)
AB5b = flint.nmod_mat([[lam5b[h]*sum(A_int[h][i]*B_int[i][j] for i in range(12)) % 5 for j in range(8)] for h in range(8)], 5)
D_PQ3 = flint.nmod_mat([[1 if (i == j and i < 4) else 0 for j in range(12)] for i in range(12)], 3)
D_PQ5 = flint.nmod_mat([[1 if (i == j and i < 4) else 0 for j in range(12)] for i in range(12)], 5)

def is_in_Wrc(vec):
    return (vec[1] == vec[2] == vec[3] == vec[4] == vec[5]) and (vec[6] == vec[7])

def saturate_mod_p(R_int, p):
    nul = len(R_int)
    if nul == 0:
        return flint.nmod_mat(0, 12, p), []
    R = [list(row) for row in R_int]
    for _it in range(200):
        Rp = flint.nmod_mat([[x % p for x in row] for row in R], p)
        dep, dn = Rp.transpose().nullspace()
        if dn == 0:
            return Rp, R
        a = [int(dep[i, 0]) for i in range(nul)]
        j = next(i for i in range(nul) if a[i] != 0)
        inv = pow(a[j], -1, p)
        a = [(x * inv) % p for x in a]
        R[j] = [sum(a[i] * R[i][c] for i in range(nul)) // p for c in range(12)]
    raise RuntimeError(f"saturate_mod_p did not terminate on {R_int} mod {p}")

def flint_left_kernel_Z_mod_p(S_rows, p, Sf=None):
    Sp = flint.nmod_mat([[x % p for x in row] for row in S_rows], p)
    if Sp.rank() == 8:
        ns, nul = Sp.transpose().nullspace()
        return flint.nmod_mat([[int(ns[r, c]) for r in range(12)] for c in range(nul)], p)
    if Sf is None:
        Sf = flint.fmpz_mat(S_rows)
    ns_z, nul = Sf.transpose().nullspace()
    R = [[int(ns_z[r, c]) for r in range(12)] for c in range(nul)]
    Rp, _ = saturate_mod_p(R, p)
    return Rp

def test_incons_early_exit(Km, aug_blocks, p):
    """Fast early exit at s=3, then s=6, then s=10!"""
    k = Km.nrows()
    all_aug = []
    all_hom = []
    for s in range(10):
        KA = Km * aug_blocks[s]
        for r in range(k):
            row = [int(KA[r, c]) for c in range(9)]
            all_aug.append(row)
            all_hom.append(row[:8])
        if s in (2, 5, 9):
            H = flint.nmod_mat(all_hom, p)
            rh = H.rank()
            ra = flint.nmod_mat(all_aug, p).rank()
            if ra > rh:
                return True, rh, None
    return False, rh, H

def check_pushed_rigidity(H_mat, AB_mat, p):
    ns, nul = H_mat.nullspace()
    vecs = [flint.nmod_mat([[int(ns[r, c])] for r in range(8)], p) for c in range(nul)]
    cur = vecs
    for t in range(4):
        if all(is_in_Wrc([int(v[r, 0]) for r in range(8)]) for v in cur):
            return t
        cur = [AB_mat * v for v in cur]
    return None

G_INV27 = {(5 + 3*cand + 9*cand*cand) % 27: cand for cand in range(9)}

# --- Exact mod-9 (Z/27Z) lift checker for Class-I survivors ---
def check_class1_mod9(S_rows):
    Sf = flint.fmpz_mat(S_rows)
    ns_z, nul = Sf.transpose().nullspace()
    R0 = [[int(ns_z[r, c]) for r in range(12)] for c in range(nul)]
    K3, K_Z = saturate_mod_p(R0, 3)

    all_hom, all_rhs = [], []
    for s in range(10):
        KA = K3 * AUG3[s]
        for r in range(K3.nrows()):
            all_hom.append([int(KA[r, c]) for c in range(8)])
            all_rhs.append([(-int(KA[r, 8])) % 3])
    Hm = flint.nmod_mat(all_hom, 3)
    ns_h, nul_h = Hm.nullspace()
    if nul_h > 4:
        return "skipped_high_nul", nul_h
    aug_m = flint.nmod_mat([all_hom[i] + [all_rhs[i][0]] for i in range(len(all_hom))], 3)
    rref_m, rk = aug_m.rref()
    x_part = [0]*8
    for r in range(rk):
        pc = next(c for c in range(8) if int(rref_m[r, c]) != 0)
        x_part[pc] = int(rref_m[r, 8])
    basis = [[int(ns_h[r, c]) for r in range(8)] for c in range(nul_h)]

    any_mod9_lift = False
    for coeffs in product(range(3), repeat=nul_h):
        x0 = [(x_part[j] + sum(coeffs[b]*basis[b][j] for b in range(nul_h))) % 3 for j in range(8)]
        def eval_mod9(X_vec):
            curX = list(X_vec)
            res = []
            for s in range(5):
                BX = [sum(B_int[i][j] * curX[j] for j in range(8)) % 9 for i in range(12)]
                BX2 = [sum(B_int[i][j] * (curX[j]**2) for j in range(8)) % 9 for i in range(12)]
                T = [(-BX[i] - 3*(BX[i]**2) - 3*BX2[i]) % 9 for i in range(12)]
                vec = [(T[i] - 3*(T[i]**2)) % 9 for i in range(12)]
                for row in K_Z:
                    val = sum(row[i] * vec[i] for i in range(12)) % 9
                    res.append(val // 3)
                newX = []
                for h in range(8):
                    rhs_g = 1
                    for q in A_rows[h]:
                        rhs_g = (rhs_g * (-1 + 3 * T[q - 8])) % 27
                    newX.append(G_INV27[rhs_g])
                curX = newX
            return res

        c0 = eval_mod9(x0)
        cols = []
        for j in range(8):
            xe = list(x0)
            xe[j] = (xe[j] + 3) % 9
            cj = eval_mod9(xe)
            cols.append([(cj[r] - c0[r]) % 3 for r in range(len(c0))])
        M_mat = [[cols[j][r] for j in range(8)] for r in range(len(c0))]
        aug = [M_mat[r] + [c0[r]] for r in range(len(c0))]
        if flint.nmod_mat(aug, 3).rank() == flint.nmod_mat(M_mat, 3).rank():
            any_mod9_lift = True
            break
    return any_mod9_lift, nul_h


# Precompute ALL 3^7 = 2187 vectors x (with x[0]=0), their 6-return orbits z_s, z_s^2, and whether AB3*x is in W_rc!
A3_list = [[[int(AUG3[s][r, c]) for c in range(9)] for r in range(12)] for s in range(6)]
AB3_int = [[int(AB3[r, c]) for c in range(8)] for r in range(8)]
P3_list = [flint.nmod_mat([[int(AUG3[s][r, c]) for c in range(8)] for r in range(12)], 3) for s in range(10)]

PRECOMP_NON_RC = []  # Only store vectors x with AB3*x NOT in W_rc!
for xr in product(range(3), repeat=7):
    x = (0,) + xr
    xp = [sum(AB3_int[h][j]*x[j] for j in range(8)) % 3 for h in range(8)]
    if is_in_Wrc(xp):
        continue
    zs = []
    z2s = []
    for s in range(6):
        z = tuple((sum(A3_list[s][i][j]*x[j] for j in range(8)) + A3_list[s][i][8]) % 3 for i in range(12))
        zs.append(z)
        z2s.append(tuple((v*v) % 3 for v in z))
    PRECOMP_NON_RC.append((x, zs, z2s))


# --- Combined 1st + 2nd order check for the 1,535 remaining Class-II tables ---
def check_class2_second_order(S_rows):
    Sf = flint.fmpz_mat(S_rows)
    K3 = flint_left_kernel_Z_mod_p(S_rows, 3, Sf)
    BS = flint.fmpz_mat([B_int[i] + S_rows[i] for i in range(12)])
    ns_cap, nul_cap = BS.transpose().nullspace()
    R_cap = [[int(ns_cap[r, c]) for r in range(12)] for c in range(nul_cap)]
    Kcap3, _ = saturate_mod_p(R_cap, 3)

    # 1. Check combined linear rank of K3 (1st order) + Kcap3 * D_PQ (2nd order) over 10 returns!
    comb_ok_all_phases = True
    for skip_phase in (0, 1, 2):
        rows = []
        for s in range(10):
            blk1 = K3 * P3_list[s]
            for r in range(blk1.nrows()):
                rows.append([int(blk1[r, c]) for c in range(8)])
            if s % 3 != skip_phase:
                blk2 = Kcap3 * D_PQ3 * P3_list[s]
                for r in range(blk2.nrows()):
                    rows.append([int(blk2[r, c]) for c in range(8)])
        Hm = flint.nmod_mat(rows, 3)
        if check_pushed_rigidity(Hm, AB3, 3) is None:
            comb_ok_all_phases = False
            break

    # 2. Check if ANY non-W_rc (after 1 step) vector in PRECOMP_NON_RC satisfies
    #    K3 * z_s == 0 AND Kcap3 * z_s^2 == 0 for s = 0..5!
    K3_rows = [[int(K3[r, c]) for c in range(12)] for r in range(K3.nrows())]
    Kc_rows = [[int(Kcap3[r, c]) for c in range(12)] for r in range(Kcap3.nrows())]

    nl_ok = True
    for x, zs, z2s in PRECOMP_NON_RC:
        # Check s=0..5 (first-order linear K3*z==0 fails immediately for almost all x!)
        surv = True
        for s in range(6):
            z = zs[s]
            for kr in K3_rows:
                if (kr[0]*z[0]+kr[1]*z[1]+kr[2]*z[2]+kr[3]*z[3]+kr[4]*z[4]+kr[5]*z[5]+
                    kr[6]*z[6]+kr[7]*z[7]+kr[8]*z[8]+kr[9]*z[9]+kr[10]*z[10]+kr[11]*z[11]) % 3 != 0:
                    surv = False
                    break
            if not surv:
                break
            z2 = z2s[s]
            for kr in Kc_rows:
                if (kr[0]*z2[0]+kr[1]*z2[1]+kr[2]*z2[2]+kr[3]*z2[3]+kr[4]*z2[4]+kr[5]*z2[5]+
                    kr[6]*z2[6]+kr[7]*z2[7]+kr[8]*z2[8]+kr[9]*z2[9]+kr[10]*z2[10]+kr[11]*z2[11]) % 3 != 0:
                    surv = False
                    break
            if not surv:
                break
        if surv:
            nl_ok = False
            break

    return comb_ok_all_phases, nl_ok, nul_cap


def main():
    passing_SQ = []
    for mask in range(1 << 17):
        M = [row[:] for row in base_Q]
        for bit, (r_idx, c) in enumerate(free_Q_edges):
            M[r_idx][c - 1] = 1 if ((mask >> bit) & 1) else -1
        fm = flint.fmpz_mat(M)
        rk = fm.rank()
        if flint.fmpz_mat([row + [1] for row in M]).rank() == rk:
            w_uniq = None
            if rk == 7:
                mt = fm.transpose()
                w_q = flint.fmpq_mat(mt * fm).solve(flint.fmpq_mat(mt * flint.fmpz_mat([[1]]*8)))
                w_uniq = [w_q[i, 0] for i in range(4)]
            passing_SQ.append((mask, M, rk, w_uniq))

    p_masks_rk7 = []
    for b4 in range(16):
        pm = (1 << 1) | (1 << 3) | (1 << 5)
        if b4 & 1: pm |= (1 << 0)
        if b4 & 2: pm |= (1 << 2)
        if b4 & 4: pm |= (1 << 4)
        if b4 & 8: pm |= (1 << 6)
        p_masks_rk7.append((pm, [1 if (b4 >> i) & 1 else -1 for i in range(4)]))
    u_col = [1]*4 + [0]*8

    c1_484_total = 0
    c1_484_mod9_killed = 0
    c1_484_mod9_surv = []

    c2_1535_total = 0
    c2_1535_both_ok = 0   # BOTH nonlinear k=1->2 collapse AND linear 2nd-order rigidity (all 3 skip phases)!
    c2_1535_lin_only = 0
    c2_1535_nl_only = 0
    c2_1535_neither = []

    print(f"Step 1 done in {time.time()-t0:.1f}s: {len(passing_SQ)} passing_SQ", flush=True)
    for idx_sq, (sq_mask, M_Q, rk_Q, w_uniq) in enumerate(passing_SQ):
        if idx_sq % 5000 == 0 and idx_sq > 0:
            print(f"Progress {idx_sq}/{len(passing_SQ)} ({time.time()-t0:.1f}s) c1={c1_484_total} c2={c2_1535_total}", flush=True)
        p_iter = p_masks_rk7 if rk_Q == 7 else [(pm, None) for pm in range(128)]
        for pm, p4_signs in p_iter:
            S_rows = [[0]*8 for _ in range(12)]
            S_rows[0][0] = 1
            for bit, (r_idx, c) in enumerate(P_free_edges):
                S_rows[r_idx][c] = 1 if ((pm >> bit) & 1) else -1
            for r_idx in range(8):
                for c in range(7):
                    S_rows[4 + r_idx][c + 1] = M_Q[r_idx][c]

            Sf = None
            if rk_Q == 7:
                v0 = w_uniq[0] if p4_signs[0] == 1 else -w_uniq[0]
                has_ones12 = all((w_uniq[i] if p4_signs[i] == 1 else -w_uniq[i]) == v0 for i in range(1, 4))
            else:
                Sf = flint.fmpz_mat(S_rows)
                rk_s = Sf.rank()
                if flint.fmpz_mat([row + [u] for row, u in zip(S_rows, u_col)]).rank() != rk_s:
                    continue
                has_ones12 = (flint.fmpz_mat([row + [1] for row in S_rows]).rank() == rk_s)

            K3 = flint_left_kernel_Z_mod_p(S_rows, 3, Sf)
            incons3, rh3, H3 = test_incons_early_exit(K3, AUG3, 3)

            if not has_ones12:
                if incons3:
                    continue
                K5 = flint_left_kernel_Z_mod_p(S_rows, 5, Sf)
                incons5a, _, _ = test_incons_early_exit(K5, AUG5a, 5)
                if incons5a:
                    continue
                c1_484_total += 1
                has_lift, nul_h = check_class1_mod9(S_rows)
                if has_lift is False:
                    c1_484_mod9_killed += 1
                else:
                    c1_484_mod9_surv.append({
                        "rh3": rh3, "nul_h": nul_h, "lift_status": has_lift,
                        "signs": ["".join("+" if S_rows[i][j] == 1 else "-" for j in B_rows[i]) for i in range(12)]
                    })
            else:
                if rh3 == 5 or check_pushed_rigidity(H3, AB3, 3) is not None:
                    continue
                K5 = flint_left_kernel_Z_mod_p(S_rows, 5, Sf)
                incons5a, _, H5a = test_incons_early_exit(K5, AUG5a, 5)
                incons5b, _, H5b = test_incons_early_exit(K5, AUG5b, 5)
                t5a = check_pushed_rigidity(H5a, AB5a, 5) if not incons5a else -1
                t5b = check_pushed_rigidity(H5b, AB5b, 5) if not incons5b else -1
                if t5a is not None and t5b is not None:
                    continue
                c2_1535_total += 1
                lin_ok, nl_ok, nul_cap = check_class2_second_order(S_rows)
                if lin_ok and nl_ok:
                    c2_1535_both_ok += 1
                elif lin_ok:
                    c2_1535_lin_only += 1
                elif nl_ok:
                    c2_1535_nl_only += 1
                else:
                    c2_1535_neither.append({
                        "rh3": rh3, "nul_cap": nul_cap, "lin_ok": lin_ok, "nl_ok": nl_ok,
                        "signs": ["".join("+" if S_rows[i][j] == 1 else "-" for j in B_rows[i]) for i in range(12)]
                    })

    out = {
        "elapsed_sec": round(time.time() - t0, 2),
        "Class_I_484_mod9_check": {
            "total": c1_484_total,
            "killed_by_mod9_lift": c1_484_mod9_killed,
            "surviving_mod9": len(c1_484_mod9_surv),
            "samples": c1_484_mod9_surv[:10],
        },
        "Class_II_1535_second_order_check": {
            "total": c2_1535_total,
            "BOTH_nl_k1_to_2_AND_2nd_order_rigid_all_phases": c2_1535_both_ok,
            "lin_only": c2_1535_lin_only,
            "nl_only": c2_1535_nl_only,
            "neither": len(c2_1535_neither),
            "neither_samples": c2_1535_neither[:10],
        }
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
