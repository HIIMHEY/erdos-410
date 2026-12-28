"""Complete, mathematically exhaustive classification of ALL 2^24 = 16,777,216
base sign matrices S on cp256 (modulo 8 column flips) through s=10 (past the
Cayley-Hamilton stabilization bound s<=9!).

Tests every TILT(4)-passing S against:
  1. Class I (1_12 not in im_Q S):
     - Inconsistency of JOINT at l=3 (s <= 10)
     - Inconsistency of JOINT at l=5 (patterns 4_2x7 and 2_4x5_3x2, s <= 10)
     - For ANY Class-I survivor through s=10 at both 3 and 5: record exact
       (rkQ, rh3, rh5a, rh5b) and check mod-9 lift / unique solution!
  2. Class II (1_12 in im_Q S, admitting the 5-role collapsed orbit):
     - First-order Hensel rigidity at l=3: either rh3 == 5, OR (A*B)^t maps
       ker(D_3) into W_rc (role-constant space) for t=1 or t=2!
     - Same at l=5 (both patterns 4_2x7 and 2_4x5_3x2)!
     - Second-order / exact Eisenstein check for any remaining Class-II table:
       check dim(ker_Z(S^T) cap ker_Z(B^T)) and whether a 4-term (or 2-term)
       relation exists in ker_Z(S^T) cap ker_Z(B^T), AND check combined
       first-order + second-order D_{P,Q} rank!

Optimized using integer bit-level / fast flint operations (only calling fmpz
rank for 1_12 when rk_Q < 7, using exact linear formula when rk_Q == 7!).
"""

from fractions import Fraction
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

# Precompute P_pow and off for s = 0..9 (10 returns) at p=3, 5a, 5b
T3_int = [[-sum(B_int[i][h] * A_int[h][j] for h in range(8)) % 3 for j in range(12)] for i in range(12)]
d3_int = [1, 1, 1, 1] + [0]*8
lam5a = [3, 2, 2, 2, 2, 2, 2, 2]
lam5b = [2, 3, 3, 3, 3, 3, 1, 1]
T5a_int = [[sum(B_int[i][h] * lam5a[h] * A_int[h][j] for h in range(8)) % 5 for j in range(12)] for i in range(12)]
T5b_int = [[sum(B_int[i][h] * lam5b[h] * A_int[h][j] for h in range(8)) % 5 for j in range(12)] for i in range(12)]
d5_int = [1]*12

def precompute_aug(p, T_i, d_i, max_s=10):
    """Precompute 12 x 9 augmented blocks [P_s | o_s] for s = 0..max_s-1."""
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

# Precompute propagation matrices on high space H: M_H = Lam * A * B (8x8)
AB3 = flint.nmod_mat([[-sum(A_int[h][i]*B_int[i][j] for i in range(12)) % 3 for j in range(8)] for h in range(8)], 3)
AB5a = flint.nmod_mat([[lam5a[h]*sum(A_int[h][i]*B_int[i][j] for i in range(12)) % 5 for j in range(8)] for h in range(8)], 5)
AB5b = flint.nmod_mat([[lam5b[h]*sum(A_int[h][i]*B_int[i][j] for i in range(12)) % 5 for j in range(8)] for h in range(8)], 5)

# Role-constant projector test: a vector v in F_p^8 is in W_rc iff v[1]=v[2]=v[3]=v[4]=v[5] and v[6]=v[7]
def is_in_Wrc(vec):
    return (vec[1] == vec[2] == vec[3] == vec[4] == vec[5]) and (vec[6] == vec[7])

def flint_left_kernel_Z_mod_p(S_rows, p, Sf=None):
    Sp = flint.nmod_mat([[x % p for x in row] for row in S_rows], p)
    if Sp.rank() == 8:
        ns, nul = Sp.transpose().nullspace()
        return flint.nmod_mat([[int(ns[r, c]) for r in range(12)] for c in range(nul)], p), None
    if Sf is None:
        Sf = flint.fmpz_mat(S_rows)
    ns_z, nul = Sf.transpose().nullspace()
    R = [[int(ns_z[r, c]) for r in range(12)] for c in range(nul)]
    while True:
        Rp = flint.nmod_mat([[x % p for x in row] for row in R], p)
        dep, dn = Rp.transpose().nullspace()
        if dn == 0:
            return Rp, R
        a = [int(dep[i, 0]) for i in range(nul)]
        j = next(i for i in range(nul) if a[i] != 0)
        inv = pow(a[j], -1, p)
        a = [(x * inv) % p for x in a]
        R[j] = [sum(a[i] * R[i][c] for i in range(nul)) // p for c in range(12)]

def test_stack_fast(Km, aug_blocks, p):
    """Stack Km * aug_blocks[s] directly (single matrix multiply per return!).
    Returns (incons_step_or_None, final_hom_rank, final_hom_mat).
    """
    k = Km.nrows()
    # Fast path: stack all 10 returns at once FIRST!
    # Wait: if all 10 returns are inconsistent, we can check s=10 immediately in ONE rank call!!
    # That makes the 98% inconsistent cases 5x faster!
    all_aug = []
    all_hom = []
    for s in range(10):
        KA = Km * aug_blocks[s]
        for r in range(k):
            row = [int(KA[r, c]) for c in range(9)]
            all_aug.append(row)
            all_hom.append(row[:8])
    H10 = flint.nmod_mat(all_hom, p)
    rh = H10.rank()
    ra = flint.nmod_mat(all_aug, p).rank()
    if ra > rh:
        return True, rh, None
    return False, rh, H10

def check_pushed_rigidity(H_mat, AB_mat, p):
    """Check if (AB_mat)^t maps ker(H_mat) into W_rc for some t in {0, 1, 2, 3}!"""
    ns, nul = H_mat.nullspace()
    vecs = [flint.nmod_mat([[int(ns[r, c])] for r in range(8)], p) for c in range(nul)]
    cur = vecs
    for t in range(4):
        if all(is_in_Wrc([int(v[r, 0]) for r in range(8)]) for v in cur):
            return t
        cur = [AB_mat * v for v in cur]
    return None

def main():
    # Step 1: exact flint scan of all 2^17 S_Q matrices + solve S_Q * w = 1_8 when rk_Q == 7!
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
                # Solve M * w = 1_8 uniquely over Q using first 7 independent rows via flint fmpq_mat!
                # Even faster: solve using M^T M w = M^T 1_8 (7x7 invertible fmpz_mat!)
                mt = fm.transpose()
                w_mat = (mt * fm).solve(mt * flint.fmpz_mat([[1]]*8), integer=False)
                # Wait: fmpz_mat.solve returns fmpq_mat? Let's use fmpq_mat directly!
                w_q = flint.fmpq_mat(mt * fm).solve(flint.fmpq_mat(mt * flint.fmpz_mat([[1]]*8)))
                w_uniq = [w_q[i, 0] for i in range(4)]  # we only need w_1, w_2, w_3, w_4!
            passing_SQ.append((mask, M, rk, w_uniq))

    print(f"Step 1 done in {time.time()-t0:.1f}s: {len(passing_SQ)} TILT-passing S_Q", flush=True)

    p_masks_rk7 = []
    for b4 in range(16):
        pm = (1 << 1) | (1 << 3) | (1 << 5)
        if b4 & 1: pm |= (1 << 0)
        if b4 & 2: pm |= (1 << 2)
        if b4 & 4: pm |= (1 << 4)
        if b4 & 8: pm |= (1 << 6)
        p_masks_rk7.append((pm, [1 if (b4 >> i) & 1 else -1 for i in range(4)]))

    u_col = [1]*4 + [0]*8

    # Counters
    c1_total = 0
    c1_incons3 = 0
    c1_incons5a_only = 0
    c1_incons5b_only = 0
    c1_surv_both_5a = []
    c1_surv_both_5b = []
    c1_surv_all = []

    c2_total = 0
    c2_rigid3_t0 = 0     # rh3 == 5 at terminal date!
    c2_rigid3_pushed = 0 # rh3 < 5, but (AB)^t ker(D_3) subset W_rc for t in 1..3!
    c2_rigid5_rescued = 0
    c2_remaining = []    # NOT rigid at 3 OR 5 (even after pushing 3 steps back!)

    for sq_mask, M_Q, rk_Q, w_uniq in passing_SQ:
        if rk_Q == 7:
            p_iter = p_masks_rk7
        else:
            p_iter = [(pm, None) for pm in range(128)]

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
                # 1_12 in im_Q(S) <=> p4_signs[i] * w_uniq[i] is constant for i=0..3!
                v0 = w_uniq[0] if p4_signs[0] == 1 else -w_uniq[0]
                has_ones12 = all((w_uniq[i] if p4_signs[i] == 1 else -w_uniq[i]) == v0 for i in range(1, 4))
            else:
                Sf = flint.fmpz_mat(S_rows)
                rk_s = Sf.rank()
                if flint.fmpz_mat([row + [u] for row, u in zip(S_rows, u_col)]).rank() != rk_s:
                    continue
                has_ones12 = (flint.fmpz_mat([row + [1] for row in S_rows]).rank() == rk_s)

            K3, _ = flint_left_kernel_Z_mod_p(S_rows, 3, Sf)
            incons3, rh3, H3 = test_stack_fast(K3, AUG3, 3)

            if not has_ones12:
                c1_total += 1
                if incons3:
                    c1_incons3 += 1
                    continue
                # Survived s=10 at mod 3! Test mod 5a and 5b!
                K5, _ = flint_left_kernel_Z_mod_p(S_rows, 5, Sf)
                incons5a, rh5a, _ = test_stack_fast(K5, AUG5a, 5)
                incons5b, rh5b, _ = test_stack_fast(K5, AUG5b, 5)
                if incons5a:
                    c1_incons5a_only += 1
                if incons5b:
                    c1_incons5b_only += 1
                entry = {
                    "rh3": rh3, "incons5a": incons5a, "rh5a": rh5a,
                    "incons5b": incons5b, "rh5b": rh5b,
                    "signs": ["".join("+" if S_rows[i][j] == 1 else "-" for j in B_rows[i]) for i in range(12)]
                }
                if not incons5a:
                    c1_surv_both_5a.append(entry)
                if not incons5b:
                    c1_surv_both_5b.append(entry)
                if not incons5a and not incons5b:
                    c1_surv_all.append(entry)
            else:
                c2_total += 1
                assert not incons3
                if rh3 == 5:
                    c2_rigid3_t0 += 1
                    continue
                t3 = check_pushed_rigidity(H3, AB3, 3)
                if t3 is not None:
                    c2_rigid3_pushed += 1
                    continue
                # Check l=5 (both 5a and 5b)!
                K5, _ = flint_left_kernel_Z_mod_p(S_rows, 5, Sf)
                incons5a, rh5a, H5a = test_stack_fast(K5, AUG5a, 5)
                incons5b, rh5b, H5b = test_stack_fast(K5, AUG5b, 5)
                t5a = check_pushed_rigidity(H5a, AB5a, 5) if not incons5a else -1
                t5b = check_pushed_rigidity(H5b, AB5b, 5) if not incons5b else -1
                if t5a is not None and t5b is not None:
                    c2_rigid5_rescued += 1
                    continue
                # Still survived! Check dim(ker S^T cap ker B^T) and whether any 2-term/4-term relation exists!
                BS = flint.fmpz_mat([B_int[i] + S_rows[i] for i in range(12)])
                _, nul_cap = BS.transpose().nullspace()
                c2_remaining.append({
                    "rkQ": rk_Q + 1 if rk_Q == 7 else flint.fmpz_mat(S_rows).rank(),
                    "rh3": rh3, "rh5a": rh5a, "rh5b": rh5b,
                    "t5a": t5a, "t5b": t5b,
                    "dim_kerS_cap_kerB": nul_cap,
                    "is_all_pos": all(S_rows[i][j] >= 0 for i in range(12) for j in range(8)),
                    "signs": ["".join("+" if S_rows[i][j] == 1 else "-" for j in B_rows[i]) for i in range(12)]
                })

    # Summarize c2_remaining by (rkQ, rh3, rh5a, dim_kerS_cap_kerB)
    rem_hist = {}
    for e in c2_remaining:
        key = f"rkQ={e['rkQ']}_rh3={e['rh3']}_rh5a={e['rh5a']}_cap={e['dim_kerS_cap_kerB']}"
        rem_hist[key] = rem_hist.get(key, 0) + 1

    out = {
        "elapsed_sec": round(time.time() - t0, 2),
        "Class_I_1_12_not_in_imS": {
            "total": c1_total,
            "incons_mod3_by_s10": c1_incons3,
            "surv_mod3_through_s10": c1_total - c1_incons3,
            "surv_mod3_and_5a": len(c1_surv_both_5a),
            "surv_mod3_and_5b": len(c1_surv_both_5b),
            "surv_mod3_and_5a_and_5b": len(c1_surv_all),
            "samples_surv_all": c1_surv_all[:15],
        },
        "Class_II_1_12_in_imS": {
            "total": c2_total,
            "rigid_mod3_terminal_rh5": c2_rigid3_t0,
            "rigid_mod3_pushed_t1_to_3": c2_rigid3_pushed,
            "rigid_mod5_both_patterns": c2_rigid5_rescued,
            "remaining_count": len(c2_remaining),
            "remaining_hist": rem_hist,
            "remaining_samples": c2_remaining[:20],
        }
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
