"""Test two critical questions for our all-positive p-adic Hensel rigidity theorem:
1. On M=2 covers of cp256 with S_lift = B_lift, test if the quadratic equation
   sum c_i y_i^2 == 0 mod 3 (for ALL c in ker_Z(B_lift^T)) across 3-4 returns
   forces solutions to be sheet-constant mod 3 (or how many solutions survive)!
   Wait: on M=2, im(B_lift) has size 3^15 = 14,348,907 (too big to brute force all),
   so we can use a fast backtracking / Groebner / incremental constraint solver over F_3!
   Even better: on return 1, row 8..11 have P's and we have 9 quadratic equations on 15 vars!
   Let's use flint/SymPy or smart layer-by-layer solving, OR test the tangent space
   rank at random solutions AND test exact Groebner basis over GF(3) / GF(5)!
2. Test skipping every 3rd return (where y_P == y_Q mod 3 on the 5-role orbit):
   does stacking K_B^lift * D_{P,Q} * P_r ONLY on returns r with r % 3 != 0 (e.g. r=1,2,4,5)
   STILL give nullity 3 on M=2,3,4,5,6 covers?!
3. Test the EXACT 3-adic Hensel rigidity numerically on a concrete M=2 cover:
   check if a nontrivial perturbation mod 9 can lift to mod 27, 81, 243!
"""

import json
import random
import flint
import sympy as sp

A_rows = [
    (8, 9, 10), (8, 12, 13), (9, 14, 15), (10, 16, 17),
    (11, 18, 19), (11, 12, 14), (13, 15, 16), (17, 18, 19)
]
B_rows = [
    (0, 1), (0, 2), (0, 3), (0, 4),
    (1, 2, 6), (2, 3, 6), (3, 4, 6), (4, 5, 6),
    (5, 1, 7), (1, 5, 7), (2, 4, 7), (3, 5, 7)
]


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
            for s, t in enumerate(get_perm()):
                A_l[h*M + s][i*M + t] = 1

    B_l = [[0]*(8*M) for _ in range(12*M)]
    for i, row in enumerate(B_rows):
        for j in row:
            for s, t in enumerate(get_perm()):
                B_l[i*M + s][j*M + t] = 1
    return A_l, B_l


def left_kernel_Z_mod_p(B_rows_int, p):
    Bf = flint.fmpz_mat(B_rows_int)
    ns_z, nullity = Bf.transpose().nullspace()
    m = Bf.nrows()
    R = [[int(ns_z[r, c]) for r in range(m)] for c in range(nullity)]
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


# --- Test 1: Skipping 1-in-3 returns (when y_P == y_Q mod 3) ---
def test_skipped_returns():
    rng = random.Random(27303)
    res = {}
    for mode in ("cyclic", "random"):
        for M in (2, 3, 4, 5):
            As, Bs, Ks = [], [], []
            for _ in range(7):
                Al, Bl = build_lift(M, mode, rng)
                As.append(flint.nmod_mat(Al, 3))
                Bs.append(flint.nmod_mat(Bl, 3))
                Kp, _ = left_kernel_Z_mod_p(Bl, 3)
                Ks.append(Kp)
            D_PQ = flint.nmod_mat(
                [[1 if (i == j and i < 4*M) else 0 for j in range(12*M)] for i in range(12*M)], 3
            )
            Lam = flint.nmod_mat([[-1 if i == j else 0 for j in range(8*M)] for i in range(8*M)], 3)
            # Test skipping every 3rd return (all 3 phases: skip s%3==0, 1, or 2)
            phase_nuls = {}
            for skip_phase in (0, 1, 2):
                cur_M = Bs[0]
                stacked = []
                nuls = []
                for s in range(7):
                    if s % 3 != skip_phase:
                        blk = Ks[s] * D_PQ * cur_M
                        for r in range(blk.nrows()):
                            stacked.append([int(blk[r, c]) for c in range(8*M)])
                    rk = flint.nmod_mat(stacked, 3).rank() if stacked else 0
                    nuls.append(8*M - rk)
                    if s < 6:
                        cur_M = Bs[s + 1] * Lam * As[s + 1] * cur_M
                phase_nuls[f"skip_mod3={skip_phase}"] = nuls
            res[f"{mode}_M={M}"] = phase_nuls
    return res


# --- Test 2: Exact enumeration of quadratic mod-3 solutions on M=2 cover via smart DFS ---
def test_m2_quadratic_solutions():
    rng = random.Random(27304)
    # Build 4 consecutive returns on M=2 (cyclic, non-trivial shifts)
    As, Bs, Ks = [], [], []
    for _ in range(4):
        Al, Bl = build_lift(2, "cyclic", rng)
        As.append(Al)
        Bs.append(Bl)
        Kp, nullity = left_kernel_Z_mod_p(Bl, 3)
        Ks.append([[int(Kp[r, c]) for c in range(24)] for r in range(Kp.nrows())])

    # Notice: on a single return B_0 (24 x 16), rank(B_0) is 15 (or 14).
    # First check how many y in im(B_0) satisfy K_0 * (y^2) == 0 mod 3!
    # Wait: use exact decomposition of M=2 cyclic cover!
    # Every vector on M=2 splits into:
    #   even part (sheet-constant): x_j^+ = (x_{j,0} + x_{j,1}) / 2  (in F_3, /2 = *2)
    #   odd part  (sheet-anti):     x_j^- = (x_{j,0} - x_{j,1}) / 2
    # So x_{j,0} = x_j^+ + x_j^-, x_{j,1} = x_j^+ - x_j^-!
    # AND LOOK AT y_{i, 0}^2 and y_{i, 1}^2!!
    #   (y^+ + y^-)^2 = (y^+)^2 + (y^-)^2 + 2 y^+ y^-
    #   (y^+ - y^-)^2 = (y^+)^2 + (y^-)^2 - 2 y^+ y^-
    # SO:
    #   - Sum over sheets (even kernel K_B): sum c_i ((y_i^+)^2 + (y_i^-)^2) == 0 mod 3!!
    #   - Difference over sheets (odd kernel K_odd): sum c_i^{odd} (y_i^+ * y_i^-) == 0 mod 3!!
    # WHOA!! FOR FIXED y^+, THE ODD KERNEL EQUATIONS ARE *PURELY LINEAR* IN y^-!!
    # WE CAN SOLVE THIS EXACTLY FOR ALL 3^8 = 6561 EVEN PARTS x^+ IN UNDER 0.5 SECONDS!!

    # Let's implement this exact Fourier decomposition on Z/2Z!
    # On Z/2Z, a shift P_0 = I acts as +1 on even, +1 on odd; P_1 = swap acts as +1 on even, -1 on odd!
    # So B_lift decomposes into block-diagonal (B_even = B, B_odd = signed matrix S_odd)!
    # Wait: let's build B_odd (12x8) and A_odd (8x12) directly from Bs, As!
    def split_even_odd_B(Bl):
        # Bl is 24x16. For each (i, j): check if Bl[2i, 2j]==1 (+1) or Bl[2i, 2j+1]==1 (-1)
        Be = [[0]*8 for _ in range(12)]
        Bo = [[0]*8 for _ in range(12)]
        for i in range(12):
            for j in range(8):
                if Bl[2*i][2*j]:
                    Be[i][j] = 1
                    Bo[i][j] = 1
                elif Bl[2*i][2*j + 1]:
                    Be[i][j] = 1
                    Bo[i][j] = -1
        return Be, Bo

    def split_even_odd_A(Al):
        Ae = [[0]*12 for _ in range(8)]
        Ao = [[0]*12 for _ in range(8)]
        for h in range(8):
            for i in range(12):
                if Al[2*h][2*i]:
                    Ae[h][i] = 1
                    Ao[h][i] = 1
                elif Al[2*h][2*i + 1]:
                    Ae[h][i] = 1
                    Ao[h][i] = -1
        return Ae, Ao

    Be_list, Bo_list, Ae_list, Ao_list = [], [], [], []
    Ke_list, Ko_list = [], []
    for s in range(4):
        Be, Bo = split_even_odd_B(Bs[s])
        Ae, Ao = split_even_odd_A(As[s])
        Be_list.append(Be); Bo_list.append(Bo)
        Ae_list.append(Ae); Ao_list.append(Ao)
        Ke, _ = left_kernel_Z_mod_p(Be, 3)
        Ko, _ = left_kernel_Z_mod_p(Bo, 3)
        Ke_list.append([[int(Ke[r, c]) for c in range(12)] for r in range(Ke.nrows())])
        Ko_list.append([[int(Ko[r, c]) for c in range(12)] for r in range(Ko.nrows())])

    # For EVERY x_even in F_3^8 (with x_even[0]=0 since ker B = <-1,1^5,-2^2>, only 3^7=2187!):
    # Wait: changing x_even by ker(B) doesn't change y_even, so 2187 cases cover ALL y_even!
    # For each y_even (and its deterministic backward orbit y_even^{(0)}, y_even^{(1)}, y_even^{(2)}, y_even^{(3)}):
    # The odd part x_odd in F_3^8 obeys LINEAR equations on ALL 4 returns:
    #   K_odd^{(s)} * diag(y_even^{(s)}) * y_odd^{(s)} == 0 mod 3!
    # Where y_odd^{(0)} = Bo_0 * x_odd, y_odd^{(s+1)} = -Bo_{s+1} * Ao_{s+1} * y_odd^{(s)} (NO affine term on odd!!)!
    # Find ALL x_odd solving the linear system, then check the even quadratic equation:
    #   K_even * ((y_even^{(s)})^2 + (y_odd^{(s)})^2) == 0 mod 3!
    from itertools import product

    def mv3(M, v):
        return [sum(M[i][j] * v[j] for j in range(len(v))) % 3 for i in range(len(M))]

    def step_even(y, s):
        xp = [(1 - sum(Ae_list[s][h][i] * y[i] for i in range(12))) % 3 for h in range(8)]
        return [sum(Be_list[s][i][h] * xp[h] for h in range(8)) % 3 for i in range(12)]

    # Precompute odd propagation matrices M_odd[s] (12 x 8) for s = 0,1,2,3
    M_odd = [flint.nmod_mat([[x % 3 for x in row] for row in Bo_list[0]], 3)]
    for s in range(1, 4):
        Bo_m = flint.nmod_mat([[x % 3 for x in row] for row in Bo_list[s]], 3)
        Ao_m = flint.nmod_mat([[(-x) % 3 for x in row] for row in Ao_list[s]], 3)
        M_odd.append(Bo_m * Ao_m * M_odd[-1])
    Ko_flint = [flint.nmod_mat(Ko_list[s], 3) for s in range(4)]

    total_sols = 0
    nonzero_odd_sols = 0
    zero_odd_sols = 0
    nonzero_samples = []

    for xr in product(range(3), repeat=7):
        xe = [0] + list(xr)
        ys_e = [mv3(Be_list[0], xe)]
        for s in range(1, 4):
            ys_e.append(step_even(ys_e[-1], s))
        # Build stacked linear system for x_odd over 4 returns
        rows_odd = []
        for s in range(4):
            # diag(ys_e[s]) * M_odd[s]
            D_m = flint.nmod_mat([[ys_e[s][i] if i == j else 0 for j in range(12)] for i in range(12)], 3)
            blk = Ko_flint[s] * D_m * M_odd[s]
            for r in range(blk.nrows()):
                rows_odd.append([int(blk[r, c]) for c in range(8)])
        L_odd = flint.nmod_mat(rows_odd, 3)
        ns_o, nul_o = L_odd.nullspace()
        # Enumerate ALL 3^{nul_o} solutions for x_odd!
        basis_o = [[int(ns_o[r, c]) for r in range(8)] for c in range(nul_o)]
        for coeffs in product(range(3), repeat=nul_o):
            xo = [sum(coeffs[b] * basis_o[b][j] for b in range(nul_o)) % 3 for j in range(8)]
            # Check even quadratic equation on all 4 returns!
            ok = True
            xo_vec = flint.nmod_mat([[v] for v in xo], 3)
            y_odd_nonzero = False
            for s in range(4):
                yo_m = M_odd[s] * xo_vec
                yo = [int(yo_m[i, 0]) for i in range(12)]
                if any(yo):
                    y_odd_nonzero = True
                sq_sum = [(ys_e[s][i]**2 + yo[i]**2) % 3 for i in range(12)]
                for krow in Ke_list[s]:
                    if sum(krow[i] * sq_sum[i] for i in range(12)) % 3 != 0:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                total_sols += 1
                if y_odd_nonzero:
                    nonzero_odd_sols += 1
                    if len(nonzero_samples) < 5:
                        nonzero_samples.append({"xe": xe, "xo": xo})
                else:
                    zero_odd_sols += 1

    return {
        "Bo_ranks_mod3": [flint.nmod_mat([[x % 3 for x in row] for row in Bo], 3).rank() for Bo in Bo_list],
        "total_4ret_solutions_mod3_M2": total_sols,
        "sheet_constant_solutions": zero_odd_sols,
        "non_sheet_constant_solutions": nonzero_odd_sols,
        "non_sheet_constant_samples": nonzero_samples,
    }


def main():
    out = {
        "skipped_1in3_returns_nullities": test_skipped_returns(),
        "m2_cyclic_4ret_exact_quadratic_solutions": test_m2_quadratic_solutions(),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
