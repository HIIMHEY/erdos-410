"""Fast float-guided simplex + 100% exact Fraction basis/Farkas certification
to find the exact continuous threshold beta* of stationary clean {2,4} controls
(mod-5, full columns, Q1 rising capacity, both-endpoint near-double capacity).
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from itertools import permutations
from pathlib import Path

from flint import fmpq_mat, fmpq


def solve_exact_linear(M_frac: list[list[Fraction]], rhs_frac: list[Fraction]) -> list[Fraction] | None:
    """Solve M x = rhs exactly via python-flint fmpq_mat."""
    n = len(M_frac)
    A = fmpq_mat(n, n, [fmpq(v.numerator, v.denominator) for row in M_frac for v in row])
    b = fmpq_mat(n, 1, [fmpq(v.numerator, v.denominator) for v in rhs_frac])
    try:
        x_mat = A.solve(b)
    except ZeroDivisionError:
        return None
    return [Fraction(int(x_mat[i, 0].p), int(x_mat[i, 0].q)) for i in range(n)]


def float_simplex_basis(
    A_eq: list[list[Fraction]],
    b_eq: list[Fraction],
    A_le: list[list[Fraction]],
    b_le: list[Fraction],
    c_obj: list[Fraction],
    minimize: bool = False,
):
    """Run fast float Dantzig-rule simplex (with Bland anti-cycling fallback),
    then certify the final primal OR Farkas dual basis in 100% exact Fraction arithmetic!"""
    n_x = len(c_obj)
    m_eq = len(A_eq)
    m_le = len(A_le)
    n_var = n_x + m_le

    # Build exact standard form A z = b, b >= 0, z >= 0
    row_signs: list[int] = []
    A_std: list[list[Fraction]] = []
    b_std: list[Fraction] = []
    for r, b in zip(A_eq, b_eq):
        row = list(r) + [Fraction(0)] * m_le
        if b < 0:
            row = [-v for v in row]
            b = -b
            row_signs.append(-1)
        else:
            row_signs.append(1)
        A_std.append(row)
        b_std.append(b)
    for i, (r, b) in enumerate(zip(A_le, b_le)):
        row = list(r) + [Fraction(0)] * m_le
        row[n_x + i] = Fraction(1)
        if b < 0:
            row = [-v for v in row]
            b = -b
            row_signs.append(-1)
        else:
            row_signs.append(1)
        A_std.append(row)
        b_std.append(b)

    m = len(A_std)
    n_tot = n_var + m

    # Phase I in float with lexicographic/tiny positive RHS perturbation (eliminates zero-RHS cycling!)
    # Wait: for Phase I, perturbing RHS of equality rows makes infeasible systems look slightly shifted,
    # so instead use exact lexicographic perturbation OR SymPy/float dual simplex!
    # Actually even simpler: run DUAL formulation or perturb only in Phase II, and in Phase I use exact Bland ONLY with sparse dict rows!
    # Wait: WHY did Phase I cycle in float? Because `ratio = max(0.0, tableau[i][n_cols]) / aij` used `tol = 1e-11` so float noise broke Bland's rule!
    # Fix: tiny deterministic perturbation of RHS on b_std ONLY in float Phase I doesn't hurt Feasibility/Infeasibility detection because
    # if we perturb b_std[i] += 1e-10 * (1.0 + 0.137 * ((i * 73) % 101)) in float, NO pivot has ratio 0!
    tab = [
        [float(v) for v in A_std[i]]
        + [0.0] * m
        + [float(b_std[i]) + 1e-10 * (1.0 + 0.01 * ((i * 73 + 17) % 101))]
        for i in range(m)
    ]
    for i in range(m):
        tab[i][n_var + i] = 1.0
    basis = [n_var + i for i in range(m)]
    obj = [0.0] * (n_tot + 1)
    for j in range(n_var):
        obj[j] = -sum(tab[i][j] for i in range(m))
    obj[n_tot] = -sum(tab[i][n_tot] for i in range(m))
    tab.append(obj)

    def run_float(tableau: list[list[float]], bas: list[int], n_cols: int) -> str:
        m_rows = len(tableau) - 1
        tol = 1e-11
        for it in range(20000):
            last = tableau[m_rows]
            if it < 800:
                # Dantzig: most negative reduced cost
                enter = -1
                best = -tol
                for j in range(n_cols):
                    if last[j] < best:
                        best = last[j]
                        enter = j
            else:
                # Bland fallback
                enter = -1
                for j in range(n_cols):
                    if last[j] < -tol:
                        enter = j
                        break
            if enter == -1:
                return "optimal"
            leave = -1
            best_ratio = float("inf")
            for i in range(m_rows):
                aij = tableau[i][enter]
                if aij > tol:
                    ratio = max(0.0, tableau[i][n_cols]) / aij
                    if ratio < best_ratio - 1e-13 or (abs(ratio - best_ratio) <= 1e-13 and bas[i] < bas[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return "unbounded"
            piv = tableau[leave][enter]
            inv_p = 1.0 / piv
            piv_row = [v * inv_p for v in tableau[leave]]
            tableau[leave] = piv_row
            nz = [(j, v) for j, v in enumerate(piv_row) if abs(v) > 1e-15]
            for i in range(m_rows + 1):
                if i != leave:
                    r_i = tableau[i]
                    fac = r_i[enter]
                    if abs(fac) > 1e-15:
                        for j, v in nz:
                            r_i[j] -= fac * v
            bas[leave] = enter
        raise RuntimeError("Float simplex iteration limit")

    st1 = run_float(tab, basis, n_tot)
    assert st1 == "optimal"
    p1_val = -tab[m][n_tot]
    if p1_val > 1e-7:
        # Certify exact Farkas dual using the final Phase-I basis!
        # Full Phase-I matrix A_P1 = [A_std | I_m], c_P1 = [0..0 | 1..1]
        # Solve B^T y = c_B exactly, then w = -y!
        B_T = [[Fraction(0)] * m for _ in range(m)]
        c_B = []
        for idx_r, col in enumerate(basis):
            if col < n_var:
                for i in range(m):
                    B_T[idx_r][i] = A_std[i][col]
                c_B.append(Fraction(0))
            else:
                B_T[idx_r][col - n_var] = Fraction(1)
                c_B.append(Fraction(1))
        y = solve_exact_linear(B_T, c_B)
        assert y is not None, "Singular Phase-I basis"
        w_raw = [-v for v in y]
        w_eq = [w_raw[i] * row_signs[i] for i in range(m_eq)]
        w_le = [w_raw[m_eq + i] * row_signs[m_eq + i] for i in range(m_le)]
        # Verify Farkas certificate EXACTLY!
        assert all(v >= 0 for v in w_le), f"Farkas w_le < 0: min={min(w_le)}"
        for j in range(n_x):
            cv = sum(w_eq[i] * A_eq[i][j] for i in range(m_eq)) + sum(w_le[i] * A_le[i][j] for i in range(m_le))
            assert cv >= 0, f"Farkas col {j} = {cv} < 0"
        rv = sum(w_eq[i] * b_eq[i] for i in range(m_eq)) + sum(w_le[i] * b_le[i] for i in range(m_le))
        assert rv < 0, f"Farkas rhs = {rv} >= 0"
        return "infeasible", None, (w_eq, w_le, rv)

    # Phase II in float: drop redundant artificials
    keep = []
    for i in range(m):
        if basis[i] >= n_var:
            piv_col = -1
            for j in range(n_var):
                if abs(tab[i][j]) > 1e-9:
                    piv_col = j
                    break
            if piv_col != -1:
                inv_p = 1.0 / tab[i][piv_col]
                piv_row = [v * inv_p for v in tab[i]]
                tab[i] = piv_row
                for r in range(m):
                    if r != i and abs(tab[r][piv_col]) > 1e-15:
                        fac = tab[r][piv_col]
                        for j in range(n_tot + 1):
                            tab[r][j] -= fac * piv_row[j]
                basis[i] = piv_col
                keep.append(i)
        else:
            keep.append(i)

    m2 = len(keep)
    tab2 = [[tab[i][j] for j in range(n_var)] + [tab[i][n_tot]] for i in keep]
    bas2 = [basis[i] for i in keep]
    c_full_frac = [v if minimize else -v for v in c_obj] + [Fraction(0)] * m_le
    c_full = [float(v) for v in c_full_frac]
    obj2 = list(c_full) + [0.0]
    for i in range(m2):
        cb = c_full[bas2[i]]
        if cb != 0.0:
            for j in range(n_var + 1):
                obj2[j] -= cb * tab2[i][j]
    tab2.append(obj2)

    st2 = run_float(tab2, bas2, n_var)
    assert st2 == "optimal"

    # Certify EXACT primal solution from optimal basis bas2!
    # Select m2 linearly independent rows of A_std[:, bas2] (from `keep` or full A_std)
    # Wait: `keep` might not correspond to original row indices after row ops, so find independent rows of A_std[:, bas2] via flint rref!
    M_bas = fmpq_mat(m, m2, [fmpq(A_std[i][col].numerator, A_std[i][col].denominator) for i in range(m) for col in bas2])
    # Transpose to find pivot rows (columns of M_bas^T)
    rref_mat, rank = M_bas.transpose().rref()
    assert rank == m2, f"Basis rank {rank} != {m2}"
    indep_rows = []
    for r in range(m2):
        for c in range(m):
            if rref_mat[r, c] != 0:
                indep_rows.append(c)
                break
    B_exact = [[A_std[i][col] for col in bas2] for i in indep_rows]
    b_exact = [b_std[i] for i in indep_rows]
    z_bas = solve_exact_linear(B_exact, b_exact)
    assert z_bas is not None
    z = [Fraction(0)] * n_var
    for col, val in zip(bas2, z_bas):
        z[col] = val
    x = z[:n_x]
    # Verify EXACT primal feasibility!
    assert all(v >= 0 for v in x), f"Primal x < 0: min={min(x)}"
    for r, b in zip(A_eq, b_eq):
        assert sum(a * v for a, v in zip(r, x)) == b
    for r, b in zip(A_le, b_le):
        assert sum(a * v for a, v in zip(r, x)) <= b
    val = sum(c * v for c, v in zip(c_obj, x))

    # Also certify optimality via exact dual y_opt (B_exact^T y = c_B)!
    B_exact_T = [[B_exact[r][c] for r in range(m2)] for c in range(m2)]
    c_B_exact = [c_full_frac[col] for col in bas2]
    y_opt = solve_exact_linear(B_exact_T, c_B_exact)
    dual_ok = True
    if y_opt is not None:
        for j in range(n_var):
            rc = c_full_frac[j] - sum(y_opt[k] * A_std[indep_rows[k]][j] for k in range(m2))
            if rc < 0:
                dual_ok = False
                break
    return "optimal", x, (val, dual_ok)


def build_and_solve(d: int, w: int, allow_five_factors: bool = False):
    h_max = min(w, 2 * w - 2 * d) if allow_five_factors else min(w, (3 * w) // 4)
    high_states = [(h, r) for h in range(d, h_max + 1) for r in (2, 3, 4)]
    hs_idx = {s: i for i, s in enumerate(high_states)}
    n_hs = len(high_states)

    low_types = []
    for q in range(d, w + 1):
        for h1 in range(d, q + 1):
            h2 = 2 * q - h1
            if h2 <= h_max:
                if h1 == h2:
                    low_types.append((q, ((h1, 2), (h2, 4))))
                else:
                    low_types.append((q, ((h1, 2), (h2, 4))))
                    low_types.append((q, ((h1, 4), (h2, 2))))
        for h1 in range(d, h_max + 1):
            for h2 in range(h1, h_max + 1):
                h3 = 2 * q - h1 - h2
                if h3 < h2 or h3 > h_max:
                    continue
                seen_tr = set()
                for r_pat in ((2, 2, 2), (2, 3, 3), (3, 4, 4)):
                    for perm in set(permutations(r_pat)):
                        outs = tuple(sorted(zip((h1, h2, h3), perm)))
                        if outs not in seen_tr:
                            seen_tr.add(outs)
                            low_types.append((q, outs))

    q_degs = sorted(set((q, len(outs)) for q, outs in low_types))
    qd_idx = {qd: i for i, qd in enumerate(q_degs)}
    n_qd = len(q_degs)

    high_row_types = []
    for h in range(d, h_max + 1):
        for i1, (q1, d1) in enumerate(q_degs):
            if 3 * q1 > 4 * h:
                break
            for i2 in range(i1, n_qd):
                q2, d2 = q_degs[i2]
                q3 = 4 * h - q1 - q2
                if q3 < q2:
                    continue
                for d3 in (2, 3):
                    if (q3, d3) in qd_idx:
                        i3 = qd_idx[(q3, d3)]
                        if i3 >= i2:
                            high_row_types.append((h, i1, i2, i3, d1 + d2 + d3))

    n_hr = len(high_row_types)
    n_lt = len(low_types)
    n_var = n_hs + n_hr + n_lt

    A_eq, b_eq = [], []
    row = [Fraction(0)] * n_var
    for i in range(n_hs):
        row[i] = Fraction(1)
    A_eq.append(row)
    b_eq.append(Fraction(1))

    for h in range(d, h_max + 1):
        row = [Fraction(0)] * n_var
        for r in (2, 3, 4):
            row[hs_idx[(h, r)]] = Fraction(1)
        for j, (rh, *_rest) in enumerate(high_row_types):
            if rh == h:
                row[n_hs + j] = Fraction(-1)
        A_eq.append(row)
        b_eq.append(Fraction(0))

    for qi, (q, deg) in enumerate(q_degs):
        row = [Fraction(0)] * n_var
        for j, (_h, i1, i2, i3, _c) in enumerate(high_row_types):
            cnt = (1 if i1 == qi else 0) + (1 if i2 == qi else 0) + (1 if i3 == qi else 0)
            if cnt:
                row[n_hs + j] = Fraction(cnt)
        for k, (lq, outs) in enumerate(low_types):
            if lq == q and len(outs) == deg:
                row[n_hs + n_hr + k] = Fraction(-2)
        A_eq.append(row)
        b_eq.append(Fraction(0))

    for hi, hs in enumerate(high_states):
        row = [Fraction(0)] * n_var
        row[hi] = Fraction(-4)
        for k, (_lq, outs) in enumerate(low_types):
            cnt = outs.count(hs)
            if cnt:
                row[n_hs + n_hr + k] = Fraction(cnt)
        A_eq.append(row)
        b_eq.append(Fraction(0))

    A_le, b_le = [], []
    for hi, (h, r) in enumerate(high_states):
        far_row = [Fraction(0)] * n_var
        far_row[hi] = Fraction(-1)
        has_far = False
        near_row = [Fraction(0)] * n_var
        near_row[hi] = Fraction(-1)
        has_near = False
        for k, (lq, outs) in enumerate(low_types):
            if len(outs) == 2:
                (h1, r1), (h2, r2) = outs
                if h1 == h2 == h and (r == r1 or r == r2):
                    near_row[n_hs + n_hr + k] = Fraction(1)
                    has_near = True
                elif h2 == h and h1 < h2 and r2 == r:
                    far_row[n_hs + n_hr + k] = Fraction(1)
                    has_far = True
        if has_far:
            A_le.append(far_row)
            b_le.append(Fraction(0))
        if has_near:
            A_le.append(near_row)
            b_le.append(Fraction(0))

    for h in range(d, h_max + 1):
        comb_row = [Fraction(0)] * n_var
        comb_row[hs_idx[(h, 2)]] = Fraction(-1)
        comb_row[hs_idx[(h, 4)]] = Fraction(-1)
        has_any = False
        for k, (lq, outs) in enumerate(low_types):
            if len(outs) == 2:
                (h1, r1), (h2, r2) = outs
                if h2 == h:
                    comb_row[n_hs + n_hr + k] = Fraction(1)
                    has_any = True
        if has_any:
            A_le.append(comb_row)
            b_le.append(Fraction(0))

    c_obj = [Fraction(0)] * n_var
    for j, (_h, _i1, _i2, _i3, ch) in enumerate(high_row_types):
        if ch < 8:
            c_obj[n_hs + j] = Fraction(1)

    status, x_opt, info = float_simplex_basis(A_eq, b_eq, A_le, b_le, c_obj, minimize=False)
    if status == "optimal":
        val, dual_ok = info
        print(
            f"d={d:2d} w={w:2d} beta={w/d:.6f} ({w}/{d}): vars={n_var:4d} "
            f"FEASIBLE (exact!) max_def={val} ({float(val):.4f}) dual_opt={dual_ok}",
            flush=True,
        )
    else:
        print(
            f"d={d:2d} w={w:2d} beta={w/d:.6f} ({w}/{d}): vars={n_var:4d} "
            f"INFEASIBLE (Farkas exact!)",
            flush=True,
        )
    return status, x_opt, info, (high_states, high_row_types, q_degs, low_types)


def main() -> None:
    tests = [
        (32, 52),  # 13/8   = 1.625000
        (40, 65),  # 13/8   = 1.625000
        (37, 60),  # 60/37  = 1.621622
        (35, 57),  # 57/35  = 1.628571
        (27, 44),  # 44/27  = 1.629630
        (38, 62),  # 31/19  = 1.631579
        (30, 49),  # 49/30  = 1.633333
        (33, 54),  # 18/11  = 1.636364
        (22, 36),  # 18/11  = 1.636364
        (36, 59),  # 59/36  = 1.638889
        (25, 41),  # 41/25  = 1.640000
        (14, 23),  # 23/14  = 1.642857
    ]
    for d, w in tests:
        build_and_solve(d, w)


if __name__ == "__main__":
    main()
