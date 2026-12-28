"""Exact symbolic verification for cp263.

1. Verifies the Universal Odd-Order Resultant Lemma Res_X(U_{e1}(X), U_{e2}(X+C)) != 0
   for all even e1, e2 in {2, 4, 6, 8, 10, 12} and all nonzero C in [-5, 5], plus sharpness
   at odd e1 = 5 (where Res(U_2(X), U_5(X+1)) == 0).
2. Verifies the exact Vandermonde higher-order expansion of P_b after substituting
   X_i = X_C + gamma_i (for |C| = 2, 3, 4 and d = 3, 5, 7) algebraically in Q[z]/(Phi_d(z)),
   confirming k_C = t_0 + 1 in [2, |C|] and exact leading coefficient formula.
3. Verifies the M_5^{alt} base Q-matrix rank and all-positive right kernel (1,1,1,1,1,-2,-2),
   confirming the 2-element pair obstruction at weight-3 anchors.
4. Verifies the exact 1-step singular algebraic center-manifold example (C_t = 0) at rho = h = 2
   showing linear T-degree growth in contrast to Model A's exponential degree growth.
"""
import ast
import json
import math
from pathlib import Path
import sympy as sp


def check_odd_order_resultants():
    X = sp.Symbol("X")
    evens = [2, 4, 6, 8, 10, 12]
    cs = [-5, -4, -3, -2, -1, 1, 2, 3, 4, 5]
    checked = 0
    for e1 in evens:
        U1 = sum(X**k for k in range(e1 + 1))
        for e2 in evens:
            if e2 < e1:
                continue
            U2 = sum(X**k for k in range(e2 + 1))
            for c in cs:
                res = sp.resultant(U1, U2.subs(X, X + c), X)
                assert res != 0, (e1, e2, c, res)
                checked += 1

    # Sharpness check: odd e = 5 has root exp(i*pi/3) = 1 + exp(2*i*pi/3), so U_2(X) and U_5(X+1) share a root!
    U2 = 1 + X + X**2
    U5 = sum(X**k for k in range(6))
    res_odd_sharp = sp.resultant(U2, U5.subs(X, X + 1), X)
    assert res_odd_sharp == 0

    return {
        "even_pairs_nonzero_checked": checked,
        "odd_sharpness_res_U2_U5_shift1": int(res_odd_sharp),
    }


def verify_vandermonde_class(d, gammas, b_blocks):
    """Algebraically verify in Q[z]/(Phi_d(z)) that substituting X_i = X + gamma_i into
    P_b(X) / M(X) = (1/(2i)) [prod_i A_i(X+gamma_i) - conj] cancels through X^{-(k_C-1)}
    and matches c_C^* = (-1)^{k_C} sum_a (sum_i b_{i,a} gamma_i^{k_C-1}) sin(2*pi*a/d) at X^{-k_C}.
    """
    z, u = sp.symbols("z u")  # u = 1/X
    phi_d = sp.cyclotomic_poly(d, z)
    half_prims = [a for a in range(1, d // 2 + 1) if math.gcd(a, d) == 1]

    # Verify sum_i b_{i,a} == 0 for all a
    for idx in range(len(half_prims)):
        assert sum(blk[idx] for blk in b_blocks) == 0

    # Find smallest t0 >= 1 with nonzero moment vector sum_i b_{i,a} gamma_i^{t0}
    t0 = None
    for t in range(1, len(gammas)):
        moments = [sum(b_blocks[i][idx] * (gammas[i] ** t) for i in range(len(gammas)))
                   for idx in range(len(half_prims))]
        if any(m != 0 for m in moments):
            t0 = t
            break
    assert t0 is not None and 1 <= t0 <= len(gammas) - 1
    k_C = t0 + 1

    # Compute formal series of prod_i A_i(1/u + gamma_i) - conj mod u^{k_C + 1}
    # Note: 1 - zeta / (1/u + gamma) = 1 - zeta * u / (1 + gamma * u)
    # Use cleared-denominator factor (1 + gamma*u - zeta*u) instead of rational function;
    # the real factor prod_i (1 + gamma_i * u)^{N_i} = 1 + O(u) does not change the leading imaginary order or coefficient!
    lhs = sp.Integer(1)
    rhs = sp.Integer(1)
    for i, gam in enumerate(gammas):
        for idx, a in enumerate(half_prims):
            b = b_blocks[i][idx]
            if b > 0:
                lhs *= (1 + (gam - z**a) * u) ** b
                rhs *= (1 + (gam - z**(d - a)) * u) ** b
            elif b < 0:
                lhs *= (1 + (gam - z**(d - a)) * u) ** (-b)
                rhs *= (1 + (gam - z**a) * u) ** (-b)

    diff_poly = sp.Poly(sp.expand(lhs - rhs), u)
    # Check orders 0 .. k_C - 1 vanish mod Phi_d(z)
    for deg in range(k_C):
        coeff = sp.rem(diff_poly.nth(deg), phi_d, z)
        assert coeff == 0, (d, gammas, deg, coeff)

    # Check order k_C equals 2i * c_C^* = (-1)^{k_C} sum_a (sum_i b_{i,a} gamma_i^{k_C-1}) (z^a - z^{d-a})
    actual_lead = sp.rem(diff_poly.nth(k_C), phi_d, z)
    expected_lead = sp.Integer(0)
    for idx, a in enumerate(half_prims):
        mom = sum(b_blocks[i][idx] * (gammas[i] ** (k_C - 1)) for i in range(len(gammas)))
        expected_lead += ((-1) ** k_C) * mom * (z**a - z**(d - a))
    expected_lead = sp.rem(sp.expand(expected_lead), phi_d, z)
    assert sp.rem(actual_lead - expected_lead, phi_d, z) == 0, (actual_lead, expected_lead)
    assert expected_lead != 0

    return {"d": d, "size_C": len(gammas), "t0": t0, "k_C": k_C, "exact_match": True}


def check_vandermonde_suite():
    cases = [
        # |C| = 2, d = 3, 5, 7 (t0 = 1, k_C = 2)
        (3, [0, -3], [[1], [-1]]),
        (5, [0, -2], [[2, -1], [-2, 1]]),
        (7, [0, 5], [[1, 0, -1], [-1, 0, 1]]),
        # |C| = 3, d = 3, t0 = 1 (k_C = 2)
        (3, [0, 1, 4], [[1], [1], [-2]]),
        # |C| = 3, d = 3, t0 = 2 (k_C = 3: first moment cancels!)
        (3, [0, 1, 2], [[1], [-2], [1]]),
        # |C| = 3, d = 5, t0 = 2 (k_C = 3 across both primitive roots!)
        (5, [0, 2, 4], [[1, -1], [-2, 2], [1, -1]]),
        # |C| = 4, d = 3, t0 = 3 (k_C = 4: first AND second moments cancel!)
        (3, [0, 1, 2, 3], [[1], [-3], [3], [-1]]),
    ]
    return [verify_vandermonde_class(*c) for c in cases]


def check_m5_alt_Q_matrix():
    routes_txt = Path("research/experiments/cp256/routes.py").read_text(encoding="utf-8")
    out = ast.literal_eval(routes_txt.split("out=")[1].split("w=")[0].strip())
    # Q rows are 12..19 (8 rows), columns are 1..7 (7 columns: five c's and two d's)
    SQ_pos = sp.Matrix(8, 7, lambda i, j: out[12 + i].count(1 + j))
    rk_pos = SQ_pos.rank()
    rker = SQ_pos.nullspace()
    assert rk_pos == 6 and len(rker) == 1
    # Verify right kernel is proportional to (1, 1, 1, 1, 1, -2, -2)
    v = rker[0]
    v_norm = v / v[0]
    assert list(v_norm) == [1, 1, 1, 1, 1, -2, -2]

    # Flip one sign on row 12 (entry at column 6 = type 7 -> actually type 6 is col 5) to confirm full rank 7 occurs
    SQ_flip = SQ_pos.copy()
    SQ_flip[0, 5] = -SQ_flip[0, 5]
    rk_flip = SQ_flip.rank()
    assert rk_flip == 7

    return {
        "SQ_all_positive_rank": rk_pos,
        "SQ_all_positive_right_kernel": [int(x) for x in v_norm],
        "SQ_single_sign_flip_rank": rk_flip,
    }


def check_one_step_algebraic_center_manifold():
    # Toy 1-step rank-drop example at rho = h = 2:
    # C_t = 0 so k = -z * (e^{-y-k} - e^{y-k}) / 2 -> e^k * (1 + ...) algebraic in (z, T = e^y)
    # Specifically test U = e^k satisfying U - 1 = z * (T + T^{-1}) * U^{-1} => U^2 - U - z*(T + T^{-1}) = 0
    z, T = sp.symbols("z T")
    U_series = sp.series((1 + sp.sqrt(1 + 4 * z * (T + 1 / T))) / 2, z, 0, 6).removeO()
    max_degs = []
    for j in range(6):
        coeff = sp.expand(U_series.coeff(z, j))
        # Check Laurent polynomial in T with max exponent == j (linear growth!)
        p_pos = sp.Poly(sp.expand(coeff * T**j), T)
        assert p_pos.degree() == 2 * j
        max_degs.append(j)
    return {"algebraic_C0_linear_T_degree_orders_0_to_5": max_degs}


def main():
    res = {
        "odd_order_resultants": check_odd_order_resultants(),
        "vandermonde_expansions": check_vandermonde_suite(),
        "m5_alt_Q_matrix": check_m5_alt_Q_matrix(),
        "algebraic_center_manifold_check": check_one_step_algebraic_center_manifold(),
    }
    out_path = Path("research/experiments/cp263/RESULT.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
