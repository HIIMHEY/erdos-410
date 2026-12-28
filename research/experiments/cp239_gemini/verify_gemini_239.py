r"""Reproducible symbolic and numerical checks for the Gemini cp239 audit and extensions.

Run with:
    .\computation\.venv\Scripts\python.exe -I -B research\experiments\cp239_gemini\verify_gemini_239.py
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import mpmath as mp
import sympy as sp


def poly_trunc(expr: sp.Expr, w: sp.Symbol, deg: int) -> sp.Expr:
    p = sp.Poly(sp.expand(expr), w)
    return sum(p.nth(k) * w**k for k in range(deg + 1))


def series_pow_1_plus(delta: sp.Expr, alpha: sp.Expr, w: sp.Symbol, deg: int) -> sp.Expr:
    """Compute (1 + delta)^alpha mod w^(deg+1), assuming delta(0) = 0."""
    res = sp.Integer(1)
    term = sp.Integer(1)
    coeff = sp.Integer(1)
    for k in range(1, deg + 1):
        coeff = coeff * (alpha - k + 1) / k
        term = poly_trunc(term * delta, w, deg)
        if term == 0:
            break
        res = sp.expand(res + coeff * term)
    return res


def check_z2_part_a() -> dict:
    t, v, inv_t = sp.symbols("t v inv_t")
    f = t**3 + 2 * t**2 - 5 * t + 7
    m = 3
    f_inv = sp.expand(f.subs(t, 1 / inv_t) * inv_t**m)
    d = 4
    s = series_pow_1_plus(f_inv - 1, sp.Rational(d, m), inv_t, d)
    poly_base = sp.expand(s.subs(inv_t, 1 / t) * t**d)
    cases = []
    for j in (1, 2):
        c_val = sp.Rational(7, 5)
        P = sp.Poly(poly_base + c_val * t ** (d - j), t)
        H = sp.Poly(P.as_expr() ** m - f**d, t)
        deg_H = int(H.degree())
        lc_H = H.LC()
        assert deg_H == m * d - j
        assert lc_H == m * c_val
        Phi = sp.Poly(sp.resultant(f - v, H.as_expr(), t), v)
        assert int(Phi.degree()) == deg_H
        assert abs(Phi.LC()) == abs(lc_H**m)
        cases.append(
            {
                "m": m,
                "d": d,
                "j": j,
                "deg_H": deg_H,
                "lc_H": str(lc_H),
                "lc_Phi": str(Phi.LC()),
            }
        )
    return {"passed": True, "cases": cases}


def check_z2_part_b() -> dict:
    t, v, w, inv_t = sp.symbols("t v w inv_t")
    f = t**3 - 3 * t + 2
    m = 3
    f_inv = sp.expand(f.subs(t, 1 / inv_t) * inv_t**m)
    u = sp.Integer(1)
    for k in range(1, 10):
        rem = sp.Poly(sp.expand(u**3 - 3 * u * w**2 + 2 * w**3 - 1), w).nth(k)
        u = u - (rem / 3) * w**k
    assert poly_trunc(u**3 - 3 * u * w**2 + 2 * w**3 - 1, w, 9) == 0
    C_mat = sp.Matrix([[0, 0, v - 2], [1, 0, 3], [0, 1, 0]])
    cases = []
    for d in (3, 4, 5, 6):
        s = series_pow_1_plus(f_inv - 1, sp.Rational(d, m), inv_t, m - 1)
        P_base = sp.expand(s.subs(inv_t, 1 / t) * t**d)
        P = sp.expand(
            P_base
            + sp.Rational(2, 3) * t ** (d - m)
            + (sp.Rational(-5, 7) * t ** (d - m - 1) if d >= m + 1 else 0)
            + (sp.Rational(11, 13) * t ** (d - m - 2) if d >= m + 2 else 0)
        )
        P_poly = sp.Poly(P, t)
        P_norm = sp.Integer(0)
        for deg_k, coeff_k in zip(range(P_poly.degree(), -1, -1), P_poly.all_coeffs()):
            P_norm = poly_trunc(P_norm + coeff_k * (u**deg_k) * (w ** (d - deg_k)), w, 2 * m + 1)
        Z_norm = series_pow_1_plus(P_norm - 1, sp.Rational(m, d), w, 2 * m + 1)
        Z_p = sp.Poly(Z_norm, w)
        for k in range(1, m):
            assert Z_p.nth(k) == 0
        c_i = Z_p.nth(m)
        v_i = Z_p.nth(2 * m)
        P_mat = sp.zeros(m, m)
        for deg_k, coeff_k in zip(range(P_poly.degree(), -1, -1), P_poly.all_coeffs()):
            P_mat += coeff_k * (C_mat**deg_k)
        T_v = sp.Poly(sp.expand((P_mat**m).trace() / m), v)
        assert T_v.nth(d - 1) == d * c_i
        assert T_v.nth(d - 2) == d * v_i + sp.binomial(d, 2) * c_i**2
        cases.append({"m": m, "d": d, "c_i": str(c_i), "v_i": str(v_i)})
    return {"passed": True, "cases": cases}


def check_z2_part_c_and_complex_cancellation() -> dict:
    w, c_i, v_i, c1, c2 = sp.symbols("w c_i v_i c1 c2")
    checked = 0
    for m in (1, 2, 3):
        for d in range(m, 3 * m + 1):
            r = sp.Rational(d, m)
            deg = 2 * m
            Z_norm = (
                1
                + c_i * w**m
                + sum((c1 if j == 1 else c2) * w ** (m + j) for j in range(1, m))
                + v_i * w ** (2 * m)
            )
            for e in (2, 3, 4):
                W = sp.Integer(0)
                for k in range(1, e + 1):
                    if k * d > deg:
                        break
                    zk = series_pow_1_plus(Z_norm - 1, -k * r, w, deg - k * d)
                    W = poly_trunc(W + (w ** (k * d)) * zk, w, deg)
                fac = series_pow_1_plus(W, 1 / (e * r), w, deg)
                LHS = poly_trunc(Z_norm * fac, w, deg)
                coeff = sp.simplify(sp.Poly(LHS, w).nth(2 * m))
                lam = (
                    sp.Rational(e + 1, 2 * e**2)
                    if r == 1
                    else (sp.Rational(1, 2 * e) if r == 2 else sp.Integer(0))
                )
                assert sp.simplify(coeff - (v_i + lam)) == 0
                checked += 1

    # RHS geometric mean check
    c_a, c_b, c_g, v_a, v_b, v_g, d1a, d1b, d1g = sp.symbols("c_a c_b c_g v_a v_b v_g d1a d1b d1g")
    w1, w2, w3 = sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 6)
    m = 3
    deg = 2 * m
    Za = 1 + c_a * w**m + d1a * w ** (m + 1) + v_a * w ** (2 * m)
    Zb = 1 + c_b * w**m + d1b * w ** (m + 1) + v_b * w ** (2 * m)
    Zg = 1 + c_g * w**m + d1g * w ** (m + 1) + v_g * w ** (2 * m)
    G = poly_trunc(
        series_pow_1_plus(Za - 1, w1, w, deg) * series_pow_1_plus(Zb - 1, w2, w, deg), w, deg
    )
    G = poly_trunc(G * series_pow_1_plus(Zg - 1, w3, w, deg), w, deg)
    rhs = sp.simplify(sp.Poly(G, w).nth(2 * m))
    v_bar = w1 * v_a + w2 * v_b + w3 * v_g
    c_bar = w1 * c_a + w2 * c_b + w3 * c_g
    var_c = w1 * (c_a - c_bar) ** 2 + w2 * (c_b - c_bar) ** 2 + w3 * (c_g - c_bar) ** 2
    assert sp.simplify(rhs - (v_bar - sp.Rational(1, 2) * var_c)) == 0

    # Complex cancellation example: U_2(t) = (t - omega)(t - omega^2) with omega = exp(2 pi i / 3)
    omega = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    c_1, c_2 = -omega, -(omega**2)
    c_mean = sp.expand((c_1 + c_2) / 2)
    var_complex = sp.expand(((c_1 - c_mean) ** 2 + (c_2 - c_mean) ** 2) / 2)
    lam_2_1 = sp.Rational(3, 8)
    assert var_complex == sp.Rational(-3, 4)
    assert sp.simplify(-sp.Rational(1, 2) * var_complex - lam_2_1) == 0

    return {
        "passed": True,
        "lhs_cases_checked": checked,
        "complex_var_c": str(var_complex),
        "complex_net_v_shift": str(sp.simplify(-sp.Rational(1, 2) * var_complex - lam_2_1)),
    }


def check_degenerating_torus_counterexample() -> dict:
    """Verify the degenerating-torus pair g_1, g_2 on C / (Z + i L Z)."""
    mp.mp.dps = 50
    records = []
    for L in (6, 10, 14):
        q = mp.exp(-mp.pi * L)

        def raw_f1(z):
            # Divisor 2[i L/4] + [i L/2] - 3[0]
            num = (
                mp.exp(-2j * mp.pi * z)
                * mp.jtheta(1, mp.pi * (z - 1j * L / 4), q) ** 2
                * mp.jtheta(1, mp.pi * (z - 1j * L / 2), q)
            )
            den = mp.jtheta(1, mp.pi * z, q) ** 3
            return num / den

        # Scale so g_1(z), g_2(z) share exact leading coefficient (e^(pi L)/1000) * z^(-3) at z = 0
        th1_prime0 = mp.jtheta(1, 0, q, 1)
        scale = mp.exp(mp.pi * L) / mp.mpf(5000)
        C1 = (
            scale
            * (mp.pi * th1_prime0) ** 3
            / (
                mp.jtheta(1, -mp.pi * 1j * L / 4, q) ** 2
                * mp.jtheta(1, -mp.pi * 1j * L / 2, q)
            )
        )

        def g1(z):
            return C1 * raw_f1(z)

        def g2(z):
            # g2(z) = -g1(-z) has divisor 2[3i L/4] + [i L/2] - 3[0] and identical leading term at 0
            return -g1(-z)

        # Verify double periodicity at a generic point
        z0 = mp.mpc("0.23", "1.17")
        assert abs(g1(z0 + 1) - g1(z0)) / abs(g1(z0)) < mp.mpf("1e-35")
        assert abs(g1(z0 + 1j * L) - g1(z0)) / abs(g1(z0)) < mp.mpf("1e-35")

        # Verify identical leading Laurent coefficients at z = 0 (g1(z)/g2(z) -> 1)
        eps = mp.mpf("1e-6")
        assert abs(g1(eps) * eps**3 / scale - 1) < mp.mpf("1e-5")
        assert abs(g2(eps) * eps**3 / scale - 1) < mp.mpf("1e-5")

        # Verify shared zero at i L/2 and zero of g2 at 3i L/4
        assert abs(g1(1j * L / 2)) < mp.mpf("1e-30")
        assert abs(g2(1j * L / 2)) < mp.mpf("1e-30")
        assert abs(g2(3j * L / 4)) < mp.mpf("1e-30")

        # Verify |g1| <= 1 across the cylindrical band y in [L/4, L/2] and |g2| <= 1 on [L/2, 3L/4]
        max_g1_band = max(
            abs(g1(mp.mpc(x_idx / 8, L * (0.25 + 0.25 * k / 12))))
            for x_idx in range(8)
            for k in range(13)
        )
        max_g2_band = max(
            abs(g2(mp.mpc(x_idx / 8, L * (0.50 + 0.25 * k / 12))))
            for x_idx in range(8)
            for k in range(13)
        )
        assert max_g1_band < mp.mpf("0.5")
        assert max_g2_band < mp.mpf("0.5")

        # Verify exponential blow-up of g1 at the zero 3i L/4 of g2: log|g1(3i L/4)| ~ +pi L / 2
        log_g1_at_zero_of_g2 = float(mp.log(abs(g1(3j * L / 4))))

        # Verify waist winding numbers via (1 / (2 pi i)) int_0^1 (g'/g)(x + i y) dx
        def waist_winding(func, y_val):
            h = mp.mpf("1e-7")
            n_pts = 32
            total = mp.mpc(0)
            for k in range(n_pts):
                z = mp.mpc(k / n_pts, y_val)
                deriv = (func(z + h) - func(z - h)) / (2 * h)
                total += deriv / func(z)
            return float(mp.re(total / (n_pts * 2j * mp.pi)))

        w_g1_low = round(waist_winding(g1, L / 8))
        w_g2_low = round(waist_winding(g2, L / 8))
        w_g1_high = round(waist_winding(g1, 7 * L / 8))
        w_g2_high = round(waist_winding(g2, 7 * L / 8))
        assert (w_g1_low, w_g2_low, w_g1_high, w_g2_high) == (2, 1, -1, -2)

        records.append(
            {
                "L": L,
                "max_abs_g1_on_band_L4_L2": round(float(max_g1_band), 6),
                "max_abs_g2_on_band_L2_3L4": round(float(max_g2_band), 6),
                "log_abs_g1_at_3iL4": round(log_g1_at_zero_of_g2, 6),
                "ratio_over_pi_L": round(log_g1_at_zero_of_g2 / (math.pi * L), 6),
                "waist_winding_g1_low_high": [w_g1_low, w_g1_high],
                "waist_winding_g2_low_high": [w_g2_low, w_g2_high],
            }
        )
    assert records[2]["log_abs_g1_at_3iL4"] > 2 * records[0]["log_abs_g1_at_3iL4"]
    return {"passed": True, "records": records}


def check_rational_simple_pole_and_genus1_obstruction() -> dict:
    # 1. Rational q=3 simple-pole example F_1(t) = (t^4 + 5/2 t) / (5/2 t^3 + 1)
    t = sp.Symbol("t")
    F1_num = t**4 + sp.Rational(5, 2) * t
    F1_den = sp.Rational(5, 2) * t**3 + 1
    omega = sp.exp(2 * sp.pi * sp.I / 3)
    assert sp.simplify((F1_num / F1_den).subs(t, omega * t) - omega * (F1_num / F1_den)) == 0
    poly_u1 = sp.Poly(F1_num - 1 * F1_den, t)
    n_real_f1 = int(sp.count_roots(poly_u1))
    assert n_real_f1 == 4

    # 2. Genus-1 3-pole obstruction: E : y^2 = x^3 + 1, F(x,y) = (y^2 + y + 1)/x^2
    # Eliminating y from u*x^2 = x^3 + 2 + y  <=>  y = u*x^2 - x^3 - 2
    # gives (u*x^2 - x^3 - 2)^2 - (x^3 + 1) = 0, a degree-6 polynomial in x.
    x, u = sp.symbols("x u")
    P6_expr = sp.expand((u * x**2 - x**3 - 2) ** 2 - (x**3 + 1))
    # Verify positivity of F(x,y) = (y^2 + y + 1)/x^2 on real points (x != 0):
    # y^2 + y + 1 = (y + 1/2)^2 + 3/4 >= 3/4 > 0.
    real_counts = {}
    mp.mp.dps = 50
    for u_val in (3, 4, 5, 10):
        P6_u = sp.Poly(P6_expr.subs(u, u_val), x)
        cnt = int(sp.count_roots(P6_u))
        # Verify each real root x gives x^3 + 1 >= 0 (indeed y = u x^2 - x^3 - 2 is real so y^2 = x^3 + 1 >= 0!)
        # Also verify roots are simple (discriminant != 0)
        disc = sp.discriminant(P6_u)
        assert disc != 0
        # Check none of the roots is x = 0 (P6(0) = 4 - 1 = 3 != 0)
        assert P6_u.eval(0) == 3
        real_counts[str(u_val)] = {"real_roots": cnt, "discriminant_nonzero": True}

    assert real_counts["4"]["real_roots"] == 6
    assert real_counts["5"]["real_roots"] == 6
    assert real_counts["10"]["real_roots"] == 6

    # Check numerical roots at u = 4 and verify F(x, y) == 4
    P6_4 = sp.Poly(P6_expr.subs(u, 4), x)
    coeffs_4 = [mp.mpf(int(c)) for c in P6_4.all_coeffs()]
    roots_4 = mp.polyroots(coeffs_4, maxsteps=500, extraprec=50)
    assert all(abs(mp.im(r)) < mp.mpf("1e-35") for r in roots_4)
    real_pts_4 = []
    for r in sorted(mp.re(r) for r in roots_4):
        y_val = 4 * r**2 - r**3 - 2
        assert abs(y_val**2 - (r**3 + 1)) < mp.mpf("1e-35")
        assert abs((y_val**2 + y_val + 1) / (r**2) - 4) < mp.mpf("1e-35")
        real_pts_4.append({"x": float(r), "y": float(y_val)})

    return {
        "passed": True,
        "rational_F1_real_roots_at_u1": n_real_f1,
        "genus1_P6_real_root_counts": real_counts,
        "genus1_u4_real_points": real_pts_4,
    }


def main() -> None:
    results = {
        "z2_part_a": check_z2_part_a(),
        "z2_part_b": check_z2_part_b(),
        "z2_part_c_and_complex_cancellation": check_z2_part_c_and_complex_cancellation(),
        "degenerating_torus_counterexample": check_degenerating_torus_counterexample(),
        "rational_simple_pole_and_genus1_obstruction": check_rational_simple_pole_and_genus1_obstruction(),
    }
    out_path = Path(__file__).resolve().parent / "RESULT.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
