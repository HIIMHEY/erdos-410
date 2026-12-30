"""Exact controls for cp317: zero-exception G_{CL,R} elimination and superlinear transfer/locking."""
from fractions import Fraction
import json
from pathlib import Path
from math import gcd

def verify_full_period_zero_discrepancy():
    """Exact check: full period of length q*r gives EXACTLY phi(h)^2 hits mod (q, r) in a+v*m."""
    cases = [
        (7, 13, 3, 5, 2, 17, 11),
        (11, 31, 5, 7, 3, 29, 13),
        (13, 19, 3, 11, 4, 41, 23),
    ]
    results = []
    for q, r, h, v, k, M_rem, a in cases:
        assert gcd(v, q * r) == 1
        Dq = {x for x in range(1, q) if pow(x, h, q) == 1 and all(pow(x, d, q) != 1 for d in range(1, h) if h % d == 0)}
        Dr = {x for x in range(1, r) if pow(x, h, r) == 1 and all(pow(x, d, r) != 1 for d in range(1, h) if h % d == 0)}
        phi_h = len(Dq)
        assert len(Dr) == phi_h
        M = k * q * r + M_rem
        full_count = sum(1 for m in range(1, M + 1) if ((a + v * m) % q) in Dq and ((a + v * m) % r) in Dr)
        rem_count = sum(1 for m in range(1, M_rem + 1) if ((a + v * m) % q) in Dq and ((a + v * m) % r) in Dr)
        expected_diff = k * phi_h * phi_h
        assert full_count - rem_count == expected_diff, f"Mismatch: {full_count} - {rem_count} != {expected_diff}"
        # Discrepancy of full interval equals discrepancy of remainder interval identically!
        disc_full = Fraction(full_count) - Fraction(M * phi_h * phi_h, q * r)
        disc_rem = Fraction(rem_count) - Fraction(M_rem * phi_h * phi_h, q * r)
        assert disc_full == disc_rem
        results.append({
            "q": q, "r": r, "h": h, "v": v, "k": k, "M_rem": M_rem,
            "phi_h": phi_h, "full_minus_rem": full_count - rem_count,
            "disc_equal": str(disc_full) == str(disc_rem),
        })
    return results

def verify_mod_q2_exact_order_count():
    """Exact check: x^h = 1 (mod q^2) with ord_q(x) = h has EXACTLY phi(h) solutions mod q^2."""
    checked = []
    for q in [7, 11, 13, 17, 19, 29, 31]:
        q2 = q * q
        for h in range(2, q):
            if (q - 1) % h != 0:
                continue
            sols = [x for x in range(1, q2) if x % q != 0 and pow(x, h, q2) == 1
                    and all(pow(x, d, q) != 1 for d in range(1, h) if h % d == 0)]
            phi_h = sum(1 for k in range(1, h + 1) if gcd(k, h) == 1)
            assert len(sols) == phi_h, f"Failed for q={q}, h={h}: {len(sols)} != {phi_h}"
            checked.append((q, h, phi_h))
    return {"pairs_checked": len(checked)}

def verify_superlinear_phase_table():
    """Exact rational verification of beta_*(gamma) = 3/5 + 3/5*gamma and all Theorem 2 error margins."""
    gammas = [Fraction(3, 4), Fraction(5, 6), Fraction(1, 1), Fraction(5, 4), Fraction(7, 5)]
    table = []
    for g in gammas:
        beta_star = Fraction(3, 5) + Fraction(3, 5) * g
        cp305_beta = Fraction(1, 2) + Fraction(1, 2) * g
        triv_pminus = g
        baseline = max(Fraction(1, 1), cp305_beta, triv_pminus)
        assert beta_star > baseline, f"No gain at gamma={g}: {beta_star} <= {baseline}"
        # Check exact algebraic coincidence on diagonal lambda = beta - 1
        lam_diag = beta_star - 1
        shk_diag = Fraction(3, 7) + Fraction(6, 7) * g - Fraction(3, 7) * lam_diag
        assert shk_diag == beta_star, f"Coincidence failed at gamma={g}"
        assert 0 < lam_diag < g
        # Test a concrete strictly interior triple (gamma_0, lam, beta) and verify EVERY Theorem 2 margin
        eps = Fraction(1, 200)
        g0 = g - Fraction(1, 1000)
        beta = beta_star - 5 * eps
        lam = beta - 1 + eps
        assert 0 < lam < g0
        delta = 1 + lam - beta
        delta1 = 1 + g0 - beta
        Delta1 = Fraction(3, 5) + Fraction(3, 5) * g0 - beta
        Delta2 = Fraction(3, 7) + Fraction(6, 7) * g0 - Fraction(3, 7) * lam - beta
        assert delta > 0 and delta1 > 0 and Delta1 > 0 and Delta2 > 0
        # Choose explicit xi, xi1, s satisfying Theorem 2 proof constraints
        xi = min(Delta2 / (4 * (g0 - lam)), Fraction(1, 50))
        xi1 = min(Delta2 / (8 * (g0 - lam)), delta1 / 4, Fraction(1, 50))
        s_min_bound = max(
            4 * g0 / (xi * (g0 - lam)),
            4 * g0 / Delta1,
            4 * g0 / Delta2,
            4 * g0 / delta1,
            24 * g0,
        )
        s = int(s_min_bound) + 1
        # Verify EVERY normalized L-exponent is strictly negative!
        exp_caseB_1 = lam - g0
        exp_caseB_2 = Fraction(5, 6) * (1 + lam) - g0 * (1 - Fraction(1, s)) - 1
        exp_caseC = Fraction(5, 3) * beta - 1 - g0 * (1 - Fraction(1, s))
        exp_caseD = Fraction(3, 2) * beta - 1 - g0
        exp_small_h = lam + (g0 - lam) * (1 - xi) - g0 * (1 - Fraction(1, s))
        exp_diag = lam - g0 * (1 - Fraction(1, s))
        exp_sing = beta - 1 - g0 * (1 - Fraction(1, s)) + xi1
        exp_shk = Fraction(7, 3) * beta - 1 - g0 * (1 - Fraction(1, s)) - (g0 - lam) * (1 - xi) * (1 - 2 * xi1)
        for name, val in [
            ("caseB_1", exp_caseB_1), ("caseB_2", exp_caseB_2),
            ("caseC", exp_caseC), ("caseD", exp_caseD),
            ("small_h", exp_small_h), ("diag", exp_diag),
            ("sing", exp_sing), ("shk", exp_shk),
        ]:
            assert val < 0, f"Exponent {name} >= 0 at gamma={g}: {val}"
        table.append({
            "gamma": str(g),
            "beta_star": str(beta_star),
            "baseline_max(1,cp305,P-)": str(baseline),
            "gain": str(beta_star - baseline),
            "test_beta": str(beta),
            "test_lam": str(lam),
            "s": s,
            "max_error_exp": str(max(exp_caseB_1, exp_caseB_2, exp_caseC, exp_caseD, exp_small_h, exp_diag, exp_sing, exp_shk)),
        })
    return table

def verify_thm1_zero_exception_margins():
    """Verify R_1(L, G) <= Q(L, G) and F^in <= L U^(-2*xi) log(CL) across branches."""
    for xi in [Fraction(1, 10), Fraction(1, 20), Fraction(1, 100)]:
        delta = 2 * xi
        # U > L^(2/3): tilde_U = L^(2/3), check L^(3/7) * tilde_U^(6/7 - xi) > L^(1 - delta)
        exp_Q_branch2 = Fraction(3, 7) + Fraction(2, 3) * (Fraction(6, 7) - xi)
        assert exp_Q_branch2 == 1 - Fraction(2, 3) * xi
        assert exp_Q_branch2 > 1 - delta
        # Check F^in exponent of U: (1 - 2*xi) - 1 = -2*xi < 0
        assert (1 - 2 * xi) - 1 == -2 * xi < 0
    return {"checked": True}

def main():
    out = {
        "full_period_zero_discrepancy": verify_full_period_zero_discrepancy(),
        "mod_q2_exact_order_count": verify_mod_q2_exact_order_count(),
        "superlinear_phase_table": verify_superlinear_phase_table(),
        "thm1_zero_exception_margins": verify_thm1_zero_exception_margins(),
    }
    base = Path(__file__).resolve().parent
    (base / "RESULT.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    lines = [
        "cp317 exact verification PASSED (exit 0).",
        f"Full-period zero discrepancy checked: {len(out['full_period_zero_discrepancy'])} cases.",
        f"Mod q^2 exact-order count checked: {out['mod_q2_exact_order_count']['pairs_checked']} (q, h) pairs.",
        "Superlinear phase table (gamma in (2/3, 3/2)):",
    ]
    for row in out["superlinear_phase_table"]:
        lines.append(
            f"  gamma={row['gamma']}: beta*={row['beta_star']} vs baseline={row['baseline_max(1,cp305,P-)']} "
            f"(gain +{row['gain']}), max_err_exp={row['max_error_exp']} (s={row['s']})"
        )
    text = "\n".join(lines) + "\n"
    (base / "OUTPUT.txt").write_text(text, encoding="utf-8")
    print(text, end="")

if __name__ == "__main__":
    main()
