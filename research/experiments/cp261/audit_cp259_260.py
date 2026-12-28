"""Exact verification script for the independent audit of cp259 and cp260 (cp261)."""
import json
import hashlib
from pathlib import Path
import sympy as sp


def check_split_at_infinity_asymptotic():
    p = sp.Symbol("p", positive=True)
    y = sp.Symbol("y", positive=True)  # y = 1/p
    F = lambda x: x**2 + x + 1
    G = lambda x: x**4 + x**3 + x**2 + x + 1

    # Express log F(p-1) - c * log F(G(p)) as series in y = 1/p
    # F(p-1) = p^2 * (1 - y + y^2)
    # G(p)   = p^4 * (1 + y + y^2 + y^3 + y^4)
    # F(G(p))= G(p)^2 * (1 + 1/G(p) + 1/G(p)^2)
    f_pm1_unit = 1 - y + y**2
    g_p_unit = 1 + y + y**2 + y**3 + y**4
    fg_unit = g_p_unit**2 * (1 + y**4 / g_p_unit + y**8 / g_p_unit**2)

    s_pm1 = sp.series(sp.log(f_pm1_unit), y, 0, 4).removeO()
    s_fg = sp.series(sp.log(fg_unit), y, 0, 4).removeO()

    # Claimed coefficient in cp259/SPLIT_AT_INFINITY.md line 32: c = 1/2
    # Actual log p coefficient: 2 - (1/2)*8 = -2 != 0!
    logp_coeff_half = 2 - sp.Rational(1, 2) * 8
    assert logp_coeff_half == -2

    # Corrected coefficient matching 2*a_i + b_i/2 = 0: c = 1/4
    logp_coeff_quarter = 2 - sp.Rational(1, 4) * 8
    assert logp_coeff_quarter == 0
    corrected_series = sp.expand(s_pm1 - sp.Rational(1, 4) * s_fg)
    assert corrected_series.coeff(y, 1) == sp.Rational(-3, 2)
    assert corrected_series.coeff(y, 2) == sp.Rational(1, 4)

    # Also check polynomial identity F(G(p)) = F(p-1) * J(p)
    J = p**6 + 3*p**5 + 5*p**4 + 6*p**3 + 7*p**2 + 6*p + 3
    assert sp.expand(F(G(p)) - F(p - 1) * J) == 0

    return {
        "logp_coeff_with_half": str(logp_coeff_half),
        "logp_coeff_with_quarter": str(logp_coeff_quarter),
        "corrected_series_in_1_over_p": str(corrected_series),
        "leading_coeff_1_over_p": str(corrected_series.coeff(y, 1)),
    }


def check_weighted_germs_countermodel():
    # Exact symbolic countermodel to cp260/WEIGHTED_GERMS.md intro lines 11-13
    # (which claims integer limiting fractions l_ti = S * u_ti alone imply x_t -> 0 by cp257 §3).
    e = sp.Matrix([4, 4])
    M = sp.Matrix([[3, 1], [1, 3]])
    E = sp.diag(4, 4)
    F = E.inv() * M  # column-stochastic since e=(4,4): F = (1/4)[[3,1],[1,3]]
    assert M.det() == 8  # square invertible
    assert list(M.T * sp.Matrix([1, 1])) == [4, 4]  # column sums match e
    assert list(F.T * sp.Matrix([1, 1])) == [1, 1]  # column-stochastic

    L0 = sp.Symbol("L0", positive=True)
    k = sp.Symbol("k", integer=True, nonnegative=True)
    h_k = sp.Matrix([L0 / 2 + 2**k, L0 / 2 - 2**k])
    h_kp1 = sp.Matrix([L0 / 2 + 2**(k + 1), L0 / 2 - 2**(k + 1)])
    assert sp.simplify(F * h_kp1 - h_k) == sp.Matrix([0, 0])

    # Numerical check along growing N with L0 = sqrt(N), B = floor((1/4) log2 L0)
    samples = []
    for log2_N in (40, 80, 160):
        log2_L0 = log2_N // 2
        B = log2_L0 // 4
        # At midpoint k = B // 2 of any block:
        k_mid = B // 2
        # x_{t,1} = (h_{k,1} - L0/2)/4 = 2^{k_mid - 2}, while s_{t,1} - 1/2 = 2^{k_mid}/L0
        samples.append({
            "log2_N": log2_N,
            "log2_L0": log2_L0,
            "block_len_B": B,
            "reset_density_upper": f"1/{B + 1}",
            "log2_x1_at_midpoint": k_mid - 2,
            "log2_share_error_max": B - log2_L0,
        })
    return {
        "matrix_M": [[3, 1], [1, 3]],
        "det_M": int(M.det()),
        "exact_transport_Fh_eq_h": True,
        "S": 8,
        "l_weights": [1, 1],
        "asymptotic_samples": samples,
    }


def check_split_frequency_constants():
    c = sp.Rational(49, 40)
    # Good (R_t <= B_{t+1}): P_{t+1} >= (3/2) B_t + c R_t vs (6/5)(R_t + c B_t)
    assert c > sp.Rational(6, 5)
    assert sp.Rational(3, 2) > sp.Rational(6, 5) * c
    # Bad (R_t > B_{t+1}): P_{t+1} >= (3/2) B_t + (c/4) R_t vs (c/4)(R_t + c B_t)
    assert sp.Rational(3, 2) > (c / 4) * c
    return {"c": str(c), "good_ratio": "6/5", "bad_ratio": str(c / 4), "verified": True}


def check_minimum_C_bounds():
    # Verify C = 1/e_v - (1 + P)/e_t lies strictly in (-1, 1) for all e_t, e_v >= 2, P in [0, 1]
    # Max: P=0, e_v=2, e_t->inf => 1/2 < 1.
    # Min: P=1, e_t=2, e_v->inf => -1, strictly > -1 since 1/e_v > 0.
    for e_t in (2, 4, 6, 100):
        for e_v in (2, 4, 6, 100):
            for P in (sp.Rational(0), sp.Rational(1, 2), sp.Rational(1)):
                val = sp.Rational(1, e_v) - (1 + P) / e_t
                assert -1 < val < 1
    return {"strict_interval_verified": True}


def hash_audited_files():
    base = Path("research/notes")
    targets = [
        "cp259/PRIVATE_PATHS.md",
        "cp259/SEVERAL_ANGLES.md",
        "cp259/OMITTED_FACTORS.md",
        "cp259/SPLIT_AT_INFINITY.md",
        "cp260/TORUS.md",
        "cp260/CONTRACTION.md",
        "cp260/WEIGHTED_GERMS.md",
        "cp260/MINIMUM.md",
        "cp261_draft/GEMINI_PROMPT.md",
        "cp261_draft/SINGULAR.md",
    ]
    out = {}
    for rel in targets:
        data = (base / rel).read_bytes()
        out[rel] = hashlib.sha256(data).hexdigest()
    return out


def main():
    res = {
        "split_at_infinity": check_split_at_infinity_asymptotic(),
        "weighted_germs_countermodel": check_weighted_germs_countermodel(),
        "split_frequency_constants": check_split_frequency_constants(),
        "minimum_C_bounds": check_minimum_C_bounds(),
        "audited_file_sha256": hash_audited_files(),
    }
    out_path = Path("research/experiments/cp261/RESULT.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
