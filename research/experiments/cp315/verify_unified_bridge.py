"""Exact rational and numerical verification for cp315:
Unified slowdown bridge across exp((log L)^(1/4)) <= U <= L^(5/18),
closing the gap between cp314 (sub-polynomial Fejer transfer) and cp313 (power slowdowns),
reaching R_+ = sqrt(L) exp((c_*/100) b(L)) for ALL orders and ALL valuations,
and reaching min(L^(2/3-2eps), max(sqrt(L) U^(1/2-xi), L^(3/7) U^(6/7-xi))) for all
single copies (every order) and all high valuations with h <= q^(1/2+eps).
"""
from __future__ import annotations

import json
import math
from fractions import Fraction as F
from pathlib import Path


def check_sieved_exponents() -> dict:
    # Check exact net U-exponents in Branch 1 (L^4) and Branch 2 (L^inf)
    # Parameters: xi in (0, 1/4), s = ceil(4/xi), eps1 = xi/40 => sieve factor H^(4*eps1) = H^(xi/10)
    # H1 = U^(1 - xi), G <= U^(-1), A^(C_s) << U^(xi/10) for U >= exp(A^(1/4))
    branch1_checks = []
    branch2_checks = []
    for num, den in ((1, 5), (1, 10), (1, 20), (1, 50), (1, 100)):
        xi = F(num, den)
        s = int(math.ceil(4 / float(xi)))

        # Branch 1 (L^4): Q = sqrt(L) U^(1/2 - xi)
        # H-exponent in dyadic sum: -1/4 + xi/10 < -1/8 < 0
        h_exp1 = F(-1, 4) + xi / 10
        assert h_exp1 < F(-1, 8)
        # Net U-exponent: 2*(1/2 - xi) - (3/4)*(1 - 1/s) + (1 - xi)*(-1/4 + xi/10) + xi/10
        u_exp1 = 2 * (F(1, 2) - xi) - F(3, 4) * (1 - F(1, s)) + (1 - xi) * h_exp1 + xi / 10
        assert u_exp1 < -xi
        branch1_checks.append({
            "xi": str(xi),
            "s": s,
            "h_exp": str(h_exp1),
            "net_u_exp": str(u_exp1),
            "ratio_over_xi": round(float(u_exp1 / xi), 6),
        })

        # Branch 2 (L^inf): Q = L^(3/7) U^(6/7 - xi)
        # H-exponent: -1 + xi/10 (sieve) + xi/10 (4^omega log^(1/3)) + xi/20 (h/phi) = -1 + xi/4 < -1/2
        h_exp2 = F(-1, 1) + xi / 4
        assert h_exp2 < F(-1, 2)
        # Net U-exponent: (7/3)*(6/7 - xi) - (1 - 1/s) + (1 - xi)*(-1 + xi/4) + xi/10
        u_exp2 = F(7, 3) * (F(6, 7) - xi) - (1 - F(1, s)) + (1 - xi) * h_exp2 + xi / 10
        assert u_exp2 < -xi / 2
        branch2_checks.append({
            "xi": str(xi),
            "s": s,
            "h_exp": str(h_exp2),
            "net_u_exp": str(u_exp2),
            "ratio_over_xi": round(float(u_exp2 / xi), 6),
        })

    # Verify Q < sqrt(L) * h for BOTH branches when h > H1 = U^(1 - xi)
    # Branch 1: U^(1/2 - xi) < U^(1 - xi) = H1 < h (since 1/2 - xi < 1 - xi)
    # Branch 2: L^(3/7) U^(6/7 - xi) < L^(1/2) U^(1 - xi) = sqrt(L) * H1 < sqrt(L) * h (since 3/7 < 1/2 and 6/7 < 1)
    assert F(3, 7) < F(1, 2) and F(6, 7) < F(1, 1)

    # Verify Regime A threshold for reaching R_+ = sqrt(L) exp((c_*/100) b(L)):
    # Need sqrt(L) U^(1/2 - xi) >= R_+ => U >= exp((c_*/(50*(1 - 2*xi))) b(L))
    c_star = F(5, 519)
    r_plus_coeff = c_star / 100
    u_r_plus_coeff = c_star / 50
    assert r_plus_coeff == F(1, 10380)
    assert u_r_plus_coeff == F(1, 5190)

    # Verify seamless gluing at U = exp(A^(1/4)):
    # For cp314 we need log U = o(A^(1/3)): A^(1/4) / A^(1/3) = A^(-1/12) -> 0.
    # For cp315 we need log H1 = (1-xi)*A^(1/4) >> log A and A^(C_s) = o(exp((xi/10)*A^(1/4))): both hold!
    glue_gap = F(1, 3) - F(1, 4)
    assert glue_gap == F(1, 12)

    # Verify Branch 1 vs Branch 2 crossover: 1/2 + gamma/2 = 3/7 + 6*gamma/7 => gamma = 1/5
    gamma_cross = (F(1, 2) - F(3, 7)) / (F(6, 7) - F(1, 2))
    assert gamma_cross == F(1, 5)
    # Verify Branch 2 hits 2/3 at gamma = 5/18
    gamma_hit_23 = (F(2, 3) - F(3, 7)) / F(6, 7)
    assert gamma_hit_23 == F(5, 18)

    return {
        "branch1_L4_checks": branch1_checks,
        "branch2_Linf_checks": branch2_checks,
        "R_plus_b_coeff": str(r_plus_coeff),
        "U_for_R_plus_b_coeff": str(u_r_plus_coeff),
        "cp314_cp315_glue_exponent_margin": str(glue_gap),
        "branch_crossover_gamma": str(gamma_cross),
        "gamma_hitting_2_3": str(gamma_hit_23),
    }


def main():
    report = check_sieved_exponents()
    out_json = Path(__file__).with_name("RESULT.json")
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="ascii")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
