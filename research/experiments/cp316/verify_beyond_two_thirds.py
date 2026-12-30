"""Exact rational and arithmetic controls for cp316:
Breaking the L^(2/3) transfer wall all the way to L^(1 - delta) outside the
static in-degree <= 1 super-Wieferich graph G_{CL, Q}, and extending cp310's
Heavy-Light rigidity and static exponent locking up to X = (2H)^(1 - delta)
on slow bands N = H^(1 + gamma).
"""
from __future__ import annotations

import json
import math
from fractions import Fraction as F
from pathlib import Path


def check_shallow_valuation_cap() -> dict:
    # For q > R_0 = sqrt(L log L)/loglog L > sqrt(C L) (for large L):
    #   q^4 > (C L)^2, so q^nu <= (C L)^2 forces nu <= 3 ALWAYS!
    # For q > (C L)^(2/3):
    #   q^3 > (C L)^2, so q^nu <= (C L)^2 forces nu <= 2 ALWAYS!
    # For general q > L^(1/2) (with L > C^4): nu <= 4.
    caps = []
    for C in (1, 10, 100):
        L = max(10**6, C ** 6 + 10)
        R0 = math.sqrt(L * math.log(L)) / math.log(math.log(L))
        # Check q > sqrt(C*L) => nu <= 3
        q1 = max(R0, math.sqrt(C * L)) * 1.0001
        nu1 = 1
        while q1 ** (nu1 + 1) <= (C * L) ** 2:
            nu1 += 1
        assert nu1 <= 3
        # Check q > (C*L)^(2/3) => nu <= 2
        q2 = ((C * L) ** (2 / 3)) * 1.0001
        nu2 = 1
        while q2 ** (nu2 + 1) <= (C * L) ** 2:
            nu2 += 1
        assert nu2 <= 2
        # Check q > L^(1/2) with L > C^4 => nu <= 4
        q3 = math.sqrt(L) * 1.0001
        nu3 = 1
        while q3 ** (nu3 + 1) <= (C * L) ** 2:
            nu3 += 1
        assert nu3 <= 4
        caps.append({
            "C": C,
            "L": L,
            "nu_cap_above_R0": nu1,
            "nu_cap_above_CL_2_3": nu2,
            "nu_cap_above_L_1_2": nu3,
        })
    return {"shallow_nu_caps": caps}


def check_exact_exponents() -> dict:
    # 1. Verify exact matching of high-val (h <= q^(2/3)) and Branch 2 (Shkredov L^inf) at gamma = 2/3:
    #    - Branch 2: beta_single(gamma) = 3/7 + 6*gamma/7
    #    - High-val (h <= q^(2/3)): beta_hv(gamma) = 3/5 + 3*gamma/5
    #    - Range 2 (cp310 Lemma 2, all h): beta_r2(gamma) = 2/3 + 2*gamma/3
    #    - cp305 (8): beta_305(gamma) = 1/2 + gamma/2
    assert F(3, 7) + F(6, 7) * F(2, 3) == F(1, 1)
    assert F(3, 5) + F(3, 5) * F(2, 3) == F(1, 1)
    assert F(2, 3) + F(2, 3) * F(1, 2) == F(1, 1)

    # Check ordering for all gamma in (1/5, 2/3):
    #   beta_305 < beta_single < beta_hv < beta_r2
    table = []
    for num, den in ((1, 5), (1, 4), (5, 18), (1, 3), (2, 5), (1, 2), (3, 5), (2, 3), (3, 4)):
        g = F(num, den)
        b305 = min(F(1, 1), F(1, 2) + g / 2)
        b_single = min(F(1, 1), max(F(1, 2) + g / 2, F(3, 7) + F(6, 7) * g))
        b_hv = min(F(1, 1), F(3, 5) + F(3, 5) * g)
        b_r2 = min(F(1, 1), F(2, 3) + F(2, 3) * g)
        assert b_single <= b_hv <= b_r2
        if F(1, 5) < g < F(1, 1):
            assert b_single > b305
        table.append({
            "gamma": str(g),
            "cp305_beta": str(b305),
            "cp316_beta": str(b_single),
            "highval_2_3_ceiling": str(b_hv),
            "range2_all_h_ceiling": str(b_r2),
            "gain_over_cp305": str(b_single - b305),
        })

    # 2. Verify high-valuation exponent margin on Branch 2 for U <= L^(2/3):
    #    R^(5/3) * G^(1 - 1/s) <= L^(5/7) * U^(3/7 - 5*xi/3 + 1/s) <= L * U^(-5*xi/3 + 1/s)
    #    With s = ceil(4/xi), -5*xi/3 + 1/s <= -17*xi/12 < -xi
    for num, den in ((1, 10), (1, 20), (1, 50)):
        xi = F(num, den)
        s = int(math.ceil(4 / float(xi)))
        net_u_hv = F(-5, 3) * xi + F(1, s)
        assert net_u_hv < -xi

    # 3. Verify Range 2 (cp310 Lemma 2) exponent margin on Branch 2 for U <= L^(2/3):
    #    R^(3/2) * G <= L^(9/14) * U^(2/7 - 3*xi/2) <= L^(9/14 + 4/21) * U^(-3*xi/2) = L^(5/6) * U^(-3*xi/2)
    assert F(9, 14) + F(2, 7) * F(2, 3) == F(5, 6)

    # 4. Verify singular error margin in cp316 Lemma 1 for Q <= L^(1 - delta) and xi < delta:
    #    -delta + xi/15 < -(14/15)*delta < 0
    for delta in (F(1, 4), F(1, 10), F(1, 100)):
        xi = delta / 2
        assert -delta + xi / 15 < F(-14, 15) * delta

    return {
        "phase_table": table,
        "gamma_hitting_1_cp316": "2/3",
        "gamma_hitting_1_cp305": "1",
        "range2_L_exponent_at_U_L_2_3": "5/6",
        "all_margins_verified": True,
    }


def main():
    report = {
        "shallow_valuation_caps": check_shallow_valuation_cap(),
        "exact_exponents": check_exact_exponents(),
    }
    out_json = Path(__file__).with_name("RESULT.json")
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="ascii")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
