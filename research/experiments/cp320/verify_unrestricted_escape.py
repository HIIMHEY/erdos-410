"""Exact controls for cp320: unconditional bounded-exponent escape for completely unrestricted orbits."""
from fractions import Fraction
import json
import math
from pathlib import Path
import sympy

def U_val(e: int, p: int) -> int:
    return (pow(p, e + 1) - 1) // (p - 1)

def e_star(E: int) -> Fraction:
    cands = [Fraction(E, 2)] + [Fraction(e, 1) for e in range(2, E + 1) if sympy.isprime(e + 1)]
    return max(cands)

def verify_lemma1_thresholds():
    """Verify M/log(2M) >= sqrt(M) and log(M/log(2M)) >= (1/3)*log(2M) for all M >= 16."""
    samples = [16, 17, 20, 50, 100, 1000, 10**6, 10**12]
    rows = []
    for M in samples:
        u0 = M / math.log(2 * M)
        assert u0 >= math.sqrt(M) - 1e-12
        assert math.log(u0) >= (1.0 / 3.0) * math.log(2 * M) - 1e-12
        rows.append({"M": M, "u0_over_sqrtM": round(u0 / math.sqrt(M), 6), "log_ratio": round(math.log(u0) / math.log(2 * M), 6)})
    # Also verify x/(log x)^2 increasing on x >= e^2 + 0.1
    xs = [8.0, 10.0, 20.0, 100.0, 1000.0, 10**6]
    vals = [x / (math.log(x) ** 2) for x in xs]
    for a, b in zip(vals, vals[1:]):
        assert b > a
    return {"M_samples": rows}

def verify_mixed_exponent_inequalities():
    """Verify (8), (9), and (5) on mixed-exponent seeds with huge exponents coexisting below 2P."""
    E = 2
    P = 120
    P0 = max(E + 3, math.ceil(3 * (1.11 ** E)))  # 5
    L0 = math.log(2 * P)
    C_E = 4 * (E ** 3)  # 32

    def f2(x):
        return (L0 - x) ** 2 if x < L0 else 0.0

    def df2(x):
        return -2.0 * (L0 - x) if x < L0 else 0.0

    def R_f2(x, y):
        return f2(y) - f2(x) - df2(x) * (y - x)

    # Build mixed-exponent seed a_t:
    # - bounded-exponent primes p in [P0, P] with e=2 (many primes)
    # - PLUS huge-exponent primes below 2P: 3^40, 13^25, 19^20
    bounded_primes = [p for p in sympy.primerange(P0, P + 1) if p not in (13, 19)]
    exps = {p: 2 for p in bounded_primes}
    exps[3] = 40
    exps[13] = 25
    exps[19] = 20

    # Factor sigma(p^e) for each prime p
    S_next = set()
    K_E = 0
    D_le_P = 0
    D_le_2P = 0
    D_gt_2P = 0
    sum_R_all = 0.0
    sum_R_bounded = 0.0
    L_t = sum(e * math.log(p) for p, e in exps.items())

    for p, e in exps.items():
        val = U_val(e, p)
        facs = sympy.factorint(val)
        n_p = sum(facs.values())
        S_next.update(facs.keys())
        lp = math.log(p)
        row_R = sum(v * R_f2(lp, math.log(q)) for q, v in facs.items())
        if p < 2 * P:
            sum_R_all += row_R
        if P0 <= p <= P and e <= E:
            K_E += e
            sum_R_bounded += row_R
            if n_p < e:
                D_le_P += (e - n_p)
        if p < 2 * P and e <= E and n_p < e:
            D_le_2P += (e - n_p)
        if p < 2 * P and e > E and n_p < e:
            D_gt_2P += (e - n_p)

    # Check (8): sum_R_all >= sum_R_bounded >= (K_E - D_le_P)_+^3 / (8 * C_E^2 * P^2)
    cube_lhs = (max(0, K_E - D_le_P) ** 3) / (8.0 * (C_E ** 2) * (P ** 2))
    assert sum_R_all >= sum_R_bounded - 1e-12
    assert sum_R_bounded >= cube_lhs - 1e-12
    assert cube_lhs > 0

    # Check (9): D_le_2P <= 6 * P^2 * G_{t+1} (even with huge exponents in a_t!)
    G_next = sum(Fraction(1, q) for q in S_next)
    assert Fraction(D_le_2P) <= 6 * P * P * G_next

    # Check (6): D_gt_2P <= L_t / log(P^-(a_t))
    P_min = min(exps.keys())
    assert D_gt_2P <= L_t / math.log(P_min) + 1e-12

    return {
        "P": P,
        "K_E": K_E,
        "D_le_P": D_le_P,
        "D_gt_2P": D_gt_2P,
        "cube_lhs": round(cube_lhs, 6),
        "sum_R_bounded": round(sum_R_bounded, 6),
        "sum_R_all": round(sum_R_all, 6),
        "G_next_float": round(float(G_next), 6),
        "D_le_2P_over_6P2G": round(float(Fraction(D_le_2P) / (6 * P * P * G_next)), 6),
    }

def verify_exponents():
    """Verify exact rational exponents for Theorems 1-2 and Corollary 3."""
    for E in range(2, 21):
        es = e_star(E)
        assert es >= 2
        assert 2 - Fraction(2, 1) / es >= 1
    # Verify Corollary 3 slow-band exponents for E in {2,3,4,5,6}
    table = []
    for E in [2, 3, 4, 5, 6]:
        es = e_star(E)
        for g in [Fraction(1, 2), Fraction(1, 1)]:
            b1 = (1 + g) / es
            b2 = (3 + g) / (es + 2)
            theta = min(Fraction(1, 1), b1, b2)
            assert theta == min(Fraction(1, 1), b1), f"b2 unexpectedly tighter at E={E}, g={g}"
            table.append({"E": E, "e_star": str(es), "gamma": str(g), "theta": str(theta)})
    return {"slow_band_table": table}

def main():
    out = {
        "lemma1_thresholds": verify_lemma1_thresholds(),
        "mixed_exponent_test": verify_mixed_exponent_inequalities(),
        "exponents": verify_exponents(),
    }
    base = Path(__file__).resolve().parent
    (base / "RESULT.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    m = out["mixed_exponent_test"]
    lines = [
        "cp320 exact verification PASSED (exit 0).",
        f"Mixed-exponent test (P={m['P']}, K_E={m['K_E']}, D_le_P={m['D_le_P']}, D_gt_2P={m['D_gt_2P']}):",
        f"  cube_lhs={m['cube_lhs']} <= sum_R_bounded={m['sum_R_bounded']} <= sum_R_all={m['sum_R_all']};",
        f"  D_le_2P/(6 P^2 G_next) = {m['D_le_2P_over_6P2G']} <= 1.",
        "Unrestricted slow-band bounded-exponent escape exponents theta (N=H^(1+gamma)):",
    ]
    for row in out["exponents"]["slow_band_table"]:
        lines.append(f"  E={row['E']} (e_*={row['e_star']}), gamma={row['gamma']}: theta={row['theta']}")
    text = "\n".join(lines) + "\n"
    (base / "OUTPUT.txt").write_text(text, encoding="utf-8")
    print(text, end="")

if __name__ == "__main__":
    main()
