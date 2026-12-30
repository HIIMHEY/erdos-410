"""Exact controls for cp319: G_{t+1}-telescoping elimination of local deficits D_t^-(2P)."""
from fractions import Fraction
import json
import math
from pathlib import Path
import sympy

def U_val(e: int, p: int) -> int:
    return (pow(p, e + 1) - 1) // (p - 1)

def is_prime(n: int) -> bool:
    return sympy.isprime(n)

def e_star(E: int) -> Fraction:
    cands = [Fraction(E, 2)] + [Fraction(e, 1) for e in range(2, E + 1) if is_prime(e + 1)]
    return max(cands)

def verify_e_star_and_composite_U():
    """Verify composite e+1 always gives composite U_{e+1}(p) and compute e_*(E) for E=2..9."""
    estars = {E: str(e_star(E)) for E in range(2, 10)}
    assert [int(e_star(E)) for E in range(2, 10)] == [2, 2, 4, 4, 6, 6, 6, 6]
    primes = list(sympy.primerange(2, 500))
    for e in [3, 5, 7, 8, 9]:  # e+1 in {4, 6, 8, 9, 10}
        assert not is_prime(e + 1)
        for p in primes:
            val = U_val(e, p)
            assert not is_prime(val), f"Unexpected prime U_{e+1}({p})"
    return {"e_star_table": estars, "composite_checks_primes": len(primes)}

def verify_quadratic_spacing_and_deficit_bound():
    """Verify |p - q| >= sqrt(q) - 1 for all q | (p^2+p+1) (p <= 2000) and Lemma 1 (9)."""
    primes = list(sympy.primerange(2, 2000))
    min_margin = 1e9
    checked_edges = 0
    quad_prime_p = []
    for p in primes:
        val = p * p + p + 1
        facs = sympy.factorint(val)
        if sum(facs.values()) == 1:
            quad_prime_p.append(p)
        for q in facs:
            margin = abs(p - q) - (math.sqrt(q) - 1.0)
            assert margin >= -1e-12, f"Spacing failed at p={p}, q={q}: margin={margin}"
            min_margin = min(min_margin, margin)
            checked_edges += 1

    # Test Lemma 1 (9) on pure-quadratic seed built from prime-valued p^2+p+1 up to 2P
    P = 200
    chosen = [p for p in quad_prime_p if p < 2 * P]
    # a = prod p^2, b = sigma(a) = prod (p^2+p+1)
    S = {p * p + p + 1 for p in chosen}
    G = sum(Fraction(1, q) for q in S)
    D_minus = len(chosen)
    assert Fraction(D_minus) <= 6 * P * P * G
    # Test mixed E=4 seed with both n_p=1 (U_5(p) prime) and n_p=2,3 (U_5(p) composite deficient)
    P4 = 100
    e4_primes = list(sympy.primerange(3, 2 * P4))
    S4 = set()
    D4 = 0
    for p in e4_primes:
        facs = sympy.factorint(U_val(4, p))
        n_p = sum(facs.values())
        S4.update(facs.keys())
        if n_p < 4:
            D4 += 4 - n_p
    G4 = sum(Fraction(1, q) for q in S4)
    C1_4 = 2 * (4 ** 2) * (2 ** 4) + 3 * (4 ** 3) * (2 ** 2)
    assert Fraction(D4) <= C1_4 * (P4 ** 4) * G4

    # Verify exact telescoping inequality log(sigma(b)/b) >= 2*log(3/2)*G on sample b
    c_tel = 2.0 * math.log(1.5)
    for b in [6, 15, 105, 3 * 5 * 7 * 11, 7 * 13 * 19 * 31, (7 ** 2) * (13 ** 4)]:
        sig_b = int(sympy.divisor_sigma(b, 1))
        lhs = math.log(sig_b / b)
        rhs = c_tel * sum(1.0 / q for q in sympy.factorint(b))
        assert lhs >= rhs - 1e-12
    return {
        "checked_quadratic_edges": checked_edges,
        "min_spacing_margin": round(min_margin, 6),
        "E2_test_D_minus": D_minus,
        "E2_ratio_over_6P2G": round(float(Fraction(D_minus) / (6 * P * P * G)), 6),
        "E4_test_D_minus": D4,
        "E4_ratio_over_bound": round(float(Fraction(D4) / (C1_4 * (P4 ** 4) * G4)), 9),
    }

def verify_exponents_and_real_weight_cycle():
    """Verify Corollary 2-3 rational exponents and width-2 pure-quadratic real-weight 2-cycle."""
    # Corollary 2: check e_*(E) >= 2 => 2/e_*(E) - 1 <= 0
    for E in range(2, 10):
        es = e_star(E)
        assert Fraction(2, 1) / es - 1 <= 0

    # Corollary 3: for gamma in (0, 1], check min(1/2 + gamma/2, 3/4 + gamma/4) == 1/2 + gamma/2
    for g in [Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1, 1)]:
        assert min(Fraction(1, 2) + g / 2, Fraction(3, 4) + g / 4) == Fraction(1, 2) + g / 2

    # Width-2 pure-quadratic real-weight 2-cycle: p1(1), p2(3) <-> q1(2), q2(2)
    # Even step: p1^2 (log 2*1=2) -> q1 (log 2, n=1); p2^2 (log 2*3=6) -> q1 q2^2 (log 2+2+2=6, n=3)
    # Odd step:  q1^2 (log 4) -> p1 p2 (log 1+3=4, n=2); q2^2 (log 4) -> p1 p2 (log 1+3=4, n=2)
    mass_even = 2 * 1 + 2 * 3
    mass_odd = 2 * 2 + 2 * 2
    assert mass_even == mass_odd == 8
    # f_2(x) = (L0 - x)^2 with L0 = 4: check middle term sum (n_p - 2)(L0^2 - x^2) on even step
    L0 = 4
    mid_even = (1 - 2) * (L0**2 - 1**2) + (3 - 2) * (L0**2 - 3**2)
    assert mid_even == -15 + 7 == -8 < 0
    # Total Phi_{f_2} on even vs odd step
    phi_even = 2 * (L0 - 1)**2 + 2 * (L0 - 3)**2
    phi_odd = 2 * (L0 - 2)**2 + 2 * (L0 - 2)**2
    assert phi_even == 20 and phi_odd == 16
    # Check exact balance: phi_odd - phi_even = R_even + mid_even
    R_even = (2 - 1)**2 + 3 * (2 - 3)**2
    assert R_even + mid_even == phi_odd - phi_even == -4
    R_odd = 2 * ((1 - 2)**2 + (3 - 2)**2)
    assert R_odd == phi_even - phi_odd == 4
    return {
        "cycle_mass": mass_even,
        "mid_even_f2": mid_even,
        "R_even": R_even,
        "R_odd": R_odd,
        "two_step_net_phi": (phi_odd - phi_even) + (phi_even - phi_odd),
    }

def main():
    out = {
        "e_star_and_composite_U": verify_e_star_and_composite_U(),
        "quadratic_spacing_and_deficit_bound": verify_quadratic_spacing_and_deficit_bound(),
        "exponents_and_real_weight_cycle": verify_exponents_and_real_weight_cycle(),
    }
    base = Path(__file__).resolve().parent
    (base / "RESULT.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    lines = [
        "cp319 exact verification PASSED (exit 0).",
        f"e_*(2..9) = {out['e_star_and_composite_U']['e_star_table']}; composite U_{{e+1}} verified over {out['e_star_and_composite_U']['composite_checks_primes']} primes.",
        f"Quadratic spacing |p-q| >= sqrt(q)-1 verified over {out['quadratic_spacing_and_deficit_bound']['checked_quadratic_edges']} edges (min margin {out['quadratic_spacing_and_deficit_bound']['min_spacing_margin']}).",
        f"Deficit bound ratios: E=2 ratio={out['quadratic_spacing_and_deficit_bound']['E2_ratio_over_6P2G']} (D^-={out['quadratic_spacing_and_deficit_bound']['E2_test_D_minus']}), E=4 ratio={out['quadratic_spacing_and_deficit_bound']['E4_ratio_over_bound']} (D^-={out['quadratic_spacing_and_deficit_bound']['E4_test_D_minus']}).",
        f"Width-2 real-weight 2-cycle: mid_even_f2={out['exponents_and_real_weight_cycle']['mid_even_f2']}, R_even={out['exponents_and_real_weight_cycle']['R_even']}, R_odd={out['exponents_and_real_weight_cycle']['R_odd']}, 2-step net={out['exponents_and_real_weight_cycle']['two_step_net_phi']}.",
    ]
    text = "\n".join(lines) + "\n"
    (base / "OUTPUT.txt").write_text(text, encoding="utf-8")
    print(text, end="")

if __name__ == "__main__":
    main()
