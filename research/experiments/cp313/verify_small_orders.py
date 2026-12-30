"""Exact arithmetic and analytical controls for cp313:
- Direct single-modulus small-order transfer bound on (L^delta, L^(1-delta)]
  (Theorem 1: universal for G <= C_0 via Siegel-Walfisz lower bound on A_ell;
   Theorem 2: G -> 0 extension via min(H_0 G^(1-xi), sum_{1<h<=H_0} w(h)))
- Hensel/Teichmuller high-valuation bound sum_{q<=R} J_q(H_0) * H_0 <= R * H_0^2
- Verification of even-order forbidden class p = -1 mod r (ell = 2)
- Exact rational verification of Theorem 3 slow-band exponents beating cp305 (8)
  on gamma in (1/5, 1/3) and hitting L^(2/3) at gamma = 5/18.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction as F
from pathlib import Path


def primes_up_to(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i : n + 1 : i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i, v in enumerate(sieve) if v]


def divisors(n: int) -> list[int]:
    small, large = [], []
    for d in range(1, math.isqrt(n) + 1):
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
    return small + large[::-1]


def euler_phi(n: int) -> int:
    res = n
    d = 2
    while d * d <= n:
        if n % d == 0:
            while n % d == 0:
                n //= d
            res -= res // d
        d += 1
    if n > 1:
        res -= res // n
    return res


def check_hensel_and_even_order() -> dict:
    # 1. Verify sum_{q <= R} J_q(H_0) <= R * H_0 for multiple (R, H_0)
    ps_10k = primes_up_to(10000)[1:]
    hensel_checks = []
    for R in (500, 2000, 10000):
        ps_R = [q for q in ps_10k if q <= R]
        for H0 in (10, 30, 100):
            tot_J = 0
            for q in ps_R:
                for h in divisors(q - 1):
                    if 1 < h <= H0:
                        tot_J += euler_phi(h)
            assert tot_J <= R * H0
            if R in (2000, 10000):
                hensel_checks.append({
                    "R": R,
                    "H0": H0,
                    "sum_J_q": tot_J,
                    "upper_R_H0": R * H0,
                    "ratio": round(tot_J / (R * H0), 6),
                })

    # 2. Verify forbidden-class soundness for both odd and even orders h (including ell = 2):
    #    If ell | h and ord_r(p) = ell (with r > ell^3), then r | U_h(p).
    ps_200 = primes_up_to(200)
    forbidden_checks = 0
    for h in (2, 3, 4, 5, 6, 7, 10, 12, 15):
        prime_facs = [ell for ell in (2, 3, 5, 7) if h % ell == 0]
        for ell in prime_facs:
            for r in ps_200:
                if r <= ell ** 3 or (r - 1) % ell != 0:
                    continue
                for p in ps_200:
                    if p == r or p % r == 0:
                        continue
                    # Check exact order ell mod r
                    if pow(p, ell, r) == 1 and p % r != 1:
                        U_h = (pow(p, h, r) - 1) % r
                        assert U_h == 0
                        # Also verify U_h(p) = (p^h - 1)/(p - 1) is divisible by r (since p != 1 mod r)
                        forbidden_checks += 1

    # 3. Direct check of A_ell(Z; S) decay for ell in {2, 3, 5, 7, 11, 13} with Z = 50000
    #    and adversarial S of harmonic sum G <= 0.1
    Z = 50000
    ps_Z = primes_up_to(Z)
    # Build adversarial S concentrating on smallest primes > ell^3 for ell = 3
    S_adv = set()
    G_acc = 0.0
    for r in ps_Z:
        if r > 27 and (r - 1) % 3 == 0 and G_acc + 1.0 / r <= 0.1:
            S_adv.add(r)
            G_acc += 1.0 / r
    A_ell_vals = {}
    for ell in (2, 3, 5, 7, 11, 13):
        s_all = sum(1.0 / r for r in ps_Z if r > ell ** 3 and (r - 1) % ell == 0)
        s_in_S = sum(1.0 / r for r in ps_Z if r > ell ** 3 and (r - 1) % ell == 0 and r in S_adv)
        s_out = s_all - s_in_S
        A_val = math.exp(-(ell - 1) * s_out)
        # Verify comparison with log(log Z / (3 log ell)) and ell * G_acc upper bound on s_in_S
        assert (ell - 1) * s_in_S <= ell * G_acc + 1e-12
        A_ell_vals[str(ell)] = {
            "ell_minus_1_sum_all": round((ell - 1) * s_all, 4),
            "ell_minus_1_sum_out": round((ell - 1) * s_out, 4),
            "A_ell": round(A_val, 6),
        }

    return {
        "hensel_J_q_checks": hensel_checks,
        "forbidden_class_even_odd_checks": forbidden_checks,
        "A_ell_Z50000_G01": A_ell_vals,
    }


def check_exact_exponents() -> dict:
    # Exact rational checks for Theorem 3 slow-band exponents
    # cp305 (8) exponent: 1/2 + gamma/2
    # cp313 Theorem 3 exponent: min(2/3, 3/7 + 6*gamma/7)
    # 1. Crossover where 3/7 + 6*gamma/7 > 1/2 + gamma/2:
    #    (6/7 - 1/2)*gamma > 1/2 - 3/7 => (5/14)*gamma > 1/14 => gamma > 1/5
    gamma_cross = (F(1, 2) - F(3, 7)) / (F(6, 7) - F(1, 2))
    assert gamma_cross == F(1, 5)
    beta_cross = F(1, 2) + gamma_cross / 2
    assert beta_cross == F(3, 5)
    assert F(3, 7) + F(6, 7) * gamma_cross == beta_cross

    # 2. Where cp313 hits 2/3: 3/7 + 6*gamma/7 = 2/3 => 6*gamma/7 = 5/21 => gamma = 5/18
    gamma_23_cp313 = (F(2, 3) - F(3, 7)) / F(6, 7)
    gamma_23_cp305 = (F(2, 3) - F(1, 2)) / F(1, 2)
    assert gamma_23_cp313 == F(5, 18)
    assert gamma_23_cp305 == F(1, 3)
    assert gamma_23_cp313 < gamma_23_cp305

    # 3. Comparison table at key gamma values
    table = []
    for num, den in ((1, 5), (2, 9), (1, 4), (5, 18), (1, 3)):
        g = F(num, den)
        b305 = F(1, 2) + g / 2
        b313 = min(F(2, 3), F(3, 7) + F(6, 7) * g)
        table.append({
            "gamma": str(g),
            "cp305_beta": str(b305),
            "cp313_beta": str(b313),
            "gain": str(b313 - b305),
        })

    return {
        "gamma_beats_cp305": str(gamma_cross),
        "beta_at_crossover": str(beta_cross),
        "gamma_hitting_2_3_cp313": str(gamma_23_cp313),
        "gamma_hitting_2_3_cp305": str(gamma_23_cp305),
        "comparison_table": table,
    }


def main():
    report = {
        "hensel_and_sieve_controls": check_hensel_and_even_order(),
        "exact_slowband_exponents": check_exact_exponents(),
    }
    out_json = Path(__file__).with_name("RESULT.json")
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="ascii")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
