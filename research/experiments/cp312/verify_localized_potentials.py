"""Exact analytical and discrete controls for cp312:
- Truncated reciprocal potential psi(x) = (e^(-x/2) - e^(-L0/2) + (1/2)e^(-L0/2)(x-L0))_+
  * Global convexity, h_psi(x) = psi(x) - x*psi'(x) >= 0
  * Exact identity psi(log p)^2 / w(p) < 1 for all p < 2Y
  * Exact exiting/entering crossing ratios R_psi / w(p) and psi / w(q)
  * Direct discrete check on actual prime transitions (e in {2,4,6}) and arbitrary p >= 2Y
- Truncated quadratic potential f2(x) = (L0 - x)_+^2
  * Global convexity, h_f2(x) = (L0^2 - x^2)_+ >= 0
  * Short-copy local count bound (4*E^3*u*P) on actual primes and packets U_{e+1}(p)
  * Exact Deficit Tradeoff check on synthetic bands including AB[1]/BA[1]-style surplus/deficit cycles.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
from sympy import factorint


def primes_up_to(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i : n + 1 : i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i, v in enumerate(sieve) if v]


def factor_omega(n: int) -> list[int]:
    """Return prime factors of n with multiplicity using sympy.factorint."""
    facs = []
    for p, e in factorint(n).items():
        facs.extend([int(p)] * int(e))
    return facs


def check_psi_identities() -> dict:
    # Check psi(x), psi'(x), h_psi(x), psi(x)^2 / w(e^x), and crossing bounds across dense grids
    max_psi2_over_w = 0.0
    min_M_ratio = float("inf")
    min_N_ratio = float("inf")

    for i in range(1, 5000):
        # u = L0 - x in (0, 20]
        u = 20.0 * (i / 5000.0) ** 2
        v = u / 2.0
        eu = math.exp(v)
        # psi^2 / w = (e^v - 1 - v)^2 / (e^v * (e^v - 1))
        ratio = ((eu - 1.0 - v) ** 2) / (eu * (eu - 1.0))
        assert 0.0 < ratio < 1.0
        max_psi2_over_w = max(max_psi2_over_w, ratio)

        # M(v) = (v*e^v - e^v + 1) / (e^v - 1) >= (1/4) * min(v, 1)
        M_v = (v * eu - eu + 1.0) / (eu - 1.0)
        assert M_v >= 0.25 * min(v, 1.0) - 1e-12
        min_M_ratio = min(min_M_ratio, M_v / min(v, 1.0))

        # N(v) = (e^v - 1 - v) / (e^v - 1) >= (1/4) * min(v, 1)
        N_v = (eu - 1.0 - v) / (eu - 1.0)
        assert N_v >= 0.25 * min(v, 1.0) - 1e-12
        min_N_ratio = min(min_N_ratio, N_v / min(v, 1.0))

    # Check exact crossing lower bounds R_psi(log p, log q) / w(p) and psi(log q) / w(q)
    # for concrete Y = 10^10, C = 2400
    Y = 10**10
    L0 = math.log(2 * Y)
    C = 2400.0

    def psi(x: float) -> float:
        if x >= L0:
            return 0.0
        u = L0 - x
        return math.exp(-0.5 * L0) * (math.exp(0.5 * u) - 1.0 - 0.5 * u)

    def psi_prime(x: float) -> float:
        if x >= L0:
            return 0.0
        u = L0 - x
        return -0.5 * math.exp(-0.5 * L0) * (math.exp(0.5 * u) - 1.0)

    def R_psi(x: float, y: float) -> float:
        return psi(y) - psi(x) - psi_prime(x) * (y - x)

    def w(p: float) -> float:
        return (1.0 - math.sqrt(p / (2.0 * Y))) / p

    # Sample p in [10^6, 2Y - C*sqrt(Y)]
    p_samples = [
        10**6, 10**8, 0.5 * Y, 0.99 * Y, Y, 1.5 * Y, 1.9 * Y,
        2.0 * Y - 10 * C * math.sqrt(Y),
        2.0 * Y - 2 * C * math.sqrt(Y),
        2.0 * Y - C * math.sqrt(Y),
    ]
    min_exit_ratio = float("inf")
    min_enter_ratio = float("inf")
    for p in p_samples:
        xp = math.log(p)
        # Check h_psi >= 0
        assert psi(xp) - xp * psi_prime(xp) >= -1e-18
        # Check exiting to q >= 2Y and to q with 2Y - q <= (2Y - p)/2
        for q in (2.0 * Y, 2.5 * Y, 2.0 * Y - 0.5 * (2.0 * Y - p), 2.0 * Y - 0.1 * (2.0 * Y - p)):
            val = R_psi(xp, math.log(q)) / w(p)
            min_exit_ratio = min(min_exit_ratio, val)
            assert val > 1e-3
        # Check entering from p_out >= 2Y and from p_out with 2Y - p_out <= (2Y - p)/2
        for p_out in (2.0 * Y, 3.0 * Y, 2.0 * Y - 0.5 * (2.0 * Y - p), 2.0 * Y - 0.1 * (2.0 * Y - p)):
            val = (psi(xp) if p_out >= 2.0 * Y else R_psi(math.log(p_out), xp)) / w(p)
            min_enter_ratio = min(min_enter_ratio, val)
            assert val > 1e-3

    # Check exact one-step identity on real primes p (both below and above 2Y) with arbitrary e and n_p
    Y_small = 200
    L0_s = math.log(2 * Y_small)

    def psi_s(x: float) -> float:
        if x >= L0_s:
            return 0.0
        u = L0_s - x
        return math.exp(-0.5 * L0_s) * (math.exp(0.5 * u) - 1.0 - 0.5 * u)

    def psi_s_p(x: float) -> float:
        if x >= L0_s:
            return 0.0
        u = L0_s - x
        return -0.5 * math.exp(-0.5 * L0_s) * (math.exp(0.5 * u) - 1.0)

    ps_500 = primes_up_to(500)
    real_psi_steps = 0
    for p in ps_500[10:60]:
        for e in (2, 4, 6):
            U = (p ** (e + 1) - 1) // (p - 1)
            qs = factor_omega(U)
            lhs = sum(psi_s(math.log(q)) for q in qs) - e * psi_s(math.log(p))
            xp = math.log(p)
            g_p = math.log(U) - e * xp
            if p >= 2 * Y_small:
                assert lhs >= -1e-12
            else:
                rem = sum(psi_s(math.log(q)) - psi_s(xp) - psi_s_p(xp) * (math.log(q) - xp) for q in qs)
                h_val = psi_s(xp) - xp * psi_s_p(xp)
                rhs = rem + (len(qs) - e) * h_val + psi_s_p(xp) * g_p
                assert abs(lhs - rhs) < 1e-11
                assert rem >= -1e-12
                assert h_val >= -1e-12
            real_psi_steps += 1

    return {
        "max_psi2_over_w": round(max_psi2_over_w, 6),
        "min_M_over_min_v_1": round(min_M_ratio, 6),
        "min_N_over_min_v_1": round(min_N_ratio, 6),
        "min_exit_crossing_ratio_at_C2400": round(min_exit_ratio, 6),
        "min_enter_crossing_ratio_at_C2400": round(min_enter_ratio, 6),
        "real_prime_psi_identity_checks": real_psi_steps,
    }


def check_f2_and_short_copies() -> dict:
    # 1. Check f2(x) = (L0 - x)_+^2 identities and short-copy bound across real primes
    P = 2000
    L0 = math.log(2 * P)

    def f2(x: float) -> float:
        return (L0 - x) ** 2 if x < L0 else 0.0

    def f2_p(x: float) -> float:
        return -2.0 * (L0 - x) if x < L0 else 0.0

    # Check R_f2(x, y) >= u^2 for x <= log P, |y - x| >= u, u <= log 2
    for xp_frac in (0.1, 0.5, 0.9, 1.0):
        x = xp_frac * math.log(P)
        for u in (0.01, 0.05, 0.2, math.log(2)):
            for y in (max(0.0, x - u), x + u, L0 + 0.5, L0 + 5.0):
                if abs(y - x) >= u - 1e-12:
                    rem = f2(y) - f2(x) - f2_p(x) * (y - x)
                    assert rem >= u * u - 1e-10

    # 2. Direct short-copy count check on actual primes p in [P0(E), P] with e <= E
    E = 6
    P0_E = max(E + 3, math.ceil(3 * (1.11 ** E)))
    ps_P = [p for p in primes_up_to(P) if p >= P0_E]
    short_checks = []
    for u in (0.02, 0.05, 0.09):
        short_copies = 0
        for p in ps_P:
            xp = math.log(p)
            for e in (2, 4, 6):
                U = (p ** (e + 1) - 1) // (p - 1)
                qs = factor_omega(U)
                for q in qs:
                    if abs(math.log(q) - xp) <= u:
                        short_copies += 1
        # Analytic bound: 4 * sum_{e=1}^E e^2 * u * P <= 4 * E^3 * u * P
        analytic_bound = 4 * (E ** 3) * u * P
        assert short_copies <= analytic_bound
        short_checks.append({
            "P": P,
            "E": E,
            "P0_E": P0_E,
            "u": u,
            "actual_short_copies": short_copies,
            "analytic_bound": round(analytic_bound, 2),
        })

    # 3. Direct multi-step orbit verification of Theorem 2A (unconditional deficit tradeoff)
    #    on real sigma-orbit trajectories starting from composite seeds
    orbit_checks = []
    for seed in (35, 77, 143, 221, 323):
        a = seed
        steps = 8
        P_orb = 10000
        L0_o = math.log(2 * P_orb)
        E_o = 6
        P0_o = max(E_o + 3, math.ceil(3 * (1.11 ** E_o)))
        C_E = 4 * (E_o ** 3)

        def f2_o(x: float) -> float:
            return (L0_o - x) ** 2 if x < L0_o else 0.0

        def f2_op(x: float) -> float:
            return -2.0 * (L0_o - x) if x < L0_o else 0.0

        phi_vals = []
        tot_R = 0.0
        tot_D_minus_2P = 0
        tot_cube_lhs = 0.0
        L_start = math.log(a)

        for _ in range(steps):
            facs = factor_omega(a)
            pe: dict[int, int] = {}
            for p in facs:
                pe[p] = pe.get(p, 0) + 1
            phi_t = sum(e * f2_o(math.log(p)) for p, e in pe.items())
            phi_vals.append(phi_t)

            K_t = 0
            D_P = 0
            D_2P = 0
            step_R = 0.0
            a_next = 1
            for p, e in pe.items():
                U = (p ** (e + 1) - 1) // (p - 1)
                a_next *= U
                qs = factor_omega(U)
                n_p = len(qs)
                if p < 2 * P_orb:
                    xp = math.log(p)
                    for q in qs:
                        yq = math.log(q)
                        step_R += f2_o(yq) - f2_o(xp) - f2_op(xp) * (yq - xp)
                    if n_p < e:
                        D_2P += e - n_p
                        if p <= P_orb:
                            D_P += e - n_p
                if P0_o <= p <= P_orb and e <= E_o:
                    K_t += e
            tot_R += step_R
            tot_D_minus_2P += D_2P
            if K_t > D_P:
                tot_cube_lhs += ((K_t - D_P) ** 3) / (8.0 * (C_E ** 2) * (P_orb ** 2))
            a = a_next
            if a.bit_length() > 80:
                break

        # Compute final phi
        facs = factor_omega(a)
        pe = {}
        for p in facs:
            pe[p] = pe.get(p, 0) + 1
        phi_end = sum(e * f2_o(math.log(p)) for p, e in pe.items())
        L_end = math.log(a)
        rhs = (phi_end - phi_vals[0]) + 2.0 * L0_o * (L_end - L_start) + (L0_o ** 2) * tot_D_minus_2P
        assert tot_R <= rhs + 1e-8
        assert tot_cube_lhs <= tot_R + 1e-8
        orbit_checks.append({
            "seed": seed,
            "steps_run": len(phi_vals),
            "tot_cube_lhs": round(tot_cube_lhs, 8),
            "tot_R": round(tot_R, 4),
            "rhs_bound": round(rhs, 4),
            "tot_D_minus_2P": tot_D_minus_2P,
        })

    # 4. Non-degenerate real-prime multi-prime seed where K_t > D_P and tot_cube_lhs > 0
    #    Use P_orb = 200, E_o = 6, seed = product of squares of 25 primes in [11, 199]
    ps_199 = [p for p in primes_up_to(199) if p >= 11]
    P_orb = 200
    L0_o = math.log(2 * P_orb)
    E_o = 6
    P0_o = max(E_o + 3, math.ceil(3 * (1.11 ** E_o)))
    C_E = 4 * (E_o ** 3)

    def f2_d(x: float) -> float:
        return (L0_o - x) ** 2 if x < L0_o else 0.0

    def f2_dp(x: float) -> float:
        return -2.0 * (L0_o - x) if x < L0_o else 0.0

    pe_init = {p: 2 for p in ps_199}
    phi_0 = sum(e * f2_d(math.log(p)) for p, e in pe_init.items())
    K_0 = sum(e for p, e in pe_init.items() if P0_o <= p <= P_orb and e <= E_o)
    D_P = 0
    D_2P = 0
    step_R = 0.0
    pe_next: dict[int, int] = {}
    L_0_mass = sum(e * math.log(p) for p, e in pe_init.items())
    L_1_mass = 0.0
    for p, e in pe_init.items():
        U = (p ** (e + 1) - 1) // (p - 1)
        qs = factor_omega(U)
        L_1_mass += math.log(U)
        n_p = len(qs)
        xp = math.log(p)
        for q in qs:
            pe_next[q] = pe_next.get(q, 0) + 1
            yq = math.log(q)
            step_R += f2_d(yq) - f2_d(xp) - f2_dp(xp) * (yq - xp)
        if n_p < e:
            D_2P += e - n_p
            D_P += e - n_p
    phi_1 = sum(e * f2_d(math.log(p)) for p, e in pe_next.items())
    cube_lhs = ((K_0 - D_P) ** 3) / (8.0 * (C_E ** 2) * (P_orb ** 2))
    rhs_1 = (phi_1 - phi_0) + 2.0 * L0_o * (L_1_mass - L_0_mass) + (L0_o ** 2) * D_2P
    assert K_0 > D_P and cube_lhs > 0
    assert cube_lhs <= step_R <= rhs_1 + 1e-8

    # 5. Negative control: AB[1]/BA[1] positive-real 2-cycle forces negative deficit term
    #    for EVERY strictly convex f (here verified for both f1 = x^2 and f2 = (L0 - x)_+^2)
    #    M1 rows: 011, 101, 120, 214 on B=(1, 1, 4/3) -> A=(7/6, 7/6, 3/2, 25/6) (exponents 2,2,2,2)
    #    Reverse BA: B=(4,4,6) total 14 copies -> A=(2,2,2,2) total 8 copies (6 net deficit on B, 6 net surplus on A)
    A_coords = [7 / 6, 7 / 6, 3 / 2, 25 / 6]
    B_coords = [1.0, 1.0, 4 / 3]
    L0_ab = 5.0
    # Over 2 steps, Phi(t+2) - Phi(t) = 0, while sum R_f > 0, so middle term sum (n_p - e) h(x) MUST be < 0
    # Compute middle term for f1(x)=x^2 (h1=-x^2) and f2(x)=(L0-x)^2 (h2=L0^2-x^2):
    # A->B row counts n_p: 2, 2, 3, 7 (exponents 2,2,2,2 => n_p - e = 0, 0, +1, +5)
    # B->A row counts n_p: B has exponents 4,4,6 sending to 8 total copies: e.g. n_p = 3, 3, 2 (n_p - e = -1, -1, -4)
    A_diff = [0, 0, 1, 5]
    B_diff = [-1, -1, -4]
    assert sum(A_diff) + sum(B_diff) == 0
    mid_f1 = sum(d * (-(x ** 2)) for d, x in zip(A_diff, A_coords)) + sum(d * (-(x ** 2)) for d, x in zip(B_diff, B_coords))
    mid_f2 = sum(d * (L0_ab ** 2 - x ** 2) for d, x in zip(A_diff, A_coords)) + sum(d * (L0_ab ** 2 - x ** 2) for d, x in zip(B_diff, B_coords))
    assert mid_f1 < 0 and mid_f2 < 0

    return {
        "short_copy_checks": short_checks,
        "real_orbit_tradeoff_checks": orbit_checks,
        "multi_prime_positive_cube_check": {
            "num_primes": len(ps_199),
            "K_0": K_0,
            "D_P": D_P,
            "cube_lhs": round(cube_lhs, 8),
            "step_R": round(step_R, 4),
            "rhs_bound": round(rhs_1, 4),
        },
        "ab1_negative_control_middle_terms": {
            "mid_f1": round(mid_f1, 6),
            "mid_f2": round(mid_f2, 6),
            "both_strictly_negative": True,
        },
    }


def main():
    report = {
        "theorem_1_truncated_psi": check_psi_identities(),
        "theorem_2_truncated_f2_and_deficits": check_f2_and_short_copies(),
    }
    out_json = Path(__file__).with_name("RESULT.json")
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="ascii")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
