"""Exact algebraic and numerical controls for cp311:
- Universal single-copy order ceiling h >= q^(1/2 + eps)
- cp310-upgraded high-valuation kill up to L^(2/3 - 2eps) for h <= q^(1/2 + eps)
- Two-variable Cauchy-Schwarz + injective CRT frequency map (m1 = m2 = 1)
- Exact Mobius inversion B_q(u) = sum_{d|h} mu(h/d) S_{H_q(d)}(u)
- Exact L^2 (Parseval), L^4 (Shkredov-Vyugin), and L^inf (Shkredov arXiv:1311.5726 Thm 1)
  checks over multiplicative subgroups of F_q^*
- Exact rational verification of all phase-diagram exponents and crossovers.
"""
from __future__ import annotations

import cmath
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


def mobius(n: int) -> int:
    if n == 1:
        return 1
    mu = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            n //= d
            if n % d == 0:
                return 0
            mu = -mu
        d += 1
    if n > 1:
        mu = -mu
    return mu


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


def omega_distinct(n: int) -> int:
    cnt = 0
    d = 2
    while d * d <= n:
        if n % d == 0:
            cnt += 1
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        cnt += 1
    return cnt


def primitive_root(q: int) -> int:
    facs = []
    m = q - 1
    d = 2
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        facs.append(m)
    for g in range(2, q):
        if all(pow(g, (q - 1) // f, q) != 1 for f in facs):
            return g
    raise RuntimeError(f"No primitive root for {q}")


def check_piece_a_and_b() -> dict:
    # Piece A: Single-copy bound for h >= q^(1/2 + eps), i.e., q <= h^(2 - eta), eta = 4*eps/(1+2*eps)
    ps_10k = primes_up_to(10000)
    pset_10k = set(ps_10k)
    piece_a_checks = 0
    for eps in (0.05, 0.1, 0.15):
        eta = 4 * eps / (1 + 2 * eps)
        for d in range(15, 120, 2):
            divs = [h for h in divisors(d) if h >= 5]
            tot_log = 0.0
            for h in divs:
                q_cap = int(h ** (2 - eta))
                if q_cap > 10000:
                    continue
                for q in range(h + 1, q_cap + 1, h):
                    if q in pset_10k:
                        tot_log += math.log(q)
                piece_a_checks += 1
            bound = sum((h ** (1 - eta)) * 2 * math.log(h) for h in divs if int(h ** (2 - eta)) <= 10000)
            assert tot_log <= bound + 1e-9

    # Piece B: Verify sum_{q <= R} J_q(q^(1/2 + eps)) <= R^(3/2 + eps)
    piece_b_results = []
    for R in (200, 1000, 3000, 6000):
        ps_R = primes_up_to(R)[1:]
        for eps in (0.05, 0.1):
            tot_J = 0
            for q in ps_R:
                cap = q ** (0.5 + eps)
                for h in divisors(q - 1):
                    if 1 < h <= cap:
                        tot_J += euler_phi(h)
            rhs = R ** (1.5 + eps)
            assert tot_J <= rhs
            if R in (1000, 6000):
                piece_b_results.append({
                    "R": R,
                    "eps": eps,
                    "sum_J_q": tot_J,
                    "upper_R_3_2_plus_eps": round(rhs, 2),
                    "ratio": round(tot_J / rhs, 6),
                })

    return {
        "piece_a_order_checks": piece_a_checks,
        "piece_b_J_q_checks": piece_b_results,
    }


def check_crt_injectivity_and_fourier_moments() -> dict:
    # 1. Verify exact injectivity of r -> -t * inv(v*r) mod q and q -> -t * inv(v*q) mod r
    #    for dyadic boxes Q1 <= Q2 whenever Q2 < Q1 * h
    ps_5000 = primes_up_to(5000)[1:]
    inj_cases = 0
    for h in (3, 5, 7, 11, 13, 17, 23, 29):
        for Q1, Q2 in ((200, 200), (200, 400), (400, 800), (500, 1000), (1000, 2000)):
            if Q2 >= Q1 * h:
                continue
            Q_set1 = [q for q in ps_5000 if Q1 / 2 < q <= Q1 and (q - 1) % h == 0]
            Q_set2 = [r for r in ps_5000 if Q2 / 2 < r <= Q2 and (r - 1) % h == 0]
            if not Q_set1 or not Q_set2:
                continue
            v = 3 if math.gcd(3, h) == 1 else 5
            t = 17
            for q in Q_set1:
                if q % t == 0 or q == v:
                    continue
                seen = set()
                for r in Q_set2:
                    if r == q or r == v:
                        continue
                    u = (-t * pow(v * r, -1, q)) % q
                    assert u not in seen
                    seen.add(u)
            for r in Q_set2:
                if r % t == 0 or r == v:
                    continue
                seen = set()
                for q in Q_set1:
                    if q == r or q == v:
                        continue
                    w = (-t * pow(v * q, -1, r)) % r
                    assert w not in seen
                    seen.add(w)
            inj_cases += 1

    # 2. Exact DFT verification on F_q^*:
    #    - Exact Mobius inversion B_q(u) = sum_{d|h} mu(h/d) S_{H_q(d)}(u)
    #    - Exact Parseval sum |B_q(u)|^2 = q * phi(h)
    #    - Exact L^4 moment sum |B_q(u)|^4 = q * E_2(D_q) <= q * E_2(H_q(h))
    #    - Empirical Shkredov (arXiv:1311.5726 Thm 1): max_{u != 0} |S_H(u)| / (h^(1/2) q^(1/6) (log(2h))^(1/6))
    #    - Direct two-variable Cauchy-Schwarz inequality check on S_h(t)
    test_qs = [q for q in primes_up_to(800) if q >= 29]
    subgroups_checked = 0
    mobius_checked = 0
    max_shkredov_H_ratio = 0.0
    worst_shkredov_case = None
    max_shkredov_D_ratio = 0.0
    max_sv_E2_ratio = 0.0
    cs_pair_checks = 0

    # Cache exact B_q arrays for a few h values to check two-variable Cauchy-Schwarz directly
    Bq_cache: dict[tuple[int, int], list[float]] = {}
    E2_cache: dict[tuple[int, int], int] = {}

    for q in test_qs:
        g = primitive_root(q)
        divs_q = [h for h in divisors(q - 1) if 2 <= h <= int(q ** (2 / 3))]
        if not divs_q:
            continue
        # Precompute exp(2*pi*i*k/q)
        roots = [cmath.exp(2j * math.pi * k / q) for k in range(q)]

        # Precompute S_{H_q(d)} for needed divisors d
        needed_d = set()
        for h in divs_q:
            for d in divisors(h):
                needed_d.add(d)
        S_H: dict[int, list[complex]] = {}
        for d in needed_d:
            step = (q - 1) // d
            gen = pow(g, step, q)
            H_elems = []
            cur = 1
            for _ in range(d):
                H_elems.append(cur)
                cur = (cur * gen) % q
            # Evaluate S_H(u) for all u = 0..q-1
            vals = [sum(roots[(u * x) % q] for x in H_elems) for u in range(q)]
            S_H[d] = vals
            if 2 <= d <= int(q ** (2 / 3)):
                max_nz = max(abs(vals[u]) for u in range(1, q))
                denom = (d ** 0.5) * (q ** (1 / 6)) * (math.log(2 * d) ** (1 / 6))
                ratio = max_nz / denom
                if ratio > max_shkredov_H_ratio:
                    max_shkredov_H_ratio = ratio
                    worst_shkredov_case = {"q": q, "h": d, "max_nz": round(max_nz, 4), "ratio": round(ratio, 6)}
                # Exact E_2(H) via additive counts
                add_cnt: dict[int, int] = {}
                for x in H_elems:
                    for y in H_elems:
                        s = (x + y) % q
                        add_cnt[s] = add_cnt.get(s, 0) + 1
                E2_H = sum(c * c for c in add_cnt.values())
                sv_ratio = E2_H / (d ** 2.5)
                if sv_ratio > max_sv_E2_ratio:
                    max_sv_E2_ratio = sv_ratio
                subgroups_checked += 1

        # Verify Mobius inversion, Parseval, and L^4 on D_q
        for h in divs_q:
            step = (q - 1) // h
            gen = pow(g, step, q)
            D_elems = []
            cur = 1
            for k in range(h):
                if math.gcd(k, h) == 1:
                    D_elems.append(cur)
                cur = (cur * gen) % q
            phi_h = len(D_elems)
            assert phi_h == euler_phi(h)
            B_direct = [sum(roots[(u * x) % q] for x in D_elems) for u in range(q)]
            B_mobius = [
                sum(mobius(h // d) * S_H[d][u] for d in divisors(h))
                for u in range(q)
            ]
            max_diff = max(abs(B_direct[u] - B_mobius[u]) for u in range(q))
            assert max_diff < 1e-8
            mobius_checked += 1

            # Parseval check
            l2 = sum(abs(v) ** 2 for v in B_direct)
            assert abs(l2 - q * phi_h) < 1e-6

            # Exact E_2(D_q) check against sum |B_q(u)|^4 / q
            add_cnt_D: dict[int, int] = {}
            for x in D_elems:
                for y in D_elems:
                    s = (x + y) % q
                    add_cnt_D[s] = add_cnt_D.get(s, 0) + 1
            E2_D = sum(c * c for c in add_cnt_D.values())
            l4 = sum(abs(v) ** 4 for v in B_direct)
            assert abs(l4 - q * E2_D) < 1e-4

            # Check Mobius L^inf bound on D_q
            max_nz_D = max(abs(B_direct[u]) for u in range(1, q))
            denom_D = (2 ** omega_distinct(h)) * (h ** 0.5) * (q ** (1 / 6)) * (math.log(2 * h) ** (1 / 6))
            max_shkredov_D_ratio = max(max_shkredov_D_ratio, max_nz_D / denom_D)

            if h in (5, 7, 11, 13, 15, 17, 21) and q <= 800:
                Bq_cache[(q, h)] = [abs(v) for v in B_direct]
                E2_cache[(q, h)] = E2_D

    # Direct check of two-variable Cauchy-Schwarz + injective L^4 bound on S_h(t)
    for h in (5, 7, 11, 13, 15, 17, 21):
        qs_h = sorted(q for (q, hh) in Bq_cache if hh == h and 100 < q <= 400)
        if len(qs_h) < 3:
            continue
        # Ensure dyadic box (200, 400] or (100, 200]
        for Q_hi in (200, 400):
            box = [q for q in qs_h if Q_hi / 2 < q <= Q_hi]
            if len(box) < 2:
                continue
            N = len(box)
            max_qE2 = max(q * E2_cache[(q, h)] for q in box)
            v = 2
            for t in (1, 7, 19, 31):
                if any(q % t == 0 for q in box):
                    continue
                S_t = 0.0
                for i in range(N):
                    for j in range(i + 1, N):
                        q, r = box[i], box[j]
                        u = (-t * pow(v * r, -1, q)) % q
                        w = (-t * pow(v * q, -1, r)) % r
                        S_t += Bq_cache[(q, h)][u] * Bq_cache[(r, h)][w]
                # Upper bound from two-variable Cauchy-Schwarz + injective L^4:
                # 2 * S_t <= sum_{q != r} |B_q(u)|^2 <= N * sqrt((N-1) * max_qE2)
                rhs = 0.5 * N * math.sqrt((N - 1) * max_qE2)
                assert S_t <= rhs + 1e-6
                cs_pair_checks += 1

    return {
        "crt_injectivity_cases_passed": inj_cases,
        "subgroups_checked_up_to_q_800": subgroups_checked,
        "mobius_parseval_L4_exact_checks": mobius_checked,
        "max_sv_E2_over_h_5_2": round(max_sv_E2_ratio, 6),
        "max_shkredov_H_ratio": round(max_shkredov_H_ratio, 6),
        "worst_shkredov_H_case": worst_shkredov_case,
        "max_shkredov_D_ratio": round(max_shkredov_D_ratio, 6),
        "two_variable_CS_L4_direct_checks": cs_pair_checks,
    }


def check_exact_exponents() -> dict:
    # Exact rational arithmetic verification of all phase-diagram exponents
    # 1. Crossover between L^(1/2) h^(1/8) and L^(3/7) h^(3/7):
    #    1/2 + eta/8 = 3/7 + 3*eta/7  =>  1/14 = (17/56) * eta  =>  eta = 4/17
    eta_cross = (F(1, 2) - F(3, 7)) / (F(3, 7) - F(1, 8))
    assert eta_cross == F(4, 17)
    beta_cross = F(1, 2) + eta_cross / 8
    assert beta_cross == F(9, 17)
    assert F(3, 7) + F(3, 7) * eta_cross == beta_cross

    # 2. Maximum beta on h = q^(1/2) (eta = beta/2):
    #    - cp306 (beta = 1/2 + eta/20): beta = 1/2 + beta/40 => beta = 20/39
    #    - L^4 (beta = 1/2 + eta/8): beta = 1/2 + beta/16 => beta = 8/15
    #    - L^inf (beta = 3/7 + 3*eta/7): beta = 3/7 + 3*beta/14 => beta = 6/11
    beta_cp306_half = F(1, 2) / (1 - F(1, 40))
    beta_L4_half = F(1, 2) / (1 - F(1, 16))
    beta_Linf_half = F(3, 7) / (1 - F(3, 14))
    assert beta_cp306_half == F(20, 39)
    assert beta_L4_half == F(8, 15)
    assert beta_Linf_half == F(6, 11)

    # 3. Maximum beta on h = q^(2/3) (eta = 2*beta/3):
    #    - cp306: beta = 1/2 + beta/30 => beta = 15/29
    #    - L^4: beta = 1/2 + beta/12 => beta = 6/11
    #    - L^inf: beta = 3/7 + 2*beta/7 => beta = 3/5
    beta_cp306_23 = F(1, 2) / (1 - F(1, 30))
    beta_L4_23 = F(1, 2) / (1 - F(1, 12))
    beta_Linf_23 = F(3, 7) / (1 - F(2, 7))
    assert beta_cp306_23 == F(15, 29)
    assert beta_L4_23 == F(6, 11)
    assert beta_Linf_23 == F(3, 5)

    # 4. Verify Piece B ceiling 2/3 strictly exceeds both 6/11 and 3/5
    assert F(6, 11) < F(3, 5) < F(2, 3)

    # 5. Slow-band G = L^(-gamma) boost with L^inf:
    #    beta = (3/7)*(1 + gamma) + (3/7)*eta. At eta = beta/2: beta = (6/11)*(1 + gamma).
    #    Hits Piece B ceiling 2/3 when (6/11)*(1 + gamma) = 2/3 => gamma = 2/9.
    gamma_hits_23 = F(2, 3) / F(6, 11) - 1
    assert gamma_hits_23 == F(2, 9)

    # 6. Check 4^omega(h) / h^eta exact finite constant C_eta for eta = 1/4, 1/5
    c_omega = {}
    for num, den in ((1, 3), (1, 4), (1, 5)):
        eta = num / den
        p_lim = int(math.ceil(4 ** (1 / eta))) + 5
        prod_c = 1.0
        for p in primes_up_to(p_lim):
            ratio = 4.0 / (p ** eta)
            if ratio > 1.0:
                prod_c *= ratio
        c_omega[f"{num}/{den}"] = round(prod_c, 4)

    return {
        "crossover_eta": str(eta_cross),
        "crossover_beta": str(beta_cross),
        "max_beta_at_h_q_half": {
            "cp306": str(beta_cp306_half),
            "cp311_L4": str(beta_L4_half),
            "cp311_Linf": str(beta_Linf_half),
        },
        "max_beta_at_h_q_2_3": {
            "cp306": str(beta_cp306_23),
            "cp311_L4": str(beta_L4_23),
            "cp311_Linf": str(beta_Linf_23),
        },
        "slow_band_gamma_reaching_2_3_at_h_q_half": str(gamma_hits_23),
        "exact_4_omega_constants": c_omega,
    }


def main():
    report = {
        "pieces_a_and_b": check_piece_a_and_b(),
        "crt_and_fourier_moments": check_crt_injectivity_and_fourier_moments(),
        "exact_exponents": check_exact_exponents(),
    }
    out_json = Path(__file__).with_name("RESULT.json")
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="ascii")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
