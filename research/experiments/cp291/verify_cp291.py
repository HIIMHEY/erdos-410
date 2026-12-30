"""Standalone exact verification script for cp291:
  - Theorem 1: Self-contained Selberg Lambda^2 sieve for Phi_ell(p)
  - Theorem 2: Exact p * x_{t,p} gain identity & refined bounded-exponent integral bounds
  - Theorem 3: Dynamic Gain-Stewart scale duality & Gain-Mesoscopic fusion constants
Zero imports from other experiment scripts.
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path

import sympy


def primes_up_to(n: int) -> list[int]:
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = b"\x00" * ((n - p * p) // p + 1)
    return [i for i, v in enumerate(sieve) if v]


def phi_ell(ell: int, a: int, mod: int) -> int:
    # (a^ell - 1)/(a - 1) mod mod, computed directly as sum_{j=0}^{ell-1} a^j mod mod
    acc = 0
    pw = 1 % mod
    a_mod = a % mod
    for _ in range(ell):
        acc = (acc + pw) % mod
        pw = (pw * a_mod) % mod
    return acc


def squarefree_divisors_up_to(primes: list[int], limit: int) -> list[int]:
    res = [1]
    for p in primes:
        if p > limit:
            break
        add = [d * p for d in res if d * p <= limit]
        res.extend(add)
    res.sort()
    return res


def check_selberg_mechanics() -> dict:
    """Exact Fraction verification of Selberg Lambda^2 sieve mechanics."""
    cases = [
        (3, 30, 15),
        (3, 60, 25),
        (5, 45, 25),
        (5, 70, 35),
        (7, 60, 35),
    ]
    results = []
    for ell, z, yp in cases:
        ps = primes_up_to(z)
        omega_p: dict[int, int] = {}
        for q in ps:
            # Brute-force count forbidden classes mod q
            if q <= yp:
                forb = [a for a in range(q) if a == 0 or phi_ell(ell, a, q) == 0]
            else:
                forb = [0]
            w = len(forb)
            # Compare against Theorem 1 piecewise formula
            if q <= yp and q % ell == 1:
                expected = ell
            elif q <= yp and q == ell:
                expected = 2
            else:
                expected = 1
            assert w == expected, f"omega mismatch at ell={ell}, q={q}: {w} vs {expected}"
            assert 1 <= w < q, f"omega(q) < q failed at ell={ell}, q={q}: w={w}"
            omega_p[q] = w

        sqf = squarefree_divisors_up_to(ps, z)

        # Factorize squarefree numbers in sqf
        def prime_factors_sqf(d: int) -> list[int]:
            out = []
            x = d
            for q in ps:
                if q * q > x:
                    break
                if x % q == 0:
                    out.append(q)
                    x //= q
            if x > 1:
                out.append(x)
            return out

        omega_d: dict[int, int] = {}
        g_d: dict[int, Fraction] = {}
        h_d: dict[int, Fraction] = {}
        mu_d: dict[int, int] = {}
        for d in sqf:
            pf = prime_factors_sqf(d)
            w = 1
            h = Fraction(1)
            for q in pf:
                wq = omega_p[q]
                w *= wq
                h *= Fraction(q - wq, wq)
            omega_d[d] = w
            g_d[d] = Fraction(w, d)
            h_d[d] = h
            mu_d[d] = -1 if (len(pf) % 2 == 1) else 1

        G_z = sum(Fraction(1) / h_d[k] for k in sqf)

        # Compute optimal y_k and lambda_d exactly
        y_k = {k: Fraction(mu_d[k]) / (h_d[k] * G_z) for k in sqf}
        lam_d: dict[int, Fraction] = {}
        for d in sqf:
            s = Fraction(0)
            for k in sqf:
                if k % d == 0:
                    s += mu_d[k // d] * y_k[k]
            lam_d[d] = s / g_d[d]

        assert lam_d[1] == 1, "lambda_1 != 1"
        max_abs_lam = max(abs(v) for v in lam_d.values())
        assert max_abs_lam <= 1, f"|lambda_d| > 1: {float(max_abs_lam)}"

        # Check diagonalized quadratic form equals 1/G(z) EXACTLY (only for smaller z to keep O(|sqf|^2) instant)
        quad_exact = None
        if len(sqf) <= 60:
            qsum = Fraction(0)
            for d1 in sqf:
                for d2 in sqf:
                    lcm = (d1 * d2) // math.gcd(d1, d2)
                    # compute g(lcm) = g(d1)*g(d2)/g(gcd)
                    g_lcm = g_d[d1] * g_d[d2] / g_d[math.gcd(d1, d2)]
                    qsum += lam_d[d1] * lam_d[d2] * g_lcm
            assert qsum == Fraction(1) / G_z, f"Quadratic form mismatch: {qsum} vs {1/G_z}"
            quad_exact = True

        # Check sum_{d <= z} omega(d) <= sum_{n <= z} tau_ell(n) <= z * (1 + log z)^(ell - 1)
        sum_omega = sum(omega_d.values())
        tau_bound = z * ((1.0 + math.log(z)) ** (ell - 1))
        assert sum_omega <= tau_bound + 1e-9

        # Check S1 * S2 <= G(z) and harmonic lower bound on S1
        q2 = {q for q in ps if q <= yp and q % ell == 1}
        q1 = set(ps) - q2
        sqrt_z = math.isqrt(z)
        S1 = Fraction(0)
        S2 = Fraction(0)
        for k in sqf:
            if k <= sqrt_z:
                pf = set(prime_factors_sqf(k))
                if pf <= q1:
                    S1 += Fraction(1) / h_d[k]
                if pf <= q2:
                    S2 += Fraction(1) / h_d[k]
        assert S1 * S2 <= G_z, "S1 * S2 > G(z)"

        harm = sum(Fraction(1, n) for n in range(1, sqrt_z + 1))
        prod_q2_minus = Fraction(1)
        for q in q2:
            prod_q2_minus *= Fraction(q - 1, q)
            # Exact algebraic cancellation check
            lhs = Fraction(q - 1, q) * (1 + Fraction(ell, q - ell))
            rhs = Fraction(q - 1, q - ell)
            assert lhs == rhs and rhs > 1 + Fraction(ell - 1, q)
        assert S1 >= harm * prod_q2_minus, "Harmonic lower bound on S1 failed"

        results.append(
            {
                "ell": ell,
                "z": z,
                "Y_prime": yp,
                "num_sqf": len(sqf),
                "G_z": float(G_z),
                "max_abs_lambda": float(max_abs_lam),
                "quadratic_form_exact": quad_exact,
                "sum_omega": sum_omega,
                "tau_ell_upper_bound": round(tau_bound, 4),
                "S1_times_S2": float(S1 * S2),
                "S1_ge_harmonic_prod": True,
            }
        )

    # Check Rankin exponent & tail ratio for ell in {3,5,7,11,13} and Y' >= 55
    rankin_checks = []
    for ell in [3, 5, 7, 11, 13]:
        yp0 = max(55, 2 * ell + 1)
        for yp in [yp0, 100, 1000, 10**6]:
            if yp < yp0:
                continue
            log_yp = math.log(yp)
            # -5*ell + (e-1)*ell*(2 + 2/log(Y'))
            exponent = -5.0 * ell + (math.e - 1.0) * ell * (2.0 + 2.0 / log_yp)
            ratio = math.exp(exponent)
            assert ratio < 0.13 < 0.5, f"Rankin ratio too large: {ratio}"
            rankin_checks.append(
                {"ell": ell, "Y_prime": yp, "exponent": round(exponent, 5), "tail_ratio_upper": round(ratio, 6)}
            )
    # Check quadratic tail sum (ell-1)^2 / (2 q^2) < pi^2/48
    max_quad_tail = 0.0
    for ell in [3, 5, 7, 11, 13, 29, 97]:
        # Upper bound by all m = 2*ell*k + 1 >= 2*ell*k
        bound = (ell - 1) ** 2 / 2.0 * sum(1.0 / ((2 * ell * k + 1) ** 2) for k in range(1, 5000))
        assert bound < (math.pi**2) / 48.0 < 0.21
        max_quad_tail = max(max_quad_tail, bound)

    return {
        "exact_sieve_cases": results,
        "rankin_tail_checks": rankin_checks,
        "max_quadratic_log_error": round(max_quad_tail, 6),
        "pi_sq_over_48": round((math.pi**2) / 48.0, 6),
    }


def check_empirical_sieve_counts() -> list[dict]:
    """Empirical prime counts #{p <= X : P^-(Phi_ell(p)) > Y} vs X / (log X * log Y)."""
    X = 300_000
    ps = primes_up_to(X)
    small_ps = primes_up_to(3000)
    out = []
    for ell in [3, 5, 7]:
        # Precompute forbidden roots of Phi_ell(a) == 0 mod q for q <= 3000
        # Only q == ell (root 1) or q == 1 mod ell (ell - 1 roots) matter.
        q_roots: list[tuple[int, set[int]]] = []
        for q in small_ps:
            if q == ell:
                q_roots.append((q, {1}))
            elif q % ell == 1:
                roots = {a for a in range(1, q) if phi_ell(ell, a, q) == 0}
                assert len(roots) == ell - 1
                q_roots.append((q, roots))
        # Find smallest prime factor <= 3000 of Phi_ell(p) for each p <= X
        min_pf = {}
        for p in ps:
            hit = 10**9
            for q, roots in q_roots:
                if (p % q) in roots:
                    hit = q
                    break
            min_pf[p] = hit
        for Y in [10, 30, 100, 300, 1000, 3000]:
            cnt = sum(1 for p in ps if min_pf[p] > Y)
            scale = X / (math.log(X) * math.log(Y))
            out.append(
                {
                    "ell": ell,
                    "X": X,
                    "Y": Y,
                    "count": cnt,
                    "ratio_to_X_over_logX_logY": round(cnt / scale, 5),
                }
            )
    return out


def check_gain_and_orbits() -> dict:
    """Verify exact p*x_{t,p} gain identity, bounded-exponent integral bounds,
    and dynamic Gain-Stewart inequality on actual sigma-orbits and synthetic profiles.
    """
    c_gain = 1.0 / (2.0 * math.log(1.5))
    assert abs(c_gain - 1.2331517311) < 1e-6

    # Check log(1 + 1/p) >= 1/(p + 1/2) and 1/p <= c_gain * log(1 + 1/p) for all primes <= 10^4
    ps = primes_up_to(10_000)
    max_ratio = 0.0
    for p in ps:
        lg = math.log1p(1.0 / p)
        assert lg >= 1.0 / (p + 0.5) - 1e-15
        r = (1.0 / p) / lg
        assert r <= c_gain + 1e-14
        max_ratio = max(max_ratio, r)
    assert abs(max_ratio - c_gain) < 1e-14  # achieved at p = 2

    # Actual sigma-orbits (exact factorint)
    seeds = [2, 3, 5, 6, 7, 11, 14, 15, 21]
    orbit_summaries = []
    for n0 in seeds:
        a = n0
        steps = 10
        L_list = []
        g_list = []
        facs = []
        for _ in range(steps):
            f = sympy.factorint(a)
            facs.append(f)
            L = math.log(a)
            L_list.append(L)
            # Compute sigma(a)
            nxt = 1
            for p, e in f.items():
                nxt *= (p ** (e + 1) - 1) // (p - 1)
            L_next = math.log(nxt)
            g_list.append(L_next - L)
            a = nxt
        L_final = math.log(a)

        # Verify nu_t(Theta) <= c_gain * (Theta / L_t) * g_t and sum nu_t(C L_t) <= c_gain * C * (L_T - L_0)
        max_nu_ratio = 0.0
        for C in [0.5, 1.0, 2.0, 5.0]:
            lhs_sum = 0.0
            for t in range(steps):
                L = L_list[t]
                g = g_list[t]
                theta = C * L
                nu = sum(e * math.log(p) for p, e in facs[t].items() if p * e * math.log(p) <= theta) / L
                rhs = c_gain * C * g
                assert nu <= rhs + 1e-12, f"nu > rhs at seed={n0}, t={t}, C={C}"
                if rhs > 0:
                    max_nu_ratio = max(max_nu_ratio, nu / rhs)
                lhs_sum += nu
            assert lhs_sum <= c_gain * C * (L_final - L_list[0]) + 1e-11

        # Verify refined bounded-exponent integral bound for E in {2,4,6}, B in {1,2,3}
        for E in [2, 4, 6]:
            for B in [1.0, 2.0, 3.0]:
                lhs_mu = 0.0
                for t in range(steps):
                    L = L_list[t]
                    if L >= 1.0:
                        cut = L**B
                        lhs_mu += sum(e * math.log(p) for p, e in facs[t].items() if p <= cut and e <= E) / L
                rhs_mu = E * (L_final**B) * math.log(L_final) + (E * B / (2.0 * math.e)) * L_final
                assert lhs_mu <= rhs_mu + 1e-11

        # Verify pointwise mu_a(Y) - E_a(D) <= nu_a(Y*D*log Y) <= c_gain * (Y*D*log Y / L) * g_a
        for t in range(steps):
            L = L_list[t]
            g = g_list[t]
            for Y in [3.0, 10.0, 50.0, 500.0]:
                for D in [2, 4, 8, 20]:
                    mu_y = sum(e * math.log(p) for p, e in facs[t].items() if p <= Y) / L
                    e_d = sum(e * math.log(p) for p, e in facs[t].items() if e + 1 >= D) / L
                    nu_yd = sum(e * math.log(p) for p, e in facs[t].items() if p * e * math.log(p) <= Y * D * math.log(Y)) / L
                    assert mu_y - e_d <= nu_yd + 1e-12
                    assert nu_yd <= c_gain * (Y * D * math.log(Y) / L) * g + 1e-12

        orbit_summaries.append(
            {
                "seed": n0,
                "steps": steps,
                "L_0": round(L_list[0], 4),
                "L_final": round(L_final, 4),
                "max_nu_to_bound_ratio": round(max_nu_ratio, 6),
            }
        )

    # Synthetic large-L profiles testing Gain-Mesoscopic split mu_t(Q_t) <= B_t(c0, eta) + nu_t(R_t L_t)
    def b_fn(u: float) -> float:
        return math.log(u) / math.log(math.log(u))

    synth_checks = []
    # Use log_L directly so we can test huge L where exp(-eta * b(L)) << 1 (e.g. L = 10^1000, 10^5000)
    for log10_L in [1000, 5000, 20000]:
        log_L = log10_L * math.log(10.0)
        bL = log_L / math.log(log_L)
        c0 = 0.002
        eta = 0.006
        assert c0 + eta < 1.0 / 104.0
        thr_frac = math.exp(-eta * bL)  # x/L threshold for B_t
        for log_R_minus_log_L in [-log_L, -0.5 * log_L, -eta * bL, 0.0]:
            log_Q = min(log_R_minus_log_L + log_L + eta * bL, log_L + c0 * bL)
            # Represent terms as (log_p, mass_fraction x/L), summing mass_fraction to 1
            # Term 1: p < Q, x/L < thr_frac (must fall in nu_t)
            # Term 2: p < Q, x/L > thr_frac (must fall in B_t)
            # Term 3: p > Q (outside mu_t(Q))
            w_small = 0.5 * thr_frac
            w_meso = 0.45
            w_out = 1.0 - w_small - w_meso
            assert w_small > 0 and w_out > 0
            terms = [
                (log_Q - 0.1, w_small),
                (log_Q - 0.01, w_meso),
                (log_Q + 1.0, w_out),
            ]
            mu_Q = sum(w for lp, w in terms if lp <= log_Q + 1e-12)
            B_val = sum(w for lp, w in terms if lp <= log_L + c0 * bL + 1e-12 and w >= thr_frac - 1e-15)
            # p * x <= R * L <=> log_p + log(x/L) <= log_R
            log_R = log_R_minus_log_L + log_L
            nu_val = sum(w for lp, w in terms if lp + math.log(w) <= log_R + 1e-12)
            assert mu_Q <= B_val + nu_val + 1e-12
            assert B_val > 0 and nu_val > 0, f"Expected both B_val and nu_val positive: {B_val}, {nu_val}"
            synth_checks.append(
                {
                    "log10_L": log10_L,
                    "b_L": round(bL, 3),
                    "thr_frac": round(thr_frac, 6),
                    "log_R_minus_log_L": round(log_R_minus_log_L, 3),
                    "mu_Q": round(mu_Q, 6),
                    "B_val": round(B_val, 6),
                    "nu_val": round(nu_val, 6),
                    "split_holds": True,
                }
            )

    return {
        "c_gain": round(c_gain, 10),
        "max_ratio_1_over_p_to_log1p": round(max_ratio, 10),
        "orbits": orbit_summaries,
        "synthetic_mesoscopic_splits": synth_checks,
    }


def check_theorem3_calculus() -> dict:
    """Verify monotonicity and integral bounds for F(x) = x^(2*beta) * exp(kappa * b(x))
    and h(x) = x^(2*beta - 1) * exp(kappa * b(x)) used in Theorem 3.
    """
    def b_fn(x: float) -> float:
        return math.log(x) / math.log(math.log(x))

    def b_prime_times_x(x: float) -> float:
        ll = math.log(math.log(x))
        return (ll - 1.0) / (ll * ll)

    # Verify max of (u - 1)/u^2 over u > 1 is 1/4 at u = 2 (x = exp(exp(2)) ~ 1618.178)
    xs = [16.0 * (1.5**k) for k in range(120)]
    max_xbp = max(b_prime_times_x(x) for x in xs)
    assert 0.249 < max_xbp <= 0.25 + 1e-12

    cases = []
    for beta in [0.5, 0.55, 2.0 / 3.0, 0.75, 0.9, 1.0]:
        if beta == 0.5:
            kappas = [0.0, 0.005, 0.02, 0.1]
        else:
            kappas = [-beta / 105.0, -beta / 210.0, 0.0, 0.01]
        for kappa in kappas:
            # Check F'(x)/h(x) = 2*beta + kappa * (x b'(x))
            ratios = [2.0 * beta + kappa * b_prime_times_x(x) for x in xs]
            # Check h'(x) >= 0 for x >= x_mon
            h_log_deriv = [(2.0 * beta - 1.0) + kappa * b_prime_times_x(x) for x in xs]
            min_h_ld = min(h_log_deriv)
            # For beta > 0.5 and kappa >= -1/104, 2*beta - 1 + kappa/4 > 0 whenever 2*beta - 1 > 1/416
            # (true for all beta >= 0.502).
            assert min_h_ld >= 0 if (beta >= 0.51 or (beta == 0.5 and kappa >= 0)) else True
            assert min_h_ld > 0 if (beta >= 0.51 or (beta == 0.5 and kappa > 0)) else True
            # Numerical quadrature check on [16, 10^6] via composite Simpson on log grid
            # int_a^b h(x) dx = int_{log a}^{log b} x h(x) dt = int x^(2*beta) exp(kappa b(x)) dt
            a_val, b_val = 100.0, 10**6
            n_grid = 2000
            la, lb = math.log(a_val), math.log(b_val)
            dt = (lb - la) / n_grid
            integral = 0.0
            for i in range(n_grid + 1):
                t = la + i * dt
                x = math.exp(t)
                val = math.exp(2.0 * beta * t + kappa * b_fn(x))
                w = 1.0 if (i == 0 or i == n_grid) else (4.0 if i % 2 == 1 else 2.0)
                integral += w * val
            integral *= dt / 3.0
            F_b = (b_val ** (2.0 * beta)) * math.exp(kappa * b_fn(b_val))
            min_ratio = min(ratios)
            assert integral <= F_b / min_ratio + 1e-6 * F_b
            cases.append(
                {
                    "beta": round(beta, 6),
                    "kappa": round(kappa, 6),
                    "min_F_prime_over_h_on_ge_16": round(min_ratio, 6),
                    "min_x_h_prime_over_h_on_ge_16": round(min_h_ld, 6),
                    "ratio_integral_to_F_over_2beta": round(integral / (F_b / (2.0 * beta)), 6),
                }
            )

    return {"max_x_b_prime": round(max_xbp, 8), "integral_checks": cases}


def main() -> None:
    t0 = time.perf_counter()
    selberg = check_selberg_mechanics()
    empirical = check_empirical_sieve_counts()
    gain = check_gain_and_orbits()
    calc = check_theorem3_calculus()
    elapsed = round(time.perf_counter() - t0, 3)

    report = {
        "script": "research/experiments/cp291/verify_cp291.py",
        "elapsed_seconds": elapsed,
        "all_assertions_passed": True,
        "selberg_mechanics": selberg,
        "empirical_sieve_counts": empirical,
        "gain_and_orbits": gain,
        "theorem3_calculus": calc,
    }
    out_path = Path(__file__).with_name("CP291_RECEIPT.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"ALL CP291 CHECKS PASSED in {elapsed}s -> {out_path}")


if __name__ == "__main__":
    main()
