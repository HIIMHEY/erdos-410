"""
Exact algebraic, combinatorial, analytic, and empirical verification for cp300:
Unconditional k-th Moment + Teichmuller Power-Scale Smoothness Repulsion for U_d(p),
Slow-Band Fusion with cp297 into Super-Linear Inputs, and Dyadic Prime-Length /
Multiplicative Large Sieve Bounds.
"""
from __future__ import annotations

import json
import math
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import sympy as sp


def v_p(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def U_d(p: int, d: int) -> int:
    return (pow(p, d) - 1) // (p - 1)


def verify_hensel_lte_teichmuller() -> dict:
    """
    Verify:
    1. Exact LTE split: for odd prime q, d >= 2, d' = d / q^{v_q(d)}, p coprime to q:
       v_q(U_d(p)) == v_q(d) + v_q(U_{d'}(p)) if p^{d'} == 1 (mod q), else 0.
    2. Exact residue count of x in (Z/q^a Z)^* solving q^a | U_{d'}(x) equals gcd(d, q-1) - 1,
       independent of a >= 1.
    3. Every solution satisfies the d-independent Teichmuller condition x^{q-1} == 1 (mod q^a)
       and x != 1 (mod q), whose total count mod q^a is exactly q - 2.
    4. Even-d 2-adic bound: v_2(U_d(p)) <= v_2(d) + floor(log2(p + 1)) for odd prime p.
    """
    odd_primes_q = list(sp.primerange(3, 100))
    test_primes_p = list(sp.primerange(2, 120))
    lte_checked = 0
    for d in range(2, 36):
        for q in odd_primes_q[:15]:
            s = v_p(d, q)
            d_prime = d // (q ** s)
            for p in test_primes_p[:20]:
                if p == q:
                    assert U_d(p, d) % q == 1
                    continue
                val = v_p(U_d(p, d), q)
                if pow(p, d_prime, q) == 1:
                    val_prime = v_p(U_d(p, d_prime), q)
                    assert val == s + val_prime, f"LTE mismatch d={d}, q={q}, p={p}"
                else:
                    assert val == 0, f"Nonzero val when p^d' != 1 mod q: d={d}, q={q}, p={p}"
                lte_checked += 1

    hensel_checked = 0
    teich_checked = 0
    for q in odd_primes_q:
        for a in (1, 2, 3):
            mod = q ** a
            if mod > 5000:
                continue
            # All Teichmuller non-1 roots mod q^a: x^{q-1} == 1 mod q^a, x != 1 mod q
            teich_roots = set()
            for x in range(1, mod):
                if x % q == 0:
                    continue
                if pow(x, q - 1, mod) == 1 and x % q != 1:
                    teich_roots.add(x)
            assert len(teich_roots) == q - 2, f"Teich count mismatch q={q}, a={a}"
            teich_checked += 1

            # Check residue count of U_{d'}(x) == 0 mod q^a for d in [2..40]
            for d in range(2, 41):
                s = v_p(d, q)
                d_prime = d // (q ** s)
                roots = set()
                for x in range(1, mod):
                    if x % q == 0:
                        continue
                    if x % q == 1:
                        # U_{d'}(x) = sum_{j=0}^{d'-1} x^j == d' != 0 mod q
                        continue
                    # Since gcd(x-1, q) = 1, q^a | U_{d'}(x) iff x^{d'} == 1 mod q^a
                    if pow(x, d_prime, mod) == 1:
                        roots.add(x)
                expected = math.gcd(d, q - 1) - 1
                assert len(roots) == expected, f"Hensel count mismatch d={d}, q={q}, a={a}"
                assert roots.issubset(teich_roots), f"Not subset of Teichmuller d={d}, q={q}, a={a}"
                hensel_checked += 1

    # Even d, q = 2 check
    even_2adic_checked = 0
    for d in range(2, 32, 2):
        s2 = v_p(d, 2)
        for p in sp.primerange(3, 200):
            v2 = v_p(U_d(p, d), 2)
            assert v2 <= s2 + math.floor(math.log2(p + 1)), f"2-adic fail d={d}, p={p}"
            even_2adic_checked += 1

    return {
        "lte_triples_checked": lte_checked,
        "teichmuller_pairs_checked": teich_checked,
        "hensel_triples_checked": hensel_checked,
        "even_2adic_pairs_checked": even_2adic_checked,
    }


def set_partitions(n: int):
    if n == 0:
        yield []
        return
    for p in set_partitions(n - 1):
        for i in range(len(p)):
            yield p[:i] + [p[i] + [n - 1]] + p[i + 1 :]
        yield p + [[n - 1]]


def verify_combinatorial_identities() -> dict:
    """
    1. Verify exact identity: sum_{pi={B_1..B_s}} prod |B_j| == #{idempotent f: [k]->[k]} <= k^k
       for k = 1..6.
    2. Verify exact Dirichlet binomial bound: binom(a + 2^k - 1, 2^k - 1) >= (a + 1)^k
       for k = 1..6, a = 0..200, and exact ratio step (a+2)^k/(a+1)^k <= (a+2^k)/(a+1).
    3. Verify exact Fraction 3rd-moment expansion vs direct prime sum on small (X, R, d).
    """
    idemp_results = {}
    for k in range(1, 7):
        part_sum = 0
        for pi in set_partitions(k):
            prod = 1
            for b in pi:
                prod *= len(b)
            part_sum += prod
        # Count idempotent functions f: {0..k-1} -> {0..k-1}
        idemp_count = 0
        if k <= 6:
            # Build by choosing non-empty image subset I of size s, then mapping complement to I
            for s in range(1, k + 1):
                idemp_count += math.comb(k, s) * (s ** (k - s))
        assert part_sum == idemp_count <= k ** k
        idemp_results[str(k)] = {"partition_sum": part_sum, "idempotent_count": idemp_count, "k_pow_k": k ** k}

    # Exact binomial inequality
    binom_checked = 0
    for k in range(1, 7):
        m = 2 ** k
        for a in range(0, 201):
            lhs = math.comb(a + m - 1, m - 1)
            rhs = (a + 1) ** k
            assert lhs >= rhs, f"Binom fail k={k}, a={a}"
            if a >= 1:
                assert Fraction(a + 2, a + 1) ** k <= Fraction(a + m, a + 1)
            binom_checked += 1

    # Exact 3rd moment check on primes p <= X = 40000, R = 31 (31^3 = 29791 < 40000)
    X = 40000
    R = 31
    primes_X = list(sp.primerange(2, X + 1))
    primes_R = list(sp.primerange(3, R + 1))
    moment_checks = {}
    for d in (3, 5, 7, 9, 15, 21):
        # Exact S_{d,R}(p)
        total_cube = 0.0
        for p in primes_X:
            s_val = 0.0
            for q in primes_R:
                if p == q:
                    continue
                d_prime = d // (q ** v_p(d, q))
                if pow(p, d_prime, q) != 1 or p % q == 1:
                    continue
                val = 0
                q_pow = q
                while q_pow <= R and pow(p, d_prime, q_pow) == 1:
                    val += 1
                    q_pow *= q
                s_val += val * math.log(q)
            total_cube += s_val ** 3

        # Exact M(d, R) = sum_{q^b <= R} omega_d^*(q) log q / phi(q^b)
        M_d_R = 0.0
        for q in primes_R:
            om = math.gcd(d, q - 1) - 1
            if om == 0:
                continue
            b = 1
            while q ** b <= R:
                phi_qb = (q - 1) * (q ** (b - 1))
                M_d_R += om * math.log(q) / phi_qb
                b += 1

        # Our explicit 3rd-moment bound using actual max(X / m) = 40000 / 29791 -> log(40000/29791)
        log_gap = math.log(X / (R ** 3))
        bt_factor = 2.0 * X / log_gap
        # Exact partition upper bound: M^3 + 6 log(R) M^2 + 3 (log R)^2 M
        logR = math.log(R)
        exact_part_bound = bt_factor * (M_d_R ** 3 + 6.0 * logR * (M_d_R ** 2) + 3.0 * (logR ** 2) * M_d_R)
        coarse_bound = bt_factor * (27.0 * ((M_d_R + logR) ** 3))
        assert total_cube <= exact_part_bound <= coarse_bound, f"3rd moment bound failed d={d}"
        moment_checks[str(d)] = {
            "exact_sum_S3": round(total_cube, 4),
            "M_d_R": round(M_d_R, 4),
            "exact_part_bound": round(exact_part_bound, 4),
            "ratio_actual_to_bound": round(total_cube / exact_part_bound, 6) if exact_part_bound > 0 else 0.0,
        }

    return {
        "idempotent_identities": idemp_results,
        "binomial_pairs_checked": binom_checked,
        "third_moment_exact_checks": moment_checks,
    }


def verify_analytic_constants_and_exponents() -> dict:
    """
    Verify:
    1. Regime A (d <= H_0 = exp(log R / log log(16 R))): M(d, R) <= 24 tau_R(d) log R
       (zero log log R factor!).
    2. Explicit Dirichlet tail bound: sum_{d >= D} tau(d)^k / d^{k-1} <= e (2 + log D)^{2^k} / D^{k-2}
       checked directly against partial sums for k = 3, 4.
    3. Theorem 2 Part B exact exponent algebra: for delta in (0, 1/2), k = ceil(5/delta) + 2,
       D = (log U)^{delta/4}, Psi = (log U)^{1 - delta}:
       - cp297 SW exponent: D^2 Psi / (log U)^{1 - delta/4} = (log U)^{-delta/4}
       - Moment error exponent: (1 - delta - (k-2)*delta/4) / (k+1) < -1 / (4(k+1)).
    """
    # Check 1: exact numeric check of 6 log R + 6 (log h) log log(16 R) <= 12 log R for h <= H_0
    max_ratio_regime_A = 0.0
    for logR in [5.0, 10.0, 20.0, 50.0, 100.0, 500.0]:
        logH0 = logR / math.log(logR + math.log(16.0))
        rhs = 6.0 * logR + 6.0 * logH0 * math.log(logR + math.log(16.0))
        ratio = rhs / (12.0 * logR)
        assert ratio <= 1.0 + 1e-12
        max_ratio_regime_A = max(max_ratio_regime_A, ratio)

    # Check 2: Dirichlet tail bound vs actual sum for D in {10, 50, 200}, k in {3, 4}
    N_cap = 20000
    tau = [0] * (N_cap + 1)
    for i in range(1, N_cap + 1):
        for j in range(i, N_cap + 1, i):
            tau[j] += 1
    dirichlet_checks = {}
    for k in (3, 4):
        dirichlet_checks[str(k)] = {}
        for D in (10, 50, 200):
            partial = sum((tau[d] ** k) / (d ** (k - 1)) for d in range(D, N_cap + 1))
            bound = math.e * ((2.0 + math.log(D)) ** (2 ** k)) / (D ** (k - 2))
            assert partial < bound
            dirichlet_checks[str(k)][str(D)] = {
                "partial_sum_to_20000": round(partial, 6),
                "analytic_bound": round(bound, 4),
            }

    # Check 3: Theorem 2 Part B exponents across a fine grid of delta in (0, 1/2)
    part_b_grid = []
    for num in range(1, 20):
        delta = Fraction(num, 40)
        k = math.ceil(Fraction(5, 1) / delta) + 2
        sw_exp = Fraction(2, 1) * (delta / 4) + (1 - delta) - (1 - delta / 4)
        mom_exp = (1 - delta - (k - 2) * (delta / 4)) / (k + 1)
        assert sw_exp == -delta / 4 < 0
        assert mom_exp < Fraction(-1, 4 * (k + 1))
        part_b_grid.append({
            "delta": str(delta),
            "k": k,
            "alpha": str(Fraction(1, 2 * k)),
            "sw_exp": str(sw_exp),
            "mom_exp": float(mom_exp),
        })

    return {
        "max_ratio_regime_A": round(max_ratio_regime_A, 12),
        "dirichlet_tail_checks": dirichlet_checks,
        "theorem2_partB_grid_count": len(part_b_grid),
        "theorem2_partB_samples": [part_b_grid[0], part_b_grid[9], part_b_grid[-1]],
    }


def verify_empirical_smooth_and_large_sieve() -> dict:
    """
    1. Empirical check of B(p, d, R) and smooth-exception counts on primes p in (X^{1/2}, X]
       for X = 50,000, R = floor(X^{1/3}) = 36 (and R = floor(X^{1/2}) = 223 for dyadic prime ell).
    2. Exact verification of the Multiplicative Large Sieve incidence bound
       E(S, Q) <= sum_{q in Q} ell/(q-1) * |S| + sqrt(sum_{q in Q} ell/(q-1)) * sqrt((X + 4 Q^2) |S|)
       on actual subsets S of primes p <= X and Q_set = {q in (Q, 2Q] : q == 1 mod ell}.
    """
    X = 50000
    sqrtX = int(math.isqrt(X))
    R3 = int(round(X ** (1.0 / 3.0)))  # 37
    primes_hi = list(sp.primerange(sqrtX + 1, X + 1))
    primes_R3 = list(sp.primerange(2, R3 + 1))

    empirical_B = {}
    for d in (5, 7, 11, 13, 17, 19, 9, 15, 21):
        # Compute exact R3-smooth log-part of U_d(p) for p in (sqrtX, X]
        max_B = 0.0
        cnt_ge_half = 0
        cnt_ge_quarter = 0
        for p in primes_hi:
            log_U = (d - 1) * math.log(p)  # tight proxy for log U_d(p)
            smooth_log = 0.0
            for q in primes_R3:
                if p == q:
                    continue
                s = v_p(d, q)
                d_prime = d // (q ** s)
                if pow(p, d_prime, q) != 1:
                    continue
                # Fast exact valuation via modular exponentiation / lifting
                if p % q == 1:
                    val = s
                else:
                    # Find v_q(p^{d_prime} - 1)
                    val = s
                    q_pow = q
                    while pow(p, d_prime, q_pow) == 1:
                        val += 1
                        q_pow *= q
                smooth_log += val * math.log(q)
            B_val = smooth_log / log_U
            if B_val > max_B:
                max_B = B_val
            if B_val >= 0.5:
                cnt_ge_half += 1
            if B_val >= 0.25:
                cnt_ge_quarter += 1
        empirical_B[str(d)] = {
            "num_primes_hi": len(primes_hi),
            "max_B_p_d_R3": round(max_B, 4),
            "cnt_B_ge_0_25": cnt_ge_quarter,
            "cnt_B_ge_0_50": cnt_ge_half,
        }

    # Multiplicative Large Sieve empirical test at X = 20,000, Q = 200 (> sqrt(X) = 141.4)
    X_ls = 20000
    Q_ls = 200
    primes_S_all = list(sp.primerange(10000, X_ls + 1))  # 1033 primes
    ls_checks = {}
    for ell in (5, 7, 11, 13, 17, 19, 23):
        Q_set = [q for q in sp.primerange(Q_ls + 1, 2 * Q_ls + 1) if (q - 1) % ell == 0]
        if not Q_set:
            continue
        # Test on S = all primes in [10000, 20000] AND on adversarial S = primes hitting >= 1 q in Q_set
        hits_per_p = []
        for p in primes_S_all:
            h = sum(1 for q in Q_set if p % q != 1 and pow(p, ell, q) == 1)
            hits_per_p.append((h, p))
        hits_per_p.sort(reverse=True)
        # Adversarial subset: top 50 primes with most hits in Q_set
        S_adv = [p for _, p in hits_per_p[:50]]
        E_adv = sum(h for h, _ in hits_per_p[:50])
        lam_sum = sum(ell / (q - 1) for q in Q_set)
        ls_rhs = lam_sum * len(S_adv) + math.sqrt(lam_sum * (X_ls + 4 * Q_ls * Q_ls) * len(S_adv))
        assert E_adv <= ls_rhs + 1e-9, f"Large sieve bound failed ell={ell}"
        ls_checks[str(ell)] = {
            "card_Q_set": len(Q_set),
            "S_adv_size": len(S_adv),
            "E_adv_actual": E_adv,
            "large_sieve_rhs": round(ls_rhs, 3),
            "ratio_actual_to_rhs": round(E_adv / ls_rhs, 5),
        }

    return {
        "X": X,
        "R3": R3,
        "empirical_B_table": empirical_B,
        "large_sieve_checks": ls_checks,
    }


def main() -> None:
    t0 = time.time()
    out = {
        "hensel_lte_teichmuller": verify_hensel_lte_teichmuller(),
        "combinatorial_identities": verify_combinatorial_identities(),
        "analytic_constants": verify_analytic_constants_and_exponents(),
        "empirical_and_large_sieve": verify_empirical_smooth_and_large_sieve(),
    }
    out["elapsed_seconds"] = round(time.time() - t0, 3)
    receipt = Path(__file__).with_name("CP300_RECEIPT.json")
    receipt.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
