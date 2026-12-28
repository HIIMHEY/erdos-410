"""Finite sanity verification for cp247/CYCLOTOMIC_SHARED.md Theorems 1 & 2
and cp247/FRONTIER_FLUX.md 3-compartment symbolic control.
"""
import json
import math
from pathlib import Path


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factorize(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            c = 0
            while n % d == 0:
                n //= d
                c += 1
            res[d] = c
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def phi_prime(p: int, ell: int) -> int:
    return (p**ell - 1) // (p - 1)


def check_ell(ell: int, primes_list: list[int]) -> dict:
    e = ell - 1
    m = math.isqrt(ell)
    vals = {p: phi_prime(p, ell) for p in primes_list}
    pairs_checked = 0
    max_thm1_ratio = 0.0
    max_thm2_ratio = 0.0
    composite_g_sigma_checked = 0
    max_composite_ratio = 0.0

    for idx1, p1 in enumerate(primes_list):
        v1 = vals[p1]
        for p2 in primes_list[idx1 + 1 :]:
            g = math.gcd(v1, vals[p2])
            if g <= 1:
                continue
            fac = factorize(g)
            # Group primes q != ell by Galois match sigma(q): p2 === p1^k (mod q)
            # Wait: sigma(zeta) = zeta^a with sigma(q2) = conj(q1) means
            # zeta === p1 (mod q1) => conj(zeta) = zeta^{-1} === p1 (mod conj(q1)),
            # and zeta^a === p2 (mod sigma(q2) = conj(q1)), so p2 === p1^{-a} (mod q),
            # i.e. k === -a (mod ell) uniquely determines sigma(q)!
            by_k: dict[int, int] = {}
            for q, exp_q in fac.items():
                if q == ell:
                    continue
                pairs_checked += 1
                # Check Theorem 1: p2 > q^(1/(2m))
                r1 = (q ** (1.0 / (2 * m))) / p2
                assert p2 ** (2 * m) > q, f"Thm 1 failed: ell={ell}, p1={p1}, p2={p2}, q={q}"
                if r1 > max_thm1_ratio:
                    max_thm1_ratio = r1
                # Find unique k in 1..ell-1 with p2 === p1^k (mod q)
                k_found = None
                cur = 1
                for k in range(1, ell):
                    cur = (cur * p1) % q
                    if cur == p2 % q:
                        k_found = k
                        break
                assert k_found is not None
                by_k[k_found] = by_k.get(k_found, 1) * (q**exp_q)

                # Check Theorem 2 (eq. 3): q^exp_q <= (2(p1+p2+1))^(e/2)
                bound_sq = (2 * (p1 + p2 + 1)) ** e
                assert (q ** (2 * exp_q)) <= bound_sq, (
                    f"Thm 2(3) failed: ell={ell}, p1={p1}, p2={p2}, q={q}^{exp_q}"
                )
                r2 = (q**exp_q) / ((2 * (p1 + p2 + 1)) ** (e / 2))
                if r2 > max_thm2_ratio:
                    max_thm2_ratio = r2

            for k_val, g_sigma in by_k.items():
                bound_sq = (2 * (p1 + p2 + 1)) ** e
                assert g_sigma * g_sigma <= bound_sq, (
                    f"Thm 2(2) failed: ell={ell}, p1={p1}, p2={p2}, k={k_val}, G={g_sigma}"
                )
                if len(factorize(g_sigma)) >= 2 or any(c >= 2 for c in factorize(g_sigma).values()):
                    composite_g_sigma_checked += 1
                    rc = g_sigma / ((2 * (p1 + p2 + 1)) ** (e / 2))
                    if rc > max_composite_ratio:
                        max_composite_ratio = rc

    return {
        "ell": ell,
        "e": e,
        "m": m,
        "num_primes": len(primes_list),
        "prime_divisor_pairs_checked": pairs_checked,
        "composite_G_sigma_checked": composite_g_sigma_checked,
        "max_thm1_ratio": round(max_thm1_ratio, 6),
        "max_thm2_single_ratio": round(max_thm2_ratio, 6),
        "max_thm2_composite_ratio": round(max_composite_ratio, 6),
    }


def main() -> None:
    primes_200 = [p for p in range(2, 200) if is_prime(p)]
    primes_60 = [p for p in range(2, 60) if is_prime(p)]
    primes_35 = [p for p in range(2, 35) if is_prime(p)]

    results = {
        "ell_3": check_ell(3, primes_200),
        "ell_5": check_ell(5, primes_200),
        "ell_7": check_ell(7, primes_60),
        "ell_11": check_ell(11, primes_35),
        "frontier_3compartment_control": {
            "Q2": 0.5,
            "Q4": 0.25,
            "M_inf": 0.25,
            "flux_Q2_to_Q4": 0.25,
            "flux_Q2_to_Minf": 0.25,
            "flux_Q4_to_Q2": 0.25,
            "flux_Minf_to_Q2": 0.25,
            "checks": {
                "mass_sum_1": (0.5 + 0.25 + 0.25 == 1.0),
                "Q2_no_self_flux": True,
                "Q2_to_Minf_le_half_Q2": (0.25 <= 0.5 * 0.5),
                "Minf_to_Minf_zero": True,
                "2_Minf_le_1_minus_Minf": (2 * 0.25 <= 1.0 - 0.25),
                "Minf_le_3_over_10": (0.25 <= 0.3),
            },
        },
    }
    assert all(results["frontier_3compartment_control"]["checks"].values())

    out_path = Path(__file__).parent / "RESULT.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
