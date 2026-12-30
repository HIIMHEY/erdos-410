"""Independent audit script for cp293 (OUTPUT_CUTOFF.md).

Replays research/experiments/cp293/check.py without modifying originals and runs
independent exact/high-precision checks of all analytic claims in cp293 §§1-3.
"""
from __future__ import annotations
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
import mpmath as mp
from sympy import factorint, primerange

ROOT = Path(__file__).resolve().parents[3]
CP293_CHECK = ROOT / "research/experiments/cp293/check.py"
CP293_JSON = ROOT / "research/experiments/cp293/check.json"
OUT_JSON = Path(__file__).resolve().parent / "AUDIT_CP293_RECEIPT.json"


def val(n: int, q: int) -> int:
    k = 0
    while n % q == 0:
        n //= q
        k += 1
    return k


def main() -> None:
    mp.mp.dps = 50

    # 1. Byte-exact replay of cp293/check.py
    pre_py = hashlib.sha256(CP293_CHECK.read_bytes()).hexdigest()
    pre_json = hashlib.sha256(CP293_JSON.read_bytes()).hexdigest()
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(CP293_CHECK)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    post_py = hashlib.sha256(CP293_CHECK.read_bytes()).hexdigest()
    post_json = hashlib.sha256(CP293_JSON.read_bytes()).hexdigest()
    assert pre_py == post_py and pre_json == post_json
    orig_obj = json.loads(CP293_JSON.read_text(encoding="utf-8"))
    replay_obj = json.loads(proc.stdout)
    assert replay_obj == orig_obj, f"Mismatch: {replay_obj} vs {orig_obj}"
    byte_match = proc.stdout.replace("\r\n", "\n") == CP293_JSON.read_text(encoding="utf-8").replace("\r\n", "\n")

    # 2. Check monotonicity of f(q) = q * exp(-2*c_* * b(q)) on q >= 16
    c_star = Fraction(5, 519)
    assert c_star > Fraction(1, 104)
    c_star_mp = mp.mpf(5) / mp.mpf(519)
    # Exact log-derivative is (1/q) * (1 - 2*c_* * (w - 1) / w^2), w = log(log(q))
    # Max of (w - 1)/w^2 over w > 0 is 1/4 at w = 2 (q = exp(exp(2)) ~ 1618.18)
    min_deriv_factor = 1 - 2 * c_star_mp * mp.mpf("0.25")
    assert min_deriv_factor > mp.mpf("0.995")
    grid_qs = [16, 17, 20, 50, 100, 1000, 1618, 1619, 10**4, 10**9, 10**50]
    vals_f = [mp.mpf(q) * mp.exp(-2 * c_star_mp * mp.log(q) / mp.log(mp.log(q))) for q in grid_qs]
    assert all(vals_f[i] < vals_f[i + 1] for i in range(len(vals_f) - 1))

    # 3. Check sum_{k|d} k^{-1/2} <= prod_{l|d} (1 - l^{-1/2})^{-1} and explicit C
    max_ratio_sqrt = mp.mpf(0)
    for d in range(2, 5001):
        fac = factorint(d)
        # Exact divisor sum of k^{-1/2} = prod_{l^a || d} (1 - l^{-(a+1)/2}) / (1 - l^{-1/2})
        lhs = mp.mpf(1)
        rhs = mp.mpf(1)
        for l, a in fac.items():
            x = mp.mpf(l) ** mp.mpf("-0.5")
            lhs *= (1 - x ** (a + 1)) / (1 - x)
            rhs *= 1 / (1 - x)
        assert lhs < rhs
        ratio = mp.log(rhs) / mp.sqrt(mp.log(d))
        if ratio > max_ratio_sqrt:
            max_ratio_sqrt = ratio

    # 4. Extended exact order/lifting decomposition and B(p, d, R) check
    ext_packets = 0
    max_lift_err = mp.mpf(0)
    for p in primerange(2, 60):
        for d in range(2, 21):
            u_val = (p**d - 1) // (p - 1)
            fac = {int(q): int(k) for q, k in factorint(u_val).items()}
            lift_sum = mp.mpf(0)
            intr_by_h: dict[int, int] = {}
            for q, k in fac.items():
                assert q != p
                if q == 2:
                    assert p % 2 == 1 and d % 2 == 0
                    extra = k - val(d, 2)
                    assert extra == (0 if p % 4 == 1 else val(p + 1, 2) - 1)
                    assert extra * mp.log(2) <= mp.log(p + 1)
                    lift_sum += k * mp.log(2)
                else:
                    h = 1
                    cur = p % q
                    while cur != 1:
                        cur = (cur * p) % q
                        h += 1
                    assert d % h == 0 and (q - 1) % h == 0
                    if h == 1:
                        assert k == val(d, q)
                        lift_sum += k * mp.log(q)
                    else:
                        vh = val(p**h - 1, q)
                        assert k == vh + val(d, q)
                        lift_sum += val(d, q) * mp.log(q)
                        intr_by_h[h] = intr_by_h.get(h, 1) * (q**vh)
            for h, part in intr_by_h.items():
                assert (p**h - 1) % part == 0
                assert mp.log(part) < h * mp.log(p)
            # Check total lifting + q=2 <= log(d) + log(p+1)
            assert lift_sum <= mp.log(d) + mp.log(p + 1) + mp.mpf("1e-30")
            # Check log U_d(p) >= (d/2) log p
            assert mp.log(u_val) >= mp.mpf(d) / 2 * mp.log(p)
            ext_packets += 1

    # 5. Check cp293 §2 pointwise boundary threshold & direct repair edge cases
    # At beta = 1/2, gamma = c_*/4: z_crit = (c_*/2) * (c_*/4 + log(2)/2)
    z_crit = (c_star_mp / 2) * (c_star_mp / 4 + mp.log(2) / 2)
    assert z_crit > mp.mpf("0.0016")

    # Verify asymptotic expansion of b(Y(L)) at large L
    beta = mp.mpf("0.5")
    gamma = c_star_mp / 4
    z_test = mp.mpf("0.001")  # < z_crit
    s0 = 2 * z_test - c_star_mp * (gamma - beta * mp.log(beta))
    assert s0 < 0
    asymp_checks = []
    for logL in [10**4, 10**6, 10**9]:
        L = mp.exp(mp.mpf(logL))
        v = mp.log(mp.mpf(logL))
        bL = mp.mpf(logL) / v
        jL = bL / v
        logY = beta * mp.mpf(logL) + gamma * bL + z_test * jL
        bY = logY / mp.log(logY)
        approx_bY = beta * bL + (gamma - beta * mp.log(beta)) * jL
        rel_err = abs(bY - approx_bY) / jL
        asymp_checks.append({"logL": logL, "rel_err_over_jL": float(rel_err)})
        assert rel_err < mp.mpf("0.05")

    # 6. Check §3 dyadic auxiliary enlargement K = max(kappa, exp(-b(W_l)))
    dyadic_checks = []
    for logH in [100, 1000, 10000]:
        for logM_ratio in [0.1, 0.5, 1.0]:
            logM = logH * logM_ratio
            logW = 0.5 * (logM + logH)
            bW = logW / math.log(logW)
            for kappa_exp in [0.0, -0.5 * bW, -1.0 * bW, -10.0 * bW]:
                logK = max(kappa_exp, -bW)
                logY = 0.5 * logK + logW - 0.5 * math.log(2 * logW) + 0.5 * (5.0 / 600.0) * bW
                ratio_b = (logY / math.log(logY)) / bW
                assert 0.85 < ratio_b < 1.15
                dyadic_checks.append({
                    "logH": logH, "logM_ratio": logM_ratio,
                    "kappa_over_bW": round(kappa_exp / bW, 3),
                    "bY_over_bW": round(ratio_b, 6),
                })

    receipt = {
        "cp293_check_py_sha256": pre_py,
        "cp293_check_json_sha256": pre_json,
        "replay_json_equal": True,
        "replay_text_equal": byte_match,
        "replay_output": replay_obj,
        "min_log_deriv_factor_q_ge_16": str(min_deriv_factor)[:20],
        "max_divisor_euler_ratio_d_le_5000": str(max_ratio_sqrt)[:20],
        "extended_packets_checked": ext_packets,
        "pointwise_z_crit": str(z_crit)[:20],
        "asymp_bY_checks": asymp_checks,
        "dyadic_enlargement_checks_count": len(dyadic_checks),
        "verdict": "PASS",
    }
    OUT_JSON.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
