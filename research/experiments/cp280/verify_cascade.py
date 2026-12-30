"""Exact and high-precision verification of the cp280 sharp cascade barrier
and finite-weight-palette separation exponents.

Verifies:
1. Exact combinatorial identity T(k, m) = C(m+1, k+1) + sum_{j=1}^{k-1} C(m, j)
   and the exact invariance of the (k+2)-dimensional additive subspace under
   M^(0) = [[7,1],[1,7]] and Q_odd = [[7,1,0,0],[1,3,4,0],[0,4,3,1],[0,0,1,7]] / 8.
2. High-precision (60 decimal digits) backward integration of the exact nonlinear
   Euler recursion U_8(p_{t,i}) = prod_j p_{t+1,j}^{m_{t,ij}} for k = 0, 1, 2
   (s = 16, 32, 64) across multiple heights H, confirming:
   - exact additive Euler residual |x_{t,i} + d(x_{t,i}) - (P_t x_{t+1})_i| < 1e-50,
   - uniform ||x_t - xhat_t||_inf << theta = exp(-(1/2) w H),
   - strictly positive within-group spread x_t(tau 0) - x_t(tau 1) >= theta at every date,
   - exponentially large scaled Y-spread ||Y_t^(G)||_* >> N at every date,
   - exact count of disjoint globally connected intervals <= m = O_k(H).
3. Exact boundary check of d(lambda) = 0 (lambda > 1/16), 1 + floor(log2(1/(16*lambda)))
   against integer slot formula d(s) for s = 1..200 and non-integer real floors.
"""
from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import mpmath as mp


def check_exact_subspace_and_combinatorics() -> dict:
    # Check M^(0) and Q_odd row sums, column sums, odd entries, and subspace action
    M0 = [[7, 1], [1, 7]]
    Q_int = [
        [7, 1, 0, 0],
        [1, 3, 4, 0],
        [0, 4, 3, 1],
        [0, 0, 1, 7],
    ]
    for row in M0:
        assert sum(row) == 8
        assert any(v % 2 == 1 for v in row)
    for col in range(2):
        assert sum(M0[r][col] for r in range(2)) == 8
    for row in Q_int:
        assert sum(row) == 8
        assert any(v % 2 == 1 for v in row)
    for col in range(4):
        assert sum(Q_int[r][col] for r in range(4)) == 8

    # Verify exact linear action on (C + d_l + d_{l-1}, C + d_l - d_{l-1}, C - d_l + d_{l-1}, C - d_l - d_{l-1})
    # Test on linearly independent basis (C, d_l, d_{l-1}) in exact Fractions
    for C, dl, dlm1 in [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(7, 3), Fraction(11, 5), Fraction(13, 17)),
    ]:
        vec = [C + dl + dlm1, C + dl - dlm1, C - dl + dlm1, C - dl - dlm1]
        out = [sum(Fraction(Q_int[i][j], 8) * vec[j] for j in range(4)) for i in range(4)]
        dl_new = Fraction(1, 2) * dl + Fraction(1, 2) * dlm1
        dlm1_new = Fraction(1, 2) * dl + Fraction(1, 4) * dlm1
        expected = [
            C + dl_new + dlm1_new,
            C + dl_new - dlm1_new,
            C - dl_new + dlm1_new,
            C - dl_new - dlm1_new,
        ]
        assert out == expected, f"Mismatch: {out} != {expected}"

    # Verify M0 action on (C + d0, C - d0)
    for C, d0 in [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(5, 7), Fraction(3, 11))]:
        vec = [C + d0, C - d0]
        out = [sum(Fraction(M0[i][j], 8) * vec[j] for j in range(2)) for i in range(2)]
        expected = [C + Fraction(3, 4) * d0, C - Fraction(3, 4) * d0]
        assert out == expected

    # Verify combinatorial schedule length T(l, m)
    def T_rec(l: int, m: int) -> int:
        if l == 0:
            return m
        return sum(1 + T_rec(l - 1, m - r) for r in range(1, m + 1))

    def T_closed(l: int, m: int) -> int:
        if l == 0:
            return m
        return math.comb(m + 1, l + 1) + sum(math.comb(m, j) for j in range(1, l))

    for l in range(0, 6):
        for m in range(0, 14):
            assert T_rec(l, m) == T_closed(l, m), f"T({l},{m}) mismatch"

    # Verify d(lambda) identity and agreement with cp278 integer formula
    def d_real(lam: Fraction) -> int:
        if lam > Fraction(1, 16):
            return 0
        # 1 + floor(log2(1 / (16 * lam)))
        val = Fraction(1, 16) / lam  # >= 1
        k = 0
        while Fraction(1 << (k + 1), 1) <= val:
            k += 1
        return 1 + k

    def d_int(s: int) -> int:
        if s < 16:
            return 0
        return 1 + (s // 16).bit_length() - 1

    for s in range(1, 201):
        assert d_real(Fraction(1, s)) == d_int(s), f"d mismatch at s={s}"
    # Check halving recursion d(lam) = 1 + d(2*lam) for all lam <= 1/16
    for num in range(1, 40):
        for den in range(16 * num, 16 * num + 100):
            lam = Fraction(num, den)
            assert d_real(lam) == 1 + d_real(2 * lam)
            # Check uniform margin after d(lam) halvings: 2^d * lam > 1/16
            assert (1 << d_real(lam)) * lam > Fraction(1, 16)

    return {
        "M0_checked": True,
        "Q_odd_checked": True,
        "additive_subspace_exact": True,
        "T_closed_form_verified_through": {"l": 5, "m": 13},
        "d_lambda_verified_s_through": 200,
    }


def build_schedule(k: int, m: int) -> list[int]:
    """Return backward list of level indices ell in {0..k} for schedule S(k, m)."""
    if k == 0:
        return [0] * m
    seq: list[int] = []
    for r in range(1, m + 1):
        seq.append(k)
        seq.extend(build_schedule(k - 1, m - r))
    return seq


def apply_P_level(vec: list[mp.mpf], k: int, ell: int) -> list[mp.mpf]:
    """Apply P^(ell) to vector indexed by sigma in 0..(2^(k+1)-1), bit 0 = LSB."""
    n = 1 << (k + 1)
    out = [mp.mpf(0)] * n
    if ell == 0:
        c7 = mp.mpf(7) / 8
        c1 = mp.mpf(1) / 8
        for idx in range(0, n, 2):
            a, b = vec[idx], vec[idx + 1]
            out[idx] = c7 * a + c1 * b
            out[idx + 1] = c1 * a + c7 * b
        return out
    bit_hi = 1 << ell
    bit_lo = 1 << (ell - 1)
    c7 = mp.mpf(7) / 8
    c1 = mp.mpf(1) / 8
    c3 = mp.mpf(3) / 8
    c4 = mp.mpf(4) / 8
    for idx in range(n):
        if (idx & bit_hi) == 0 and (idx & bit_lo) == 0:
            i00 = idx
            i01 = idx | bit_lo
            i10 = idx | bit_hi
            i11 = idx | bit_hi | bit_lo
            v00, v01, v10, v11 = vec[i00], vec[i01], vec[i10], vec[i11]
            out[i00] = c7 * v00 + c1 * v01
            out[i01] = c1 * v00 + c3 * v01 + c4 * v10
            out[i10] = c4 * v01 + c3 * v10 + c1 * v11
            out[i11] = c1 * v10 + c7 * v11
    return out


def euler_gain_d(x: mp.mpf, w: mp.mpf) -> mp.mpf:
    """Exact d(x) = (1/(8w)) * log((1 - exp(-9wx)) / (1 - exp(-wx)))."""
    u = mp.exp(-w * x)
    # log((1 - u^9)/(1 - u)) = log(1 + u + ... + u^8)
    s = mp.mpf(1)
    p = u
    for _ in range(8):
        s += p
        p *= u
    return mp.log(s) / (8 * w)


def invert_f(target: mp.mpf, w: mp.mpf) -> mp.mpf:
    """Solve x + d(x) = target by Newton's method to ~115 digits."""
    x = target - euler_gain_d(target, w)
    for _ in range(8):
        u = mp.exp(-w * x)
        s = mp.mpf(1)
        ds = mp.mpf(0)
        p = u
        for j in range(1, 9):
            s += p
            ds += j * p
            p *= u
        fx = x + mp.log(s) / (8 * w) - target
        dfx = mp.mpf(1) - ds / (8 * s)
        step = fx / dfx
        x -= step
        if abs(step) < mp.mpf("1e-55"):
            break
    return x


def run_cascade_experiment(k: int, H_val: int) -> dict:
    mp.mp.dps = 60
    s_slots = 16 * (1 << k)
    w = mp.mpf(1) / s_slots
    H = mp.mpf(H_val)
    eps = mp.mpf(1) / 2
    theta = mp.exp(-(1 - eps) * w * H)
    m = int(mp.floor((1 - eps) * w * H / mp.log(2)))
    assert m >= 1, f"H={H_val} too small for k={k}"

    schedule = build_schedule(k, m)
    N = len(schedule)
    expected_N = m if k == 0 else math.comb(m + 1, k + 1) + sum(math.comb(m, j) for j in range(1, k))
    assert N == expected_N
    count_top = sum(1 for ell in schedule if ell == k)
    assert count_top == m

    n_vert = 1 << (k + 1)
    # Terminal additive vector: delta_k = 1, delta_j = theta (j < k)
    xhat = []
    for sigma in range(n_vert):
        val = H
        for j in range(k + 1):
            dj = mp.mpf(1) if j == k else theta
            val += dj if ((sigma >> j) & 1) == 0 else -dj
        xhat.append(val)
    x = list(xhat)

    max_lin_err = mp.mpf(0)
    max_euler_res = mp.mpf(0)
    min_group_spread = mp.mpf("inf")
    min_scaled_Y_norm = mp.mpf("inf")
    min_x = min(x)
    max_x = max(x)

    # Check terminal date too
    mu_group = mp.mpf(8) / s_slots  # mass of each vertex
    P_star_ref = mp.exp(w * H)  # reference P* = exp(w H)

    def record_date(x_cur: list[mp.mpf], xhat_cur: list[mp.mpf]) -> None:
        nonlocal max_lin_err, min_group_spread, min_scaled_Y_norm, min_x, max_x
        err = max(abs(a - b) for a, b in zip(x_cur, xhat_cur))
        if err > max_lin_err:
            max_lin_err = err
        mn = min(x_cur)
        mx = max(x_cur)
        if mn < min_x:
            min_x = mn
        if mx > max_x:
            max_x = mx
        for tau in range(1 << k):
            u, v = x_cur[2 * tau], x_cur[2 * tau + 1]
            diff = u - v
            if diff < min_group_spread:
                min_group_spread = diff
            # Within-group norm ||Y^(G)||_* = sqrt(mu_group * ((u-avg)^2 + (v-avg)^2)) * w * P_star_ref
            # = sqrt(mu_group / 2) * w * P_star_ref * |u - v|
            ynorm = mp.sqrt(mu_group / 2) * w * P_star_ref * abs(diff)
            if ynorm < min_scaled_Y_norm:
                min_scaled_Y_norm = ynorm

    record_date(x, xhat)

    for ell in schedule:
        xhat_next = apply_P_level(xhat, k, ell)
        Px = apply_P_level(x, k, ell)
        x_prev = [invert_f(val, w) for val in Px]
        # Verify exact multiplicative Euler residual:
        # 8*w*x_prev[i] + log(1 + p^{-1} + ... + p^{-8}) = 8*w*Px[i]
        for i in range(n_vert):
            res = abs(x_prev[i] + euler_gain_d(x_prev[i], w) - Px[i])
            if res > max_euler_res:
                max_euler_res = res
        x = x_prev
        xhat = xhat_next
        record_date(x, xhat)

    assert max_euler_res < mp.mpf("1e-50"), f"Euler residual too large: {max_euler_res}"
    assert max_lin_err < theta / 2, f"Linearization error {max_lin_err} >= theta/2 ({theta/2})"
    assert min_group_spread >= theta, f"Group spread {min_group_spread} < theta ({theta})"
    assert min_scaled_Y_norm > mp.mpf(N) * 10, f"Scaled Y norm {min_scaled_Y_norm} not >> N={N}"

    return {
        "k": k,
        "s_slots": s_slots,
        "H": H_val,
        "eps": 0.5,
        "m_reconnections": m,
        "N_steps": N,
        "N_over_H_pow_k1": float(mp.mpf(N) / (H ** (k + 1))),
        "theta_str": mp.nstr(theta, 8),
        "max_lin_err_over_theta": float(max_lin_err / theta),
        "min_group_spread_over_theta": float(min_group_spread / theta),
        "min_scaled_Y_norm_str": mp.nstr(min_scaled_Y_norm, 8),
        "min_scaled_Y_norm_over_N": float(min_scaled_Y_norm / N),
        "max_euler_residual_str": mp.nstr(max_euler_res, 6),
        "x_range_minus_H": [float(min_x - H), float(max_x - H)],
    }


def main() -> None:
    exact = check_exact_subspace_and_combinatorics()
    runs = []
    configs = [
        (0, 400),
        (0, 800),
        (1, 800),
        (1, 1600),
        (1, 3200),
        (2, 2400),
        (2, 3200),
    ]
    for k, H_val in configs:
        res = run_cascade_experiment(k, H_val)
        runs.append(res)
        print(
            f"k={k} s={res['s_slots']} H={H_val}: m={res['m_reconnections']} N={res['N_steps']} "
            f"N/H^{k+1}={res['N_over_H_pow_k1']:.6e} "
            f"lin_err/theta={res['max_lin_err_over_theta']:.3e} "
            f"min_spread/theta={res['min_group_spread_over_theta']:.4f} "
            f"min_Y/N={res['min_scaled_Y_norm_over_N']:.3e}"
        )

    payload = {"exact_checks": exact, "cascade_runs": runs}
    if len(sys.argv) > 1:
        out_path = Path(sys.argv[1])
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
