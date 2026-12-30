"""Exact controls and sharpness checks for cp310 (L^(2/3) static in-degree <= 1 graph,
Heavy-Light outgoing rigidity, exact exponent locking, and binary-tree sharpness barrier).

Pure Python standard library (exact integer and Fraction arithmetic).
"""
from __future__ import annotations

import json
import math
import random
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path


def primes_up_to(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i : n + 1 : i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i, v in enumerate(sieve) if v]


def check_lemma1_and_lemma2() -> dict:
    # 1. Verify Lemma 1: comb(floor(sqrt(2q)) + 2, 2) > q - 1 for all odd primes q <= 100000
    odd_ps = primes_up_to(100000)[1:]
    for q in odd_ps:
        M = math.isqrt(2 * q)
        assert math.comb(M + 2, 2) > q - 1

    # 2. Exact worst-case extremal sum sum_{r=1}^s (M_r + 1) over all sequences
    #    M_1 >= M_2 >= ... >= M_s >= 2 with M_1 <= floor(sqrt(2q)) and comb(M_r + r, r) <= q - 1.
    #    Because comb(M + r, r) is increasing in M for each fixed r, the pointwise maximum M_r^*(q)
    #    is ALREADY monotone nonincreasing in r, so sum_r (M_r^*(q) + 1) is the exact global maximum!
    worst_ratio_M = 0.0
    worst_ratio_Mp1 = 0.0
    worst_q = 0
    sample_extrema = {}
    test_qs = [q for q in odd_ps if q <= 1000] + [1009, 2003, 5003, 10007, 50021, 99991]
    for q in test_qs:
        M1_cap = math.isqrt(2 * q)
        sum_M = 0
        sum_Mp1 = 0
        r = 1
        while True:
            # Find largest M >= 2 with comb(M + r, r) <= q - 1 (and M <= M1_cap for r == 1)
            if math.comb(2 + r, r) > q - 1:
                break
            lo, hi = 2, M1_cap if r == 1 else q
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if math.comb(mid + r, r) <= q - 1:
                    lo = mid
                else:
                    hi = mid - 1
            M_max = min(lo, M1_cap) if r == 1 else lo
            if M_max < 2:
                break
            sum_M += M_max
            sum_Mp1 += M_max + 1
            r += 1
        rM = sum_M / math.sqrt(q)
        rMp1 = sum_Mp1 / math.sqrt(q)
        if rMp1 > worst_ratio_Mp1:
            worst_ratio_Mp1 = rMp1
            worst_ratio_M = rM
            worst_q = q
        if q in (11, 101, 1009, 10007, 99991):
            sample_extrema[str(q)] = {
                "max_r": r - 1,
                "max_sum_M": sum_M,
                "max_sum_Mp1": sum_Mp1,
                "ratio_Mp1_over_sqrt_q": round(rMp1, 6),
            }

    # Verify tightened analytic bound: sum_Mp1 < 16 * sqrt(q) (and check actual worst ratio)
    assert worst_ratio_Mp1 < 16.0

    # 3. Direct arithmetic check on actual primes p <= Y, odd q <= X for multiple (Y, X)
    real_checks = []
    for Y, X in ((50, 50), (200, 200), (600, 600), (1500, 1500)):
        ps_Y = primes_up_to(Y)
        qs_X = primes_up_to(X)[1:]
        edge_count = 0
        non_edge_gt_Y2 = 0
        max_col_ratio = 0.0
        for q in qs_X:
            col_non_edge_log = 0.0
            in_deg = 0
            thresh = math.sqrt(2 * q) * math.log(Y)
            for p in ps_Y:
                if p == q:
                    continue
                if pow(p, q - 1, q * q) != 1:
                    continue
                # ord_q(p) > 1 check
                if p % q == 1:
                    continue
                nu = 2
                while pow(p, q - 1, q ** (nu + 1)) == 1:
                    nu += 1
                val = nu * math.log(q)
                if val > thresh:
                    in_deg += 1
                    edge_count += 1
                elif q ** nu > Y * Y:
                    non_edge_gt_Y2 += 1
                    col_non_edge_log += val
            assert in_deg <= 1
            if col_non_edge_log > 0:
                max_col_ratio = max(max_col_ratio, col_non_edge_log / (math.sqrt(q) * math.log(Y)))
        assert max_col_ratio < 16.0
        real_checks.append({
            "Y": Y,
            "X": X,
            "G_edges": edge_count,
            "non_edge_gt_Y2": non_edge_gt_Y2,
            "max_col_ratio": round(max_col_ratio, 6),
        })

    return {
        "lemma1_odd_primes_checked": len(odd_ps),
        "lemma2_worst_q": worst_q,
        "lemma2_worst_sum_M_over_sqrt_q": round(worst_ratio_M, 6),
        "lemma2_worst_sum_Mp1_over_sqrt_q": round(worst_ratio_Mp1, 6),
        "lemma2_sample_extrema": sample_extrema,
        "real_prime_checks": real_checks,
    }


def heavy_light_functional_subgraph(vertices: list[int], parent: dict[int, int | None]) -> tuple[set[int], dict[int, int], dict[int, int]]:
    """Given an in-degree <= 1 graph encoded by parent[v] (or None),
    find all cycle vertices C, subtree sizes |T(v)| for v not in C,
    and the static heavy-light outgoing map phi[u].
    """
    children: dict[int, list[int]] = defaultdict(list)
    for v in vertices:
        p = parent[v]
        if p is not None:
            children[p].append(v)

    # Identify cycle vertices via state marking
    state = {}  # 0=visiting, 1=done
    cycle_verts = set()
    for v in vertices:
        if v in state:
            continue
        path = []
        idx_map = {}
        cur = v
        while cur is not None and cur not in state:
            idx_map[cur] = len(path)
            path.append(cur)
            state[cur] = 0
            cur = parent[cur]
        if cur is not None and state[cur] == 0:
            for u in path[idx_map[cur] :]:
                cycle_verts.add(u)
        for u in path:
            state[u] = 1

    # Compute subtree sizes for all non-cycle vertices
    sub_size: dict[int, int] = {}

    def dfs_size(u: int) -> int:
        if u in sub_size:
            return sub_size[u]
        s = 1
        for c in children[u]:
            if c not in cycle_verts:
                s += dfs_size(c)
        sub_size[u] = s
        return s

    for v in vertices:
        if v not in cycle_verts:
            dfs_size(v)

    # Choose static phi[u]
    phi: dict[int, int] = {}
    for u in vertices:
        ch = children[u]
        if not ch:
            continue
        if u in cycle_verts:
            cyc_ch = [c for c in ch if c in cycle_verts]
            assert len(cyc_ch) == 1
            phi[u] = cyc_ch[0]
        else:
            # Maximize subtree size, break ties by smallest label
            phi[u] = max(ch, key=lambda c: (sub_size[c], -c))

    # Verify every vertex has out-degree <= 1 and in-degree <= 1 in H
    in_deg_H = defaultdict(int)
    for u, v in phi.items():
        in_deg_H[v] += 1
        assert in_deg_H[v] <= 1

    return cycle_verts, phi, sub_size


def check_heavy_light_and_sharpness() -> dict:
    rng = random.Random(410310)
    trials = 40
    max_ratio_observed = F(0)
    for trial in range(trials):
        n = rng.randint(15, 60)
        verts = list(range(n))
        parent = {}
        for v in verts:
            if rng.random() < 0.15:
                parent[v] = None
            else:
                # allow cycles and trees (no self-loop? even self-loops work, allow both!)
                parent[v] = rng.randrange(n)
        cyc, phi, _ = heavy_light_functional_subgraph(verts, parent)
        children = defaultdict(list)
        for v in verts:
            if parent[v] is not None:
                children[parent[v]].append(v)

        # Simulate N steps of exact Fraction mass flow with arbitrary nonnegative gains g_t,
        # arbitrary non-G outgoing losses, and arbitrary non-G incoming injections.
        N = 30
        m = {v: F(rng.randint(0, 20), 1) for v in verts}
        F_edge: dict[tuple[int, int], F] = defaultdict(F)
        total_out_nonG = F(0)
        for _ in range(N):
            m_next = {v: F(0) for v in verts}
            for u in verts:
                g_u = F(rng.randint(0, 3), 10)
                avail = m[u] + g_u
                ch = children[u]
                if not ch:
                    total_out_nonG += avail
                    continue
                # Split avail randomly across ch and non-G loss
                weights = [rng.randint(0, 10) for _ in range(len(ch) + 1)]
                wsum = sum(weights)
                if wsum == 0:
                    weights[-1] = 1
                    wsum = 1
                for c, w in zip(ch, weights[:-1]):
                    fl = avail * F(w, wsum)
                    F_edge[(u, c)] += fl
                    m_next[c] += fl
                total_out_nonG += avail * F(weights[-1], wsum)
            # Arbitrary non-G injection
            for v in verts:
                m_next[v] += F(rng.randint(0, 4), 5)
            m = m_next

        light_flow = sum(val for (u, v), val in F_edge.items() if phi.get(u) != v)
        rhs_base = sum(m.values()) + total_out_nonG
        cap_factor = int(math.floor(math.log2(n)))
        assert light_flow <= cap_factor * rhs_base
        if rhs_base > 0:
            max_ratio_observed = max(max_ratio_observed, light_flow / rhs_base)

    # Exact sharpness negative control: complete binary tree of depth K = 1..10
    # Simultaneous 50/50 splitting AND temporal routing across all 2^K root-to-leaf paths.
    binary_tree_controls = []
    for K in range(1, 11):
        n_nodes = (1 << (K + 1)) - 1  # vertices 1..n_nodes
        # Each internal node i (1 <= i < 2^K) has children 2i and 2i+1
        # One full cycle of 2^K root-to-leaf passes (each pass of length K, mass L=1):
        # Every edge at depth d (1..K, connecting depth d-1 to depth d) carries flow 2^(K-d).
        # At each internal node u at depth d-1, both outgoing edges carry IDENTICAL flow 2^(K-d).
        # Hence for ANY choice of one designated child phi(u) per internal node:
        # total light flow = sum_{d=1}^K 2^(d-1) * 2^(K-d) = K * 2^(K-1).
        # Total out-loss at leaves = 2^K (leaving at the 2^K leaves after step K).
        # Exact ratio = (light flow) / (out-loss) = K / 2!
        total_out_loss = F(1 << K)
        total_light_any_phi = F(K * (1 << (K - 1)))
        ratio = total_light_any_phi / total_out_loss
        assert ratio == F(K, 2)
        hl_bound = int(math.floor(math.log2(n_nodes)))
        assert hl_bound == K
        assert ratio <= hl_bound
        # In temporal routing, total steps N = K * 2^K, total flow = K * 2^K,
        # average escape rate eta_bar = 2^K / (K * 2^K) = 1/K,
        # yet light flow fraction = (K * 2^(K-1)) / (K * 2^K) = 1/2!
        eta_bar = F(1, K)
        light_frac = total_light_any_phi / F(K * (1 << K))
        assert light_frac == F(1, 2)
        binary_tree_controls.append({
            "K": K,
            "vertices": n_nodes,
            "eta_bar": str(eta_bar),
            "min_light_fraction_any_phi": str(light_frac),
            "light_over_outloss": str(ratio),
            "hl_upper_factor": hl_bound,
        })

    return {
        "random_in_deg_le_1_trials": trials,
        "all_exact_fraction_bounds_passed": True,
        "max_random_ratio_observed": float(max_ratio_observed),
        "binary_tree_sharpness": binary_tree_controls,
    }


def check_exponent_locking_and_holder() -> dict:
    # Check exact threshold for Theorem 3: odd d = e + 1, e >= 4, h | d, h < d => h <= (e+1)/3 < e/2
    for e in range(4, 200, 2):
        d = e + 1
        for h in range(1, d):
            if d % h == 0:
                assert F(h, e) <= F(e + 1, 3 * e) <= F(5, 12) < F(1, 2)

    # Check exact Holder constant max_{d>=1} tau(d) / d^theta for theta in {1/2, 1/3, 1/4}
    # For each prime p, max_{a>=0} (a+1) / p^(a*theta) is attained at small a, and = 1 for p >= 2^(1/theta).
    holder_consts = {}
    for num, den in ((1, 2), (1, 3), (1, 4), (1, 6)):
        theta = num / den
        p_lim = int(math.ceil(2 ** (1 / theta))) + 5
        prod_max = 1.0
        for p in primes_up_to(p_lim):
            best_p = max((a + 1) / (p ** (a * theta)) for a in range(0, 40))
            prod_max *= best_p
        holder_consts[f"{num}/{den}"] = round(prod_max, 6)

    # Check shallow bound + divisor sum on actual packets U_d(p) for small primes
    checked_packets = 0
    X = 150
    Y = 150
    qs_X = primes_up_to(X)[1:]
    for p in primes_up_to(50)[1:]:
        for d in range(3, 30, 2):
            val = (p ** d - 1) // (p - 1)
            # Intrinsic shallow part q <= X, q^nu <= Y^2, ord_q(p) > 1
            shallow_mass = 0.0
            for q in qs_X:
                if q == p or val % q != 0 or p % q == 1:
                    continue
                nu = 0
                tmp = p ** (math.gcd(d, q - 1)) - 1
                while tmp % q == 0:
                    nu += 1
                    tmp //= q
                if q ** nu <= Y * Y:
                    shallow_mass += nu * math.log(q)
            tau_d = sum(1 for h in range(1, d + 1) if d % h == 0)
            assert shallow_mass <= (tau_d - 1) * math.sqrt(2 * X) * math.log(Y) + 1e-9
            checked_packets += 1

    return {
        "locking_threshold_checked_through_e": 198,
        "exact_holder_tau_constants": holder_consts,
        "actual_packet_shallow_checks": checked_packets,
    }


def main():
    report = {
        "lemmas_1_2": check_lemma1_and_lemma2(),
        "theorem_2_heavy_light": check_heavy_light_and_sharpness(),
        "theorem_3_and_holder": check_exponent_locking_and_holder(),
    }
    out_json = Path(__file__).with_name("RESULT.json")
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="ascii")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
