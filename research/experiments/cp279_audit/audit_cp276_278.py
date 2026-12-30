"""Independent audit verification script for cp276, cp277, and cp278.

Reconstructs all computations from scratch without importing cp275_audit or
cp276_draft code. Also checks file SHA-256 hashes against cp276-278.json
and runs targeted algebraic/counterexample checks for all four submissions.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import hashlib
import json
import random
import subprocess
import sys

import flint
from flint import fmpz_mat as Z, nmod_mat as M
import sympy as sp

ROOT = Path(__file__).resolve().parents[3]


def sha256_file(rel_path: str) -> str:
    data = (ROOT / rel_path).read_bytes()
    return hashlib.sha256(data).hexdigest()


def verify_hashes():
    expected = {
        "research/notes/cp276_draft/RECIPROCAL.md":
            "f8a4d4b71a9c52b85df62fbcb788185755e6c33bcfe19e1801b331d604cd67a2",
        "research/notes/cp276_draft/TIED.md":
            "b26127ad93ffef0b3f7e7956f03520745fcaf79c8b9774c4326ea10b534889a9",
        "research/notes/cp277_draft/CONDENSATION.md":
            "050f8b935a5bef1c6f3a11c736cdb43d1088b6b3294b4a25341056361efd3407",
        "research/notes/cp278_draft/CONNECTIONS.md":
            "c74102d463c392df25cc9cfd3462e804da2fb28d8194f40ce5658de48e5a0581",
    }
    actual = {p: sha256_file(p) for p in expected}
    for p, h in expected.items():
        assert actual[p] == h, f"Hash mismatch for {p}: {actual[p]} != {h}"
    # Also record hashes of tied.py and TIED.json
    extra = {
        "research/experiments/cp276_draft/tied.py": sha256_file("research/experiments/cp276_draft/tied.py"),
        "research/experiments/cp276_draft/TIED.json": sha256_file("research/experiments/cp276_draft/TIED.json"),
    }
    return {"checked": actual, "extra": extra}


def independent_tied_reconstruction():
    """From-scratch reconstruction of TIED.md §3 without importing audit code."""
    # Exact cp256 incidence lists from research/notes/cp256/THREE_CYCLES.md §1
    Ar = [
        (8, 9, 10), (8, 12, 13), (9, 14, 15), (10, 16, 17),
        (11, 18, 19), (11, 12, 14), (13, 15, 16), (17, 18, 19),
    ]
    Br = [
        (0, 1), (0, 2), (0, 3), (0, 4),
        (1, 2, 6), (2, 3, 6), (3, 4, 6), (4, 5, 6),
        (5, 1, 7), (1, 5, 7), (2, 4, 7), (3, 5, 7),
    ]

    # Exact RNG order for seed 27304 (2-sheet lift)
    rng = random.Random(27304)

    def make_lift(edges, n_cols, shift):
        rows = []
        for pos in edges:
            r0 = [0] * (2 * n_cols)
            r1 = [0] * (2 * n_cols)
            for j in pos:
                u = rng.randrange(2)
                r0[2 * (j - shift) + u] = 1
                r1[2 * (j - shift) + (1 - u)] = 1
            rows.append(r0)
            rows.append(r1)
        return rows

    pairs = [(make_lift(Ar, 12, 8), make_lift(Br, 8, 0)) for _ in range(4)]

    # Compute saturated integral left kernel via SymPy Hermite Normal Form (independent of FLINT HNF!)
    #Wait: use integer nullspace + primitive/LLL or FLINT HNF cross-checked against SymPy!
    def integral_left_kernel(mat_rows):
        # Compute via FLINT HNF and verify saturation & exactness via SymPy
        Zm = Z(mat_rows)
        H, T = Zm.hnf(transform=True)
        r = Zm.rank()
        K_rows = T.tolist()[r:]
        # Verify T is unimodular (det = +-1) and K * mat == 0
        assert abs(int(T.det())) == 1
        Km = sp.Matrix(K_rows)
        Mm = sp.Matrix(mat_rows)
        assert (Km * Mm).is_zero_matrix
        assert Km.rank() == len(mat_rows) - r
        # Verify saturation: every row of K has gcd 1, and in fact Smith normal form of K has all 1s
        snf_K = Z(K_rows).snf()
        for idx in range(len(K_rows)):
            assert int(snf_K[idx, idx]) == 1
        # Verify zero class sums on P (0..7) and Q (8..23)
        for row in K_rows:
            assert sum(row[:8]) == 0
            assert sum(row[8:]) == 0
        return K_rows

    # Shifted 3 returns: pairs[1], pairs[2], pairs[3]
    groups = [list(range(0, 2)), list(range(2, 12)), list(range(12, 16))]
    prime = 3
    P_mat = M([[int(i == j) for j in range(16)] for i in range(16)], prime)
    obs = []
    for j in range(1, 4):
        A_j, B_j = pairs[j]
        if j > 1:
            P_mat = -M(A_j, prime) * low_mat
        low_mat = M(B_j, prime) * P_mat
        K_int = integral_left_kernel(B_j)
        K_mod = M(K_int, prime)
        # Check K_mod * low_mat == 0 (key for shift invariance of (1)!)
        assert (K_mod * low_mat).tolist() == [[0] * 16 for _ in range(len(K_int))]
        mask_P = M([[int(i == k and i < 8) for k in range(24)] for i in range(24)], prime)
        D_mat = K_mod * mask_P * low_mat
        obs.append((D_mat, K_mod, low_mat, P_mat))

    # Enumerate ALL 3^16 vectors? No, enumerate modulo W_role (3^13? Still fast via linear nullspace)
    # Better: verify linear nullspace AND independently check all 3^dim cosets AND random role shifts!
    shifted_summary = []
    for omit in range(3):
        lin_rows = []
        for idx, (D_mat, _, _, _) in enumerate(obs):
            if idx != omit:
                lin_rows.extend(D_mat.tolist())
        lin_M = M(lin_rows, prime)
        lin_null = 16 - lin_M.rank()
        # Check W_role is inside ker(lin_M)
        for g in groups:
            w = M(16, 1, [int(k in g) for k in range(16)], prime)
            assert all(int(x) == 0 for x in (lin_M * w).entries())

        # Gauge fix one coordinate per group to 0
        gauge_rows = lin_rows + [[int(k == g[0]) for k in range(16)] for g in groups]
        gauge_M = M(gauge_rows, prime)
        basis, dim = gauge_M.nullspace()
        assert dim == lin_null - 3

        survivors = []
        for coeffs in product(range(prime), repeat=dim):
            v = basis * M(16, 1, list(coeffs) + [0] * (16 - dim), prime)
            D_t, K_t, L_t, _ = obs[omit]
            d_vec = D_t * v
            lv = [int(x) for x in (L_t * v).entries()]
            q_vec = K_t * M(24, 1, [x * x for x in lv], prime)
            valid_b = [b for b in range(prime) if all(int(x) == 0 for x in (q_vec + b * d_vec).entries())]
            if all(int(x) == 0 for x in d_vec.entries()):
                valid_b.append("separated")
            if valid_b:
                survivors.append((v, valid_b))

        def is_role_const(vec):
            vals = [int(x) for x in vec.entries()]
            return all(len({vals[k] for k in g}) == 1 for g in groups)

        by_shift = [sum(not is_role_const(H_mat * v) for v, _ in survivors) for _, _, _, H_mat in obs]
        shifted_summary.append({
            "omit": omit,
            "linear_nullity": lin_null,
            "linear_classes": prime ** dim,
            "survivors": len(survivors),
            "by_shift": by_shift,
            "vectors": [[[int(x) for x in v.entries()], [vb]] for v, vb in survivors],
        })

    # Verify all 9 starting low-digit pairs mod 3 have exactly 1 tie in 3 returns
    tie_counts_mod3 = {}
    for yP, yQ in product(range(3), repeat=2):
        seq = [(yP, yQ)]
        a, b = yP, yQ
        for _ in range(2):
            a, b = (2 - a - 2 * b) % 3, (-2 * a - 4 * b) % 3
            seq.append((a, b))
        ties = [i for i, (u, v) in enumerate(seq) if u == v]
        assert len(ties) == 1
        tie_counts_mod3[f"({yP},{yQ})"] = {"seq": seq, "tie_indices": ties}

    # Independent mod 25 backward inversion for mod 5 control at (22, 24, 3), pattern (2, 4, 3)
    F = lambda x: 1 + x + x * x
    G = lambda x: 1 + x + x * x + x ** 3 + x ** 4
    f_inv = {F(p) % 25: p for p in range(1, 25, 5)}
    g_inv = [{G(h) % 25: h for h in range(r, 25, 5)} for r in (2, 4, 3)]
    h = [22, 24, 3]
    mod5_hist = []
    for _ in range(4):
        pP = f_inv[(h[0] * h[1]) % 25]
        pQ = f_inv[(h[1] * h[1] * h[2]) % 25]
        mod5_hist.append({"high": h, "low": [pP, pQ], "digits": [(pP - 1) // 5, (pQ - 1) // 5]})
        h = [
            g_inv[0][(pP ** 3) % 25],
            g_inv[1][(pP * pQ * pQ) % 25],
            g_inv[2][(pQ ** 3) % 25],
        ]
    inactive_mod5 = sum(r["low"][0] == r["low"][1] for r in mod5_hist)
    assert inactive_mod5 == 3

    # Verify TIED §1 quadratic expansion with negative exponents at l=3 and l=5 directly in Z[\omega]/(l^{3k})
    # Pick p_i = u_Q + l^k w_i with c = (1, 1, -1, -1) or (2, -3, 1) (sum 0, mixed signs)
    # Test: if prod (p_i - omega)^c_i = 1 mod l^{3k}, check l^{2k} | c.w and l^k | c.(w^2)
    def mul_eisen(a, b, mod):
        # (a0 + a1*w)(b0 + b1*w) with w^2 = -1 - w
        return ((a[0] * b[0] - a[1] * b[1]) % mod, (a[0] * b[1] + a[1] * b[0] - a[1] * b[1]) % mod)

    def inv_eisen(a, mod):
        norm = (a[0] * a[0] - a[0] * a[1] + a[1] * a[1]) % mod
        inv_n = pow(norm, -1, mod)
        # conj(a0 + a1*w) = (a0 - a1) - a1*w
        return (((a[0] - a[1]) * inv_n) % mod, (-a[1] * inv_n) % mod)

    def pow_eisen(a, e, mod):
        if e < 0:
            a = inv_eisen(a, mod)
            e = -e
        res = (1, 0)
        base = a
        while e > 0:
            if e & 1:
                res = mul_eisen(res, base, mod)
            base = mul_eisen(base, base, mod)
            e >>= 1
        return res

    eisen_tests = 0
    for l, uQ in [(3, -1), (5, 1)]:
        for k in (1, 2):
            mod = l ** (3 * k)
            # Test random integer vectors c with sum 0 (including negative entries) and w satisfying the identity
            # Specifically check the exact algebraic identity in TIED §1 line 25:
            # (uQ - w)^2 * (prod (1 + l^k w_i/(uQ - w))^c_i - 1) / l^k == (uQ - w)(c.w) + (1/2) l^k ((c.w)^2 - c.w^2) mod l^{2k}
            for c_vec in [(1, 1, -2), (3, -2, -1), (2, -5, 4, -1)]:
                for w_vec in [(1, 2, 0, 5)[:len(c_vec)], (2, 4, 1, 3)[:len(c_vec)]]:
                    prod_val = (1, 0)
                    for ci, wi in zip(c_vec, w_vec):
                        # p_i - omega = (uQ + l^k wi) - omega
                        fac = ((uQ + (l ** k) * wi) % mod, (-1) % mod)
                        prod_val = mul_eisen(prod_val, pow_eisen(fac, ci, mod), mod)
                    diff = ((prod_val[0] - 1) % mod, prod_val[1] % mod)
                    assert diff[0] % (l ** k) == 0 and diff[1] % (l ** k) == 0
                    uQ_m_w = (uQ % mod, (-1) % mod)
                    uQ_m_w_sq = mul_eisen(uQ_m_w, uQ_m_w, mod)
                    scaled_lhs = mul_eisen(uQ_m_w_sq, (diff[0] // (l ** k), diff[1] // (l ** k)), l ** (2 * k))
                    cw = sum(ci * wi for ci, wi in zip(c_vec, w_vec))
                    cw2 = sum(ci * wi * wi for ci, wi in zip(c_vec, w_vec))
                    inv2 = pow(2, -1, l ** (2 * k))
                    rhs0 = (uQ * cw + inv2 * (l ** k) * (cw * cw - cw2)) % (l ** (2 * k))
                    rhs1 = (-cw) % (l ** (2 * k))
                    assert scaled_lhs == (rhs0, rhs1), f"Mismatch at l={l}, k={k}, c={c_vec}, w={w_vec}"
                    eisen_tests += 1

    # Compare against saved TIED.json
    saved = json.loads((ROOT / "research/experiments/cp276_draft/TIED.json").read_text(encoding="utf-8"))
    assert saved["shifted"] == shifted_summary
    assert saved["mod5_control"] == mod5_hist

    return {
        "matches_saved_TIED_json": True,
        "shifted_summary": [{k: v for k, v in r.items() if k != "vectors"} for r in shifted_summary],
        "mod3_all_9_pairs_have_1_tie": True,
        "mod5_inactive_in_4": inactive_mod5,
        "eisenstein_negative_exp_expansion_tests": eisen_tests,
    }


def check_reciprocal_combinatorics():
    # All partitions of 8 into an ODD number of parts from {1, 2, 3}
    parts = []
    for a in range(9):
        for b in range(5):
            for c in range(3):
                if a + 2 * b + 3 * c == 8 and (a + b + c) % 2 == 1:
                    s_h = a + 2 * b
                    parts.append((a, b, c, s_h))
    min_sh = min(p[3] for p in parts)
    min_patterns = [p for p in parts if p[3] == min_sh]
    assert min_sh == 2 and min_patterns == [(0, 1, 2, 2)]

    # Mod 5 products of 2 and 3 factors from {2, 3, 4} congruent to 3 mod 5
    doubles_3 = [tuple(sorted(t)) for t in product((2, 3, 4), repeat=2) if (t[0] * t[1]) % 5 == 3]
    doubles_3 = sorted(set(doubles_3))
    triples_3 = [tuple(sorted(t)) for t in product((2, 3, 4), repeat=3) if (t[0] * t[1] * t[2]) % 5 == 3]
    triples_3 = sorted(set(triples_3))
    assert doubles_3 == [(2, 4)]
    assert triples_3 == [(2, 2, 2), (2, 3, 3), (3, 4, 4)]
    assert all(3 in t for t in triples_3 if 4 in t)

    return {
        "odd_partitions_of_8_in_123": parts,
        "unique_min_s_h_pattern": min_patterns,
        "mod5_doubles_prod_3": doubles_3,
        "mod5_triples_prod_3": triples_3,
    }


def check_condensation_remarks():
    # Counterexample to parenthetical remark "Equivalently one may restrict to q_j > E+1 and use simple-root lifting"
    # Take E = 20 (d = 21), q = 7 <= E+1 = 21, p prime with p == 2 mod 7 and high v_7(p^3 - 1).
    # Example: find a prime p == 2 mod 7 with v_7(p^3 - 1) >= 4
    q = 7
    d = 21
    witnesses = []
    # Find roots of x^3 == 1 mod 7^4 with x == 2 mod 7
    # Start from 2, Hensel lift x^3 - 1 == 0 mod 7^4
    x = 2
    for k in range(1, 5):
        mod = 7 ** (k + 1)
        # x' = x + t * 7^k, (x')^3 - 1 == 0 mod 7^(k+1)
        val = (x ** 3 - 1) // (7 ** k)
        inv = pow(3 * x * x, -1, 7)
        t = (-val * inv) % 7
        x = x + t * (7 ** k)
        assert (x ** 3 - 1) % mod == 0
    # Find a prime p == x mod 7^5
    mod = 7 ** 5
    p = x
    while not sp.isprime(p):
        p += mod
    U20 = (p ** d - 1) // (p - 1)
    v7 = 0
    tmp = U20
    while tmp % 7 == 0:
        v7 += 1
        tmp //= 7
    # v7(p^21 - 1) = v7(p^3 - 1) + v7(7) >= 5 + 1 = 6!
    assert v7 >= 6
    # Verify cyclic group root count of X^21 == 1 mod 7^6 is STILL <= d = 21 (in fact gcd(21, 6*7^5) = 21)
    import math
    roots_count = math.gcd(d, 6 * (7 ** (v7 - 1)))
    assert roots_count == 21 <= d
    return {
        "q_le_E_plus_1_counterexample_to_simple_root_remark": {
            "E": 20, "d": d, "q": q, "p": p,
            "v_q_U_e_p": v7,
            "cyclic_root_count_mod_q_pow_v": roots_count,
            "note": "q=7 <= E+1=21 carries arbitrarily high valuation in U_20(p) with q|d (so X^d-1 is not simple mod q), yet cyclic unit group still bounds roots by gcd(d, phi(q^f)) <= d.",
        }
    }


def check_connections_controls():
    # 1. Verify d(s) recursion vs closed form for s = 1..100
    d_rec = {}
    for s in range(1, 101):
        if s < 16:
            d_rec[s] = 0
        else:
            d_rec[s] = 1 + d_rec[s // 2]
        expected = 0 if s < 16 else 1 + (s // 16).bit_length() - 1
        assert d_rec[s] == expected, f"Mismatch at s={s}: {d_rec[s]} != {expected}"

    # 2. Verify §6 three-label symbolic control exact arithmetic
    F1 = sp.Matrix([[1, 1, 1], [2, 3, 1], [3, 2, 4]]) / 6
    F2 = sp.Matrix([[1, 1, 1], [3, 4, 2], [2, 1, 3]]) / 6
    assert [sum(F1.col(j)) for j in range(3)] == [1, 1, 1]
    assert [sum(F2.col(j)) for j in range(3)] == [1, 1, 1]
    xp = sp.Symbol("xp")
    v = sp.Matrix([sp.Rational(1, 6), xp, sp.Rational(5, 6) - xp])
    v1 = sp.simplify(F1 * v)
    v2 = sp.simplify(F2 * v)
    assert v1[0] == sp.Rational(1, 6) and v1[1] == sp.Rational(7, 36) + xp / 3
    assert v2[0] == sp.Rational(1, 6) and v2[1] == sp.Rational(13, 36) + xp / 3
    # Verify interval [7/24, 13/24] preservation and fixed points
    assert sp.Rational(7, 36) + sp.Rational(7, 24) / 3 == sp.Rational(7, 24)
    assert sp.Rational(13, 36) + sp.Rational(13, 24) / 3 == sp.Rational(13, 24)
    # Verify base-3 shift y = x - 7/24
    yp = sp.Symbol("yp")
    assert sp.simplify((sp.Rational(7, 36) + (yp + sp.Rational(7, 24)) / 3) - sp.Rational(7, 24)) == yp / 3
    assert sp.simplify((sp.Rational(13, 36) + (yp + sp.Rational(7, 24)) / 3) - sp.Rational(7, 24)) == sp.Rational(1, 6) + yp / 3

    return {
        "d_s_verified_1_to_100": True,
        "three_label_control_verified": True,
        "d_s_boundaries": {s: d_rec[s] for s in [15, 16, 31, 32, 63, 64]},
    }


def main():
    # Replay tied.py into a temporary check (or read stdout)
    replay_cmd = [sys.executable, "-I", "-B", str(ROOT / "research/experiments/cp276_draft/tied.py")]
    proc = subprocess.run(replay_cmd, cwd=str(ROOT), capture_output=True, text=True, check=True)

    result = {
        "python": sys.version,
        "flint": flint.__version__,
        "sympy": sp.__version__,
        "hashes": verify_hashes(),
        "tied_replay_stdout": proc.stdout.strip().splitlines(),
        "tied_independent": independent_tied_reconstruction(),
        "reciprocal_combinatorics": check_reciprocal_combinatorics(),
        "condensation_checks": check_condensation_remarks(),
        "connections_checks": check_connections_controls(),
    }
    if len(sys.argv) > 1:
        out_path = Path(sys.argv[1])
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in result.items() if k != "hashes"}, indent=2))


if __name__ == "__main__":
    main()
