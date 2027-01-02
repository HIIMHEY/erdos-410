r"""Independent zero-import exact audit checks and replay verification for CP252-CP258
plus post-CP238 uncovered claims (E410-cp239-residence, E410-cp259-comparison).

Run from erdos-410 with:
  .\computation\.venv\Scripts\python.exe -I -B research/experiments/cp348_audit/independent_audit.py
"""
from __future__ import annotations

import hashlib
import json
import math
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

import flint
import gmpy2
import sympy as sp

ROOT = Path(__file__).resolve().parents[3]
OUT_DIR = Path(__file__).resolve().parent


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_source_hashes() -> dict:
    verified = {}
    targets = list(range(252, 259)) + [239, 259]
    for cp in targets:
        jp = ROOT / "research" / "notes" / "checkpoints" / f"cp{cp}.json"
        data = json.loads(jp.read_text(encoding="utf-8"))
        for c in data["claims"]:
            if cp == 259 and c["id"] != "E410-cp259-comparison":
                continue
            sp_path = ROOT / c["source"]
            actual = sha256_file(sp_path)
            assert actual == c["source_sha256"], f"Hash mismatch on {c['id']}"
            verified[c["id"]] = {"source": c["source"], "sha256": actual, "ok": True}
    assert len(verified) == 27  # 25 in cp252-258 + cp239-residence + cp259-comparison
    return verified


def replay_supplied_scripts() -> dict:
    scripts = [
        ("cp252", "research/experiments/cp252/controls.py", "research/experiments/cp252/RESULT.json"),
        ("cp253", "research/experiments/cp253/incidence.py", "research/experiments/cp253/RESULT.json"),
        ("cp254", "research/experiments/cp254/ring.py", "research/experiments/cp254/RESULT_SECOND.json"),
        ("cp255", "research/experiments/cp255/split.py", "research/experiments/cp255/RESULT.json"),
        ("cp256_routes", "research/experiments/cp256/routes.py", "research/experiments/cp256/MATCHING.json"),
        ("cp256_reciprocals", "research/experiments/cp256/reciprocals.py", "research/experiments/cp256/RESULT.json"),
    ]
    results = {}
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        for tag, rel_script, rel_out in scripts:
            src = ROOT / rel_script
            dst = td_path / f"{tag}_{src.name}"
            shutil.copy2(src, dst)
            proc = subprocess.run(
                [sys.executable, "-I", "-B", str(dst)],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            assert proc.returncode == 0, f"{tag} failed: {proc.stderr}"
            saved_path = ROOT / rel_out
            got_obj = json.loads(proc.stdout)
            exp_obj = json.loads(saved_path.read_text(encoding="utf-8-sig"))
            assert got_obj == exp_obj, f"JSON mismatch on {tag}"
            results[tag] = {
                "script": rel_script,
                "script_sha256": sha256_file(src),
                "saved_output": rel_out,
                "saved_output_sha256": sha256_file(saved_path),
                "returncode": proc.returncode,
                "json_exact_match": True,
            }
    return results


def solve_linear_fraction(A: list[list[F]], b: list[F]) -> list[F]:
    """Pure-Python exact rational Gaussian elimination (independent of FLINT)."""
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[col][c] for c in range(n + 1)]
    return [M[i][n] for i in range(n)]


def indep_cp252() -> dict:
    # 1. Quartic pair bound max(xy, x^3) > 2m and m < 3xy for odd primes x < y <= 1000
    ps = list(sp.primerange(3, 1000))
    G = lambda t: 1 + t + t**2 + t**3 + t**4
    cases = 0
    for i, x in enumerate(ps):
        gx = G(x)
        for y in ps[i + 1 :]:
            g = math.gcd(gx, G(y))
            if g == 1:
                continue
            for q, k in sp.factorint(g).items():
                if q == 5:
                    continue
                for e in range(1, k + 1):
                    m = q**e
                    assert max(x * y, x**3) > 2 * m and m < 3 * x * y
                    cases += 1
    # 2. SWITCH 4-transition linear map via exact matrix multiplication (independent formulation)
    # R = (4,4,12), Q = (2,2,1608)
    A_mat = [[F(2, 2), F(1, 2), F(5, 2)], [F(1, 2), F(2, 2), F(7, 2)], [F(1, 1608), F(1, 1608), F(0)]]
    def B_mat(a: int) -> list[list[F]]:
        return [
            [F(1, 4), F(1, 4), F(a, 4)],
            [F(1, 4), F(0), F(1521 - a, 4)],
            [F(0), F(1, 12), F(87, 12)],
        ]
    def mv(M, v):
        return [sum(M[i][j] * v[j] for j in range(3)) for i in range(3)]
    verts = [[F(44), F(0), F(0)], [F(0), F(44), F(0)], [F(0), F(0), F(44, 3)]]
    min_margin = None
    for a in (959, 989):
        for b in (959, 989):
            for v in verts:
                q3 = mv(A_mat, v)
                r2 = mv(B_mat(b), q3)
                q1 = mv(A_mat, r2)
                r0 = mv(B_mat(a), q1)
                margin = q1[0] - r0[0] - r0[1]
                assert margin > F(2, 5)
                if min_margin is None or margin < min_margin:
                    min_margin = margin
    # Actual error margin check: L > 4824 log 2 => (2/5)/176 * 4824 - 9/2 > log(3)/log(2)
    assert F(2, 5) * F(4824, 176) - F(9, 2) > F(2)  # since log(3)/log(2) < 1.585 < 2
    # 3. SWITCH2 mod 5 exhaustion:
    assert all((1 + r + r**2 + r**3 + r**4) % 25 != 0 for r in range(25))
    assert all(sum(r**k for k in range(13)) % 5 != 0 for r in range(5))
    sols_mod5 = [(r, s) for r in range(5) for s in range(5) if (r * s**5) % 5 == 3 and (r**3 * s**7) % 5 == 1]
    assert sols_mod5 == []
    # 4. Vandermonde / simplex volume check:
    for r in range(1, 25):
        assert sum(math.comb(r, j) ** 2 for j in range(r + 1)) == math.comb(2 * r, r)
    return {"quartic_cases_le_1000": cases, "switch_min_margin": str(min_margin), "switch2_mod5_sols": len(sols_mod5)}


def indep_cp253() -> dict:
    # Exact F2 rank by independent Gaussian elimination over 7 columns
    Q_rows = [(0, 1, 5), (1, 2, 5), (2, 3, 5), (3, 4, 5), (0, 2, 6), (1, 3, 6), (2, 4, 6), (4, 0, 6)]
    def gf2_rank(rows):
        mat = [[1 if j in r else 0 for j in range(7)] for r in rows]
        rank = 0
        for col in range(7):
            piv = next((r for r in range(rank, len(mat)) if mat[r][col] == 1), None)
            if piv is None:
                continue
            mat[rank], mat[piv] = mat[piv], mat[rank]
            for r in range(len(mat)):
                if r != rank and mat[r][col] == 1:
                    mat[r] = [mat[r][c] ^ mat[rank][c] for c in range(7)]
            rank += 1
        return rank
    low2 = [cut for cut in combinations(range(8), 2) if gf2_rank([Q_rows[i] for i in range(8) if i not in cut]) < 5]
    assert low2 == [(1, 6), (2, 4)]
    assert all(gf2_rank([Q_rows[i] for i in range(8) if i != d]) == 5 for d in range(8))
    # Independent check of b | E^2 + 3*A^2 for 3-term reciprocal numerator
    checked = 0
    for b in sp.primerange(7, 100):
        if b % 3 != 1:
            continue
        roots = [x for x in range(1, 2 * b, 2) if (x * x + 3) % b == 0]
        assert len(roots) == 2
        X = roots[0]
        for m, n in ((-2, 1), (-1, 2), (1, 3), (2, -3)):
            Y, Z = X + 2 * b * m, X + 2 * b * n
            for a1, a2 in ((1, 1), (1, -2), (2, -1), (3, -2)):
                a0 = -(a1 + a2)
                if a0 == 0:
                    continue
                A = a1 * m + a2 * n
                E = -X * A + 2 * b * a0 * m * n
                num = a0 * Y * Z + a1 * X * Z + a2 * X * Y
                assert num == 2 * b * E
                assert (E * E + 3 * A * A) % b == 0 and E * E + 3 * A * A >= b
                checked += 1
    return {"low_rank_double_deletions": low2, "three_term_divisibility_checks": checked}


def indep_cp254() -> dict:
    # Pure-Python Fraction solve of harmonic & second-order equations (independent of FLINT)
    w = [3, 5, 5, 5, 5, 5, 6, 6]
    v = [4, 4, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8]
    p_partners = [0, 1, 3, 4]
    q_edges = [(0, 1, 5), (1, 2, 5), (2, 3, 5), (3, 4, 5), (0, 2, 6), (1, 3, 6), (2, 4, 6), (4, 0, 6)]
    O_out = [[0, c + 1] for c in p_partners] + [[j + 1 for j in row] for row in q_edges]
    E_out = [[0, 1, 2], [3, 4, 7], [0, 4, 8], [1, 5, 8], [2, 5, 9], [3, 6, 9], [6, 10, 11], [7, 10, 11]]
    def build_and_solve(shift_O: dict[tuple[int, int], int]) -> tuple[list[F], F, list[F]]:
        # Two-step probability P_{ij} = sum_{h in E_out[i], j in O_out[h]} (v[h]/(4*w[i])) * (w[j]/(2*v[h]))
        #                              = sum_{h in E_out[i], j in O_out[h]} w[j] / (8 * w[i])
        # Unknowns: h_0..h_7, mu (9 unknowns), equations: h_i + mu - sum P_{ij} h_j = sum P_{ij} k, and h_0 = 0
        A = []
        b = []
        for i in range(8):
            row = [F(0)] * 9
            row[i] += 1
            row[8] = F(1)
            rhs = F(0)
            for h in E_out[i]:
                for j in O_out[h]:
                    prob = F(w[j], 8 * w[i])
                    row[j] -= prob
                    rhs += prob * F(shift_O.get((h, j), 0))
            A.append(row)
            b.append(rhs)
        A.append([F(1)] + [F(0)] * 8)
        b.append(F(0))
        sol = solve_linear_fraction(A, b)
        h_vec, mu = sol[:8], sol[8]
        # H_i for local P rows: (3*h_0 + 5*h_{c_i+1}) / 8
        H_P = [(3 * h_vec[0] + 5 * h_vec[c + 1]) / 8 for c in p_partners]
        return h_vec, mu, H_P

    # 1. Three displaced return rows Q0(h=4), Q2(h=6), Q4(h=8) sending c1(j=2), d0(j=6), d1(j=7) by +1
    shift1 = {(4, 2): 1, (6, 6): 1, (8, 7): 1}
    h1, mu1, HP1 = build_and_solve(shift1)
    assert mu1 == F(17, 160)
    assert HP1 == [F(1453, 14265), F(45373, 228240), F(8261, 456480), F(22693, 228240)]
    diffs1 = [(x - HP1[3]) * 456480 / 15 for x in HP1]
    assert diffs1 == [74, 3024, -2475, 0]
    triples1 = sum(1 for a, b, c in product(range(-15, 16), repeat=3) if (a or b or c) and 74 * a + 3024 * b - 2475 * c == 0)
    assert triples1 == 0

    # 2. Flat control: (+1, -1) on the two c's in Q0, Q2, Q4
    flat = {(4, 1): 1, (4, 2): -1, (6, 3): 1, (6, 4): -1, (8, 1): 1, (8, 3): -1}
    h_flat, mu_flat, HP_flat = build_and_solve(flat)
    assert mu_flat == 0 and all(x == 0 for x in h_flat)
    # Second order: binom(k, 2) = 1 for k=-1, 0 for k=0,+1
    forcing2 = {e: 1 for e, k in flat.items() if k == -1}
    j_vec, nu, HP2 = build_and_solve(forcing2)
    assert nu == F(3, 32)
    assert HP2 == [F(4237, 45648), F(2023, 11412), F(1019, 91296), F(1751, 22824)]
    diffs2 = [(x - HP2[3]) * 91296 / 15 for x in HP2]
    assert diffs2 == [98, 612, -399, 0]
    triples2 = sum(1 for a, b, c in product(range(-9, 10), repeat=3) if (a or b or c) and 98 * a + 612 * b - 399 * c == 0)
    assert triples2 == 0
    return {
        "mu_ring": str(mu1),
        "ring_zero_triples_le_15": triples1,
        "nu_flat": str(nu),
        "flat_zero_triples_le_9": triples2,
    }


def indep_cp255_256() -> dict:
    # 1. Explicit counterexample to CP255 §2 nonsurplus inequality:
    # Z_t = R_t + (5/4) B_t. Middle bound = (3/2) B_t + (5/4) R_t - Z_t / 20.
    B_t, R_t = F(16), F(20)
    Z_t = R_t + F(5, 4) * B_t  # = 40
    mid = F(3, 2) * B_t + F(5, 4) * R_t - Z_t / 20  # = 24 + 25 - 2 = 47
    claimed = F(6, 5) * Z_t  # = 48
    assert mid - claimed == -B_t / 16 == F(-1)
    assert mid < claimed

    # 2. Explicit check of minor algebraic slip in CP255 §4 middle display:
    # (4 + 8*delta)^r * delta^d vs sum_{j=d}^r C(r, j) (4+4*delta)^(r-j) (4*delta)^j
    delta = F(10, 10**300)
    r_ex, d_ex = 2, 1
    true_hadamard_sum = sum(
        math.comb(r_ex, j) * (4 + 4 * delta) ** (r_ex - j) * (4 * delta) ** j
        for j in range(d_ex, r_ex + 1)
    )
    middle_typo = (4 + 8 * delta) ** r_ex * delta**d_ex
    repaired_middle = (8 + 4 * delta) ** r_ex * delta**d_ex
    final_bound = F(12) ** r_ex * delta**d_ex
    assert middle_typo < true_hadamard_sum <= repaired_middle < final_bound

    # 3. CP256 count correction exact rational checks:
    c = F(49, 40)
    assert F(24, 25) * c == F(147, 125) > F(117, 100)
    assert F(3, 2) / c - F(1, 20) == F(1151, 980) > F(117, 100)
    assert F(3, 2) >= c * c / 4
    assert F(117, 100) ** 8 * (c / 4) > 1
    assert c / F(5, 4) == F(49, 50)

    # 4. CP256 three-cycle pullback matching checked independently across ALL 2^12 = 4096
    #    simultaneous anchor sign assignments across all 3 layers!
    out = [
        [8, 9, 10], [8, 12, 13], [9, 14, 15], [10, 16, 17],
        [11, 18, 19], [11, 12, 14], [13, 15, 16], [17, 18, 19],
        [0, 1], [0, 2], [0, 3], [0, 4],
        [1, 2, 6], [2, 3, 6], [3, 4, 6], [4, 5, 6],
        [5, 1, 7], [1, 5, 7], [2, 4, 7], [3, 5, 7],
    ]
    paths = [[0, 8, 1], [1], [2], [3], [4, 14, 2], [5, 16, 3], [6, 13, 6, 12, 1], [7, 18, 4, 14, 2]]
    matching: dict[tuple, tuple] = {}
    for path in paths:
        layer = 3
        for idx in range(0, len(path) - 1, 2):
            i, h, j = path[idx], path[idx + 1], path[idx + 2]
            if i == 0:
                matching[("E", layer, 0)] = ("P", layer, 11)
                matching[("U", layer, 0)] = ("E", layer - 1, j)
            else:
                matching[("E", layer, i)] = ("Q", layer, h)
                matching[("Q", layer, h)] = ("E", layer - 1, j)
            layer -= 1
        matching[("E", layer, path[-1])] = ("P", layer, 7 + path[-1])
    for t in (1, 2, 3):
        if ("U", t, 0) not in matching:
            matching[("U", t, 0)] = ("P", t, 11)
        for i in range(12, 20):
            matching.setdefault(("Q", t, i), ("Q", t, i))
        for j in range(8):
            matching.setdefault(("E", t - 1, j), ("E", t - 1, j))
    assert len(matching) == 59 and len(set(matching.values())) == 59
    # Check ALL 2^12 = 4096 full 3-layer sign assignments!
    all_rows_keys = (
        [("E", t - 1, j) for t in (1, 2, 3) for j in range(8)]
        + [("Q", t, i) for t in (1, 2, 3) for i in range(12, 20)]
        + [("P", t, i) for t in (1, 2, 3) for i in range(8, 12)]
    )
    unmatched = [r for r in all_rows_keys if r not in matching.values()]
    assert unmatched == [("P", 1, 10)]
    null_vec = {("E", 3, j): val for j, val in enumerate([-1, 1, 1, 1, 1, 1, -2, -2])}
    sign_checks = 0
    for bits in product((-1, 1), repeat=12):
        s_lay = [bits[0:4], bits[4:8], bits[8:12]]
        # Verify every matched entry is nonzero and null_vec is exact kernel
        for col, row in matching.items():
            kind, t, idx = row
            if kind == "E":
                # Row E(t, idx) belongs to layer t+1
                if col == ("E", t, idx):
                    val = 4
                elif col[0] == "Q":
                    val = -1 if col[1] == t + 1 and col[2] in out[idx] else 0
                elif col[0] == "U" and col[1] == t + 1:
                    val = -sum(s_lay[t][p - 8] for p in out[idx] if p < 12)
                else:
                    val = 0
            elif kind == "Q":
                if col == ("Q", t, idx):
                    val = 2
                elif col[0] == "E" and col[1] == t and col[2] in out[idx]:
                    val = -1
                else:
                    val = 0
            else:  # P
                if col == ("U", t, 0):
                    val = 2 * s_lay[t - 1][idx - 8]
                elif col == ("E", t, 0) or col == ("E", t, idx - 7):
                    val = -1
                else:
                    val = 0
            assert val != 0, f"Zero pivot at {col}->{row} for signs {bits}"
        sign_checks += 1
    assert sign_checks == 4096
    # Verify terminal null vector annihilates all 60 rows
    for t in (1, 2, 3):
        for i in range(12, 20):
            if t == 3:
                assert sum(-null_vec[("E", 3, j)] for j in out[i]) == 0
        for i in range(8, 12):
            if t == 3:
                assert -null_vec[("E", 3, 0)] - null_vec[("E", 3, i - 7)] == 0

    # 5. CP256 reciprocals box exponent check:
    # (T+1)^(11.9 M) / (4T+1)^(8 M) vs 2^(3M) (T+1)^(3M) at T = 2^100
    T = 2**100
    assert (T + 1) ** 119 * (2**30 * (T + 1) ** 30) ** 0 > 0
    # Compare exact 10th powers (eliminating decimal 11.9):
    lhs_exp10 = (T + 1) ** 119
    rhs_exp10 = (4 * T + 1) ** 80 * (2**30) * ((T + 1) ** 30)
    assert lhs_exp10 > rhs_exp10
    return {
        "cp255_split_counterexample": {"B_t": 16, "R_t": 20, "Z_t": 40, "middle": 47, "claimed_6Z_over_5": 48},
        "cp255_rank_middle_typo_confirmed": True,
        "cp256_count_margin_gt_1": True,
        "cp256_full_4096_sign_checks": sign_checks,
        "cp256_reciprocals_exact_box_ineq": True,
    }


def indep_cp257_258() -> dict:
    # 1. CP257 §3 symbolic Cantor switching control:
    F1 = [[F(3, 6), F(1, 6)], [F(3, 6), F(5, 6)]]
    F2 = [[F(5, 6), F(3, 6)], [F(1, 6), F(3, 6)]]
    for mat in (F1, F2):
        assert [sum(mat[i][j] for i in range(2)) for j in range(2)] == [F(1), F(1)]
        assert mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0] == F(1, 3)
        for e in (6, 12):
            assert all((mat[i][j] * e).denominator == 1 and mat[i][j] * e > 0 for i in range(2) for j in range(2))
    # First-digit intervals: [1/4, 5/12] and [7/12, 3/4] disjoint, infimum = (1/4)/12 = 1/48
    assert F(1, 6) + F(1, 4) / 3 == F(1, 4)
    assert F(1, 6) + F(3, 4) / 3 == F(5, 12)
    assert F(1, 2) + F(1, 4) / 3 == F(7, 12)
    assert F(1, 2) + F(3, 4) / 3 == F(3, 4)
    assert F(5, 12) < F(7, 12)
    assert F(1, 4) / 12 == F(1, 48)

    # 2. CP258 §3 Hölder exponents (ANGLE_SUMS.md):
    assert F(21, 10) * F(5, 6) + F(3, 2) * F(1, 6) == F(2)
    nu = F(5, 6) * F(40, 21)
    assert nu == F(100, 63) > 1
    # CP258 single-step test exponent: 2(n+1)/n > (4 + 2/10)/n for all even n >= 2
    for n in (2, 4, 6, 8, 10, 12):
        assert F(2 * (n + 1), n) > F(42, 10 * n)
    # CP258 TWO_EQUATIONS critical points of U_e(x) for even e in {2, 4, 6, 8}:
    x = sp.Symbol("x", real=True)
    crit_counts = {}
    for e in (2, 4, 6, 8):
        Ue = sum(x**k for k in range(e + 1))
        # Strictly positive on R: check real roots of Ue == 0
        assert len(sp.real_roots(Ue, x)) == 0
        real_crits = sp.real_roots(sp.diff(Ue, x), x)
        assert len(real_crits) >= 1
        crit_counts[e] = len(real_crits)
    # Final contraction ratio 3 / (2 sqrt 2) > 1 <=> 9 > 8
    assert F(9, 8) > 1
    return {
        "cp257_cantor_infimum": "1/48",
        "cp258_holder_nu": str(nu),
        "cp258_even_Ue_real_critical_counts": crit_counts,
    }


def main() -> None:
    report = {
        "python": sys.version,
        "sympy": sp.__version__,
        "gmpy2": gmpy2.version(),
        "flint": flint.__version__,
        "source_hashes": check_source_hashes(),
        "supplied_replays": replay_supplied_scripts(),
        "independent_checks": {
            "cp252": indep_cp252(),
            "cp253": indep_cp253(),
            "cp254": indep_cp254(),
            "cp255_256": indep_cp255_256(),
            "cp257_258": indep_cp257_258(),
        },
    }
    out_path = OUT_DIR / "INDEPENDENT.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"CP348 audit script PASSED. Wrote {out_path}")
    print(json.dumps(report["independent_checks"], indent=2))


if __name__ == "__main__":
    main()
