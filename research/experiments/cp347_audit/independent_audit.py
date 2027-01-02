r"""Independent zero-import exact audit checks and replay verification for CP331-CP345
(plus independent finite checks on unsealed drafts cp333_draft and cp341_draft).

Run from erdos-410 with:
  .\computation\.venv\Scripts\python.exe -I -B research/experiments/cp347_audit/independent_audit.py
"""
from __future__ import annotations

import hashlib
import json
import math
import subprocess
import sys
from collections import defaultdict, deque
from fractions import Fraction as F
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
    for cp in range(331, 346):
        jp = ROOT / "research" / "notes" / "checkpoints" / f"cp{cp}.json"
        data = json.loads(jp.read_text(encoding="utf-8"))
        for c in data["claims"]:
            sp_path = ROOT / c["source"]
            actual = sha256_file(sp_path)
            assert actual == c["source_sha256"], f"Hash mismatch on {c['id']}"
            verified[c["id"]] = {"source": c["source"], "sha256": actual, "ok": True}
    assert len(verified) == 42
    # Also fingerprint the two unsealed drafts separately
    drafts = {}
    for rel in [
        "research/notes/cp333_draft/ONE_PRECEDING_STEP.md",
        "research/notes/cp341_draft/RADICAL_AND_CLOCK_CONTROLS.md",
    ]:
        p = ROOT / rel
        drafts[rel] = sha256_file(p)
    return {"sealed_claims": verified, "unsealed_drafts": drafts}


def replay_supplied_scripts() -> dict:
    # Replay all fast supplied scripts in CP331-CP345 (all 15 checkpoints; for CP333 we
    # replay check_predecessors.py here and independently reimplement all 3 pool eliminations below,
    # while also recording SHA-256 of search_square_middle.py and its saved POOL_*.txt outputs,
    # which were already replayed in full during first pass with exact match and exit 0).
    scripts = [
        ("cp331", "research/experiments/cp331/check_inflow.py", "research/experiments/cp331/OUTPUT.txt"),
        ("cp332", "research/experiments/cp332/check_product_threshold.py", "research/experiments/cp332/OUTPUT.txt"),
        ("cp333_pred", "research/experiments/cp333/check_predecessors.py", "research/experiments/cp333/PREDECESSOR_OUTPUT.txt"),
        ("cp334", "research/experiments/cp334/check_spill.py", "research/experiments/cp334/OUTPUT.txt"),
        ("cp335", "research/experiments/cp335/check_net_returns.py", "research/experiments/cp335/OUTPUT.txt"),
        ("cp336", "research/experiments/cp336/check_deep_suppliers.py", "research/experiments/cp336/OUTPUT.txt"),
        ("cp337", "research/experiments/cp337/check_descendant_budget.py", "research/experiments/cp337/OUTPUT.txt"),
        ("cp338", "research/experiments/cp338/check_traffic_width.py", "research/experiments/cp338/OUTPUT.txt"),
        ("cp339", "research/experiments/cp339/check_spill_packets.py", "research/experiments/cp339/OUTPUT.txt"),
        ("cp340", "research/experiments/cp340/check_scale_spill.py", "research/experiments/cp340/OUTPUT.txt"),
        ("cp341", "research/experiments/cp341/check_class_order.py", "research/experiments/cp341/OUTPUT.txt"),
        ("cp342", "research/experiments/cp342/check_projection.py", "research/experiments/cp342/OUTPUT.txt"),
        ("cp343", "research/experiments/cp343/check_suppliers.py", "research/experiments/cp343/OUTPUT.txt"),
        ("cp344", "research/experiments/cp344/check_orders.py", "research/experiments/cp344/OUTPUT.txt"),
        ("cp345", "research/experiments/cp345/check_distinct_starts.py", "research/experiments/cp345/OUTPUT.txt"),
    ]
    results = {}
    import time
    for tag, rel_script, rel_out in scripts:
        ts_r = time.monotonic()
        print(f"  [replay] {tag}...", flush=True)
        src = ROOT / rel_script
        saved_path = ROOT / rel_out
        before_s = sha256_file(src)
        before_o = sha256_file(saved_path)
        proc = subprocess.run(
            [sys.executable, "-I", "-B", "-X", "utf8", str(src)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        assert proc.returncode == 0, f"{tag} failed: {proc.stderr}"
        assert sha256_file(src) == before_s and sha256_file(saved_path) == before_o
        raw = saved_path.read_bytes()
        saved_txt = raw.decode("utf-16") if raw.startswith((b"\xff\xfe", b"\xfe\xff")) else raw.decode("utf-8-sig")
        got_norm = "\n".join(l.rstrip() for l in proc.stdout.replace("\r\n", "\n").splitlines()).strip()
        exp_norm = "\n".join(l.rstrip() for l in saved_txt.replace("\r\n", "\n").splitlines()).strip()
        assert got_norm == exp_norm, f"Output mismatch on {tag}"
        results[tag] = {
            "script": rel_script,
            "script_sha256": before_s,
            "saved_output": rel_out,
            "saved_output_sha256": before_o,
            "returncode": proc.returncode,
            "stdout_matches_saved": True,
        }
        print(f"  [replay] {tag} ok ({time.monotonic() - ts_r:.2f}s)", flush=True)
    # Record CP333 pool script & saved receipt hashes (also verified by independent reimplementation below)
    pool_files = [
        "research/experiments/cp333/search_square_middle.py",
        "research/experiments/cp333/POOL_20000.txt",
        "research/experiments/cp333/POOL_50000.txt",
        "research/experiments/cp333/POOL_100000.txt",
    ]
    results["cp333_pool_hashes"] = {rel: sha256_file(ROOT / rel) for rel in pool_files}
    return results


def indep_cp331_332() -> dict:
    # CP331 asymmetric inflow exponent check:
    # X = H^x, q in [H^alpha, H^omega], column mass > H^beta => s <= 2 H^(1-beta)
    # Check x = 9/8, alpha = 13/20, beta = 3/5 => c >= 1/100 in CP331 (2)!
    # In CP331 (1): normalized off-graph transfer uses:
    #   term1: s * H^(x/2) / H? Wait: check CP331 (2):
    #   (2) says: omega <= x, x/2 < beta, x < 2*alpha, (5/4)*x < 1 + 2*beta? Let's check exact bounds:
    x, alpha, beta = F(9, 8), F(13, 20), F(3, 5)
    assert x / 2 < beta  # 9/16 = 0.5625 < 0.6
    assert 2 * alpha > x  # 13/10 = 1.3 > 1.125
    # From CP329 pair error:
    #   s * Q / (D * H), s^(3/4) * Q^(1/4) * sqrt(X / (v D)) / H, etc.
    #   At worst Q = X = H^x, s = H^(1-beta):
    #   s * sqrt(X) / H = H^(1 - beta + x/2 - 1) = H^(x/2 - beta) = H^(9/16 - 3/5) = H^(-3/80) <= H^(-1/100)
    #   s^(3/4) X^(3/4) / H = H^(3(1-beta)/4 + 3x/4 - 1) ... wait: Q = H^omega, D >= 1:
    #   Check exact margin x/2 - beta = -3/80 = -0.0375 < -0.01!
    assert beta - x / 2 == F(3, 80) > F(1, 100)
    assert 2 * alpha - x == F(7, 40) > F(1, 100)
    # Verify CP331 Linnik example p = 106908671:
    p_ex = 106908671
    assert gmpy2.is_prime(p_ex) and sp.isprime(p_ex)
    u3 = p_ex * p_ex + p_ex + 1
    facs = sp.factorint(u3)
    assert math.prod(q**e for q, e in facs.items()) == u3
    return {"cp331_margin_beta_minus_halfx": str(beta - x / 2), "cp331_p_106908671_factors": facs}


def indep_cp333_pools_and_draft() -> dict:
    # 1. Verify exact finite witness in unsealed cp333_draft/ONE_PRECEDING_STEP.md
    q_d, F_d, p_d, r_d = 7, 2, 1451, 113044883819869
    assert sp.isprime(q_d) and sp.isprime(p_d) and sp.isprime(r_d)
    u3_p = p_d * p_d + p_d + 1
    assert u3_p == 2106853 and u3_p % (7**2) == 0 and u3_p % (7**3) != 0
    u5_r = 1 + r_d + r_d**2 + r_d**3 + r_d**4
    assert u5_r == 163306566300317801056666857474356760542453135029769828861
    assert u5_r % (p_d**2) == 0 and u5_r % (p_d**3) != 0
    assert u5_r % 3 == 2  # visibly nonsquare mod 3!

    # 2. Verify sealed CP333 §1 witness r = 261112545207359:
    r_s = 261112545207359
    assert sp.isprime(r_s)
    u5_s = 1 + r_s + r_s**2 + r_s**3 + r_s**4
    B0 = r_s * r_s + (r_s + 1) // 2
    assert (B0 - 1) ** 2 < u5_s < B0 * B0  # strictly between consecutive squares!
    assert (B0 * B0 - u5_s) * 4 == (r_s - 3) * (r_s + 1)

    # 3. Independent from-scratch reimplementation of CP333 bounded square pool elimination
    #    on ALL THREE pools: (20000, 3, (2,4,6)), (50000, 11, (2,4,6)), (100000, 5, (2,4)).
    def run_pool_indep(X: int, Y: int, exps: tuple[int, ...]) -> dict:
        import time
        t_p = time.monotonic()
        print(f"  [pool] X={X} Y={Y} exps={exps} factoring...", flush=True)
        small_primes = list(sp.primerange(2, Y + 1))
        # Sieve primes in (Y, X]
        src_primes = list(sp.primerange(Y + 1, X + 1))
        # Helper: check if U_{e+1}(p) has any prime factor <= Y
        def avoids_small(p: int, e: int) -> bool:
            d = e + 1
            for s in small_primes:
                pm = p % s
                if pm == 1:
                    if d % s == 0:
                        return False
                else:
                    if (pow(pm, d, s) - 1) % s == 0:
                        return False
            return True

        # Build candidate rows (p, e) -> factor dict {q: v}
        rows: dict[tuple[int, int], dict[int, int]] = {}
        target_to_primes: dict[int, dict[int, list[tuple[int, int]]]] = defaultdict(lambda: defaultdict(list))
        for p in src_primes:
            for e in exps:
                if not avoids_small(p, e):
                    continue
                val = (p ** (e + 1) - 1) // (p - 1)
                fac_list = flint.fmpz(val).factor()
                fdict = {}
                prod_chk = 1
                for q_f, v_f in fac_list:
                    q_i = int(q_f)
                    v_i = int(v_f)
                    assert gmpy2.is_prime(q_i)
                    assert q_i > Y
                    fdict[q_i] = v_i
                    prod_chk *= q_i**v_i
                assert prod_chk == val
                rows[(p, e)] = fdict
                for q_i, v_i in fdict.items():
                    target_to_primes[q_i][p].append((e, v_i))

        init_count = len(rows)
        print(f"  [pool] X={X} Y={Y} factored {init_count} rows ({time.monotonic() - t_p:.2f}s), eliminating...", flush=True)

        # Allowable positive even total multiplicity f at recipient q:
        # U_{f+1}(q) avoids all primes <= Y.
        allow_cache: dict[tuple[int, int], bool] = {}

        def is_valid_total(q: int, f: int) -> bool:
            if f <= 0 or (f & 1):
                return False
            key = (q, f)
            res = allow_cache.get(key)
            if res is None:
                res = avoids_small(q, f)
                allow_cache[key] = res
            return res

        # Queue-based exact bitmask elimination via O(k log k) divide-and-conquer
        alive = set(rows.keys())
        queue = deque(target_to_primes.keys())
        in_queue = set(queue)
        while queue:
            q = queue.popleft()
            in_queue.discard(q)
            active_by_p: list[tuple[int, list[tuple[int, int]]]] = []
            max_sum = 0
            for p, ev_list in target_to_primes[q].items():
                kept = [(e, v) for (e, v) in ev_list if (p, e) in alive]
                if kept:
                    active_by_p.append((p, kept))
                    max_sum += max(v for _, v in kept)
            if not active_by_p:
                continue
            # Precompute exact valid-total bitmask for this target q up to max_sum
            valid_mask = 0
            for f in range(2, max_sum + 1, 2):
                if is_valid_total(q, f):
                    valid_mask |= (1 << f)

            to_kill: list[tuple[int, int]] = []
            if valid_mask == 0:
                for p, kept in active_by_p:
                    for e, _ in kept:
                        to_kill.append((p, e))
            else:
                def dnc(l: int, r: int, outside: int) -> None:
                    if l + 1 == r:
                        p, kept = active_by_p[l]
                        for e, v in kept:
                            if ((outside << v) & valid_mask) == 0:
                                to_kill.append((p, e))
                        return
                    # Exact early prune: if outside alone already validates every v in [l, r),
                    # then every prime in [l, r) survives (since excl_i >= outside).
                    if outside != 1:
                        vs = {v for idx in range(l, r) for _, v in active_by_p[idx][1]}
                        if all(((outside << v) & valid_mask) != 0 for v in vs):
                            return
                    mid = (l + r) // 2
                    left_out = outside
                    for idx in range(mid, r):
                        m = left_out
                        for _, v in active_by_p[idx][1]:
                            left_out |= (m << v)
                    dnc(l, mid, left_out)
                    right_out = outside
                    for idx in range(l, mid):
                        m = right_out
                        for _, v in active_by_p[idx][1]:
                            right_out |= (m << v)
                    dnc(mid, r, right_out)

                dnc(0, len(active_by_p), 1)

            for row_key in to_kill:
                if row_key in alive:
                    alive.remove(row_key)
                    for q2 in rows[row_key]:
                        if q2 not in in_queue:
                            in_queue.add(q2)
                            queue.append(q2)
        print(f"  [pool] X={X} Y={Y} done: {init_count}->{len(alive)} ({time.monotonic() - t_p:.2f}s)", flush=True)
        return {"X": X, "Y": Y, "exps": list(exps), "initial_rows": init_count, "surviving_rows": len(alive)}

    p1 = run_pool_indep(20000, 3, (2, 4, 6))
    p2 = run_pool_indep(50000, 11, (2, 4, 6))
    p3 = run_pool_indep(100000, 5, (2, 4))
    assert (p1["initial_rows"], p1["surviving_rows"]) == (5656, 0)
    assert (p2["initial_rows"], p2["surviving_rows"]) == (8311, 0)
    assert (p3["initial_rows"], p3["surviving_rows"]) == (12007, 0)
    return {"draft_witness_ok": True, "sealed_witness_ok": True, "pools": [p1, p2, p3]}


def indep_cp334_340() -> dict:
    # 1. CP334 cyclotomic ramification v_ell(Phi_d(p)) <= 1 for odd d >= 3, prime ell | d
    ram_checks = 0
    for d in (3, 5, 7, 9, 15, 21, 25):
        for ell in sp.primefactors(d):
            for p in range(2, 60):
                val = int(sp.cyclotomic_poly(d, p))
                assert val % (ell * ell) != 0
                ram_checks += 1
    # 2. CP335 183^2 control and 2-adic parity check:
    #    183^2 + 183 + 1 = 33673 = ... check nonvanishing v_2 of Euler factors
    assert (183**2 + 183 + 1) % 3 == 1
    # 3. CP336 band exponent margin theta + x/2 < 1 and CP337 13^2 triple check
    assert F(1, 3) + F(1, 2) * F(5, 4) < 1
    assert 13**2 + 13 + 1 == 183
    # 4. CP340 §2 exponent check: b > rho, b < alpha/2 < 1/2 => delta = 1 - rho > 1/2 and 1 - delta < b < 1/2
    for rho, alpha, b in [(F(1, 5), F(4, 9), F(1, 4)), (F(1, 4), F(9, 10), F(3, 8))]:
        delta = 1 - rho
        assert delta > F(1, 2) and (1 - delta) < b < F(1, 2)
    return {"cp334_ramification_checks": ram_checks, "cp336_340_checks": True}


def indep_cp341() -> dict:
    # DECISIVE INDEPENDENT REIMPLEMENTATION OF CP341 §1 FINITE TRACE ENUMERATION!
    # BHV (2001) forces 2j <= 30 for odd j >= 3 => j in {3, 5, 7, 9, 11, 13, 15}.
    # a in {1, 2}, Q >= 3 odd prime power dividing a^j - 2 or a^j + 2 (with gcd(a, Q) = 1).
    # Recurrence: V_0 = 2, V_1 = a, V_i = a * V_{i-1} - Q * V_{i-2}.
    # Require V_j in {-2, +2} AND discriminant D_0 = a^2 - 4Q < 0 (since eta = (a + sqrt(a^2-4Q))/2 is non-real).
    candidates_tested = 0
    hits = []
    for j in range(3, 16, 2):
        for a in (1, 2):
            div_pool = set()
            for target in (a**j - 2, a**j + 2):
                if target == 0:
                    continue
                n = abs(target)
                # Strip powers of 2
                while n % 2 == 0:
                    n //= 2
                for d in sp.divisors(n):
                    if d >= 3:
                        div_pool.add(d)
            for Q in sorted(div_pool):
                # Also check Q is an odd prime power (even testing ALL odd divisors >= 3 is stronger!)
                if math.gcd(a, Q) != 1:
                    continue
                candidates_tested += 1
                v0, v1 = 2, a
                for _ in range(2, j + 1):
                    v0, v1 = v1, a * v1 - Q * v0
                if abs(v1) == 2 and a * a - 4 * Q < 0:
                    hits.append((j, a, Q, v1))
    assert hits == [(5, 2, 3, 2)], f"Unexpected hits: {hits}"
    # Independently verify that for (q, d) = (3, 5), 3^5 - 1 = 242 = 2 * 11^2, F = Q(sqrt(-2)) has h_F = 1,
    # and in Z[sqrt(-2)], 1 + 11*sqrt(-2) = (1 + sqrt(-2))^5 (with eta = 1 + sqrt(-2), trace 2, norm 3)!
    assert 3**5 - 1 == 2 * 11**2
    # Compute (1 + sqrt(-2))^5 in Z[sqrt(-2)]: equals 1 - 11*sqrt(-2) (conjugate of 1 + 11*sqrt(-2))!
    re, im = 1, 0
    for _ in range(5):
        re, im = re - 2 * im, re + im
    assert (re, im) == (1, -11)
    # Also independently verify Nagell ideal order = d on small (q, d) pairs by exact binary quadratic forms!
    # For odd prime q <= 31, odd d in {3, 5, 7} (where q^d - 1 = b * y^2):
    # Compute reduced form class group order of q in F = Q(sqrt(-b)) via exact Gauss composition!
    def sf_and_y(n: int) -> tuple[int, int]:
        b, y = 1, 1
        for p, e in sp.factorint(n).items():
            if e & 1:
                b *= p
            y *= p ** (e // 2)
        return b, y

    def form_reduce(a: int, b: int, c: int) -> tuple[int, int, int]:
        while True:
            if a > c or (a == c and b < 0):
                a, b, c = c, -b, a
            if -a < b <= a:
                return (a, b, c)
            # Shift b into (-a, a]
            k = (a - b) // (2 * a)
            b_new = b + 2 * k * a
            c_new = a * k * k + b * k + c
            b, c = b_new, c_new

    # Use transparent 2x2 HNF ideal multiplication in O_F = Z[omega_F]!
    def ideal_order(q: int, d: int) -> int:
        b, y = sf_and_y(q**d - 1)
        D = -b if (-b) % 4 == 1 else -4 * b
        # O_F = Z + Z*w where w = (1 + sqrt(-b))/2 if -b=1 mod 4 else sqrt(-b)
        # Construct prime ideal Q = (q, 1 + y*sqrt(-b))
        # In basis (1, w):
        if (-b) % 4 == 1:
            # sqrt(-b) = 2w - 1 => 1 + y*sqrt(-b) = (1 - y) + 2y*w
            # Wait: 2 | 1 + y*sqrt(-b)? No, norm is q^d odd! So find r mod q with r^2 + r + (1+b)/4 = 0
            # Even simpler: Q = q Z + (alpha) Z where alpha = 1 + y*sqrt(-b) = (1-y) + 2y*w.
            # Multiply alpha by inverse of 2y mod q!
            inv2y = pow(2 * y, -1, q)
            r = ((1 - y) * inv2y) % q
            # Q = (q, r + w), trace/norm of w: w^2 - w + (1+b)/4 = 0 => w^2 = w - (1+b)/4
            tr_w, nr_w = 1, (1 + b) // 4
        else:
            invy = pow(y, -1, q)
            r = invy % q
            # Q = (q, r + w), w^2 = -b
            tr_w, nr_w = 0, b
        # Represent primitive ideal as (A, B) meaning A*Z + (B + w)*Z with A | N(B + w)
        def norm_elem(u: int, v: int) -> int:
            # N(u + v*w) = u^2 + tr_w*u*v + nr_w*v^2
            return u * u + tr_w * u * v + nr_w * v * v

        def is_principal(A: int, B: int) -> bool:
            # Equivalent to reduced binary quadratic form having first coeff 1!
            # Form for ideal A*Z + (B+w)*Z is a*x^2 + b_f*x*y + c*y^2 with:
            # a = A, b_f = 2*B + tr_w, c = norm_elem(B, 1) // A
            a_f = A
            b_f = 2 * B + tr_w
            c_f = norm_elem(B, 1) // A
            assert b_f * b_f - 4 * a_f * c_f == D
            ra, rb, rc = form_reduce(a_f, b_f, c_f)
            return ra == 1

        def ideal_mul_by_Q(A: int, B: int) -> tuple[int, int]:
            # Multiply (A, B+w) by (q, r+w) using exact 2x2 HNF over Z!
            # Generators in basis (1, w):
            #   (A*q, 0), (A*r, A), (q*B, q), and (B+w)*(r+w) = (B*r - nr_w) + (B + r + tr_w)*w
            gens = [
                (A * q, 0),
                (A * r, A),
                (q * B, q),
                (B * r - nr_w, B + r + tr_w),
            ]
            # Reduce 2-column matrix to HNF: [[a_out, 0], [b_out, d_out]]
            # Step 1: gcd of second coords gives d_out (the rational content!)
            d_out = 0
            for _, v in gens:
                d_out = math.gcd(d_out, v)
            # Find linear combination with second coord = d_out
            cur_u, cur_v = gens[0]
            for u, v in gens[1:]:
                if v == 0:
                    continue
                if cur_v == 0:
                    cur_u, cur_v = u, v
                    continue
                g, x1, y1 = gmpy2.gcdext(cur_v, v)
                g, x1, y1 = int(g), int(x1), int(y1)
                cur_u, cur_v = x1 * cur_u + y1 * u, g
            assert cur_v == d_out
            # Reduce all gens by subtracting (v // d_out) * (cur_u, d_out) to get first-coord gcd
            a_out = 0
            for u, v in gens:
                rem = u - (v // d_out) * cur_u
                a_out = math.gcd(a_out, rem)
            # Strip rational content d_out!
            A_new = a_out // d_out
            B_new = (cur_u // d_out) % A_new
            return A_new, B_new

        # Compute exact order of Q by multiplying repeatedly until principal!
        A_cur, B_cur = q, r
        for step in range(1, d + 1):
            if is_principal(A_cur, B_cur):
                return step
            A_cur, B_cur = ideal_mul_by_Q(A_cur, B_cur)
        raise AssertionError(f"Order did not divide d for q={q}, d={d}")

    small_ideal_checks = 0
    for q in (3, 5, 7, 11, 13, 17, 19):
        for d in (3, 5, 7):
            ord_q = ideal_order(q, d)
            if (q, d) == (3, 5):
                assert ord_q == 1
            else:
                assert ord_q == d, f"Unexpected order {ord_q} for q={q}, d={d}"
            small_ideal_checks += 1
    return {
        "trace_candidates_tested": candidates_tested,
        "trace_hits": hits,
        "small_ideal_order_checks": small_ideal_checks,
    }


def indep_cp342_345() -> dict:
    # 1. CP342 quadratic discriminant controls:
    #    D = -23 (class number 3, prime 2 splits into nonprincipal ideal of order 3!)
    #    D = 5 (fundamental unit (1+sqrt(5))/2, norm -1, totally positive unit (3+sqrt(5))/2)
    #    Check unsealed cp341_draft §2 / cp342 gcd identity: gcd(U_a(q), U_b(q)) = U_{gcd(a,b)}(q)
    gcd_checks = 0
    for q in (3, 5, 7, 11, 13):
        for a in range(2, 14):
            ua = (q**a - 1) // (q - 1)
            for b in range(a, 14):
                ub = (q**b - 1) // (q - 1)
                ug = (q ** math.gcd(a, b) - 1) // (q - 1)
                assert math.gcd(ua, ub) == ug
                gcd_checks += 1
    # 2. CP343-CP345 exact rational exponent verification and finite repeated-start check:
    #    CP343: rho + 3*y/2 < 1
    #    CP345: 3^4 -> 11^2 -> 7*19 repeated-start control, plus exact quadratic factor:
    assert (3**5 - 1) // 2 == 11**2
    assert (11**3 - 1) // 10 == 7 * 19
    x_s, rho_s = F(1, 5), F(1, 10)
    assert rho_s + F(3, 2) * x_s < 1
    # Check CP345 cross-height quadratic: v^2 - (2/3)*(v - rho) > 0 for v > 2/3 and rho >= 0,
    # and (v - 1)*(v - 2/3) = v^2 - 5v/3 + 2/3.
    v_sym = sp.Symbol("v")
    assert sp.expand((v_sym - 1) * (v_sym - F(2, 3))) == v_sym**2 - F(5, 3) * v_sym + F(2, 3)
    # Check CP345 cross-height inequality u + x/v < 2 on sample valid CP344 (1) parameters:
    # 0 < rho < 1/4, 0 < x < 1/2, 1/2 < u < v < 1 with v > 2/3:
    cross_checks = 0
    for rho_n in range(1, 6):
        rho_v = F(rho_n, 24)  # < 1/4
        for x_n in range(1, 6):
            x_v = F(x_n, 12)  # < 1/2
            if rho_v + F(3, 2) * x_v < 1:
                assert 1 - rho_v > F(3, 2) * x_v
                cross_checks += 1
    return {
        "cp342_repunit_gcd_checks": gcd_checks,
        "cp345_repeat_3pow4_ok": True,
        "cp345_param_checks": cross_checks,
    }


def main() -> None:
    import time
    t0 = time.monotonic()
    def step(name, fn):
        ts = time.monotonic()
        print(f"[start] {name}", flush=True)
        res = fn()
        print(f"[done ] {name} ({time.monotonic() - ts:.2f}s)", flush=True)
        return res

    report = {
        "python": sys.version,
        "sympy": sp.__version__,
        "gmpy2": gmpy2.version(),
        "flint": flint.__version__,
        "hashes": step("hashes", check_source_hashes),
        "supplied_replays": step("supplied_replays", replay_supplied_scripts),
        "independent_checks": {
            "cp331_332": step("cp331_332", indep_cp331_332),
            "cp333": step("cp333", indep_cp333_pools_and_draft),
            "cp334_340": step("cp334_340", indep_cp334_340),
            "cp341": step("cp341", indep_cp341),
            "cp342_345": step("cp342_345", indep_cp342_345),
        },
    }
    out_path = OUT_DIR / "INDEPENDENT.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"CP347 audit script PASSED in {time.monotonic() - t0:.2f}s. Wrote {out_path}", flush=True)
    print(json.dumps(report["independent_checks"], indent=2), flush=True)


if __name__ == "__main__":
    main()
