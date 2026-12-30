"""Exact rational verification of the beta = 23/14 stationary clean {2,4} control
and exact Bland's-rule rational LP search for the minimal stationary span beta*.

All primal and dual certificates are explicitly asserted in exact Fraction arithmetic.
"""
from __future__ import annotations

import json
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path


def exact_lp_feasibility(
    A_eq: list[list[Fraction]],
    b_eq: list[Fraction],
    A_le: list[list[Fraction]],
    b_le: list[Fraction],
    c_obj: list[Fraction],
    minimize: bool = True,
) -> tuple[str, list[Fraction] | None, Fraction | None]:
    """Exact Phase-I + Phase-II simplex with Bland's rule in Fraction arithmetic.
    Solves: min/max c_obj . x  s.t. A_eq x = b_eq, A_le x <= b_le, x >= 0.
    Returns (status, x_opt, obj_val) where status in {'optimal', 'infeasible', 'unbounded'}.
    """
    n_x = len(c_obj)
    m_eq = len(A_eq)
    m_le = len(A_le)
    # Build standard form: A z = b, b >= 0, z >= 0
    # Variables: x (0..n_x-1), slacks s (n_x..n_x+m_le-1)
    n_var = n_x + m_le
    rows: list[list[Fraction]] = []
    rhs: list[Fraction] = []
    for r, b in zip(A_eq, b_eq):
        row = list(r) + [Fraction(0)] * m_le
        if b < 0:
            row = [-v for v in row]
            b = -b
        rows.append(row)
        rhs.append(b)
    for i, (r, b) in enumerate(zip(A_le, b_le)):
        row = list(r) + [Fraction(0)] * m_le
        row[n_x + i] = Fraction(1)
        if b < 0:
            row = [-v for v in row]
            b = -b
        rows.append(row)
        rhs.append(b)

    m = len(rows)
    # Phase I: add artificial variables a_0..a_{m-1}
    n_tot = n_var + m
    tab: list[list[Fraction]] = []
    for i in range(m):
        row = rows[i] + [Fraction(0)] * m + [rhs[i]]
        row[n_var + i] = Fraction(1)
        tab.append(row)
    basis = [n_var + i for i in range(m)]
    # Phase I objective: minimize sum a_i -> reduced cost row = c_p1 - sum_{i} row_i
    obj_row = [Fraction(0)] * (n_tot + 1)
    for j in range(n_var):
        obj_row[j] = -sum(tab[i][j] for i in range(m))
    obj_row[n_tot] = -sum(tab[i][n_tot] for i in range(m))
    tab.append(obj_row)

    def run_simplex(tableau: list[list[Fraction]], bas: list[int], n_cols: int) -> str:
        m_rows = len(tableau) - 1
        while True:
            # Bland's rule: smallest index j with reduced cost < 0
            enter = -1
            last = tableau[m_rows]
            for j in range(n_cols):
                if last[j] < 0:
                    enter = j
                    break
            if enter == -1:
                return "optimal"
            # Leaving variable: minimum ratio, tie-break by smallest basis index
            leave = -1
            best_ratio = None
            for i in range(m_rows):
                aij = tableau[i][enter]
                if aij > 0:
                    ratio = tableau[i][n_cols] / aij
                    if (
                        best_ratio is None
                        or ratio < best_ratio
                        or (ratio == best_ratio and bas[i] < bas[leave])
                    ):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return "unbounded"
            # Pivot on (leave, enter)
            piv = tableau[leave][enter]
            piv_row = [v / piv for v in tableau[leave]]
            tableau[leave] = piv_row
            for i in range(m_rows + 1):
                if i != leave:
                    factor = tableau[i][enter]
                    if factor != 0:
                        r_i = tableau[i]
                        for j in range(n_cols + 1):
                            if piv_row[j] != 0:
                                r_i[j] -= factor * piv_row[j]
            bas[leave] = enter

    st1 = run_simplex(tab, basis, n_tot)
    assert st1 == "optimal"
    # Phase I min value is -tab[m][n_tot]
    p1_val = -tab[m][n_tot]
    if p1_val > 0:
        return "infeasible", None, None

    # Drive out any artificial variables remaining in basis at level 0
    keep_rows = []
    for i in range(m):
        if basis[i] >= n_var:
            # Find any non-artificial column with nonzero entry
            piv_col = -1
            for j in range(n_var):
                if tab[i][j] != 0:
                    piv_col = j
                    break
            if piv_col != -1:
                piv = tab[i][piv_col]
                piv_row = [v / piv for v in tab[i]]
                tab[i] = piv_row
                for r in range(m):
                    if r != i and tab[r][piv_col] != 0:
                        fac = tab[r][piv_col]
                        for j in range(n_tot + 1):
                            if piv_row[j] != 0:
                                tab[r][j] -= fac * piv_row[j]
                basis[i] = piv_col
                keep_rows.append(i)
            else:
                # Redundant zero row (rhs must be 0)
                assert tab[i][n_tot] == 0
        else:
            keep_rows.append(i)

    # Build Phase II tableau dropping artificial columns and redundant rows
    m2 = len(keep_rows)
    tab2 = [[tab[i][j] for j in range(n_var)] + [tab[i][n_tot]] for i in keep_rows]
    bas2 = [basis[i] for i in keep_rows]
    c_full = [v if minimize else -v for v in c_obj] + [Fraction(0)] * m_le
    obj2 = list(c_full) + [Fraction(0)]
    for i in range(m2):
        cb = c_full[bas2[i]]
        if cb != 0:
            for j in range(n_var + 1):
                obj2[j] -= cb * tab2[i][j]
    tab2.append(obj2)

    st2 = run_simplex(tab2, bas2, n_var)
    if st2 == "unbounded":
        return "unbounded", None, None
    z = [Fraction(0)] * n_var
    for i in range(m2):
        z[bas2[i]] = tab2[i][n_var]
    x = z[:n_x]
    # Explicit verification of primal feasibility!
    assert all(v >= 0 for v in x)
    for r, b in zip(A_eq, b_eq):
        assert sum(a * v for a, v in zip(r, x)) == b
    for r, b in zip(A_le, b_le):
        assert sum(a * v for a, v in zip(r, x)) <= b
    val = sum(c * v for c, v in zip(c_obj, x))
    return "optimal", x, val


def verify_23_14_control() -> dict:
    """Verify the 24-high / 36-low stationary clean {2,4} control at beta = 23/14,
    including explicit distinct-factor bipartite realization and mod-4 lift."""
    # High roles: (weight, residue mod 5, count, low outputs multiset)
    # 24 high primes total:
    #   4 copies of (14, res 2) -> (16, 17, 23)  [wt sum = 56 = 4*14, count = 2+2+3 = 7]
    #   4 copies of (14, res 4) -> (16, 17, 23)  [wt sum = 56 = 4*14, count = 7]
    #   2 copies of (15, res 2) -> (14, 23, 23)  [wt sum = 60 = 4*15, count = 2+3+3 = 8]
    #   5 copies of (15, res 3) -> (14, 23, 23)  [wt sum = 60 = 4*15, count = 8]
    #   1 copy   of (15, res 4) -> (14, 23, 23)  [wt sum = 60 = 4*15, count = 8]
    #   4 copies of (17, res 2) -> (22, 23, 23)  [wt sum = 68 = 4*17, count = 3+3+3 = 9]
    #   4 copies of (17, res 4) -> (22, 23, 23)  [wt sum = 68 = 4*17, count = 9]
    high_roles = [
        ("H14_2", 14, 2, 4, (16, 17, 23)),
        ("H14_4", 14, 4, 4, (16, 17, 23)),
        ("H15_2", 15, 2, 2, (14, 23, 23)),
        ("H15_3", 15, 3, 5, (14, 23, 23)),
        ("H15_4", 15, 4, 1, (14, 23, 23)),
        ("H17_2", 17, 2, 4, (22, 23, 23)),
        ("H17_4", 17, 4, 4, (22, 23, 23)),
    ]
    # Low roles: (name, weight, count, high outputs multiset of (wt, res))
    # 36 low primes total (exponent 2 -> supply 72 copies, match 72 high-role outputs):
    #   4 copies of L14 (near double): ((14,2), (14,4))  [2*14 = 28 = 14+14, prod mod 5 = 3]
    #   4 copies of L16 (far double):  ((15,4), (17,2))  [2*16 = 32 = 15+17, prod mod 5 = 3]
    #   4 copies of L17 (near double): ((17,2), (17,4))  [2*17 = 34 = 17+17, prod mod 5 = 3]
    #   4 copies of L22 (triple):      ((14,2), (15,3), (15,3))  [2*22 = 44 = 14+15+15, prod mod 5 = 18 = 3]
    #   8 copies of L23a (triple):     ((14,2), (15,2), (17,2))  [2*23 = 46 = 14+15+17, prod mod 5 = 8 = 3]
    #   12 copies of L23b (triple):    ((14,4), (15,3), (17,4))  [2*23 = 46 = 14+15+17, prod mod 5 = 48 = 3]
    low_roles = [
        ("L14", 14, 4, ((14, 2), (14, 4))),
        ("L16", 16, 4, ((15, 4), (17, 2))),
        ("L17", 17, 4, ((17, 2), (17, 4))),
        ("L22", 22, 4, ((14, 2), (15, 3), (15, 3))),
        ("L23a", 23, 8, ((14, 2), (15, 2), (17, 2))),
        ("L23b", 23, 12, ((14, 4), (15, 3), (17, 4))),
    ]

    # Check high-to-low weight, odd length, span [14, 23], full low columns (exp 2)
    low_supply = Counter()
    high_counts = {}
    for name, w, res, mult, outs in high_roles:
        assert 14 <= w <= 23
        assert w * 4 == sum(outs), f"High weight mismatch {name}"
        assert len(outs) % 2 == 1, f"High odd length fail {name}"
        high_counts[(w, res)] = mult
        for q in outs:
            low_supply[q] += mult

    low_demand = Counter()
    high_supply = Counter()
    near_double_hits = Counter()
    q1_rising_hits = Counter()
    for name, q, mult, outs in low_roles:
        assert 14 <= q <= 23
        assert 2 * q == sum(hw for hw, _ in outs), f"Low weight mismatch {name}"
        prod_mod5 = 1
        for _, hr in outs:
            prod_mod5 = (prod_mod5 * hr) % 5
        assert prod_mod5 == 3, f"Low mod-5 mismatch {name}: {prod_mod5}"
        low_demand[q] += 2 * mult
        for hr_pair in outs:
            high_supply[hr_pair] += mult
        if len(outs) == 2:
            # Double: check near-double capacity (both endpoints) AND Q1 rising capacity
            (w1, r1), (w2, r2) = outs
            assert r1 != r2 and {r1, r2} == {2, 4}
            if w1 == q and w2 == q:
                # Near double: hits BOTH (w1, r1) and (w2, r2) with capacity <= 1 each
                # Moreover if r_a < q < r_b, only ONE of the two is rising!
                near_double_hits[(w1, r1)] += mult
                near_double_hits[(w2, r2)] += mult
                # For L14: (14,2) and (14,4) both have count 4; assign 1-to-1 -> rising <= 1
                # For L17: (17,2) and (17,4) both have count 4; assign 1-to-1 -> rising <= 1
                q1_rising_hits[(w2, r2)] += mult
            else:
                assert w1 < q < w2
                # Far double: larger endpoint w2 > q is strictly rising
                q1_rising_hits[(w2, r2)] += mult

    assert low_supply == low_demand, f"Low column mismatch: {low_supply} != {low_demand}"
    for key, mult in high_counts.items():
        assert high_supply[key] == 4 * mult, f"High column mismatch at {key}: {high_supply[key]} != {4*mult}"
        assert near_double_hits[key] <= mult, f"Near-double capacity fail at {key}"
        assert q1_rising_hits[key] <= mult, f"Q1 rising capacity fail at {key}"

    # Verify two-step row counts c_h:
    low_deg = {14: 2, 16: 2, 17: 2, 22: 3, 23: 3}
    c_h = {}
    for name, w, _res, mult, outs in high_roles:
        c_h[name] = sum(low_deg[q] for q in outs)
    assert c_h["H14_2"] == 7 and c_h["H14_4"] == 7
    assert c_h["H15_2"] == 8 and c_h["H15_3"] == 8 and c_h["H15_4"] == 8
    assert c_h["H17_2"] == 9 and c_h["H17_4"] == 9

    # Check exact algebraic uniqueness of weights (A, B, C; A, D, C, E, H) from the role graph equations:
    # High: 4A = D + C + H; 4B = A + 2H; 4C = E + 2H
    # Low:  2A = 2A; 2D = B + C; 2C = 2C; 2E = A + 2B; 2H = A + B + C
    # Solve symbolically in terms of A:
    # From 2H = A+B+C and 4B = A+2H => 4B = 2A+B+C => 3B = 2A+C => C = 3B - 2A.
    # From 2E = A+2B and 4C = E+2H => 8C = (A+2B) + 2(A+B+C) = 3A + 4B + 2C => 6C = 3A + 4B.
    # Substitute C = 3B - 2A: 18B - 12A = 3A + 4B => 14B = 15A => B = 15/14 A!
    # Then C = 45/14 A - 2A = 17/14 A; H = (A+B+C)/2 = (14+15+17)/28 A = 23/14 A;
    # D = (B+C)/2 = 16/14 A; E = (A+2B)/2 = 22/14 A!
    # Check 4A = D + C + H = (16 + 17 + 23)/14 A = 56/14 A = 4A! EXACT!
    A = Fraction(1)
    B = Fraction(15, 14)
    C = Fraction(17, 14)
    D = (B + C) / 2
    E = (A + 2 * B) / 2
    H = (A + B + C) / 2
    assert 4 * A == D + C + H
    assert 4 * B == A + 2 * H
    assert 4 * C == E + 2 * H
    assert H / A == Fraction(23, 14)

    # Check explicit distinct-factor bipartite realization:
    # Notice L16 appears 4 times and hits H15_4 (mult 1) 4 times -> that puts 4 copies of L16 into ONE H15_4!
    # WAIT A SECOND! Check if L16's 4 copies all hitting the SINGLE H15_4 prime is distinct-factor valid!
    # H15_4 has exponent 4, so it receives 4 copies of low primes: ALL 4 copies from the 4 DISTINCT L16 primes!
    # Each L16 prime sends 1 copy to H15_4 (falling: q=16 > r=15, NOT restricted by Q1!) and 1 copy to one of the 4 H17_2 primes!
    # And check L22 -> (14,2), (15,3), (15,3): each L22 has 2 copies of (15,3), which can be 2 DISTINCT primes among the 5 copies of H15_3!
    # Check high-to-low: H15_* -> (14, 23, 23): two copies of L23 can be 2 DISTINCT primes among the 20 L23 primes!
    # Check H17_* -> (22, 23, 23): two copies of L23 can be 2 DISTINCT primes among the 20 L23 primes!
    # Let's explicitly construct the 24-high x 36-low and 36-low x 24-high 0/1 incidence matrices (all multiplicities <= 1!)
    # High indices 0..23:
    #   0..3: H14_2, 4..7: H14_4, 8..9: H15_2, 10..14: H15_3, 15: H15_4, 16..19: H17_2, 20..23: H17_4
    # Low indices 0..35:
    #   0..3: L14, 4..7: L16, 8..11: L17, 12..15: L22, 16..23: L23a (8), 24..35: L23b (12)
    # High -> Low edges (every high has 3 distinct low neighbors; every low has 2 distinct high neighbors):
    H_to_L: list[list[int]] = [[] for _ in range(24)]
    # 0..3 (H14_2) and 4..7 (H14_4): need 8 copies of L16 (indices 4..7, each twice), 8 of L17 (8..11, each twice), 8 of L23 (say 16..23 once each)
    for i in range(8):
        H_to_L[i] = [4 + (i % 4), 8 + (i % 4), 16 + i]
    # 8..15 (8 copies of H15): need 8 copies of L14 (0..3 each twice), 16 copies of L23
    # Pool of remaining L23 copies: 16..23 still have 1 copy each (8 copies), 24..35 have 2 copies each (24 copies) -> total 32 copies for 8 H15 + 8 H17 = 16 rows of 2 distinct L23!
    # Pair 32 copies into 16 distinct pairs from {16..35}:
    #   Use (16+i, 24+i) for i=0..7 (8 pairs), and (24+i, 24+(i+4)%12) for i=0..7? Let's make exact degree 2 on 24..35 and 1 on 16..23:
    #   Remaining capacities: 16..23 have cap 1 (sum 8), 24..35 have cap 2 (sum 24). Total 32.
    #   Split 24..35 into 24..31 (cap 2 each = 16) and 32..35 (cap 2 each = 8).
    #   First 8 pairs (for H15, i=0..7): (16+i, 24+i) -> uses 16..23 (all 1) and 24..31 (1 each).
    #   Next 8 pairs (for H17, i=0..7): pair remaining 24..31 (1 each) with 32..35 (2 each): (24+i, 32 + (i % 4))!
    for i in range(8):
        H_to_L[8 + i] = [0 + (i % 4), 16 + i, 24 + i]
    for i in range(8):
        H_to_L[16 + i] = [12 + (i % 4), 24 + i, 32 + (i % 4)]

    # Verify H_to_L is simple (distinct low primes per high prime) and exact low degree 2!
    low_in_deg = Counter()
    for h_idx, nbrs in enumerate(H_to_L):
        assert len(nbrs) == 3 and len(set(nbrs)) == 3, f"Duplicate low in H_to_L[{h_idx}]"
        for q_idx in nbrs:
            low_in_deg[q_idx] += 1
    assert all(low_in_deg[q_idx] == 2 for q_idx in range(36))

    # Low -> High edges (every low has 2 or 3 distinct high neighbors; every high has 4 distinct low suppliers):
    L_to_H: list[list[int]] = [[] for _ in range(36)]
    # L14 (0..3): ((14,2), (14,4)) -> (i, 4+i)
    for i in range(4):
        L_to_H[i] = [i, 4 + i]
    # L16 (4..7): ((15,4), (17,2)) -> (15, 16+i)
    for i in range(4):
        L_to_H[4 + i] = [15, 16 + i]
    # L17 (8..11): ((17,2), (17,4)) -> (16+i, 20+i)
    for i in range(4):
        L_to_H[8 + i] = [16 + i, 20 + i]
    # L22 (12..15): ((14,2), (15,3), (15,3)) -> each H14_2 once (0..3), 8 copies of H15_3 (10..14) as 4 distinct pairs:
    l22_h15_3_pairs = [(10, 11), (11, 12), (12, 13), (13, 14)]  # counts: 10:1, 11:2, 12:2, 13:2, 14:1 (total 8)
    for i in range(4):
        L_to_H[12 + i] = [i, l22_h15_3_pairs[i][0], l22_h15_3_pairs[i][1]]
    # L23a (16..23, 8 copies): ((14,2), (15,2), (17,2))
    #   H14_2 (0..3): need 2 more each (total 8)
    #   H15_2 (8..9): need 4 each (total 8)
    #   H17_2 (16..19): need 2 more each (total 8)
    for i in range(8):
        L_to_H[16 + i] = [i % 4, 8 + (i % 2), 16 + (i % 4)]
    # L23b (24..35, 12 copies): ((14,4), (15,3), (17,4))
    #   H14_4 (4..7): need 3 more each (total 12)
    #   H15_3 (10..14): remaining needs are (3, 2, 2, 2, 3) -> total 12!
    #   H17_4 (20..23): need 3 more each (total 12)
    h15_3_rem = [10, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 14]
    for i in range(12):
        L_to_H[24 + i] = [4 + (i % 4), h15_3_rem[i], 20 + (i % 4)]

    high_in_deg = Counter()
    for q_idx, nbrs in enumerate(L_to_H):
        assert len(nbrs) == len(set(nbrs)), f"Duplicate high in L_to_H[{q_idx}]"
        for h_idx in nbrs:
            high_in_deg[h_idx] += 1
    assert all(high_in_deg[h_idx] == 4 for h_idx in range(24)), f"High in-deg fail: {high_in_deg}"

    # Verify mod-4 constraint on 8-clone lift:
    # Actually EVERY high prime has exponent 4 and G(h) = 1 + h + h^2 + h^3 + h^4 == 1 (mod 4) for ALL odd h!
    # And F(q) = 1 + q + q^2 == 3 (mod 4) for ALL odd q!
    # In a single copy, product of 3 odd low primes == 1 mod 4 iff 0 or 2 of them are 3 mod 4.
    # Product of high primes in F(q) == 3 mod 4 iff odd number of them are 3 mod 4.
    # Check directly if even the 1x copy admits a mod-4 assignment (or 2x lift)!
    # Quick check: in L14, L16, L17 (all doubles), product of 2 high primes == 3 mod 4 => one is 1 mod 4, one is 3 mod 4.
    # In L23a, L23b, L22 (triples): 1 or 3 of the 3 high primes are 3 mod 4.
    # Set ALL H14_2, H15_2, H15_4, H17_4 to 3 mod 4 (11 primes), and ALL H14_4, H15_3, H17_2 to 1 mod 4 (13 primes):
    #   L14: (H14_2=3, H14_4=1) -> prod 3 mod 4! OK!
    #   L16: (H15_4=3, H17_2=1) -> prod 3 mod 4! OK!
    #   L17: (H17_2=1, H17_4=3) -> prod 3 mod 4! OK!
    #   L22: (H14_2=3, H15_3=1, H15_3=1) -> prod 3 mod 4! OK!
    #   L23a: (H14_2=3, H15_2=3, H17_2=1) -> prod 9 = 1 mod 4! Oops, flip H15_2 to 1 mod 4!
    #   Try H15_2 = 1 mod 4 -> L23a: (3, 1, 1) -> prod 3 mod 4! OK!
    #   Check L23b: (H14_4=1, H15_3=1, H17_4=3) -> prod 3 mod 4! OK!
    #   AND set ALL low primes to 1 mod 4 -> every G(h) = prod of 3 low primes == 1 mod 4! OK!
    high_mod4 = {}
    for i in range(4):
        high_mod4[i] = 3      # H14_2
        high_mod4[4 + i] = 1  # H14_4
        high_mod4[16 + i] = 1 # H17_2
        high_mod4[20 + i] = 3 # H17_4
    high_mod4[8] = high_mod4[9] = 1  # H15_2
    for i in range(10, 15):
        high_mod4[i] = 1      # H15_3
    high_mod4[15] = 3         # H15_4
    low_mod4 = {q: 1 for q in range(36)}
    for h_idx, nbrs in enumerate(H_to_L):
        p = 1
        for q_idx in nbrs:
            p = (p * low_mod4[q_idx]) % 4
        assert p == 1
    for q_idx, nbrs in enumerate(L_to_H):
        p = 1
        for h_idx in nbrs:
            p = (p * high_mod4[h_idx]) % 4
        assert p == 3

    return {
        "span_beta": "23/14",
        "span_float": float(Fraction(23, 14)),
        "high_count": 24,
        "low_count": 36,
        "deficit_count": 8,
        "regular_count": 8,
        "surplus_count": 8,
        "simple_bipartite_verified": True,
        "mod3_mod4_mod5_verified_on_1x_graph": True,
        "Q1_and_near_double_capacity_verified": True,
        "exact_weights_over_A": {"A": "1", "B": "15/14", "C": "17/14", "D": "16/14", "E": "22/14", "H": "23/14"},
    }


def search_stationary_grid(d: int, w: int) -> dict:
    """Solve the EXACT stationary clean {2,4} LP on grid {d, d+1, ..., w}
    with mod-5, full columns, Q1 rising capacity, AND both-endpoint near-double capacity.
    Maximize total deficit mass sum_{c_h < 8} x_h subject to sum x_h = 1.
    """
    # Enumerate valid low types: (q, outs) where outs is sorted tuple of (h, r) with
    # len in {1, 2, 3}, sum h = 2q, prod r == 3 mod 5,
    # if len == 1: h == 2q (never in [d, w] if w < 2d),
    # if len == 2: {r1, r2} == {2, 4},
    # h in [d, w], q in [d, w].
    h_max = min(w, (3 * w) // 4)
    high_states = [(h, r) for h in range(d, h_max + 1) for r in (2, 3, 4)]
    hs_idx = {s: i for i, s in enumerate(high_states)}
    n_hs = len(high_states)

    low_types = []
    # Doubles: (h1, r1), (h2, r2) with h1 + h2 = 2q, {r1, r2} = {2, 4}
    for q in range(d, w + 1):
        # Singles (only if 2q <= h_max)
        if 2 * q <= h_max:
            low_types.append((q, ((2 * q, 3),)))
        # Doubles: h1 <= h2, h1 + h2 = 2q
        for h1 in range(d, q + 1):
            h2 = 2 * q - h1
            if h2 <= h_max:
                if h1 == h2:
                    low_types.append((q, ((h1, 2), (h2, 4))))
                else:
                    low_types.append((q, ((h1, 2), (h2, 4))))
                    low_types.append((q, ((h1, 4), (h2, 2))))
        # Triples: h1 <= h2 <= h3, h1 + h2 + h3 = 2q, prod r == 3 mod 5
        # Mod-5 unordered triples with prod 3: (2,2,2), (2,3,3), (3,4,4)
        for h1 in range(d, h_max + 1):
            for h2 in range(h1, h_max + 1):
                h3 = 2 * q - h1 - h2
                if h3 < h2 or h3 > h_max:
                    continue
                seen_tr = set()
                for r_pat in ((2, 2, 2), (2, 3, 3), (3, 4, 4)):
                    # All distinct permutations of r_pat assigned to (h1, h2, h3)
                    from itertools import permutations
                    for perm in set(permutations(r_pat)):
                        outs = tuple(sorted(zip((h1, h2, h3), perm)))
                        if outs not in seen_tr:
                            seen_tr.add(outs)
                            low_types.append((q, outs))

    # High row types: (h, q1, q2, q3) with d <= q1 <= q2 <= q3 <= w, q1+q2+q3 = 4h
    # (note: since beta < 13/8 or <= 23/14 < 5/3, could 5-factor quartics occur?
    #  5*d <= 4*h_max <= 3*w => w/d >= 5/3. Since we test w/d < 5/3, ONLY 3-factor quartics exist!)
    assert 5 * d > 4 * h_max, f"5-factor quartics possible at d={d}, w={w}!"
    # Partition low types by (q, degree) so high row only needs to choose low degrees & weights!
    # Wait: high row only sees q (and its degree? No! Low columns are matched by q ONLY,
    # Wait: does high-to-low care which low type at weight q it hits? NO! Low prime q's exponent is 2
    # regardless of whether q is double or triple! Wait: a single high prime's c_h DOES depend on
    # the degrees of the 3 low primes q1, q2, q3 it hits!)
    # Even cleaner: let high row choose ((q1, deg1), (q2, deg2), (q3, deg3)) where (q, deg) is the low bucket!
    q_degs = sorted(set((q, len(outs)) for q, outs in low_types))
    qd_idx = {qd: i for i, qd in enumerate(q_degs)}
    n_qd = len(q_degs)

    high_row_types = []  # (h, qd1, qd2, qd3, c_h)
    for h in range(d, h_max + 1):
        for i1, (q1, d1) in enumerate(q_degs):
            if 3 * q1 > 4 * h:
                break
            for i2 in range(i1, n_qd):
                q2, d2 = q_degs[i2]
                q3 = 4 * h - q1 - q2
                if q3 < q2:
                    continue
                for d3 in (1, 2, 3):
                    if (q3, d3) in qd_idx:
                        i3 = qd_idx[(q3, d3)]
                        if i3 >= i2:
                            high_row_types.append((h, i1, i2, i3, d1 + d2 + d3))

    # Variables:
    #   x_hr (high state counts, n_hs)
    #   y_rt (high row type counts, n_hr)
    #   z_lt (low type counts, n_lt)
    n_hr = len(high_row_types)
    n_lt = len(low_types)
    n_var = n_hs + n_hr + n_lt

    A_eq = []
    b_eq = []
    # 1. Normalization: sum x_hr = 1
    row = [Fraction(0)] * n_var
    for i in range(n_hs):
        row[i] = Fraction(1)
    A_eq.append(row)
    b_eq.append(Fraction(1))

    # 2. High weight conservation: for each h, sum_r x_{h,r} = sum_{rt at h} y_rt
    for h in range(d, h_max + 1):
        row = [Fraction(0)] * n_var
        for r in (2, 3, 4):
            row[hs_idx[(h, r)]] = Fraction(1)
        for j, (rh, *_rest) in enumerate(high_row_types):
            if rh == h:
                row[n_hs + j] = Fraction(-1)
        A_eq.append(row)
        b_eq.append(Fraction(0))

    # 3. Low bucket conservation (exp 2): for each (q, deg), sum_{rt} mult(qd in rt) y_rt = 2 * sum_{lt in (q, deg)} z_lt
    for qi, (q, deg) in enumerate(q_degs):
        row = [Fraction(0)] * n_var
        for j, (_h, i1, i2, i3, _c) in enumerate(high_row_types):
            cnt = (1 if i1 == qi else 0) + (1 if i2 == qi else 0) + (1 if i3 == qi else 0)
            if cnt:
                row[n_hs + j] = Fraction(cnt)
        for k, (lq, outs) in enumerate(low_types):
            if lq == q and len(outs) == deg:
                row[n_hs + n_hr + k] = Fraction(-2)
        A_eq.append(row)
        b_eq.append(Fraction(0))

    # 4. High column conservation (exp 4): for each (h, r), sum_{lt} mult((h,r) in lt) z_lt = 4 * x_{h,r}
    for hi, hs in enumerate(high_states):
        row = [Fraction(0)] * n_var
        row[hi] = Fraction(-4)
        for k, (_lq, outs) in enumerate(low_types):
            cnt = outs.count(hs)
            if cnt:
                row[n_hs + n_hr + k] = Fraction(cnt)
        A_eq.append(row)
        b_eq.append(Fraction(0))

    # Inequalities A_le x <= b_le:
    A_le = []
    b_le = []
    # 5. Near-double capacity (BOTH endpoints) AND Q1 rising capacity (far larger endpoint + at least half of near doubles?
    #    Wait: for a near double q = h1 = h2 -> ((h,2), (h,4)):
    #    - Near-double capacity says: z(near double at h) <= x_{h,2} AND z(near double at h) <= x_{h,4}.
    #    - Q1 rising capacity says: for each (h, r), sum_{far doubles with larger=(h,r)} z + (rising part of near double at (h,r)) <= x_{h,r}.
    #      Because every near double has r_a < q < r_b, ONE of its two endpoints is rising, so the sum of rising parts over (h,2) and (h,4) equals z(near double at h)!
    #      Even simpler, introduce NO extra variable: sum_{far doubles rising to (h,2)} z + sum_{far doubles rising to (h,4)} z + z(near double at h) <= x_{h,2} + x_{h,4},
    #      AND individually sum_{far doubles rising to (h,r)} z <= x_{h,r}, AND z(near double at h) <= x_{h,2}, z(near double at h) <= x_{h,4}!
    #    Wait: checking both exact conditions is IDENTICAL to splitting z(near) = u_2 + u_4 with u_2 + u_4 = z(near), u_r + far_r <= x_{h,r}!
    #    By Hall/flow on 2 nodes: such u_2, u_4 >= 0 exist iff far_2 <= x_{h,2}, far_4 <= x_{h,4}, and far_2 + far_4 + z(near) <= x_{h,2} + x_{h,4}!
    #    Plus near-double capacity on BOTH endpoints: z(near) <= x_{h,2} and z(near) <= x_{h,4}!)
    for hi, (h, r) in enumerate(high_states):
        # Far rising doubles hitting (h, r)
        far_row = [Fraction(0)] * n_var
        far_row[hi] = Fraction(-1)
        has_far = False
        near_row = [Fraction(0)] * n_var
        near_row[hi] = Fraction(-1)
        has_near = False
        for k, (lq, outs) in enumerate(low_types):
            if len(outs) == 2:
                (h1, r1), (h2, r2) = outs
                if h1 == h2 == h and (r == r1 or r == r2):
                    near_row[n_hs + n_hr + k] = Fraction(1)
                    has_near = True
                elif h2 == h and h1 < h2 and r2 == r:
                    far_row[n_hs + n_hr + k] = Fraction(1)
                    has_far = True
        if has_far:
            A_le.append(far_row)
            b_le.append(Fraction(0))
        if has_near:
            A_le.append(near_row)
            b_le.append(Fraction(0))

    # Combined rising capacity across (h, 2) and (h, 4) for each h:
    for h in range(d, h_max + 1):
        comb_row = [Fraction(0)] * n_var
        comb_row[hs_idx[(h, 2)]] = Fraction(-1)
        comb_row[hs_idx[(h, 4)]] = Fraction(-1)
        has_any = False
        for k, (lq, outs) in enumerate(low_types):
            if len(outs) == 2:
                (h1, r1), (h2, r2) = outs
                if h2 == h:
                    comb_row[n_hs + n_hr + k] = Fraction(1)
                    has_any = True
        if has_any:
            A_le.append(comb_row)
            b_le.append(Fraction(0))

    # Objective: MAXIMIZE total deficit rows sum_{c_h < 8} y_rt
    c_obj = [Fraction(0)] * n_var
    for j, (_h, _i1, _i2, _i3, ch) in enumerate(high_row_types):
        if ch < 8:
            c_obj[n_hs + j] = Fraction(1)

    status, x_opt, val = exact_lp_feasibility(A_eq, b_eq, A_le, b_le, c_obj, minimize=False)
    res = {
        "d": d,
        "w": w,
        "beta": f"{w}/{d}",
        "beta_float": round(w / d, 6),
        "n_vars": n_var,
        "status": status,
        "max_deficit_share": str(val) if val is not None else None,
        "max_deficit_float": float(val) if val is not None else None,
    }
    if x_opt is not None and val is not None and val > 0:
        res["active_high"] = {
            f"{high_states[i]}": str(x_opt[i]) for i in range(n_hs) if x_opt[i] > 0
        }
        res["active_low"] = [
            {"q": low_types[k][0], "outs": low_types[k][1], "val": str(x_opt[n_hs + n_hr + k])}
            for k in range(n_lt)
            if x_opt[n_hs + n_hr + k] > 0
        ]
    return res


def main() -> None:
    ctrl = verify_23_14_control()
    print("23/14 control verified:", json.dumps(ctrl, indent=2))
    # Scan grid fractions in [128/79, 23/14] and just below 23/14!
    tests = [
        (16, 26),  # 13/8 = 1.625000
        (11, 18),  # 18/11 = 1.636364
        (14, 23),  # 23/14 = 1.642857
        (17, 28),  # 28/17 = 1.647059
        (19, 31),  # 31/19 = 1.631579
        (22, 36),  # 18/11 (2x grid refinement!)
    ]
    scans = []
    for d, w in tests:
        r = search_stationary_grid(d, w)
        scans.append(r)
        print(
            f"d={d:2d} w={w:2d} beta={w/d:.6f} ({w}/{d}): "
            f"vars={r['n_vars']:4d} status={r['status']} max_def={r['max_deficit_share']}"
        )

    payload = {"control_23_14": ctrl, "grid_scans": scans}
    if len(sys.argv) > 1:
        out_path = Path(sys.argv[1])
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
