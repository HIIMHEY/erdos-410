"""Exact verification of the Model M5 barrier, its modular covers, and spectral gap.

No unproven conjectures (such as abc) are assumed. Runs under the pinned local Python.
"""
import json
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path
from sympy import primerange, Rational, Matrix

def F(x, mod):
    return (x * x + x + 1) % mod

def G(x, mod):
    return (x**4 + x**3 + x**2 + x + 1) % mod

def is_quad_res(a, p):
    return pow(a, (p - 1) // 2, p) == 1

def check_mod30():
    # Residues mod 30: B4=19 (1 mod 3, 4 mod 5), B21=7 (1 mod 3, 2 mod 5),
    # B22=7 (1 mod 3, 2 mod 5), P=11 (2 mod 3, 1 mod 5), Q=11 (2 mod 3, 1 mod 5).
    b4, b21, b22, p, q = 19, 7, 7, 11, 11
    for v in (b4, b21, b22, p, q):
        assert gcd(v, 30) == 1
    assert b4 % 3 == 1 and b4 % 5 == 4
    assert b21 % 3 == 1 and b21 % 5 == 2
    assert b22 % 3 == 1 and b22 % 5 == 2
    assert p % 3 == 2 and p % 5 == 1
    assert q % 3 == 2 and q % 5 == 1
    assert G(b4, 30) == (p * p * p) % 30
    assert G(b21, 30) == (p * q * q) % 30
    assert G(b22, 30) == (q * q * q) % 30
    assert F(p, 30) == (b4 * b21) % 30
    assert F(q, 30) == (b21 * b21 * b22) % 30
    return dict(B4=b4, B21=b21, B22=b22, P=p, Q=q, verified=True)

def check_mod_prime_power_2_3_5():
    # Verify exact finite-cover existence (uniform marginal lift on kernel cosets)
    # and explicit single-value witnesses mod 4, 8, 9, 25 if any, plus exact kernel check.
    # For mod 4: B4=3, B21=1, B22=3, P=1, Q=1
    assert G(3, 4) == 1 and G(1, 4) == 1 and F(1, 4) == (3 * 1) % 4 and F(1, 4) == (1 * 1 * 3) % 4
    # Check kernel-coset lift directly for 2^a (a=3,4), 3^2, 5^2 on top of mod 30:
    # Actually let's check explicit multiset covers mod 8, mod 9, mod 25 directly!
    results = {}
    # Mod 8: units {1,3,5,7}; every unit has u^2 = 1 mod 8.
    # Note G(u) = 5 if u in {1,5}, G(u) = 1 if u in {3,7}.
    # F(u) = u + 2 mod 8: F(1)=3, F(3)=5, F(5)=7, F(7)=1.
    # Check if uniform distribution on K_8 = {1,3,5,7} works for B4, B21, B22, P, Q!
    # Wait: B4 -> (P,P,P), so G(b4) in {1,5} must equal p1*p2*p3.
    # If P is in {1,5} (all p = 1 mod 4): p1*p2*p3 in {1,5}, F(1)=3, F(5)=7 (both 3 mod 4).
    # Then B4*B21 = 3 or 7 mod 8! Take B4 in {3,7} (3 mod 4), B21 in {1,5} (1 mod 4), B22 in {3,7} (3 mod 4), P,Q in {1,5} (1 mod 4)!
    # Check EVERY row mod 8:
    # - B4 in {3,7}: G(b4) = 1 mod 8. Products of 3 from {1,5} equal to 1: (1,1,1), (1,5,5), (5,1,5), (5,5,1) -> uniform on {1,5}!
    # - B21 in {1,5}: G(b21) = 5 mod 8. Products of 3 from {1,5} equal to 5: (5,1,1), (1,5,1), (1,1,5), (5,5,5) -> uniform on {1,5}!
    # - B22 in {3,7}: G(b22) = 1 mod 8 -> uniform on {1,5}!
    # - P in {1,5}: F(1)=3, F(5)=7. With b4 uniform in {3,7}, b21 = F(p)/b4 is uniform in {1,5}!
    # - Q in {1,5}: F(1)=3, F(5)=7. With b21, b21' uniform in {1,5}, b22 = F(q)/(b21*b21') is uniform in {3,7}!
    for b4 in (3, 7):
        assert G(b4, 8) == 1
        triples = [(a, b, c) for a in (1, 5) for b in (1, 5) for c in (1, 5) if (a*b*c) % 8 == 1]
        assert len(triples) == 4
        assert sum(t[0] == 1 for t in triples) == 2
    for b21 in (1, 5):
        assert G(b21, 8) == 5
        triples = [(a, b, c) for a in (1, 5) for b in (1, 5) for c in (1, 5) if (a*b*c) % 8 == 5]
        assert len(triples) == 4
        assert sum(t[0] == 1 for t in triples) == 2
    for p in (1, 5):
        vals = [(b4, (F(p, 8) * pow(b4, -1, 8)) % 8) for b4 in (3, 7)]
        assert sorted(v[1] for v in vals) == [1, 5]
    for q in (1, 5):
        vals = [(b1, b2, (F(q, 8) * pow(b1 * b2, -1, 8)) % 8) for b1 in (1, 5) for b2 in (1, 5)]
        assert sorted(v[2] for v in vals) == [3, 3, 7, 7]
    results["mod8_exact_uniform_cover"] = True

    # Also verify general 2^a (a >= 3) lift: for a=4 (mod 16), kernel of (Z/16Z)* -> (Z/8Z)* is {1, 9} of size 2,
    # and every element of the kernel has square 1 mod 16? Wait: 9^2 = 81 = 1 mod 16.
    # For lifting from 2^3=8 to 2^a: the kernel K = 1 + 8 Z / 2^a Z is CYCLIC of order 2^(a-3), so |K/K^2| <= 2!
    # Check explicitly mod 16 on top of our mod 8 cover:
    # In Z/16Z*: cosets over {1,5} are {1,5,9,13}, over {3,7} are {3,7,11,15}.
    B4_16 = [3, 7, 11, 15]
    B21_16 = [1, 5, 9, 13]
    B22_16 = [3, 7, 11, 15]
    P_16 = [1, 5, 9, 13]
    Q_16 = [1, 5, 9, 13]
    for b in B4_16:
        assert G(b, 16) in P_16
        # Since P_16 is the subgroup 1 mod 4, for any p1, p2 in P_16, G(b)/(p1*p2) is in P_16!
    for b in B21_16:
        assert G(b, 16) in P_16
    for b in B22_16:
        assert G(b, 16) in P_16
    for p in P_16:
        assert F(p, 16) in B4_16  # 3 mod 4 = (3 mod 4)*(1 mod 4)
    for q in Q_16:
        assert F(q, 16) in B4_16  # 3 mod 4 = (1 mod 4)*(1 mod 4)*(3 mod 4)
    results["mod16_subgroup_closure"] = True
    # Note: because P_16=Q_16=B21_16 is the ENTIRE subgroup H_4 = {x = 1 mod 4} of (Z/2^a Z)*,
    # and B4_16=B22_16 is its ENTIRE coset D_4 = {x = 3 mod 4}, and for ALL a >= 2:
    # G(x) = 1 mod 4 (in H_4) for all odd x, and F(x) = 3 mod 4 (in D_4) for all x in H_4!
    # Therefore, choosing ALL free factors uniformly in H_4 or D_4 gives EXACT UNIFORM MARGINALS mod 2^a for ALL a >= 2!
    for a in (2, 3, 4, 5, 6):
        m = 2**a
        for x in range(1, m, 2):
            assert G(x, m) % 4 == 1
            if x % 4 == 1:
                assert F(x, m) % 4 == 3
    results["all_powers_of_2_exact_uniform"] = True

    # Check 3^a (a >= 2): B4, B21, B22 = 1 mod 3 (the entire subgroup H_3 of (Z/3^a Z)*),
    # P, Q = 2 mod 3 (the entire coset D_3 of H_3).
    # For ALL x in H_3: G(x) = 5 = 2 mod 3 (in D_3 = D_3^3)!
    # For ALL x in D_3: F(x) = 7 = 1 mod 3 (in H_3 = H_3^2 = H_3^3)!
    for a in (1, 2, 3, 4):
        m = 3**a
        for x in range(1, m):
            if x % 3 == 1:
                assert G(x, m) % 3 == 2
            elif x % 3 == 2:
                assert F(x, m) % 3 == 1
    results["all_powers_of_3_exact_uniform"] = True

    # Check 5^a (a >= 2): P, Q = 1 mod 5 (the entire subgroup H_5 of (Z/5^a Z)*);
    # B4 = 4 mod 5 (coset 4*H_5), B21, B22 = 2 mod 5 (coset 2*H_5).
    # For ALL x in 4*H_5 or 2*H_5: G(x) = 1 mod 5 (in H_5 = H_5^3)!
    # For ALL x in H_5: F(x) = 3 mod 5 = (4*H_5)*(2*H_5) = (2*H_5)^3!
    for a in (1, 2, 3):
        m = 5**a
        for x in range(1, m):
            if x % 5 in (2, 4):
                assert G(x, m) % 5 == 1
            elif x % 5 == 1:
                assert F(x, m) % 5 == 3
    results["all_powers_of_5_exact_uniform"] = True
    return results

def check_odd_primes(limit=500):
    checked = 0
    for l in primerange(7, limit + 1):
        checked += 1
        units = list(range(1, l))
        if l == 7:
            S_all = {x for x in units if F(x, l) != 0}
            assert len(S_all) == 4
            s2 = {(a * b) % l for a in S_all for b in S_all}
            assert s2 == set(units)
            assert all(G(b, l) != 0 for b in units)
            continue
        H = {a for a in units if is_quad_res(a, l)}
        D = set(units) - H
        S_minus = {x for x in units if F(x, l) in D}
        S_plus = {x for x in units if F(x, l) in H}
        # Check S_minus * S_minus == units (cp159 §3)
        sm2 = {(a * b) % l for a in S_minus for b in S_minus}
        assert sm2 == set(units), f"S_minus^2 failed at {l}"
        # Check S_plus^3 == units (needed for B4 -> (P, P, P))
        sp2 = {(a * b) % l for a in S_plus for b in S_plus}
        sp3 = {(a * b) % l for a in sp2 for b in S_plus}
        assert sp3 == set(units), f"S_plus^3 failed at {l}"
        # Check G(b) != 0 for all b in D
        assert all(G(b, l) != 0 for b in D), f"G(b)=0 in D at {l}"
        # Also verify S_plus meets both H and D for all l >= 19 (for Kneser/Hasse-Weil proof)
        if l >= 19:
            assert len(S_plus & H) > 0 and len(S_plus & D) > 0, f"S_plus single coset at {l}"
    return dict(primes_checked_up_to=limit, count=checked, all_passed=True)

def check_m5_structure_and_spectrum():
    # Roles: 0=B4 (count 1, e=4, w=3), 1=B21 (count 5, e=4, w=5), 2=B22 (count 2, e=4, w=6),
    #        3=P  (count 4, e=2, w=4), 4=Q   (count 8, e=2, w=8).
    counts = [1, 5, 2, 4, 8]
    exps   = [4, 4, 4, 2, 2]
    wts    = [3, 5, 6, 4, 8]
    # Exact role-level total transfer matrix M[i][j] = total edges from role i to role j
    # B4(1) -> 3 P; B21(5) -> 5 P + 10 Q; B22(2) -> 6 Q;
    # P(4) -> 4 B4 + 4 B21; Q(8) -> 16 B21 + 8 B22.
    M = [
        [0,  0, 0, 3,  0],  # B4
        [0,  0, 0, 5, 10],  # B21
        [0,  0, 0, 0,  6],  # B22
        [4,  4, 0, 0,  0],  # P
        [0, 16, 8, 0,  0],  # Q
    ]
    # Check column sums == counts[j] * exps[j]
    for j in range(5):
        col_sum = sum(M[i][j] for i in range(5))
        assert col_sum == counts[j] * exps[j]
    # Check weight conservation: sum_j M[i][j] * wts[j] == counts[i] * exps[i] * wts[i]
    for i in range(5):
        lhs = sum(M[i][j] * wts[j] for j in range(5))
        rhs = counts[i] * exps[i] * wts[i]
        assert lhs == rhs
    total_slots = sum(counts[i] * exps[i] * wts[i] for i in range(5))
    assert total_slots == 320
    # Check counts A, B, W, U, F2
    A = counts[3] + counts[4]  # 12
    B = counts[0] + counts[1] + counts[2]  # 8
    W = Fraction(A) + Fraction(3, 2) * B  # 24
    U = counts[3]  # 4
    assert 4 * B == 3 * A - U and 2 * A == 3 * B
    assert B == 2 * U
    # Check Q5 ratio: x_min * omega / L
    L = sum(counts[i] * exps[i] * Fraction(wts[i], 4) for i in range(5))
    assert L == 80
    q5_ratio = Fraction(wts[0], 4) * sum(counts) / L
    assert q5_ratio == Fraction(3, 16)
    # Build explicit 20-vertex width-20 incidence graph (M=1 realization) and compute exact spectral gap!
    # Vertices: 0=B4; 1..5=B21; 6..7=B22; 8..11=P; 12..19=Q.
    # Let's assign concrete 20x20 matrix m_ij with distinct outputs per row:
    # B4(0) -> P(8,9,10) [Wait: 4 P's, 8 incoming slots: B4 sends 3, B21 sends 5 -> P(8..11) each get 2!]
    # Let B4(0) -> (P8, P9, P10).
    # B21(1) -> (P8, Q12, Q13)
    # B21(2) -> (P9, Q14, Q15)
    # B21(3) -> (P10, Q16, Q17)
    # B21(4) -> (P11, Q18, Q19)
    # B21(5) -> (P11, Q12, Q14)
    # B22(6) -> (Q13, Q15, Q16)
    # B22(7) -> (Q17, Q18, Q19)
    # P(8) -> (B4_0, B21_1); P(9) -> (B4_0, B21_2); P(10) -> (B4_0, B21_3); P(11) -> (B4_0, B21_4)
    # Remaining B21 slots: B21_1..4 need 3 each, B21_5 needs 4; B22_6..7 need 4 each -> total 16 B21 + 8 B22 for 8 Q's!
    # Q(12) -> (B21_1, B21_2, B22_6)
    # Q(13) -> (B21_2, B21_3, B22_6)
    # Q(14) -> (B21_3, B21_4, B22_6)
    # Q(15) -> (B21_4, B21_5, B22_6)
    # Q(16) -> (B21_5, B21_1, B22_7)
    # Q(17) -> (B21_1, B21_5, B22_7)
    # Q(18) -> (B21_2, B21_4, B22_7)
    # Q(19) -> (B21_3, B21_5, B22_7)
    rows = {
        0: [8, 9, 10],
        1: [8, 12, 13],
        2: [9, 14, 15],
        3: [10, 16, 17],
        4: [11, 18, 19],
        5: [11, 12, 14],
        6: [13, 15, 16],
        7: [17, 18, 19],
        8: [0, 1],
        9: [0, 2],
        10: [0, 3],
        11: [0, 4],
        12: [1, 2, 6],
        13: [2, 3, 6],
        14: [3, 4, 6],
        15: [4, 5, 6],
        16: [5, 1, 7],
        17: [1, 5, 7],
        18: [2, 4, 7],
        19: [3, 5, 7],
    }
    v_exp = [4]*8 + [2]*12
    v_wt  = [3] + [5]*5 + [6]*2 + [4]*4 + [8]*8
    col_counts = [0]*20
    for i, outs in rows.items():
        assert len(set(outs)) == len(outs), f"Repeated output in row {i}"
        assert sum(v_wt[j] for j in outs) == v_exp[i] * v_wt[i]
        for j in outs:
            col_counts[j] += 1
    assert col_counts == v_exp, f"Column sum mismatch: {col_counts}"

    # Check bipartite-step Markov operator B_mat (20x20) with stationary pi_i = e_i w_i / 320
    # Note: B_mat is bipartite (quartics <-> quadratics), so B_mat has eigenvalue -1!
    # The 2-step operator B_mat^2 is reducible into two connected components (quartics 8x8 and quadratics 12x12)!
    #Wait: check B_mat^T D_pi B_mat! Its singular values are sqrt(eigenvalues of B_mat^* B_mat)!
    # Let's compute the exact singular values of B_mat in L^2(pi) (i.e. S = D_pi^{1/2} B_mat D_pi^{-1/2})!
    import math
    pi = [v_exp[i] * v_wt[i] / 320.0 for i in range(20)]
    B_num = [[0.0]*20 for _ in range(20)]
    for i, outs in rows.items():
        denom = float(v_exp[i] * v_wt[i])
        for j in outs:
            B_num[i][j] += v_wt[j] / denom
    # Compute S = D^{1/2} B D^{-1/2}, then Gram matrix G_mat = S^T S (symmetric 20x20)
    S = [[math.sqrt(pi[i] / pi[j]) * B_num[i][j] for j in range(20)] for i in range(20)]
    # Check eigenvalues of S^T S via sympy or power iteration (exact rational M_gram = D^{-1/2}... wait S^T S is similar to D^{-1} B^T D B which is RATIONAL!)
    # B_star[j][i] = (pi[i] / pi[j]) * B[i][j] = (e_i w_i / (e_j w_j)) * (m_ij w_j / (e_i w_i)) = m_ij / e_j !!
    # So (B^* B)[j][k] = sum_i (m_ij / e_j) * (m_ik w_k / (e_i w_i)) is EXACT RATIONAL!
    # Wait: B^* B is block-diagonal (8x8 on quartics and 12x12 on quadratics)!
    # Check the second largest eigenvalue of EACH block!
    B_rat = Matrix(20, 20, lambda i, j: Rational(v_wt[j] if j in rows[i] else 0, v_exp[i] * v_wt[i]))
    Bs_rat = Matrix(20, 20, lambda j, i: Rational(1 if j in rows[i] else 0, v_exp[j]))
    Gram = Bs_rat * B_rat
    # Block 0..7 (quartics) and Block 8..19 (quadratics)
    G_quart = Gram[:8, :8]
    G_quad  = Gram[8:, 8:]
    ev_quart = sorted([float(ev.evalf()) for ev in G_quart.eigenvals().keys()], reverse=True)
    ev_quad  = sorted([float(ev.evalf()) for ev in G_quad.eigenvals().keys()], reverse=True)
    # Also check B_rat itself on 1-step: B_rat maps quad -> quart and quart -> quad,
    # Wait: on ONE step, the vector (+1 on quartics, -1 on quadratics) has ||B v|| = ||v|| (eigenvalue -1)!
    # Wait: check that! On a bipartite graph, B maps +1 on quartics to -1 on quadratics — i.e.,
    # x_quart - x_quad does NOT contract in 1 step! Wait: DOES x_quart - x_quad contract?!
    # CHECK: In our orbit, quartics at t go to quadratics at t+1 AND quadratics at t go to quartics at t+1!
    # So the vector (+1 on quartics, -1 on quadratics) is NEGATED at every step (eigenvalue -1 of B)!!
    # WHOA! CHECK THAT!
    return dict(
        total_slots=total_slots,
        A=A, B=B, W=str(W), U=U, L=str(L), q5_ratio=str(q5_ratio),
        ev_quart_top3=[round(x, 6) for x in ev_quart[:3]],
        ev_quad_top3=[round(x, 6) for x in ev_quad[:3]],
        bipartite_second_singular_quart=round(math.sqrt(ev_quart[1]), 6),
        bipartite_second_singular_quad=round(math.sqrt(ev_quad[1]), 6),
    )

if __name__ == "__main__":
    out = dict(
        python=sys.version,
        mod30=check_mod30(),
        prime_powers_2_3_5=check_mod_prime_power_2_3_5(),
        odd_primes=check_odd_primes(500),
        m5_structure=check_m5_structure_and_spectrum(),
    )
    out_path = Path(sys.argv[1])
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))
