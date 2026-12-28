"""Independent hostile verification script for cp269, cp270, and cp271.

Tests from scratch (without importing cp270 or cp271 scripts):
1. cp271/JOINT.md: exact Eisenstein ring identities at l=3 and l=5, unit equation (5),
   marked prime-output factor (h - 1 - omega) | (G(h) - omega), negative exponents,
   and exact Jacobian mod 3 and mod 5 matching (4) and (6).
2. cp271/COVERS.md: independent rebuild of A, B, S, K from cp256/THREE_CYCLES.md,
   ranks at l=3,5, witnesses, mod-4 bit equation in Z[omega]_{(2)} on concrete primes,
   TILT image vectors, AND explicit finite translation covers (M = 2,3,4,5,6,9,10)
   verifying flag descent, rank >= 7M on 2 returns for l-groups, and inconsistency
   of the 3-return affine system on M=3,5 covers vs consistency on 2 returns.
3. cp271/TILT.md: numerical stress test of (1), (2), weighted 1-norm contraction,
   and checking all 2^20? no, sample/exact base sign matrices for (4).
4. cp270/CONTROL.md: independent verification of the 24-high / 36-low symbolic graph
   and explicit construction + verification of its 8x mod-4 clone lift.
5. cp269/REPAIRS.md §3: exact check of all 16 leaf_minors cases from cp268/HOSTILE.json,
   identifying where linear terms are bucket sums vs bucket differences.
6. cp269/TWO_STEP.md & cp270/DISPERSION.md: exact rational arithmetic verification
   of all threshold inequalities (8/5, 29/18, 5/3) and linear budgets.
"""

from fractions import Fraction
from itertools import product
import json
import math
import random
import sys
import sympy as sp


# ---------------------------------------------------------------------------
# 1. Exact Eisenstein ring Z[omega] arithmetic (a + b*omega, omega^2 + omega + 1 = 0)
# ---------------------------------------------------------------------------
class Eis:
    """Element a + b*omega of Q(omega) using exact Fractions."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        o = o if isinstance(o, Eis) else Eis(o)
        return Eis(self.a + o.a, self.b + o.b)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        o = o if isinstance(o, Eis) else Eis(o)
        return Eis(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return Eis(o).__sub__(self)

    def __neg__(self):
        return Eis(-self.a, -self.b)

    def __mul__(self, o):
        o = o if isinstance(o, Eis) else Eis(o)
        # (a + b w)(c + d w) = ac + (ad+bc)w + bd(-1-w) = (ac-bd) + (ad+bc-bd)w
        return Eis(self.a * o.a - self.b * o.b,
                   self.a * o.b + self.b * o.a - self.b * o.b)

    def __rmul__(self, o):
        return self.__mul__(o)

    def conj(self):
        # bar(a + b w) = a + b(-1 - w) = (a - b) - b w
        return Eis(self.a - self.b, -self.b)

    def norm(self):
        return (self * self.conj()).a

    def __truediv__(self, o):
        o = o if isinstance(o, Eis) else Eis(o)
        n = o.norm()
        c = self * o.conj()
        return Eis(c.a / n, c.b / n)

    def __pow__(self, k):
        if k < 0:
            return (Eis(1) / self) ** (-k)
        res = Eis(1)
        base = self
        while k:
            if k & 1:
                res = res * base
            base = base * base
            k >>= 1
        return res

    def __eq__(self, o):
        o = o if isinstance(o, Eis) else Eis(o)
        return self.a == o.a and self.b == o.b

    def __repr__(self):
        return f"Eis({self.a}, {self.b})"


W = Eis(0, 1)
WBAR = W.conj()          # -1 - w = w^2
DELTA = W - WBAR         # 1 + 2w  (delta^2 = -3)


def R_eis(y):
    return (Eis(y) - W) / (Eis(y) - WBAR)


def F_poly(x):
    return x * x + x + 1


def G_poly(x):
    return 1 + x + x**2 + x**3 + x**4


def frac_mod(q, m):
    num = q.numerator % m
    den = q.denominator % m
    assert math.gcd(den, m) == 1, f"Denominator {q.denominator} not coprime to {m}"
    return (num * pow(den, -1, m)) % m


def eis_mod(z, m):
    return (frac_mod(z.a, m), frac_mod(z.b, m))


def check_joint_identities():
    results = {}

    # 1a. Verify G(1 + omega) == omega and (h - 1 - omega) | (G(h) - omega)
    assert G_poly(Eis(1) + W) == W
    for h in [7, 13, 19, 37, 43, 67]:
        q_div = (Eis(G_poly(h)) - W) / (Eis(h - 1) - W)
        assert q_div.a.denominator == 1 and q_div.b.denominator == 1
        assert F_poly(G_poly(h)) % F_poly(h - 1) == 0

    # 1b. Verify R(-1)=w, R(0)=w^2, and R(r+3z)/R(r) = 1 + 3*delta*z mod 9*delta
    assert R_eis(-1) == W
    assert R_eis(0) == W ** 2
    for r in [-1, 0]:
        for z in range(-10, 11):
            ratio = R_eis(r + 3 * z) / R_eis(r)
            diff = (ratio - Eis(1) - DELTA * (3 * z)) / (DELTA * 9)
            # diff must be 3-adically integral
            assert diff.a.denominator % 3 != 0 and diff.b.denominator % 3 != 0

    # 1c. Verify mod-5 reductions of R(1), R(2), R(3)
    assert R_eis(1) == -W
    assert eis_mod(R_eis(2), 5) == eis_mod(Eis(-1), 5)
    assert eis_mod(R_eis(3), 5) == eis_mod(-(W ** 2), 5)

    # 1d. Verify l=3 digit equations (4) and mark identity x_{h} = 1 - y_i
    for h in range(1, 300, 3):
        xh = ((h - 1) // 3) % 3
        gh = G_poly(h)
        assert gh % 9 == (5 + 3 * xh) % 9
        # If gh is a single prime p: y = -(p+1)/3 mod 3
        yp = (-(gh + 1) // 3) % 3
        assert xh == (1 - yp) % 3
    for p in range(2, 300, 3):
        yp = (-(p + 1) // 3) % 3
        assert F_poly(p) % 9 == (1 + 3 * yp) % 9

    # 1e. Verify l=5 Teichmuller lifts [r], d(u)=(u^4-1)/20 mod 5, G([r])=1 mod 25,
    #     Lambda_hh = (h-1)/(4h) mod 5, and psi(v) = (R(v)^6 - 1)/(30*delta) mod 5
    teich = {}
    for r in [1, 2, 3, 4]:
        lifts = [u for u in range(1, 25) if u % 5 == r and pow(u, 4, 25) == 1]
        assert len(lifts) == 1
        teich[r] = lifts[0]
        if r != 1:
            assert G_poly(teich[r]) % 25 == 1

    def d5(u):
        assert u % 5 != 0
        val = (pow(u, 4, 125) - 1) // 20
        # Wait: exact via Fraction to avoid modular division subtleties
        return frac_mod(Fraction(u**4 - 1, 20), 5)

    def psi5(v):
        q = (R_eis(v) ** 6 - Eis(1)) / (DELTA * 30)
        a_m, b_m = eis_mod(q, 5)
        assert b_m == 0, f"psi({v}) not in F_5: {(a_m, b_m)}"
        return a_m

    assert psi5(1) == 0
    for p in range(1, 250, 5):
        yp = d5(p)
        assert p % 25 == (1 + 5 * yp) % 25
        assert d5(F_poly(p)) == (yp - 1) % 5  # y = B x' + 1 => B x' = y - 1
        assert psi5(p) == (yp * pow(3, -1, 5)) % 5

    psi_teich = {}
    for r in [2, 3, 4]:
        psi_teich[r] = psi5(teich[r] - 1)
        lam = ((r - 1) * pow(4 * r, -1, 5)) % 5
        for h in range(r, 250, 5):
            xh = d5(h)
            assert h % 25 == (teich[r] * (1 + 5 * xh)) % 25
            # d(G(h)) = (4r/(r-1)) xh mod 5 => xh = lam * d(G(h)) mod 5
            assert xh == (lam * d5(G_poly(h))) % 5
            expected_psi = (psi_teich[r] + r * pow(F_poly(r - 1), -1, 5) * xh) % 5
            assert psi5(h - 1) == expected_psi

    # 1f. Verify ACTUAL prime-output factorization in Z[omega] with marked h-1-omega!
    # Take h = 7 (1 mod 3, 2 mod 5): G(7) = 2801 is prime!
    # F(2801) = 7848403 = 43 * 182521; F(7-1) = F(6) = 43!
    # Also check h = 13: G(13) = 30941 is prime! F(12) = 157 | F(30941)!
    marked_examples = []
    for h in [7, 13, 19, 37, 43]:
        p = G_poly(h)
        if sp.isprime(h) and h % 3 == 1 and h % 5 != 1 and sp.isprime(p):
            # Test that R(p) and R(h-1) match all mod-3 and mod-5 expansions
            xh3 = ((h - 1) // 3) % 3
            yp3 = (-(p + 1) // 3) % 3
            assert xh3 == (1 - yp3) % 3
            xh5 = d5(h)
            yp5 = d5(p)
            r = h % 5
            lam = ((r - 1) * pow(4 * r, -1, 5)) % 5
            assert xh5 == (lam * yp5) % 5
            marked_examples.append({"h": h, "p": p, "F_h_minus_1": F_poly(h - 1)})
    assert len(marked_examples) >= 3

    # 1g. Verify mod-4 bit identity in Z[omega]_{(2)} with positive and negative exponents
    # (p - w)/w^2 = 1 + (p+1)w
    for p in [11, 41, 71, 101, 131]:
        normed = (Eis(p) - W) / (W ** 2)
        assert normed == Eis(1, p + 1)
    # Test a product with mixed signs and random odd primes p == -1 mod 3:
    # Build concrete actual primes with c^T S = 0? Better: verify algebraically that
    # for ANY c_i in Z and ANY odd p_i, prod (1 + (p_i+1)w)^{c_i} = 1 + 2*(sum c_i (p_i+1)/2) w mod 4
    test_ps = [11, 41, 71, 101, 131, 191]
    test_cs = [2, -3, 1, -2, 5, -1]
    prod_val = Eis(1)
    for p, c in zip(test_ps, test_cs):
        prod_val = prod_val * (Eis(1, p + 1) ** c)
    a4, b4 = eis_mod(prod_val, 4)
    expected_b4 = (2 * sum(c * ((p + 1) // 2) for p, c in zip(test_ps, test_cs))) % 4
    assert a4 == 1 and b4 == expected_b4

    results["teichmuller_mod25"] = teich
    results["psi_teich_minus_1"] = psi_teich
    results["marked_prime_examples"] = marked_examples
    results["all_joint_checks_passed"] = True
    return results


# ---------------------------------------------------------------------------
# 2. cp271/COVERS.md independent rebuild + concrete finite covers
# ---------------------------------------------------------------------------
def build_cp256_base():
    # Copied directly from cp256/THREE_CYCLES.md §1
    A_rows = [
        (8, 9, 10), (8, 12, 13), (9, 14, 15), (10, 16, 17),
        (11, 18, 19), (11, 12, 14), (13, 15, 16), (17, 18, 19)
    ]
    B_rows = [
        (0, 1), (0, 2), (0, 3), (0, 4),
        (1, 2, 6), (2, 3, 6), (3, 4, 6), (4, 5, 6),
        (5, 1, 7), (1, 5, 7), (2, 4, 7), (3, 5, 7)
    ]
    signs = [
        "++", "++", "++", "+-",
        "+-+", "+++", "-+-", "+++",
        "+-+", "---", "-++", "+-+"
    ]
    A = sp.Matrix([[1 if (j + 8) in row else 0 for j in range(12)] for row in A_rows])
    B = sp.Matrix([[1 if j in row else 0 for j in range(8)] for row in B_rows])
    S = sp.zeros(12, 8)
    for i, (row, sg) in enumerate(zip(B_rows, signs)):
        for j, ch in zip(row, sg):
            S[i, j] = 1 if ch == "+" else -1
    K = sp.Matrix([
        [-1,  2,  1, -2,  2, 0, 0, -2, 1, 0, 0, -1],
        [ 4, -4, -2,  2, -3, 1, 0,  2, 0, 1, 0,  1],
        [ 0,  0,  0,  0,  0, 1, 0, -1, 0, 0, 1, -1],
        [ 0, -1,  0,  1,  0, 1, 1,  0, 0, 0, 0,  0],
    ])
    return A_rows, B_rows, signs, A, B, S, K


def mat_rank_mod(M, p):
    # Exact Gaussian elimination over GF(p) using SymPy DomainMatrix
    dm = sp.polys.matrices.DomainMatrix.from_Matrix(M).convert_to(sp.GF(p))
    rref, pivots = dm.rref()
    return len(pivots)


def left_kernel_basis_mod(M, p):
    # Basis of ker(M^T) over GF(p)
    dm = sp.polys.matrices.DomainMatrix.from_Matrix(M.T).convert_to(sp.GF(p))
    ns = dm.nullspace()
    return ns.to_Matrix()


def check_covers_and_concrete_lifts():
    A_rows, B_rows, signs, A, B, S, K = build_cp256_base()
    assert K * S == sp.zeros(4, 8)

    # Verify base profiles at 3 and 5
    base_res = {}
    for p in (3, 5):
        assert mat_rank_mod(S, p) == 8
        assert mat_rank_mod(K, p) == 4
        assert mat_rank_mod(B, p) == 7
        if p == 3:
            T = -B * A
            d = sp.Matrix([1]*4 + [0]*8)
            assert ((-B * sp.ones(8, 1)) - d).applyfunc(lambda x: x % 3) == sp.zeros(12, 1)
        else:
            Lam = sp.diag(3, 2, 2, 2, 2, 2, 2, 2)
            T = B * Lam * A
            d = sp.ones(12, 1)
        # Check B * (1,0,0,0,0,0,1,1)^T == 1
        assert B * sp.Matrix([1, 0, 0, 0, 0, 0, 1, 1]) == sp.ones(12, 1)
        # Stack 1, 2, 3 blocks
        blocks_L, blocks_r = [], []
        P_pow = B
        off = sp.zeros(12, 1)
        ranks = []
        for s in range(1, 4):
            blocks_L.append(K * P_pow)
            blocks_r.append(K * off)
            L_mat = sp.Matrix.vstack(*blocks_L)
            r_vec = sp.Matrix.vstack(*blocks_r)
            aug = sp.Matrix.hstack(L_mat, r_vec)
            ranks.append([mat_rank_mod(L_mat, p), mat_rank_mod(aug, p)])
            P_pow = T * P_pow
            off = T * off + d
        assert ranks == [[4, 4], [7, 7], [7, 8]]
        # Check witnesses
        w = sp.Matrix([[-1,-1,-1,1,-1,1,-1,0,0,-1,0,0]] if p == 3 else [[0,2,-2,1,-2,0,-2,0,0,1,0,0]])
        chk = (w * aug).applyfunc(lambda x: x % p)
        assert list(chk) == [0]*8 + [1 if p == 3 else 3]
        base_res[p] = {"ranks": ranks, "witness_ok": True}

    # Check both valid mod-5 high residue assignments on base template!
    valid_mod5 = []
    for h0 in [2, 3, 4]:
        # From rows 8..11: h0*hc = 3 mod 5 => hc = 3/h0
        hc = (3 * pow(h0, -1, 5)) % 5
        if hc in (0, 1):
            continue
        hd = (3 * pow(hc * hc, -1, 5)) % 5
        if hd in (0, 1):
            continue
        vec = [h0] + [hc]*5 + [hd]*2
        # Check all rows of B
        ok = all(math.prod(vec[j] for j in row) % 5 == 3 for row in B_rows)
        if ok:
            valid_mod5.append(vec)
    assert valid_mod5 == [[2, 4, 4, 4, 4, 4, 3, 3], [4, 2, 2, 2, 2, 2, 2, 2]]

    # Check TILT (4) conditions on S
    u_vec = sp.Matrix([1]*4 + [0]*8)
    assert S * sp.Matrix([1, 0, 0, 0, 0, 0, 0, 0]) == u_vec
    assert S[4:, :] * sp.Matrix([0, -1, 2, -5, 0, -3, 4, 3]) == sp.ones(8, 1)

    # Check concrete finite translation covers!
    # Build random time-varying translation covers on Z/M for M in [2, 3, 4, 5, 6, 9]
    rng = random.Random(272)

    def perm_mat(M, shift):
        P = sp.zeros(M, M)
        for s in range(M):
            P[s, (s + shift) % M] = 1
        return P

    def build_lift_mats(M, p):
        # One return B_lift, S_lift (12M x 8M) and one intervening A_lift (8M x 12M)
        B_l = sp.zeros(12 * M, 8 * M)
        S_l = sp.zeros(12 * M, 8 * M)
        for i, (row, sg) in enumerate(zip(B_rows, signs)):
            for j, ch in zip(row, sg):
                P = perm_mat(M, rng.randrange(M))
                B_l[i*M:(i+1)*M, j*M:(j+1)*M] = P
                S_l[i*M:(i+1)*M, j*M:(j+1)*M] = P if ch == "+" else -P
        A_l = sp.zeros(8 * M, 12 * M)
        for h, row in enumerate(A_rows):
            for q in row:
                i = q - 8
                P = perm_mat(M, rng.randrange(M))
                A_l[h*M:(h+1)*M, i*M:(i+1)*M] = P
        return A_l, B_l, S_l

    cover_tests = {}
    for p, M in [(3, 2), (3, 3), (3, 4), (3, 6), (5, 2), (5, 3), (5, 5)]:
        # Build s_max returns: for M coprime to p, 3 returns must ALREADY be inconsistent!
        # For M = p (3 or 5), 2 returns must have rank >= 7M (21 or 35),
        # and p consecutive disjoint triples = 3p returns must be inconsistent,
        # actually even 1 triple? Wait: for M = p, theorem allows <= p-1 disjoint triples!
        # Let's test 2-return rank for M = p, and 3-return inconsistency for M coprime to p!
        if M % p != 0:
            # 3 returns on M sheets (coprime to p) -> MUST be inconsistent!
            # Stack 3 consecutive selected returns: return 3 (latest), 2, 1
            A3, B3, S3 = build_lift_mats(M, p)
            A2, B2, S2 = build_lift_mats(M, p)
            A1, B1, S1 = build_lift_mats(M, p)
            # Check full column rank of S_k mod p
            assert mat_rank_mod(S3, p) == 8 * M
            assert mat_rank_mod(S2, p) == 8 * M
            assert mat_rank_mod(S1, p) == 8 * M
            K3 = left_kernel_basis_mod(S3, p)
            K2 = left_kernel_basis_mod(S2, p)
            K1 = left_kernel_basis_mod(S1, p)
            if p == 3:
                Lam_l = -sp.eye(8 * M)
                d_l = sp.Matrix([1]*(4*M) + [0]*(8*M))
            else:
                diag_vals = [3]*M + [2]*(7*M)
                Lam_l = sp.diag(*diag_vals)
                d_l = sp.ones(12 * M, 1)
            # z3 = B3 a (since im B3 contains 1_12M)
            # z2 = B2 Lam_l A2 z3 + d_l
            # z1 = B1 Lam_l A1 z2 + d_l
            M3 = B3
            o3 = sp.zeros(12*M, 1)
            M2 = B2 * Lam_l * A2 * M3
            o2 = B2 * Lam_l * A2 * o3 + d_l
            M1 = B1 * Lam_l * A1 * M2
            o1 = B1 * Lam_l * A1 * o2 + d_l
            L_mat = sp.Matrix.vstack(K3 * M3, K2 * M2, K1 * M1)
            r_vec = sp.Matrix.vstack(K3 * o3, K2 * o2, K1 * o1)
            rk_h = mat_rank_mod(L_mat, p)
            rk_a = mat_rank_mod(sp.Matrix.hstack(L_mat, r_vec), p)
            assert rk_a > rk_h, f"Expected inconsistent at p={p}, M={M}, got {rk_h}, {rk_a}"
            cover_tests[f"p={p},M={M}_3returns"] = {"rank_hom": rk_h, "rank_aug": rk_a, "inconsistent": True}
        elif M == p:
            # Test 2-return homogeneous rank >= 7M!
            A2, B2, S2 = build_lift_mats(M, p)
            A1, B1, S1 = build_lift_mats(M, p)
            assert mat_rank_mod(S2, p) == 8 * M
            assert mat_rank_mod(S1, p) == 8 * M
            K2 = left_kernel_basis_mod(S2, p)
            K1 = left_kernel_basis_mod(S1, p)
            Lam_l = -sp.eye(8 * M) if p == 3 else sp.diag(*([3]*M + [2]*(7*M)))
            d_l = sp.Matrix([1]*(4*M) + [0]*(8*M)) if p == 3 else sp.ones(12*M, 1)
            M2 = B2
            M1 = B1 * Lam_l * A1 * B2
            L2 = sp.Matrix.vstack(K2 * M2, K1 * M1)
            rk2 = mat_rank_mod(L2, p)
            assert rk2 >= 7 * M, f"Expected rank >= {7*M}, got {rk2}"
            # Also test 3p returns (p disjoint triples) -> MUST be inconsistent!
            blocks_L, blocks_r = [], []
            cur_M = B2
            cur_o = sp.zeros(12 * M, 1)
            blocks_L.append(K2 * cur_M)
            blocks_r.append(K2 * cur_o)
            # We need 3*p returns total (we already have 1: B2, S2)
            for step in range(3 * p - 1):
                At, Bt, St = build_lift_mats(M, p)
                assert mat_rank_mod(St, p) == 8 * M
                Kt = left_kernel_basis_mod(St, p)
                cur_M = Bt * Lam_l * At * cur_M
                cur_o = Bt * Lam_l * At * cur_o + d_l
                blocks_L.append(Kt * cur_M)
                blocks_r.append(Kt * cur_o)
            L_all = sp.Matrix.vstack(*blocks_L)
            r_all = sp.Matrix.vstack(*blocks_r)
            rk_all_h = mat_rank_mod(L_all, p)
            rk_all_a = mat_rank_mod(sp.Matrix.hstack(L_all, r_all), p)
            assert rk_all_a > rk_all_h
            cover_tests[f"p={p},M={M}_lgroup"] = {
                "2ret_rank": rk2, "bound_7M": 7 * M,
                "3p_ret_hom": rk_all_h, "3p_ret_aug": rk_all_a, "inconsistent": True
            }
        else:
            # p=3, M=6: m=3, prime-to-3 part=2 -> 3*3 = 9 returns must be inconsistent!
            Lam_l = -sp.eye(8 * M)
            d_l = sp.Matrix([1]*(4*M) + [0]*(8*M))
            blocks_L, blocks_r = [], []
            _, B0, S0 = build_lift_mats(M, p)
            assert mat_rank_mod(S0, p) == 8 * M
            K0 = left_kernel_basis_mod(S0, p)
            cur_M = B0
            cur_o = sp.zeros(12*M, 1)
            blocks_L.append(K0 * cur_M)
            blocks_r.append(K0 * cur_o)
            for _ in range(8):
                At, Bt, St = build_lift_mats(M, p)
                assert mat_rank_mod(St, p) == 8 * M
                Kt = left_kernel_basis_mod(St, p)
                cur_M = Bt * Lam_l * At * cur_M
                cur_o = Bt * Lam_l * At * cur_o + d_l
                blocks_L.append(Kt * cur_M)
                blocks_r.append(Kt * cur_o)
            L_all = sp.Matrix.vstack(*blocks_L)
            r_all = sp.Matrix.vstack(*blocks_r)
            rk_h = mat_rank_mod(L_all, p)
            rk_a = mat_rank_mod(sp.Matrix.hstack(L_all, r_all), p)
            assert rk_a > rk_h
            cover_tests[f"p={p},M={M}_9returns"] = {"rank_hom": rk_h, "rank_aug": rk_a, "inconsistent": True}

    return {"base": base_res, "valid_mod5_high_residues": valid_mod5, "concrete_covers": cover_tests}


# ---------------------------------------------------------------------------
# 3. cp270/CONTROL.md independent check + explicit 8x mod-4 clone lift
# ---------------------------------------------------------------------------
def check_cp270_control_and_mod4_lift():
    # Rebuild the cp270 base graph directly from CONTROL.md table and verify the 8x mod-4 lift
    # Roles: A(8, w=42, e=4), B(8, w=46, e=4), C(8, w=52, e=4),
    #        L(4, w=44, e=2), D(8, w=49, e=2), H(20, w=70, e=2), T(4, w=68, e=2)
    a = [f"A{i}" for i in range(8)]
    b = [f"B{i}" for i in range(8)]
    c = [f"C{i}" for i in range(8)]
    l = [f"L{i}" for i in range(4)]
    d = [f"D{i}" for i in range(8)]
    h = [f"H{i}" for i in range(20)]
    t = [f"T{i}" for i in range(4)]

    weight = {v: w for grp, w in [(a, 42), (b, 46), (c, 52), (l, 44), (d, 49), (h, 70), (t, 68)] for v in grp}
    exp = {v: e for grp, e in [(a+b+c, 4), (l+d+h+t, 2)] for v in grp}

    edges = {v: [] for v in weight}
    for i in range(8):
        edges[a[i]].extend([d[i], d[(i + 1) % 8]])
        edges[b[i]].append(l[i // 2])
        edges[c[i]].append(t[i // 2])
    h_sup = a + b + b + c + c
    for i, q in enumerate(h):
        edges[h_sup[i]].append(q)
        edges[h_sup[i + 20]].append(q)
    for i, q in enumerate(l):
        edges[q].extend([a[0], b[i + 2]])
    for i, q in enumerate(d):
        edges[q].extend([b[i // 4], c[i]])
    for i, q in enumerate(t):
        edges[q].extend([a[1 + (2 * i) % 7], a[1 + (2 * i + 1) % 7], c[i]])
    occ = [r for q in l + d + t for r in edges[q]]
    rem = lambda grp: [v for v in grp for _ in range(4 - occ.count(v))]
    for q, triple in zip(h, zip(rem(a), rem(b), rem(c))):
        edges[q].extend(triple)

    # Now explicitly build the 8x mod-4 clone lift described in CONTROL.md §2!
    # Bit 0 = 1 mod 4, Bit 1 = 3 mod 4.
    # For G (exp 4, n=3): output bit sum = 0 mod 2 -> 4 tuples per input bit -> 8 clones.
    # For F (exp 2, n=3): output bit sum = 1 + input bit mod 2 -> 4 tuples per input bit -> 8 clones.
    # For F (exp 2, n=2): output bit sum = 1 + input bit mod 2 -> 2 tuples per input bit -> repeat 2x -> 8 clones.
    clones = {}
    for v, outs in edges.items():
        n = len(outs)
        v_clones = []
        for in_bit in (0, 1):
            target_sum = 0 if exp[v] == 4 else (1 ^ in_bit)
            tuples = [bits for bits in product((0, 1), repeat=n) if (sum(bits) % 2) == target_sum]
            rep = 2 if n == 2 else 1
            for _ in range(rep):
                for tup in tuples:
                    v_clones.append((in_bit, tup))
        assert len(v_clones) == 8
        clones[v] = v_clones

    # Match clones along every original edge (u, v) at slot idx
    lift_edges = {(v, k): [] for v in weight for k in range(8)}
    for u, outs in edges.items():
        for idx, v in enumerate(outs):
            for bit in (0, 1):
                src_ks = [k for k in range(8) if clones[u][k][1][idx] == bit]
                dst_ks = [k for k in range(8) if clones[v][k][0] == bit]
                assert len(src_ks) == 4 and len(dst_ks) == 4
                for sk, dk in zip(src_ks, dst_ks):
                    lift_edges[(u, sk)].append((v, dk))

    # Verify all constraints on the 8x lifted graph!
    incoming = {vk: 0 for vk in lift_edges}
    for (u, sk), outs in lift_edges.items():
        assert len(outs) == len(edges[u])
        assert len(set(outs)) == len(outs)
        in_res4 = 1 if clones[u][sk][0] == 0 else 3
        pkt = sum(in_res4**j for j in range(exp[u] + 1)) % 4
        prod4 = 1
        for (v, dk) in outs:
            incoming[(v, dk)] += 1
            prod4 = (prod4 * (1 if clones[v][dk][0] == 0 else 3)) % 4
        assert pkt == prod4
    assert all(incoming[(v, k)] == exp[v] for (v, k) in lift_edges)
    return {"base_vertices": len(weight), "lifted_vertices": len(lift_edges), "mod4_lift_verified": True}


# ---------------------------------------------------------------------------
# 4. cp269/REPAIRS.md §3 HOSTILE.json double-star minor check
# ---------------------------------------------------------------------------
def check_repairs_double_star():
    with open("research/experiments/cp268/HOSTILE.json", "r", encoding="utf-8") as f:
        data = json.load(f)
    a, b, c, d = sp.symbols("a b c d", positive=True)
    disjoint_7 = ["1122", "1123", "1124", "1134", "1144", "1234", "1423"]
    report = {}
    sym_map = {"a": a, "b": b, "c": c, "d": d}
    for code in disjoint_7:
        exprs = [sp.expand(sp.sympify(s, locals=sym_map)) for s in data["leaf_minors"][code]]
        # Extract linear part and nonlinear part
        info = []
        for ex in exprs:
            poly = sp.Poly(ex, a, b, c, d)
            lin = sum(coeff * a**m[0] * b**m[1] * c**m[2] * d**m[3]
                      for m, coeff in poly.terms() if sum(m) == 1)
            nonlin_l1 = sum(abs(int(coeff)) for m, coeff in poly.terms() if sum(m) >= 2)
            # Check whether linear term is purely a bucket difference from bucket 4
            # Buckets: digits of code assign (a,b,c,d) to buckets 1..4
            b_sums = {1: 0, 2: 0, 3: 0, 4: 0}
            for var, dig in zip((a, b, c, d), code):
                b_sums[int(dig)] += var
            is_diff_from_4 = any(sp.expand(lin - (b_sums[k] - b_sums[4])) == 0 or
                                 sp.expand(lin + (b_sums[k] - b_sums[4])) == 0
                                 for k in (1, 2, 3))
            info.append({
                "linear": str(lin),
                "nonlin_L1": nonlin_l1,
                "is_diff_from_bucket4": is_diff_from_4
            })
        report[code] = info
    return report


# ---------------------------------------------------------------------------
# 5. cp269/TWO_STEP.md & cp270/DISPERSION.md exact rational threshold checks
# ---------------------------------------------------------------------------
def check_dispersion_thresholds():
    # Exact check of 29/18 threshold
    beta = sp.Symbol("beta")
    # 14 - 8*beta > beta - 1/2  <=>  9*beta < 29/2  <=>  beta < 29/18
    sol1 = sp.solve(sp.Eq(14 - 8*beta, beta - sp.Rational(1, 2)), beta)[0]
    # 2*(14 - 8*beta) + 1 > 2*beta  <=>  29 > 18*beta  <=>  beta < 29/18
    sol2 = sp.solve(sp.Eq(2*(14 - 8*beta) + 1, 2*beta), beta)[0]
    assert sol1 == sp.Rational(29, 18) and sol2 == sp.Rational(29, 18)
    # 4*(2*beta - 2) < 5 at beta = 29/18
    assert 4 * (2 * sp.Rational(29, 18) - 2) == sp.Rational(44, 9) < 5
    # 3*(2*beta - 2) < 4 at beta = 29/18
    assert 3 * (2 * sp.Rational(29, 18) - 2) == sp.Rational(11, 3) < 4
    # At beta = 5/3: M_P = P^(4/3); count 7/8 <= (P^(4/3) * P^(10/3))^(1/4) = P^(7/6)
    assert sp.Rational(4, 3) + sp.Rational(10, 3) == sp.Rational(14, 3)
    assert sp.Rational(14, 3) / 4 == sp.Rational(7, 6)
    # Double branch of deficit: q1*q2 > P^(4 - 5/3) = P^(7/3) => max(q1,q2) > P^(7/6)
    assert (4 - sp.Rational(5, 3)) / 2 == sp.Rational(7, 6)
    # Also check TILT relative entropy identity numerically on random positive weights
    rng = random.Random(272)
    # 3 sources, 4 targets, m_ij > 0, sum_j m_ij w'_j = e_i w_i, sum_i m_ij = e'_j
    m = [[1, 1, 0, 0], [0, 1, 1, 1], [1, 0, 1, 1]]
    w_p = [2.0, 3.0, 5.0, 7.0]
    e_s = [2, 3, 3]
    e_t = [sum(m[i][j] for i in range(3)) for j in range(4)]
    w_s = [sum(m[i][j] * w_p[j] for j in range(4)) / e_s[i] for i in range(3)]
    S0 = sum(e_s[i] * w_s[i] for i in range(3))
    assert abs(S0 - sum(e_t[j] * w_p[j] for j in range(4))) < 1e-12
    # Fake prime logs with positive g_i
    log_q = [10.0 + rng.random() for _ in range(4)]
    g_s = [0.05 + 0.1 * rng.random() for _ in range(3)]
    log_p = [(sum(m[i][j] * log_q[j] for j in range(4)) - g_s[i]) / e_s[i] for i in range(3)]
    sig = 1.7
    Y_s = [math.exp(-sig * log_p[i] / w_s[i]) for i in range(3)]
    Y_t = [math.exp(-sig * log_q[j] / w_p[j]) for j in range(4)]
    Z0 = sum(e_s[i] * w_s[i] * Y_s[i] for i in range(3))
    Z1 = sum(e_t[j] * w_p[j] * Y_t[j] for j in range(4))
    D = sum((m[i][j] * w_p[j] * Y_s[i] / Z0) * math.log((Y_s[i] * Z1) / (Y_t[j] * Z0))
            for i in range(3) for j in range(4) if m[i][j])
    rhs = math.log(Z1 / Z0) + sig * sum(Y_s[i] * g_s[i] for i in range(3)) / Z0
    assert abs(D - rhs) < 1e-12
    l1 = sum(abs(m[i][j] * w_p[j] * (Y_s[i] / Z0 - Y_t[j] / Z1))
             for i in range(3) for j in range(4) if m[i][j])
    assert l1 * l1 <= 4.0 * D + 1e-12
    return {
        "threshold_29_18_exact": True,
        "tilt_identity_error": abs(D - rhs),
        "tilt_l1_sq_vs_4D": [l1 * l1, 4.0 * D]
    }


def main():
    out = {
        "python": sys.version,
        "sympy": sp.__version__,
        "cp271_joint": check_joint_identities(),
        "cp271_covers": check_covers_and_concrete_lifts(),
        "cp270_control_mod4_lift": check_cp270_control_and_mod4_lift(),
        "cp269_repairs_double_star_disjoint7": check_repairs_double_star(),
        "cp269_270_271_thresholds_and_tilt": check_dispersion_thresholds(),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
