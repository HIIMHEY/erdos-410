import math
import json
import random
import sympy as sp

class EisMod:
    def __init__(self, a, b, mod):
        self.a = a % mod
        self.b = b % mod
        self.mod = mod
    def __mul__(self, other):
        m = self.mod
        a, b = self.a, self.b
        c, d = other.a, other.b
        return EisMod((a*c - b*d) % m, (a*d + b*c - b*d) % m, m)
    def pow(self, e):
        res = EisMod(1, 0, self.mod)
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res
    def conj(self):
        return EisMod((self.a - self.b) % self.mod, (-self.b) % self.mod, self.mod)
    def norm(self):
        m = self.mod
        return (self.a*self.a - self.a*self.b + self.b*self.b) % m
    def inv(self):
        n_inv = pow(self.norm(), -1, self.mod)
        c = self.conj()
        return EisMod((c.a * n_inv) % self.mod, (c.b * n_inv) % self.mod, self.mod)
    def __eq__(self, other):
        return self.mod == other.mod and self.a == other.a and self.b == other.b
    def __repr__(self):
        return f"({self.a}+{self.b}w mod {self.mod})"

def F(x): return x*x + x + 1
def G(x): return x**4 + x**3 + x**2 + x + 1

receipt = {}

# ==============================================================================
# PART 1: WEIGHT-BOUND-FREE SCALE-INVARIANT TILT (THEOREM 1)
# ==============================================================================
print("=== PART 1: Weight-Bound-Free Scale-Invariant TILT (Theorem 1) ===")
random.seed(42)
tilt_checks = 0
tilt_max_ratio_D = 0.0
tilt_max_ratio_Z = 0.0
max_w_ratio = 0.0
for trial in range(120):
    N = 15
    W = [random.randint(3, 7) for _ in range(N + 1)]
    e = [[random.choice([2, 4, 6]) for _ in range(W[t])] for t in range(N + 1)]
    M = []
    valid_graph = True
    for t in range(N):
        if sum(e[t+1]) < W[t]:
            valid_graph = False
            break
        mat = [[0]*W[t+1] for _ in range(W[t])]
        for j in range(W[t+1]):
            for _ in range(e[t+1][j]):
                i = random.randrange(W[t])
                mat[i][j] += 1
        for i in range(W[t]):
            if sum(mat[i]) == 0:
                donors = [k for k in range(W[t]) if sum(mat[k]) > 1]
                k = random.choice(donors)
                cols = [j for j in range(W[t+1]) if mat[k][j] > 0]
                j = random.choice(cols)
                mat[k][j] -= 1
                mat[i][j] += 1
        M.append(mat)
    if not valid_graph:
        continue
    # Canonical combinatorial weights w_{N, j} = 1 (unbounded dynamic range!)
    w = [None]*(N + 1)
    w[N] = [1.0]*W[N]
    for t in range(N - 1, -1, -1):
        w[t] = [sum(M[t][i][j]*w[t+1][j] for j in range(W[t+1])) / e[t][i] for i in range(W[t])]
    w_all = [x for row in w for x in row]
    w_ratio = max(w_all) / min(w_all)
    # Build exact-conservation synthetic log-primes backwards with realistic gains g_i = log(1 + 1/p_i)
    logp = [None]*(N + 1)
    logp[N] = [random.uniform(12.0, 60.0) for _ in range(W[N])]
    g = [None]*N
    ok = True
    for t in range(N - 1, -1, -1):
        logp[t] = []
        g[t] = []
        for i in range(W[t]):
            rhs = sum(M[t][i][j]*logp[t+1][j] for j in range(W[t+1]))
            lp_approx = rhs / e[t][i]
            if lp_approx < math.log(50.0):
                ok = False
                break
            gi = math.log1p(math.exp(-lp_approx))
            lpi = (rhs - gi) / e[t][i]
            if lpi < math.log(20.0):
                ok = False
                break
            logp[t].append(lpi)
            g[t].append(gi)
        if not ok:
            break
    if not ok:
        continue
    max_w_ratio = max(max_w_ratio, w_ratio)
    P0 = math.exp(min(min(lp) for lp in logp))
    S0 = sum(e[N][j]*w[N][j] for j in range(W[N]))
    L0 = sum(e[0][i]*logp[0][i] for i in range(W[0]))
    LN = sum(e[N][j]*logp[N][j] for j in range(W[N]))
    xbarN = LN / S0
    e_min = min(min(row) for row in e)
    for alpha in [0.25, 1.0, 5.0, 20.0]:
        sigma = alpha / xbarN
        D_sum = 0.0
        l1sq_sum = 0.0
        logZ_var = 0.0
        # Use log-sum-exp stabilization for extreme alpha / tiny w!
        logZ = []
        exps = []
        for t in range(N + 1):
            terms = [math.log(e[t][i]*w[t][i]) - sigma * logp[t][i] / w[t][i] for i in range(W[t])]
            m_t = max(terms)
            lz = m_t + math.log(sum(math.exp(v - m_t) for v in terms))
            logZ.append(lz)
            exps.append((m_t, terms))
        for t in range(N):
            # tau_t = sigma * sum_i exp(-sigma*x_i - logZ[t]) * g_i
            tau_t = sigma * sum(math.exp(-sigma * logp[t][i] / w[t][i] - logZ[t]) * g[t][i] for i in range(W[t]))
            Dt = (logZ[t+1] - logZ[t]) + tau_t
            assert Dt >= -1e-11, f"Negative Dt={Dt}"
            D_sum += max(0.0, Dt)
            logZ_var += abs(logZ[t+1] - logZ[t])
            l1 = 0.0
            for i in range(W[t]):
                log_Yi_Z = -sigma * logp[t][i] / w[t][i] - logZ[t]
                for j in range(W[t+1]):
                    if M[t][i][j] > 0:
                        log_Yj_Z = -sigma * logp[t+1][j] / w[t+1][j] - logZ[t+1]
                        l1 += M[t][i][j] * w[t+1][j] * abs(math.exp(log_Yi_Z) - math.exp(log_Yj_Z))
            l1sq_sum += l1 * l1
        # Exact proved RHS with e_min >= 2 (all even exponents here):
        rhs_D = alpha * (1.0 + (2.0 / e_min) * (LN - L0) / math.log(P0))
        rhs_Z = alpha * (1.0 + 2.0*math.exp(-alpha) + (4.0 / e_min) * (LN - L0) / math.log(P0))
        assert D_sum <= rhs_D + 1e-11, f"D_sum {D_sum} > rhs {rhs_D}"
        assert l1sq_sum <= 4.0 * D_sum + 1e-9
        assert logZ_var <= rhs_Z + 1e-11
        tilt_max_ratio_D = max(tilt_max_ratio_D, D_sum / rhs_D)
        tilt_max_ratio_Z = max(tilt_max_ratio_Z, logZ_var / rhs_Z)
        tilt_checks += 1

print(f"Verified Theorem 1 across {tilt_checks} extreme-weight instances (max weight ratio w_max/w_min = {max_w_ratio:.2e}):")
print(f"  max(D_sum / RHS_D) = {tilt_max_ratio_D:.6f} <= 1, max(logZ_var / RHS_Z) = {tilt_max_ratio_Z:.6f} <= 1. ALL PASSED!")
receipt["theorem1_tilt"] = {
    "instances_verified": tilt_checks,
    "max_weight_dynamic_range": max_w_ratio,
    "max_D_ratio": tilt_max_ratio_D,
    "max_logZ_ratio": tilt_max_ratio_Z,
}

# ==============================================================================
# PART 2: CANONICAL BACKWARD DP CEILING v_{t,p} (THEOREM 2)
# ==============================================================================
print("\n=== PART 2: Canonical Backward DP Ceiling v_{t,p} (Theorem 2) ===")

# 2A. cp270/CONTROL exact 7-role table (span beta = 70/42 = 5/3):
# High (e=4): A(42) -> (D,D,H), B(46) -> (L,H,H), C(52) -> (T,H,H)
# Low  (e=2): L(44) -> (A,B),   D(49) -> (B,C),   H(70) -> (A,B,C), T(68) -> (A,A,C)
def run_dp_control(beta, delta0, max_steps=5000):
    # v_h = [A, B, C], v_l = [L, D, H, T]
    v_h = [beta]*3
    v_l = [beta]*4
    for step in range(1, max_steps + 1):
        new_l = [
            min(beta, (v_h[0] + v_h[1]) / 2.0 - delta0),       # L -> A, B
            min(beta, (v_h[1] + v_h[2]) / 2.0 - delta0),       # D -> B, C
            min(beta, (v_h[0] + v_h[1] + v_h[2]) / 2.0 - delta0), # H -> A, B, C
            min(beta, (2*v_h[0] + v_h[2]) / 2.0 - delta0),     # T -> A, A, C
        ]
        new_h = [
            min(beta, (2*new_l[1] + new_l[2]) / 4.0 - delta0), # A -> D, D, H
            min(beta, (new_l[0] + 2*new_l[2]) / 4.0 - delta0), # B -> L, H, H
            min(beta, (new_l[3] + 2*new_l[2]) / 4.0 - delta0), # C -> T, H, H
        ]
        v_l, v_h = new_l, new_h
        if min(v_h + v_l) < 1.0:
            return step, v_h, v_l
    return None, v_h, v_l

# 2B. cp256 exact 5-role table (span beta = 8/3):
def run_dp_cp256(beta, delta0, max_steps=5000):
    v_h = [beta]*3
    v_l = [beta]*2
    for step in range(1, max_steps + 1):
        new_l = [
            min(beta, (v_h[0] + v_h[1]) / 2.0 - delta0),
            min(beta, (2*v_h[1] + v_h[2]) / 2.0 - delta0),
        ]
        new_h = [
            min(beta, (3*new_l[0]) / 4.0 - delta0),
            min(beta, (new_l[0] + 2*new_l[1]) / 4.0 - delta0),
            min(beta, (3*new_l[1]) / 4.0 - delta0),
        ]
        v_l, v_h = new_l, new_h
        if min(v_h + v_l) < 1.0:
            return step, v_h, v_l
    return None, v_h, v_l

# 2C. Non-equitable, strictly superharmonic time-varying perturbation of cp270/CONTROL
# (At random dates, some B/C rows drop a heavy output to a lighter one so K_t w* < w* strictly,
#  violating exact row-weight conservation, while remaining superharmonic!)
def run_dp_superharmonic_perturbation(beta, delta0, max_steps=5000):
    rng = random.Random(12345)
    v_h = [beta]*3
    v_l = [beta]*4
    for step in range(1, max_steps + 1):
        # Low -> High: sometimes T -> (A,A,B) instead of (A,A,C) (strictly superharmonic!)
        if rng.random() < 0.5:
            t_val = (2*v_h[0] + v_h[1]) / 2.0 - delta0
        else:
            t_val = (2*v_h[0] + v_h[2]) / 2.0 - delta0
        new_l = [
            min(beta, (v_h[0] + v_h[1]) / 2.0 - delta0),
            min(beta, (v_h[1] + v_h[2]) / 2.0 - delta0),
            min(beta, (v_h[0] + v_h[1] + v_h[2]) / 2.0 - delta0),
            min(beta, t_val),
        ]
        # High -> Low: sometimes B -> (L,D,H) instead of (L,H,H) (strictly superharmonic!)
        if rng.random() < 0.5:
            b_val = (new_l[0] + new_l[1] + new_l[2]) / 4.0 - delta0
        else:
            b_val = (new_l[0] + 2*new_l[2]) / 4.0 - delta0
        new_h = [
            min(beta, (2*new_l[1] + new_l[2]) / 4.0 - delta0),
            min(beta, b_val),
            min(beta, (new_l[3] + 2*new_l[2]) / 4.0 - delta0),
        ]
        v_l, v_h = new_l, new_h
        if min(v_h + v_l) < 1.0:
            return step, v_h, v_l
    return None, v_h, v_l

dp_res = {"control": {}, "cp256": {}, "superharmonic_perturbed": {}}
for k in [3, 6, 9, 12]:
    d0 = 10.0**(-k)
    s_ctrl, _, _ = run_dp_control(5.0/3.0, d0)
    s_256, _, _ = run_dp_cp256(8.0/3.0, d0)
    s_pert, _, _ = run_dp_superharmonic_perturbation(5.0/3.0, d0)
    dp_res["control"][f"1e-{k}"] = s_ctrl
    dp_res["cp256"][f"1e-{k}"] = s_256
    dp_res["superharmonic_perturbed"][f"1e-{k}"] = s_pert
    print(f"  delta0=1e-{k:2d}: CONTROL dies in {s_ctrl:2d} ret ({s_ctrl/k:.2f}/dec), "
          f"cp256 in {s_256:2d} ret ({s_256/k:.2f}/dec), perturbed-superharmonic in {s_pert:2d} ret")

receipt["theorem2_dp_ceiling"] = dp_res

# ==============================================================================
# PART 3: NORM-FREE EISENSTEIN RATIO LAWS (UNSPLIT & SPLIT, MOD 5, 25, 125, 9, 27)
# ==============================================================================
print("\n=== PART 3: Norm-Free Eisenstein Ratio Laws (Theorem 3) ===")

w_27 = EisMod(0, 1, 27)
w_inv27 = EisMod(-1, -1, 27)
g5_125 = EisMod(6, 10, 125) * EisMod(-4, -10, 125).inv() # (1+5*theta)/(1-5*theta) mod 125
g5_125_pows = { (g5_125.pow(e).a, g5_125.pow(e).b): e for e in range(25) }
neg_w_inv125 = EisMod(1, 1, 125)
g5_25 = EisMod(11, 20, 25)
g5_25_pows = { (g5_25.pow(e).a, g5_25.pow(e).b): e for e in range(5) }
w25 = EisMod(0, 1, 25)
neg1_25 = EisMod(-1, 0, 25)

# Exhaustive residue-class verification:
# 3A. Mod 27 (all y in Z/9Z, all z in Z/9Z)
ok_u27 = all(
    EisMod(-1 + 3*y, -1, 27) * EisMod(-1 + 3*y, -1, 27).conj().inv() * w_inv27
    == EisMod(1 + 3*((y - 3*y*y) % 9), 6*((y - 3*y*y) % 9), 27)
    for y in range(9)
)
ok_d27 = all(
    EisMod(3*z, -1, 27) * EisMod(3*z, -1, 27).conj().inv() * w_27
    == EisMod(1 + 3*((z + 3*z*z) % 9), 6*((z + 3*z*z) % 9), 27)
    for z in range(9)
)
ok_g27 = all(
    (EisMod(G(1+3*z), -1, 27) * EisMod(3*z, -1, 27).inv())
    * (EisMod(G(1+3*z), -1, 27) * EisMod(3*z, -1, 27).inv()).conj().inv() * w_27
    == EisMod(1 + 3*((-1 - 3*(z + z*z)) % 9), 6*((-1 - 3*(z + z*z)) % 9), 27)
    for z in range(9)
)
# Also check -1 - 3*(z+z^2) == -(1 - 3*1_{z==1 mod 3}) mod 9
ok_g27_ind = all(
    (-1 - 3*(z + z*z)) % 9 == (-(1 - 3*(1 if z % 3 == 1 else 0))) % 9
    for z in range(9)
)

# 3B. Mod 125 unsplit (all t in Z/25Z)
inv6_25 = pow(6, -1, 25) # 21
ok_u125 = all(
    g5_125_pows[(
        (EisMod(1 + 5*t, -1, 125) * EisMod(1 + 5*t, -1, 125).conj().inv() * neg_w_inv125).a,
        (EisMod(1 + 5*t, -1, 125) * EisMod(1 + 5*t, -1, 125).conj().inv() * neg_w_inv125).b,
    )] == (inv6_25 * (t + 10*t*t)) % 25
    for t in range(25)
)

# 3C. Mod 25 split (all r in {2,3,4}, all u in Z/5Z)
# Exact formulas:
# tau(r): 2->1, 3->0, 4->2
# E_d(r, u): r=2 => u; r=3 => 2 + 4u; r=4 => 1 + u  (mod 5)
# E_q(r, u): r=2 => 1 + 4u; r=3 => 4 + 2u; r=4 => 3 + 3u (mod 5)
# E_g(r, u): r=2 => 1 + 3u; r=3 => 2 + 3u; r=4 => 2 + 2u (mod 5)
tau_map = {2: 1, 3: 0, 4: 2}
Ed_coeff = {2: (0, 1), 3: (2, 4), 4: (1, 1)}
Eq_coeff = {2: (1, 4), 3: (4, 2), 4: (3, 3)}
Eg_coeff = {2: (1, 3), 3: (2, 3), 4: (2, 2)}

ok_split25 = True
for r in [2, 3, 4]:
    tau = tau_map[r]
    for u in range(5):
        p = r + 5*u
        q = G(p)
        ed = EisMod(p - 1, -1, 25)
        eq = EisMod(q, -1, 25)
        eg = eq * ed.inv()
        rd = ed * ed.conj().inv() * (neg1_25 * w25.pow(tau)).inv()
        rq = eq * eq.conj().inv() * (neg1_25 * w25).inv()
        rg = eg * eg.conj().inv() * w25.pow((1 - tau) % 3).inv()
        if g5_25_pows[(rd.a, rd.b)] != (Ed_coeff[r][0] + Ed_coeff[r][1]*u) % 5:
            ok_split25 = False
        if g5_25_pows[(rq.a, rq.b)] != (Eq_coeff[r][0] + Eq_coeff[r][1]*u) % 5:
            ok_split25 = False
        if g5_25_pows[(rg.a, rg.b)] != (Eg_coeff[r][0] + Eg_coeff[r][1]*u) % 5:
            ok_split25 = False

# 3D. Actual prime-packet verification + Universal Quadratic Reciprocity (p/q)=+1 for odd d=e+1
packet_count = 0
qr_checks = 0
for p in sp.primerange(7, 5000):
    if p % 3 != 1 or p % 5 == 1:
        continue
    q = G(p)
    if not sp.isprime(q):
        continue
    packet_count += 1
    z = (p - 1) // 3
    y = (q + 1) // 3
    t_q = (q - 1) // 5
    r = p % 5
    u = (p - r) // 5
    # Verify exact Z[omega] identities
    assert EisMod(q, -1, 27) * EisMod(q, -1, 27).conj().inv() * w_inv27 == EisMod(1 + 3*((y - 3*y*y)%9), 6*((y - 3*y*y)%9), 27)
    assert EisMod(p-1, -1, 27) * EisMod(p-1, -1, 27).conj().inv() * w_27 == EisMod(1 + 3*((z + 3*z*z)%9), 6*((z + 3*z*z)%9), 27)
    gam27 = EisMod(q, -1, 27) * EisMod(p-1, -1, 27).inv()
    assert gam27 * gam27.conj().inv() * w_27 == EisMod(1 + 3*((-1 - 3*(z+z*z))%9), 6*((-1 - 3*(z+z*z))%9), 27)
    assert EisMod(q, -1, 125) * EisMod(q, -1, 125).conj().inv() * neg_w_inv125 == g5_125.pow((inv6_25 * (t_q + 10*t_q*t_q)) % 25)
    assert sp.legendre_symbol(p, q) == 1
    qr_checks += 1

# Also check Legendre symbol (p/q)=+1 across ALL odd d=e+1 in {3,5,7,9,11,13} for p <= 200
for p in sp.primerange(3, 200):
    for e in [2, 4, 6, 8, 10, 12]:
        val = (pow(p, e + 1) - 1) // (p - 1)
        for q in sp.factorint(val):
            if q > 2 and q != p:
                assert sp.legendre_symbol(p, q) == 1
                qr_checks += 1

print(f"3A. Mod-27 exact laws (unsplit, split-first, split-quotient, indicator): {ok_u27}, {ok_d27}, {ok_g27}, {ok_g27_ind}")
print(f"3B. Mod-125 unsplit law (6*E5 == t + 10*t^2 mod 25): {ok_u125}")
print(f"3C. Mod-25 split laws (r=2,3,4): {ok_split25}")
print(f"3D. Verified on {packet_count} actual prime packets q=G(p) (p<5000) and {qr_checks} Legendre symbol (p/q)=+1 edges: ALL PASSED!")

assert all([ok_u27, ok_d27, ok_g27, ok_g27_ind, ok_u125, ok_split25])

receipt["theorem3_ratio_laws"] = {
    "unsplit_mod27_ok": ok_u27,
    "split_first_mod27_ok": ok_d27,
    "split_quotient_mod27_ok": ok_g27 and ok_g27_ind,
    "unsplit_mod125_ok": ok_u125,
    "split_mod25_ok": ok_split25,
    "prime_packets_verified_below_5000": packet_count,
    "legendre_edges_verified": qr_checks,
}

with open("research/experiments/cp274/RESULT.json", "w") as f:
    json.dump(receipt, f, indent=2)
print("Wrote research/experiments/cp274/RESULT.json")
