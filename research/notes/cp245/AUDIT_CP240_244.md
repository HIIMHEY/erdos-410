# Independent Paper Audit of cp240–cp244

Independent solo paper audit performed under **VERIFIER THEN SOLVER** mode before any solver repairs or continuation work. All original files in `cp240`–`cp244` and `research/experiments/cp241/` were preserved untouched. Every mathematical claim below was re-derived from first principles and primary external sources (`Alvanos–Bilu–Poulakis 2009, Thm. 1.2`, `openai/math` `SharpHigherABC.lean` at `d8a83e95f278`, and Andrew Sutherland's verification report) **before** consulting `cp241/RECHECK.md`, `cp241/NEON_AUDIT.md`, `cp244/FRONTIER.md`, or `cp239_draft/` reviews.

**Global status:** Neither unconditional exponential growth ($\liminf_{T\to\infty} L_T / T > 0$) nor full Erdős #410 ($\lim_{T\to\infty} L_T / T = \infty$) is proved or disproved by `cp240`–`cp244`. All completed mathematical arguments in `cp240`–`cp244` pass independent paper verification within their stated unconditional or conditional scopes. The unfinished stationary extension in `cp244/FRONTIER.md` is a proposal with explicit remaining obligations recorded in §2.2 below.

---

## 0. Frozen File Manifest (SHA-256)

| SHA-256 | File |
|---|---|
| `362dbe5473fd152ea319733da180d0cbb609fa13b888f33e44fe9fda43387713` | `research/notes/cp240/CURVE_RETURN.md` |
| `299a68e855965a3d88a86de7de7884ea393c7cbd13a890a29e7992c2849c5915` | `research/notes/cp240/HIGH_INPUT.md` |
| `26a60ce0e168513d4b78b1c59a9e5a95ea7dff39f23beca8e2f148bf0f97cf2c` | `research/notes/cp241/ANGLE.md` |
| `c8a091d9032065c45fd7f30c8a00bd9896e6658bcd41403869d8be6ccddd17e7` | `research/notes/cp241/NEON_AUDIT.md` |
| `7a2fb64e0c6f86a740d7d402fd86ca597381c1a753c09805bfb5720b1f44a26c` | `research/notes/cp241/RECHECK.md` |
| `0403a27947e31b307b788084fc7ac635dd185aa75252ba9c92553f9d9baf4bfb` | `research/notes/cp242/MORSE.md` |
| `a129bddbaf105217b56b0276527366253bc138c7a91cd1955cfbd6f3b392a382` | `research/notes/cp242/TERMINAL.md` |
| `171d17a0ae3acc771db07ef74863f42b7e2ccd41757e7d6f19275eebc477d727` | `research/notes/cp243/CAPACITY.md` |
| `e0146a94182b9c2874b0800a42a08a4cf1effa36e846999564bd9f5aaa8ecc8c` | `research/notes/cp243/MOD5.md` |
| `f32662cb7ab65784a24092e29e989f5aed27872282e428d54c88452937d80021` | `research/notes/cp243/POWERS.md` |
| `3174d9673c3bfdbe62482796cd5a6b83384169788b0010e7689352c21efaf941` | `research/notes/cp243/SPREAD.md` |
| `845d6bdc0ab24543d8b09a20a97b6127b3261787f0ead63964e0aebb68ec9005` | `research/notes/cp243/TWO_SCALES.md` |
| `5eef7c57eafe8b3f307404b420eeda638fa93f72334c37ee9b101d6a9d4e4d57` | `research/notes/cp244/EXPANSION.md` |
| `711834045b1ebe3784c1a1dfc8ebb05716ac14463f10bc8a4ec136023eaafcef` | `research/notes/cp244/FRONTIER.md` |
| `00c3f03ecd67d26b75c02ba90be06ab28378210dbae4cf4f96babdb132d8b5b4` | `research/notes/cp244/NEON_HANDOFF.md` |
| `702c82f27c75190f10e78cd733b19d29429d674b443a528e1c294f48591ba487` | `research/experiments/cp241/test_rotation.py` |
| `c6575ca343c1745ac7ca7dab5efadca99d2e2da31153bb2909d45b1bae292423` | `research/experiments/cp241/RESULT.json` |

---

## Summary Table of Independent Verdicts

| Group | File | Scope / Dependencies | Verdict | Notes |
|---|---|---|---|---|
| 1 | `cp243/SPREAD.md` | Unconditional | **SOUND** | Exact constants ($4L_N$, $5L_N$, factor $4$ in (3)); counterexample to copy-count cancellation verified. |
| 1 | `cp243/CAPACITY.md` | Main (1) unconditional; §4 conditional on rational `abc` | **SOUND** | Lift-mod-$q^2$ parity bound (2) and restricted $j_t$ (full exponent 6 at $t+1$) both airtight. |
| 1 | `cp243/TWO_SCALES.md` | Unconditional under stated hypotheses (1)–(3) | **SOUND** | Hypotheses (1)–(3) are in fact contradictory for actual orbits by `MOD5.md`; proof itself is valid. |
| 1 | `cp243/MOD5.md` | Unconditional | **SOUND** | Explicit constants $c=1/38, K=1$ in (3); genuinely refutes simultaneous hypotheses of `TWO_SCALES.md`. Direct-charge bound needs only $\log(2+L_N)$, not $L_N$. |
| 1 | `cp243/POWERS.md` | Unconditional | **SOUND** | Monomial counting (1) and both prime-packet restrictions ($z > r$; $(p^2-p+1) \mid F(G(p))$ forcing $4 \mid n(r)$) verified. |
| 2 | `cp244/EXPANSION.md` | Conditional on rational `sharp_higher_abc` | **SOUND** | Exact match to `SharpHigherABC.lean` (`d8a83e95f278`); dominant rational inverse for $P \ne 0$, simultaneous sublists, and $2R(I)+2R(I_2)$ all verified. |
| 2 | `cp244/FRONTIER.md` | Unfinished proposal | **INCOMPLETE PROPOSAL** | No proof claimed. Obligations F1–F5 below isolate what closes under $M_\infty=0$ and what remains open. |
| 3 | `cp242/MORSE.md` | Unconditional (uses ABP Thm 1.2) | **SOUND** | Monodromy $S_e$, subset covers (including $e=4, n=2$ unequal ramification indices), $e=4, k=2$ irrationality of critical values, and second-supplier elimination all verified. |
| 3 | `cp242/TERMINAL.md` | Main unconditional; §5 para 3 conditional on `HIGH_INPUT` | **SOUND** | Strictly weakens `cp240` tightness from $\Omega$ to max individual exponent; constant-coordinate centering $(e+1)/(2e)$ and real lifting verified. |
| 3 | `cp240/CURVE_RETURN.md` | Unconditional (uses ABP Thm 1.2) | **SOUND** | Stationary diagonalization, two-pole exclusion, and 2-adic valuation induction $v_2(s_u) \ge 1 + v_2(s_{u+1})$ verified. |
| 3 | `cp240/HIGH_INPUT.md` | Conditional on `abc` over $\mathbb{Q}$ and fixed real quadratic fields | **SOUND** | One-pole and two-pole height/radical bounds ($g \ge 0$ favorable) and linear-exception two-supplier `abc` exclusion verified. |
| 4 | `cp241/ANGLE.md` | Construction & quality (1),(4) unconditional; finiteness conditional on rational `abc` | **SOUND** | Independent split-prime orientations, $g \in \{1,4\}$ at $2$, zero-vector `arctan(t)/t` exclusion, all orderings, and variable-exponent ratio $\min(1/10, 1/(18C))$ verified. |
| 4 | `cp241/test_rotation.py`, `RESULT.json` | Finite exact computation ($p \le 20000$) | **SOUND (finite evidence)** | Exact integer and cone checks match the paper; no asymptotic conclusion claimed. |

---

## 1. Group 1 — `cp243` (Spread, Capacity, Two Scales, Mod 5, Powers)

### 1.1 `cp243/SPREAD.md` — **SOUND (unconditional)**
- **Hypotheses:** Any consecutive segment $t=0,\dots,N$ of an actual orbit $a_{t+1}=\sigma(a_t)$ with $a_0>1$.
- **Independent verification:**
  - $G(X) = |X|^{-1}\sum_{u,v}|X_u-X_v|$ satisfies $0 \le G(X_t) \le 2(1-1/s_t)L_t < 2L_t$ and is $2$-Lipschitz for $\|\cdot\|_1$ on fixed-length lists.
  - Row averaging $\bar{y}_i = (e_i x_i + g_i)/n_i$ yields $G(X_{t+1}) \ge D_t/s_{t+1} + G(\bar{Y}_t)$ by the triangle inequality on cross-row pairs, and $\|\bar{Y}_t - Z_t\|_1 = \sum_i g_i = L_{t+1}-L_t$. Telescoping gives $\sum_{t<N} D_t/s_{t+1} \le G(X_N) - G(X_0) + 2(L_N - L_0) + \sum_{t<N} C_t \le 4L_N + \sum_{t<N} C_t$, proving (1).
  - Within each row, $\sum_j |y_{ij} - \bar{y}_i| \le n_i^{-1}\sum_{j,k}|y_{ij}-y_{ik}| \le \sum_{j,k}|y_{ij}-y_{ik}|$, so $\sum_{i,j}|y_{ij}-e_i x_i/n_i| \le D_t + \sum_i g_i$. Dividing by $\eta s_{t+1}$ and noting $s_{t+1} \ge 1$ gives (2) with constant $5L_N$.
  - For (3): splitting $X_t = M \sqcup \Delta$ and $W = M \sqcup A$ with $|M_i| = \min(e_i, n_i)$, discarding pairs meeting $\Delta$ costs $\le 2\sum_{e_i>n_i}(e_i-n_i)(x_i+L_t/s_t)$; changing normalization $1/s_t \to 1/s_{t+1}$ loses only when $s_{t+1}>s_t$, by $(s_{t+1}-s_t)S_M/(s_t s_{t+1}) \le 2(s_{t+1}-s_t)L_t/s_t$; and $G(W)-G(Z_t) \le 2\|W-Z_t\|_1 = 2\sum_i|n_i-e_i|x_i$. Summing gives $\le \sum_i |n_i-e_i|(4x_i + 2L_t/s_t) \le 4\sum_i|n_i-e_i|(x_i+L_t/s_t)$.
  - The formal counterexample $(u,u,3u,3u) \to (2u,2u,2u,2u)$ gives $G(X_t)=4u, G(Z_t)=0$ with $s_t=s_{t+1}=4$, confirming $C_t$ can be large even when total copy count is preserved.

### 1.2 `cp243/CAPACITY.md` — **SOUND (main bound unconditional; §4 conditional on rational `abc`)**
- **Independent verification:**
  - **Nearby supplier counts (§2):** For $p, q > 100$ odd primes, $|p/q-1|<1/100$, and $e\in\{2,4,6\}$, $p$ has order $e+1$ mod $q$. If all $e$ roots of $U_e \bmod q$ appeared in $(0.99q, 1.01q)$, the even integer $\sum(p_k - q)$ would satisfy $\equiv -1 \pmod q$ with $|\sum(p_k-q)| < 6q/100 < q-1$, forcing it to equal $-1$, impossible by parity. Thus $\le e-1$ distinct near suppliers.
  - **Near quadratic multiplicity:** $U_2(p) < 1.031 q^2 < 2q^2$ and $p^2 < U_2(p) < (p+1)^2$, so $q^2 \nmid U_2(p)$. Thus quadratics send $\le 1$ near copy total.
  - **Near quartic $q^2$-lift bound (2):** Distinct near $p, r$ with $q^2 \mid U_4(p), U_4(r)$ satisfy $r \equiv p^k \pmod{q^2}$ for $k \in \{2,3,4\}$ ($k=1$ excluded by $|r-p|<0.02q<q$). In each case one of $pr-1, p^2-r, r^2-p$ is an even multiple of $q^2$ in $(0.97q^2, 1.021q^2) \subset (0.5q^2, 1.5q^2)$, forcing equality with the odd integer $q^2$, contradiction. Hence without a triple-power supplier $q^3 \mid U_4(p)$, near quartics send $\le 2+1+1=4$ copies.
  - **Restricted $j_t$ and inequalities (3):** $|\log(q/p)| < 1/200 \implies |p/q-1| < 0.00502 < 1/100$, so $\sum r_t \ll L_N + \sum C_t$. When $w_t = 0$, $s_{t+1}=s_t$, and dates $t,t+1,t+2$ avoid primes $\le 100$, precluding $6\to 6$, $4\to 4$, and $2\to 2$ transfers. A near quartic with $q^3 \mid U_4(p)$ cannot feed $f_q=2$ (since $f_q \ge 3$) or $f_q=4$ (since $4\to 4$ is excluded), and affects (3) only if $f_q=6$, justifying restricting $j_t$ to $q$ of full exponent $6$ at $t+1$ (with $j_N=0$). Summing $D_{t+1}^* \le 6E_t$, $B_{t+1} \le \frac{4}{3}(E_t+D_t^*)$, $A_{t+1} \le E_t+B_t+D_t^*$ (all trivially valid when $w_t=1$ since $E_t \ge 1$) and using $\mathbf{1}_{\exists i: n_i\ne e_i} \le b_t/\log 2$ gives (1).
  - **§4 (`abc` suppression):** $1 + (p-1)U_4(p) = p^5$ is primitive with $\operatorname{rad} \le p(p^5-1)/q^2 < 1.021 p^4$, giving quality $\ge 5/4 - o(1) > 1.24$. Bounded $p \le P$ contribute $O_P(1+L_N)$ to $\sum j_t$ by Euler gain, so rational `abc` bounds $p$ and replaces $\sum j_t$ by $O_{\mathrm{abc}}(1+L_N)$.

### 1.3 `cp243/TWO_SCALES.md` — **SOUND (unconditional under its hypotheses; hypotheses shown impossible by `MOD5.md`)**
- **Independent verification:**
  - $3s_t/8 \le W_t \le s_t/2$ and $\omega(a_t) \le 2W_t$ hold unconditionally on every date (including bad dates, keeping the bad-date contribution to (1) bounded by $2\cdot o(1)=o(1)$).
  - Note on roughness: on good dates ($a_{t-1},\dots,a_{t+2}$ coprime to $30$, exponents in $\{2,4\}$), any nonfailing quadratic copy $|\log(q/p)| < 1/200$ automatically forces $p, q > 398 > 100$ (since $p \ne q$ are odd primes, so $|p-q| \ge 2$), making `CAPACITY §2` applicable without needing primes $>100$ in the definition of good dates.
  - Exact identities $4B'=3A-U-2V_2+E_2$, $2A'=3B-2V_4+E_4$, and $W'-W=(B'-2U)/6 + E_2/3 + E_4/2 - 2V_2/3 - V_4$ check identically. On good dates $W' \ge W/3$, so $(\log(W/W'))_+ \le (W-W')/W' \le F/(6W') + 3(V_2+V_4)/W$. Telescoping $\log W_N - \log W_0 = O(\log(2+L_N)) = o(N)$ gives $\frac{1}{N}\sum |\log(W'/W)| \to 0$, hence $W'/W \to_P 1$, and nonnegativity of $(B'-2U+F)/(6W), E_2/(3W), E_4/(2W)$ gives $E_2+E_4 = o_P(W)$ and $2U = B' + o_P(W)$.
  - In §3, $v_{t+1}(q) - v_t(p) = \log(e_i/n_i) + o_P(1)$ uniformly over nonfailing retained copies (avoiding any fixed prime cutoff with probability $1-o(1)$ by $L_N=o(N)$ and using $g_t \le \log(1+L_t)$). Both translation equations $\mu_A = T_{\log(4/3)}\mu_B$ and $\mu_A = \frac{1}{3}\mu_B + \frac{2}{3}T_{\log(3/2)}\mu_B$ hold for all $f \in C_c(\mathbb{R})$. Strict convexity on the unit circle kills $\widehat{\mu}_B$ on $(-\frac{2\pi}{\log(3/2)}, \frac{2\pi}{\log(3/2)}) \setminus \{0\}$, hence $\mu_A = \mu_B = 0$ on $\mathbb{R}$. Exponential moment $\int e^v d(\mu_{A,t}+\mu_{B,t}) \le 1/2 \le 1$ kills mass at $+\infty$, proving (1).

### 1.4 `cp243/MOD5.md` — **SOUND (unconditional)**
- **Independent verification:**
  - On a good update ($a_{t-1},\dots,a_{t+2}$ coprime to $30$, exponents in $\{2,4\}$): every quadratic input $p$ at $t$ comes from a quartic at $t-1$, so $p \equiv 1 \pmod 5$ and $U_2(p) \equiv 3 \pmod 5$; every quartic output $q$ at $t+1$ satisfies $q \in \{2,3,4\} \pmod 5$.
  - Modulo $5$, the only $2$-factor product giving $3$ is $(2,4)$; any $3$-factor product giving $3$ with a factor $4$ must be $(3,4,4)$ (contributing $1$ copy at residue $3$ and $2$ copies at residue $4$).
  - Nonfailing copies from $2$-factor quadratic rows ($2U - F_2$ of them) land at distinct quartic targets, so $D = B' - 2U + F_2 \ge 0$ counts quartic targets without a nonfailing $2$-factor copy. Since $2$-factor rows never hit residue $3$, at most $D$ quartic targets are $3 \pmod 5$ ($\le 4D$ copies).
  - At least $U - F_2$ distinct quartic targets are $4 \pmod 5$, requiring $\ge 4(U-F_2)$ copies, while supplies of residue $4$ come from: $0$ ($n_i=1$), $U$ ($n_i=2$), $\le 8D$ ($n_i=3$), and $\le 4E_2$ ($n_i \ge 4$). Thus $4(U-F_2) \le U + 8D + 4E_2$, so $3B' \le 6U + 3D \le 8F_2 + 19D + 8E_2$.
  - Substituting into $W'-W = D/6 + E_2/3 + E_4/2 - F_2/6 - 2V_2/3 - V_4$ yields (3) with explicit constants $c = 1/38$ and $K = 1$:
    $$W' - W \ge \frac{1}{38} B' - \frac{9}{38} F_2 - \frac{2}{3} V_2 - V_4.$$
  - Telescoping via $\log(W'/W) \ge (W'-W)/W'$, bounding dates with $W' > 2W$ by $\frac{1}{\log 2}\sum (\log(W'/W))_+ = \frac{1}{\log 2}(\log W_N - \log W_0 + \sum (\log(W/W'))_+)$, using $1 \le 8B'/W' + \frac{3}{2}B/W$ when $W' \le 2W$ (good dates), and absorbing the endpoint terms $B_0/W_0 \le 2/3$ and $-\log W_0 \le \log 2$ yields the **sharp direct-charge bound**:
    $$N \ll 1 + \log(2 + L_N) + \sum_{t<N}\left(h_t + v_t + \mathbf{1}_{\mathrm{good}}(t)\frac{F_2(t)}{W_{t+1}}\right).$$
  - **Refutation of `TWO_SCALES.md` hypotheses:** Under Assumptions (1)–(3) of `TWO_SCALES.md` and $L_N = o(N)$, $\sum h_t = o(N)$, $\sum v_t = o(N)$, $\sum \mathbf{1}_{\mathrm{good}} F_2/W' \le \frac{8}{3}\sum_{\mathrm{good}} F/s_{t+1} = o(N)$, and $\log(2+L_N) = o(N)$, giving $N \ll o(N)$, contradiction. Moreover, applying `SPREAD` (2) to $F_2/s_{t+1}$ recovers (1) of `MOD5.md`.
  - **Audit remark (useful for Phase 2):** Because $L_N = O_n(N \log N)$ on **every** orbit of a fixed seed $n > 1$, $\log(2+L_N) = O_n(\log N) = o(N)$ unconditionally. Hence on every fixed-seed orbit, $\sum_{t<N}(h_t + v_t + \mathbf{1}_{\mathrm{good}} F_2/W') \gg N$ without any slow-growth hypothesis.

### 1.5 `cp243/POWERS.md` — **SOUND (unconditional)**
- **Independent verification:**
  - **Monomial counting (1):** $q^k \mid U_{e_i}(p_i) \implies p_i^{d_i} \equiv 1 \pmod{q^k}$ for $d_i = e_i+1$. For $(a_i) \in \mathbb{N}_0^I$ with $\sum a_i r_i \le k$, $M(a) = \prod p_i^{a_i}$ is odd, satisfies $\log M(a) \le k(\log q + \delta) < \log(2q^k)$, and $M(a)^D \equiv 1 \pmod{q^k}$. Parity + unique factorization give injectivity into the cyclic group $(\mathbb{Z}/q^k\mathbb{Z})^\times$, whose $D$-torsion has size $\le D$. Note: the proof needs only $\log p_i \le r_i(\log q + \delta)$ (not $r_i = n_i/e_i$); when $r_i = n_i/e_i$, $|\log p_i - r_i \log q| \le \delta r_i$ is identical to `SPREAD` (2)'s condition $|\log q - (e_i/n_i)\log p_i| \le \delta$.
  - **Prime quartic outputs:** If $r = G(p)$ is prime ($p > 100$), the 4 roots of $G(x) \equiv 0 \pmod r$ in $[1, r)$ are exactly $p, p^2, p^3, p^4$, only $p$ prime, forcing any second supplier $z$ of $r$ to satisfy $z > r$ (incompatible with a passing $n(z)=3$ row, which satisfies $\log z < \frac{3}{4}\log r + \frac{3}{800} < \log r$). Also $(p^2 - p + 1) \mid F(G(p)) = F(r)$ identically (since $G(\zeta_6) = \zeta_6 - 1 = \zeta_6^2$ is a primitive cube root of unity). Passing copies in $F(r)$ force $n(r) \ge 4$ (as $\frac{8}{3}\log p - \frac{1}{200} > 2\log p$) and $2 = 8h/n(r) \implies 4 \mid n(r)$ for fixed $n(r)$ with unbounded $p$.

---

## 2. Group 2 — `cp244` (`EXPANSION.md` and `FRONTIER.md`)

### 2.1 `cp244/EXPANSION.md` — **SOUND (conditional on rational `sharp_higher_abc`)**
- **External input check:** Verified against `openai/math` commit `d8a83e95f278` (`lean/ComparatorChallenges/SharpHigherABC.lean`) and Andrew Sutherland's report (`math.mit.edu/~drew/abc/`). Specializing `sharp_higher_abc` to $n = m+1 \ge 2$, $b=1$, $u=1$, $F=E=\mathbb{Q}$ gives nonzero homogeneous $P_{m,\varepsilon} \in \mathbb{Q}[T_0,\dots,T_m]$ ($P_{1,\varepsilon}=1$ for $m=1$) and $C_{m,\varepsilon}$ such that every nonzero zero-sum tuple $a \in \mathbb{Q}^{m+2}$ with $P_{m,\varepsilon}(a_0,\dots,a_m) \ne 0$ satisfies $\operatorname{tupleHeight}(a) \le (1+\varepsilon)\operatorname{radical}(a) + C'_{m,\varepsilon}$ (`charge ℚ ℚ = 0`, `cost 1 ℚ` constant).
- **Independent verification of the application:**
  - For $B_0=1, B_j = \prod_{r\le j} Z_r$ ($Z_r > 1$), the tuple $(1, B_1-B_0, \dots, B_m-B_{m-1}, -B_m)$ sums to $0$, has all nonzero integer entries, projective height $\log B_m$, and radical $\log\operatorname{rad}(\prod_j Z_j(Z_j-1))$ because $a_0=1$ has valuation $0$ at every prime.
  - Homogeneity ensures $P_{m,\varepsilon}(1, T_1, \dots, T_m) \ne 0$. The map $(Z_1,\dots,Z_m) \mapsto (B_1-B_0, \dots, B_m-B_{m-1})$ maps $(1,\infty)^m$ bijectively onto $(0,\infty)^m$ with rational inverse $Z_j = (1+\sum_{r\le j}T_r)/(1+\sum_{r<j}T_r)$, so the substituted polynomial $Q_I$ is nonzero. Multiplying over all $2^k-1$ nonempty subsets $I \subseteq [k]$ yields a nonzero $P \in \mathbb{Q}[Z_1,\dots,Z_k]$.
  - Substituting $Z_i = X_i = p_i^{e_i+1}$ gives $\operatorname{radical} \le 2\sum_{i\in I} x_i + R(I)$ and height $\sum_{i\in I}(e_i+1)x_i$. Dividing by $1+\varepsilon$ and using $(e_i+1)/e_i \le 3/2$ gives the $R(I)$ bound in (1).
  - Under the hypotheses ($a,\sigma(a)$ odd squares; $\sigma(a),\sigma^{[2]}(a)$ coprime to $3$), every $q \in Q(I)$ has $f_q \ge 2$ and every $q \in Q(I_2)$ has $q \equiv 1 \pmod 3$, forcing $f_q \ge 4$. Hence $D(I) \ge 2R(I) + 2R(I_2)$, yielding $c_2 = 2$ and $c_e = 2 - 2/e \ge 3/2$ ($e \ge 4$ even) with $\varepsilon = \eta/10$.
  - Outside log mass formula and all three bullets in §3 (concentration $> 2/3+\delta$, leading-log linear relation from the two largest terms of $P(X)=0$, and $O_{K,\rho}(\log(2H_*))$ bound on expanding steps of size $\le K$ using canonical ordering or symmetricized $P$) verify completely.

### 2.2 `cp244/FRONTIER.md` — **INCOMPLETE PROPOSAL (exact remaining obligations)**
`FRONTIER.md` correctly labels its stationary extension of `EXPANSION.md` as an unfinished proposal. Auditing each step identifies five precise obligations:
- **F1 (Closure of finite-exponent atoms when $M_\infty = 0$ — actually works):** At any receiving atom $q_j$ of finite exponent $f_j < \infty$, every supplier carries mass $\ge z'_j/f_j$, so all $\le f_j$ suppliers appear at bounded ranks and $z'_j = \sum_i \mathrm{edge}_{ij}$ with no Fatou loss. On the sending side, $\sum_j \mathrm{edge}_{ij} \le z_i$ by Fatou/MCT. Hence **assuming** $M_\infty = 0$ a.s. (no atoms with infinite exponent), $M_{\mathrm{fin}}(t+1) \le M_{\mathrm{fin}}(t)$ a.s., and stationarity forces equality a.s. and **zero leakage from finite-exponent atoms to dust**.
- **F2 (Eliminating tail primes in $D(I)$ under zero leakage — actually works via $R$):** Although outside high exponents $f_q$ could inflate $D(I) - D_{\mathrm{atom}}(I)$ at tiny primes $q \in Q(I) \setminus \Gamma(I)$, bypassing $D(I)$ and bounding $D_{\Gamma_0}(I) \ge 2R_{\Gamma_0}(I) + 2R_{\Gamma_0}(I_2)$ directly for large finite $\Gamma_0 \subset \Gamma(I)$ bounds the tail error $R(I) - R_{\Gamma_0}(I) \le \sum_{i\in I}\sum_{q \notin \Gamma_0} m_{iq}\log q$, which vanishes under zero leakage. Together with $\mathbb{Q}$-linear independence of $(z_i)_{i\in I}$ (ruling out any leading-log relation from $P_{k,\eta}(X)=0$), this proves $\sum_{i\in I} c_{e_i} z_i \le \sum_{j \in \Gamma(I)} z'_j$ on a closed zero-leakage finite-exponent component.
- **F3 (OPEN — Infinite-exponent atoms $M_\infty > 0$):** Uncontrolled flux between $M_\infty$, $M_{\mathrm{fin}}$, and dust breaks the stationarity closure in F1.
- **F4 (OPEN — Low rational rank of atomic masses):** Even with F1–F2 proved, $\sum_{i\in I} c_{e_i} z_i \le M_{\mathrm{fin}}$ only bounds the mass of any $\mathbb{Q}$-linearly independent subset by $\frac{2}{3} M_{\mathrm{fin}}$; it leaves open that all atomic masses are rationally proportional (e.g., $\mathbb{Q}$-rank $1$), which does not imply a 1-dimensional curve of integral points.
- **F5 (OPEN — All-diffuse regime $M_{\mathrm{dust}} = 1$):** When no individual prime carries positive fraction of $L_t$, fixed-$k$ `EXPANSION` is completely silent.

---

## 3. Group 3 — `cp242` and `cp240` (Curve Descent, Terminal Bound, Stationary Return, High Input)

### 3.1 `cp242/MORSE.md` — **SOUND (unconditional; uses Alvanos–Bilu–Poulakis Thm 1.2)**
- **Independent verification:**
  - Checked `Alvanos, Bilu & Poulakis (2009), Theorem 1.2` (`arXiv:0907.2097`): over $\mathbb{Q}$ (ring $\mathbb{Z}$), an irreducible affine curve with infinitely many integral points is geometrically irreducible, has genus $0$, and has $s \in \{1, 2\}$ points at infinity (either one $\mathbb{Q}$-rational point or two conjugate points over a real quadratic field).
  - Monodromy of $U_e$ ($e \ge 4$ even): numerator of $U_e'$ is $N(x) = e x^{e+1} - (e+1)x^e + 1$ with $N'(x) = e(e+1)x^{e-1}(x-1)$ and $N(0)=1$, so $U_e$ has $e-1$ simple critical points with distinct critical values $U_e(a) = (e+1)/(e+1-ea)$ (injective Möbius function of $a$). Transitive + generated by transpositions $\implies S_e$; inertia at $\infty$ is an $e$-cycle.
  - Subset covers ($1 < n < e$): for $2 \le n \le e-2$ and $e \ge 6$, orbits of an $e$-cycle on $n$-subsets number $\ge \binom{e}{2}/e = (e-1)/2 > 2 \ge s_Y$. For $e=4, n=2$, the two orbits (adjacent/opposite pairs) have ramification indices $4 \ne 2$ over $\infty$, which cannot be swapped by $\operatorname{Gal}(\bar{\mathbb{Q}}/\mathbb{Q})$, excluding the two-conjugate-pole case. For $n=e-1$, ordered distinct pairs have $e-1 \ge 3 > s_X$ infinite places.
  - Pullback Riemann–Hurwitz ($n=e$): $\operatorname{Ram}_{\mathrm{fin}}(\pi) = 2e-2-es_Y+s_X$, while over each critical value a local ramification index $j$ of $R$ contributes $r(j) = j \bmod 2 \ge j - 2(j-1)$ (exact for $j=1,2$, strict for $j\ge 3$). Using $\operatorname{Ram}_{\mathrm{fin}}(R) = k + s_Y - 2$ gives $2e-2-es_Y+s_X \ge (e-3)k - 2s_Y + 4$. This kills $s_Y=2$ ($0 \ge k \ge 1$) and for $s_Y=1$ gives $(e-3)(k-1) \le 1$, forcing $k=1$ for $e \ge 6$ and $k \in \{1,2\}$ for $e=4$. For $e=4, k=2$, equality forces the unique rational finite branch value of the quadratic $R \in \mathbb{Q}[t]$ to be a critical value $(5)/(5-4a)$ of $U_4$, impossible since $4x^3+3x^2+2x+1$ has no rational root.
  - Second supplier (§2): $P \notin \mathbb{Q}(Y)$ forces $s_Y=1, \mathbb{Q}(Y)=\mathbb{Q}(Q), U_e(P)=Q$. A second row $U_f(Z)=B(Q)$ with $B(0)=0$ cannot have $Z \in \mathbb{Q}(Q)$ (monicity $\implies Z \in \mathbb{Q}[Q]$, impossible at $Q=0$ since $U_f > 0$ on $\mathbb{R}$). If $f \ge 4$, §1 gives $B(Q)=Q$ and over $Y_P$ (where $\deg Q = e > 1$) forces $Z \in \mathbb{Q}(P)$ and symmetrically $P \in \mathbb{Q}(Z)$, giving $e=f$ and $P=Z$ on positive samples, contradiction. If $f=2$, over $Y_{Q,Z}$ (where $\deg Q = 2 > 1$), §1 forces $P \in \mathbb{Q}(Q,Z)$, contradicting $e \ge 4 > 2$.

### 3.2 `cp242/TERMINAL.md` — **SOUND (main unconditional; §5 para 3 conditional on `HIGH_INPUT`)**
- **Independent verification:**
  - Actual odd squares coprime to $3$ preclude $2 \to 2$ at dates $0,\dots,b-2$, ensuring every exponent-$2$ coordinate at internal dates $1 \le u \le b-1$ has an incoming supplier of exponent $\ge 4$ (and date $b$ needs no such restriction because all coordinates at dates $2,\dots,b$ are already forced positive on $J \subset C_1(\mathbb{R})_{\mathrm{aff}}$ by incoming rows from dates $\ge 1$).
  - Real lifting (§3): downward induction on $u = b, \dots, 1$ away from the finite set of terminal images of singularities of all $V_{[u,b]}$ proves injectivity of $J \to J_b$ off a finite set (nonquadratics by descent on $C_{u+1}$, quadratics by positivity on $J$ and strict monotonicity of $U_2$ on $(0,\infty)$). A proper continuous map $\mathbb{R} \to \mathbb{R}$ injective off a finite set tends to opposite ends and is therefore surjective by IVT. Lifting one fixed point per real affine component of $C_b$ gives $b-2 < A_b$.
  - Constant coordinates (§4): constant sources force constant targets, leaving every date with $\ge 1$ nonconstant coordinate and moving constant factors into positive integer coefficients $c, d$. Centering $U_e(T - 1/e) = T^e + \frac{e+1}{2e} T^{e-2} + \dots$ forces $a^2=1$ in $U_e(aX+b_0)=(d/c)U_e(X)$, and positivity gives $a=1, d=c, b_0=0$, contradiction.
  - **Comparison with `cp240/CURVE_RETURN.md` tightness:** Confirmed! `TERMINAL.md` §5 strictly improves `cp240`: for fixed curve $C \subset \mathbb{A}^w$, tightness of the **maximum individual exponent** $M(a_t) = \max_{p \mid a_t} v_p(a_t)$ alone suffices to give a finite set of terminal exponent lists $f$, a single fixed depth $b > \max_f B(C, f)$, and a union bound over the $b+1$ offsets, forcing visit density to $C$ to tend to $0$ even when width $\omega(a_t)$ and total multiplicity $\Omega(a_t)$ diverge away from $C$.

### 3.3 `cp240/CURVE_RETURN.md` — **SOUND (unconditional; uses ABP Thm 1.2)**
- **Independent verification:**
  - Stationary compactification, countable clopen null removal, and diagonal realization over increasingly rough samples verify that $\mathfrak{p}_I(\omega)$ is a prime ideal with Zariski-dense integral points and nonconstant coordinates.
  - Shift-invariance implies $\{\forall t \le 0, \Omega_t < \infty\} = \{\forall t \in \mathbb{Z}, \Omega_t < \infty\}$ a.s., and monotonicity $d_t \le d_{t+1}$ implies $d_t$ is a.s. constant.
  - Two-pole blocks are excluded path-by-path because morphisms $z \mapsto c z^k$ ($c \in \mathbb{R}^\times, k \ne 0$) map real affine components surjectively, lifting one of two fixed terminal points arbitrarily far back and contradicting $A_0 \ge r - 1$.
  - Single-pole 2-adic valuation step (§4): $S_I = \sum_i e_{ti}\deg_I(p_{ti})$ is date-independent and multiplies by morphism degrees. An even-degree deletion $C_{[t,b]} \to C_{[t+1,b]}$ forces an odd-degree coordinate at date $t$ (else all first-date coordinates are even-degree, positive near both $\pm\infty$, creating infinitely many identified opposite-end fibers by strict monotonicity of $U_e$). Adding date $t-1$ makes that coordinate strictly positive on $\mathbb{R}$ (hence even degree), propagating even deletion degree to all $u \le t$, while the odd degree at $u$ forces $\deg(C_{[u,b]} \to C_{\{u\}})$ odd, giving $v_2(s_u) = v_2(S_{[u,b]}) \ge 1 + v_2(S_{[u+1,b]}) \ge 1 + v_2(s_{u+1})$. Stationarity of finite $v_2(s_u)$ excludes this event with probability $0$. Hence all deletions have odd degree (surjective on $\mathbb{R}$), lifting a fixed point of $C_{\{0\}}$ arbitrarily far back, contradiction.

### 3.4 `cp240/HIGH_INPUT.md` — **SOUND (conditional on `abc` over $\mathbb{Q}$ and fixed real quadratic fields)**
- **Independent verification:**
  - Uses only the $n=2, P=1$ specialization of `SharpHigherABC.lean` over $K = \mathbb{Q}$ and fixed real quadratic fields $K$.
  - One-pole case (§3): clearing denominators makes $z \in \mathbb{Z}$ at nonsingular integral samples; $R(z) = a(z+c)^D + B(z)$ ($\deg B \le D-2$) in $p^{e+1} = (p-1)a(z+c)^D + (1+(p-1)B(z))$ gives height $\ge D\log|z| - \log g - O(1)$ and radical $\le (D-1)\log|z| - \log g + O(\log p + 1)$, with $-(1+\varepsilon)\log g \le -\log g$ favorable and $\log p = o(\log|z|)$ as $e \to \infty$, contradicting `abc` for $D \ge 2$.
  - Two-pole case (§3): conjugation gives $\bar{z} = c/z$ ($c \in \mathbb{Q}^\times$), $z, z^{-1}$ are $S$-units for fixed $S$, $R(z) = \sum_{j=-D}^D a_j z^j$ ($D \ge 1, a_{\pm D} \ne 0$). Setting $X=p^{e+1}, Y=(p-1)a_D z^D, W=X-Y$ with $Z = |\sigma_1(z)| \to \infty$ gives $|\sigma_1(W)| \ll p Z^{D-1}$, $|\sigma_2(W)| \asymp p Z^D$ (so $W \ne 0$), $|N(W)| \ll p^2 Z^{2D-1}$, height $\ge D\log Z - g - O(1)$, and radical $\le (D-1/2)\log Z - g + O(\log p + 1)$, contradicting `abc` for all $D \ge 1$.
  - Incoming rows (§4): adjoining fixed-exponent suppliers yields an integral curve $\widetilde{C}$; §3 forces any diverging-exponent row to be $U_e(p) = q$ on a one-pole curve with parameter $q$. Even exponent of $q$ requires a second supplier $r$; fixed-exponent $r$ is polynomial in $q$ and fails at $q=0$ ($U_f > 0$ on $\mathbb{R}$); second diverging-exponent supplier gives $(r-1)p^d - (p-1)r^h = r-p$ with height $\ge \log q - O(\log(pr))$ and radical $O(\log(pr)) = o(\log q)$, contradicting rational `abc`. Iterating for every fixed depth $k$ gives $\forall t \le 0, \Omega_t < \infty$ a.s. on visits to $(C, f)$, feeding directly into `CURVE_RETURN.md` §1–§2 without global tightness.

---

## 4. Group 4 — `cp241` (`ANGLE.md` and Controls)

### 4.1 `cp241/ANGLE.md` — **SOUND (triple construction & quality unconditional; finiteness conditional on rational `abc`)**
- **Independent verification:**
  - **Eisenstein cancellation (§1):** In $\mathcal{O} = \mathbb{Z}[\frac{1+\sqrt{-3}}{2}]$, $z_x = (2x+1+\rho)/2$ has norm $F(x) = x^2+x+1$, odd and $3$-free. Every prime $q \mid F(x)$ splits as $(q) = \mathfrak{q}_+ \mathfrak{q}_-$ with $\gcd(z_x, \bar{z}_x) = 1$ since $z_x - \bar{z}_x = \rho$. Choosing orientations independently per prime $q$ (fixed across rows), removing rational content $M = \prod_q q^{\min(v_{\mathfrak{q}_+}(W), v_{\mathfrak{q}_-}(W))}$ preserves $\arg(w) = \arg(W)$ and leaves $w = (A+B\rho)/2 \in \mathcal{O}$ of odd, $3$-free norm $N = \prod_q q^{|d_q|}$ with no rational prime divisor.
  - **Bounds, content at $2$, and nonvanishing:** $|\arg(w)| \le \sum |b_i|\arctan(\sqrt{3}/(2x_i+1)) < \sum |b_i|/x_i = \delta < 1/2 < \pi/2 \implies A > 0$. If $d \ne 0$ then $B \ne 0$ (else $w = A/2 \in \mathbb{Z}$ forces $v_{\mathfrak{q}_+} = v_{\mathfrak{q}_-}$, hence $d=0$). From $1 \le |B| \le 2\sqrt{N}\delta/\sqrt{3}$ comes $N \ge \frac{3}{4}\delta^{-2}$. In $A^2 + 3B^2 = 4N$, no odd prime divides $\gcd(A^2, 3B^2)$ ($3 \nmid N$ rules out $3$; odd $p \mid A, B$ would divide $w$ in $\mathcal{O}$), and when $A, B$ are even, $(A/2)^2 + 3(B/2)^2 = N$ odd forces $g = \gcd(A^2, 3B^2) = 4$. Thus $g \in \{1, 4\}$, $N \le c = 4N/g \le 4N$, $c \gg \delta^{-2}$, and $\operatorname{rad}(abc) \le 6|AB|R \le 8\sqrt{3} c R \delta \ll c R \delta$, proving (1) and the `abc` implication (2).
  - **Zero-vector case:** For distinct $x, y$ canceling a common prime $Q$ with bounded weights $i, j$ and large $\min(x,y)$, $d = 0$ forces $w$ to be a unit of $\mathcal{O}$ with $|\arg w| < \pi/3$, hence $w=1$ and $i\arctan(\sqrt{3}/X) = j\arctan(\sqrt{3}/Y)$ (same-sign case; opposite-sign gives positive sum). Expanding gives $iY - jX = O_{i,j}(1/X)$, hence $iY=jX$ for large $\min(x,y)$, and strict monotonicity of $\arctan(t)/t = \int_0^1 (1+t^2s^2)^{-1}ds$ forces $X=Y$, contradiction.
  - **Repaired pattern (3) (§2):** Checked both size orderings ($P>Q$ and $Q>P$) and all independent orientations at $P, Q, D$:
    - $P>Q$ ($b_x=1, b_y=\pm 2$): $|d_Q| = |\pm 1 \pm 4| \in \{3,5\}$ (automatically nonzero!), $|d_D| = |\pm 5 \pm 14| \le 19 \implies \log N \le 5k+19l$.
    - $Q>P$ ($b_x=2, b_y=\pm 1$): $|d_P| = |\pm 4 \pm 1| \in \{3,5\}$ (nonzero!), $|d_D| = |\pm 10 \pm 7| \le 17 \le 19 \implies \log N \le 5k+19l$.
    - Always $\min(\log F(x), \log F(y)) \ge h + 2k + 5l$, so $\log\min(x,y) - (k+l) \ge \frac{1}{2}h + \frac{3}{2}l - O(1) \ge \frac{3}{38}(5k+19l) - O(1) \ge \frac{3}{38}\log N - O(1)$. With $\log c \le \log N + \log 4$ and $\log c \ge 2\log\min(x,y) - O(1)$, $\log\operatorname{rad}(abc) \le \frac{35}{38}\log c + O(1)$, giving unbounded primitive triples of quality $\ge 38/35 - o(1) > 1.08$. Classical rational `abc` then yields finiteness of (3) and vanishing frequency on zero-slope subsequences.
  - **Variable exponents (§3):** Replacing $5, 7$ by $u, v \ge 3$ with $M = \max(u,v) \le C\min(u,v) = Cm$ gives gap $\frac{1}{2}h + (\frac{m}{2}-1)l - O(1)$ vs $\log N \le 5k + 3Ml$; since $\frac{1/2}{5} = \frac{1}{10}$ and $\frac{m/2-1}{3Cm} = \frac{1-2/m}{6C} \ge \frac{1}{18C}$, the ratio is $\ge \min(\frac{1}{10}, \frac{1}{18C})$, giving finiteness of $(x,y,P,Q,D,u,v)$ under rational `abc`.
  - **Comparison with `cp231` and `cp235`:** Accurately targets the exact quadratic pair $F(Q_1)=R_1^2 R_2 R_3^5$, $F(Q_2)=R_1 R_2^2 R_3^7$ of `cp231/BARRIER_AND_SLOPE.md` §1.2 and `cp235/SWITCH.md`. Does not invalidate the symbolic modular/leading-size checks of `cp231` or `cp235/SWITCH.md`; rather, it conditionally rules out their large arithmetic realization using rational `abc`.
  - **Finite experiment (`test_rotation.py`, `RESULT.json`):** Verified exact code logic (including `sign = -1 if (p-r)%q==0 else 1`, norm scaling, sine check, and 12 cone rays). Serves as finite sanity evidence only ($5 \le p, r \le 20000$, 108,510 incidences).

---

## 5. Reconciliation with Prior Rechecks and Context

After completing the blind derivations above, we compared them with `cp241/RECHECK.md`, `cp241/NEON_AUDIT.md`, `cp244/FRONTIER.md`, `checkpoints/cp239.json`, `cp239_draft/GEMINI_CONTINUATION_SUMMARY.md`, and `cp239_draft/AUDIT_239_GEMINI.md`:
- Every point flagged in `cp241/RECHECK.md` and `cp241/NEON_AUDIT.md` (two real conjugate poles in ABP Thm 1.2, oddness of $C_{[u,b]} \to C_{\{u\}}$, independent split-prime orientations, $g \in \{1,4\}$, variable exponents) agrees completely with our independent derivation.
- No disagreement with `checkpoints/cp239.json` receipts: six auxiliary Comparator-accepted logs exist (`cp238` uniform superpolynomial growth is separately sealed; `Q6` local log and unfinished `Z2 Part C` log carry no protected receipt).
- **Proceeding to Phase 2 (Solver Mode):** All `cp240`–`cp244` deductions stand intact as verified paper prerequisites (with their conditional vs. unconditional boundaries strictly preserved). Next, we begin autonomous solver research toward unconditional exponential growth ($\liminf_{T\to\infty} L_T / T > 0$), starting with the direct far-transfer term $F_2/W'$ in `cp243/MOD5.md` §3 and the two-factor quadratic mechanism.
