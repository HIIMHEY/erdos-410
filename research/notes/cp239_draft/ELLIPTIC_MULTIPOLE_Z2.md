# Height-Free Elliptic Stopping, Multi-Pole Z2, 2-Pole Laurent Stopping, and Low-Degree Polynomial Obstructions

New solo paper proofs extending [Z2_TOTAL_AND_CURVES.md](Z2_TOTAL_AND_CURVES.md), [CLUSTERS.md](CLUSTERS.md) (Z1), and [JET_STOP.md](JET_STOP.md) (Z2). Supporting exact symbolic verifications are recorded in [verify_elliptic_and_q6.py](../../experiments/cp239_gemini/verify_elliptic_and_q6.py) ([ELLIPTIC_Q6_RESULT.json](../../experiments/cp239_gemini/ELLIPTIC_Q6_RESULT.json)). The complete multi-step Z2 Part C stopping engine is separately Comparator-verified in Z2PartCStopping.lean (local archive).

---

## 1. Hardened Archimedean Curve-Z1 for Single-Pole Elliptic Curves (Uniform in $\tau$ and $|\kappa|$)

We first close two boundary subtleties in Theorem 7 of [Z2_TOTAL_AND_CURVES.md](Z2_TOTAL_AND_CURVES.md) — arbitrary leading modulus $|\kappa| \in (0, \infty)$ under Galois conjugates and the initial boundary clearance $a_0 \ge 2$ on the degenerating cylinder $L > 10$ — making the archimedean Curve-Z1 bound completely unconditional over all $\tau \in \mathcal{M}_1$ and all $|\kappa| > 0$.

**Theorem 1 (Hardened Archimedean Curve-Z1 on $E_\tau$).** *Let $E_\tau = \mathbb{C} / (\mathbb{Z} + \tau \mathbb{Z})$ with $\tau$ in the standard fundamental domain ($|\operatorname{Re}\tau| \le 1/2$, $|\tau| \ge 1$, $L = \operatorname{Im}\tau \ge \sqrt{3}/2$), and let $P_{ti} \in \mathbb{C}(E_\tau)^\times$ ($0 \le t \le N$) be an exact array with unique pole $[0]$, slot sum $s \le S$ ($S \ge 2$), and uniform leading normalization $P_{ti}(z) = \kappa^{d_{ti}} z^{-d_{ti}}(1 + O(z))$ as $z \to 0$ for any $\kappa \in \mathbb{C}^\times$ (arbitrary $|\kappa| > 0$). Put $J = \lceil 100 S^3 \log(2S) \rceil$. After discarding a suffix containing $(3 S + 5) J$ disjoint connected intervals, for every $z_0 \in E_\tau \setminus \{[0]\}$ and any two retained functions $f, g$:*
\[
 |f(z_0)| \le 1 \quad \Longrightarrow \quad \log |g(z_0)| \le C S^3 \log(2 S (N + 1)),
\]
*with an absolute constant $C$ completely independent of $\tau$, $\kappa$, and coefficient heights.*

### Proof of the $|\kappa|$-Invariant Pre-Pass and Boundary Clearance
Write every $P_{ti}$ in theta-function form using zeros $z_r = x_r + i y_r$ ($y_r \in [0, L)$, $\sum z_r = n_0 + m_0 \tau$):
\[
 P_{ti}(z) = \kappa^{d_{ti}} \bigl(\pi \theta_1'(0, q)\bigr)^{d_{ti}}
 \frac{e^{-2\pi i m_0 z} \prod_{r=1}^{d_{ti}} \theta_1(\pi(z - z_r), q)}
      {\theta_1(\pi z, q)^{d_{ti}} \prod_{r=1}^{d_{ti}} \theta_1(-\pi z_r, q)}.
\]
1. **Uniform holomorphic factor on $D(0, 1/4)$.** On the pole disc $D(0, 1/4)$, factor out the $k_{ti}$ zeros $z_r \in D(0, 1/2)$:
   \[
    P_{ti}(z) = \kappa^{d_{ti}} z^{-d_{ti}} \prod_{z_r \in D(0, 1/2)} \left(1 - \frac{z}{z_r}\right) \cdot \Psi_{ti}(z),
   \]
   where $\Psi_{ti}$ is holomorphic and nonvanishing on $D(0, 1/2)$ with $\Psi_{ti}(0) = 1$. Since $0 \le m_0 / d_{ti} \le 1$, $|e^{-2\pi i m_0 z}|^{1/d_{ti}} = e^{2\pi (m_0/d_{ti}) \operatorname{Im} z} \in [e^{-\pi/2}, e^{\pi/2}]$ on $|z| \le 1/4$, and every zero $z_r \notin D(0, 1/2)$ has $\operatorname{dist}_{E_\tau}(z, z_r) \ge 1/4$ and $\operatorname{dist}_{E_\tau}(0, z_r) \ge 1/2$, giving $\bigl|\frac{1}{d_{ti}} \log|\Psi_{ti}(z)|\bigr| \le 10$ uniformly in $\tau, \kappa, d_{ti}, z \in D(0, 1/4)$.
2. **Rescaled monic polynomial in $\tilde{w} = \kappa / z$.** Setting $w = 1/z$, $w_r = 1/z_r$, $\tilde{w} = \kappa w$, and $\tilde{w}_r = \kappa w_r$, notice $z^{-d} \prod_{r=1}^k (1 - z / z_r) = w^{d-k} \prod_{r=1}^k (w - w_r)$. Thus on $|\tilde{w}| \ge 4|\kappa|$ ($|z| \le 1/4$),
   \[
    \frac{1}{d_{ti}} \log |P_{ti}(\kappa/\tilde{w})| = \frac{1}{d_{ti}} \log |\widetilde{Q}_{ti}(\tilde{w})| + O(10),
    \qquad \widetilde{Q}_{ti}(\tilde{w}) := \tilde{w}^{d_{ti} - k_{ti}} \prod_{|w_r| > 2} (\tilde{w} - \tilde{w}_r).
   \]
   Treat the closed disc $\Delta_0 := \{|\tilde{w}| \le 4|\kappa|\}$ as a single root-cluster of multiplicity $d_{ti} - k_{ti}$, and run Z1's nested single-linkage clustering (using $S J$ intervals) on $\{\Delta_0\} \cup \{\tilde{w}_r : |\tilde{w}_r| > 4|\kappa|\}$, splitting only along annuli inside $|\tilde{w}| > 4|\kappa|$ where $|P_{ti}| > 2$ for all retained $(t, i)$. Let $C$ be the minimal separated cluster containing $\Delta_0$, with outer radius $R_C \ge 4|\kappa|$.
   - **Subcase 1 ($C = \Delta_0$):** Every external cluster $C_a$ is separated from $\Delta_0$ by an annulus where $|P_{ti}| > 2$, synchronizing both its root fraction and its distance to $0$ up to factor $2$, and synchronizing the root fraction inside $\Delta_0$. Evaluating the exact Jensen average at $|z| = 1/4$ (and on the waist circles $y = 1$ and $y = L - 1$ when $L > 10$, where all $L$ and $y_r$ terms cancel identically in the theta product!) yields
     \[
      \Phi_{ti}(1) = \log|\kappa| + \frac{1}{d_{ti}}\sum_{z_r \in D(0, 1/2)} \log\frac{1}{|z_r|} + O(1),
      \qquad \Phi_{ti}(L - 1) = \Phi_{ti}(1) + O(1),
     \]
     so $|\Phi_{ti}(y_1) - \Phi_{t'j}(y_2)| \le 25$ for all retained $(t, i), (t', j)$ and all $y_1, y_2 \in \{1, L - 1\}$.
   - **Subcase 2 ($C \supsetneq \Delta_0$):** Since $C$ failed to split down to $\Delta_0$, Z1's cluster bound gives a witness $(t', i')$ with $\frac{1}{d_{t', i'}} \log|P_{t', i'}| \le C_0 S^2 \log(2S(N+1))$ on the outer circle $|\tilde{w}| = 2 R_C$. Because every external cluster $C_a$ and the total root fraction in $C$ are synchronized across all retained $(t, i)$, the same bound holds on $|\tilde{w}| = 2 R_C$ for **every** retained $(t, i)$. By monotonicity of the Jensen average in $r \in [4|\kappa|, 2 R_C]$ (and the Maximum Modulus Principle on $E_\tau \setminus D(0, 1/4)$ for $L \le 10$, or convexity of $\Phi_{ti}(y)$ on $[1, L - 1]$ for $L > 10$), we immediately obtain $\log|g(z_0)| \le C S^3 \log(2 S (N + 1))$ on the entire complement $E_\tau \setminus D(0, 1/4)$ without needing vertical descent at all!
3. **Stage-$0$ boundary clearance for $L > 10$ (Subcase 1).** Set $M_0 := 100 + 2\log(10 S (N + 1))$, $M_k := (2 + 4(S + 2 - k)) M_0$ ($k = 0, \dots, S + 2$), and $M_{\mathrm{init}} := M_0^{\mathrm{top}} + 50 = (4 S + 10) M_0 + 50$.
   - If $\min_{t, i} \Phi_{ti}(1) \le M_{\mathrm{init}}$, then Subcase 1 gives $\Phi_{ti}(1), \Phi_{ti}(L - 1) \le M_{\mathrm{init}} + 25$ for **every** retained $(t, i)$, and convexity immediately bounds $\Phi_{ti}(y) \le M_{\mathrm{init}} + 25$ on all of $[1, L - 1]$ — termination at stage $0$!
   - Otherwise $\Phi_{ti}(1), \Phi_{ti}(L - 1) > M_0^{\mathrm{top}} + 50$ for every retained $(t, i)$. Since $|\Phi'_{ti}(y)| \le 2\pi$, on all of $[1, 2] \cup [L - 2, L - 1]$ we have $\Phi_{ti}(y) > M_0^{\mathrm{top}}$, so $[1, 2] \cup [L - 2, L - 1] \subseteq V_0^{\mathrm{trop}}$. Hence $a_0 \ge 2$ and $b_0 \le L - 2$, guaranteeing that the trimmed complement endpoints $a_k^* := \sup([1, a_k] \setminus \bigcup B_\ell)$ and $b_k^* := \inf([b_k, L - 1] \setminus \bigcup B_\ell)$ satisfy $a_k^* \in (1, a_k]$, $b_k^* \in [b_k, L - 1)$, $h'(a_k^*) = 0$, $h'(b_k^*) = 0$, and $a_{k+1} - a_k \ge (2 M_0 - 27)/(4\pi) > 10$, ensuring strict containment $\widehat{W}_{k+1} \subsetneq \widehat{W}_k$ and strict descent $S_0(\widehat{W}_{k+1}) \le S_0(\widehat{W}_k) - 1$ at every non-terminating stage. $\blacksquare$

---

## 2. Theorem Z2-Elliptic: Height-Free, Moduli-Uniform Stopping on All Real Single-Pole Elliptic Curves

**Theorem 2 (Z2-Elliptic).** *There is an absolute constant $K_1 \ge 100$ with the following property. Let $E : y^2 = x^3 + A x + B$ ($A, B \in \mathbb{R}$, $4 A^3 + 27 B^2 \ne 0$) be any real elliptic curve, with origin $O = \infty$ and local uniformizer $\pi = -x/y$ at $O$. Let $P_{ti} \in \mathbb{R}[E] = \mathbb{R}[x, y]/(y^2 - x^3 - A x - B)$ ($0 \le t \le N$) be any exact array of nonconstant regular functions on $E \setminus \{O\}$ with pole orders $d_{ti} = \omega_O(P_{ti}) \ge 2$, slot sum $s = \sum_i e_{ti} d_{ti} \le S$ ($S \ge 2$), source exponents $e_{ti} \ge 2$, and uniform positive leading normalization $P_{ti} = \kappa^{d_{ti}} \pi^{-d_{ti}}(1 + O(\pi))$ ($\kappa > 0$). Then*
\[
 N \;\le\; (K_1 S^{10})^{2 S} \;=\; S^{O(S)},
\]
*completely independent of $A, B$, $j(E)$, $\kappa$, and the heights or magnitudes of the coefficients of $P_{ti}$.*

### Proof
Rescaling $(x, y) \mapsto (\kappa^2 x, \kappa^3 y)$ (replacing $A, B$ by $\kappa^{-4} A, \kappa^{-6} B$) normalizes $\kappa = 1$ with zero loss of generality.

**Step 1 (Number-field case).** Assume $A, B \in K \subset \mathbb{R}$ and all $P_{ti} \in K[E]$ for a real number field $K \subset \mathbb{R}$ (working embedding $\sigma_0 : K \hookrightarrow \mathbb{R}$). Fix the minimum source degree $m = \min_{t < N, i} d_{ti} \ge 2$ and a marked source $f$ of degree $m$, and let $z := f^{1/m} = \pi^{-1}(1 + O(\pi)) \in K((\pi))$.
1. **Curve-Z1 at every place of $K$:**
   - At every finite place $v$ of $K$ (including places of bad reduction, since $E_{\mathbb{C}_v}$ is smooth projective with $b_1(E_v^{\mathrm{an}}) \le 1$ and $\pi$ is a $K$-rational local uniformizer with $|P_{ti} \pi^{d_{ti}}|_v = 1$ on $D^*(O, \varepsilon_v)$), Theorem 3 of [Z2_TOTAL_AND_CURVES.md](Z2_TOTAL_AND_CURVES.md) yields $B_v = 1$ after $(S + 4) J$ connected intervals.
   - At every archimedean place $\sigma : K \hookrightarrow \mathbb{C}$, $E^\sigma(\mathbb{C}) \cong E_{\tau_\sigma}$ with $\pi^\sigma(z) = c_\sigma z + O(z^2)$, so $P_{ti}^\sigma(z) = c_\sigma^{-d_{ti}} z^{-d_{ti}}(1 + O(z))$ satisfies Theorem 1 with $\kappa_\sigma = c_\sigma^{-1} \in \mathbb{C}^\times$, yielding $\log B_\sigma \le C S^3 \log(2 S (N + 1))$ uniformly in $\tau_\sigma$ and $|\kappa_\sigma|$ after $(3 S + 5) J$ connected intervals.
2. **Part A ($j = 1, \dots, m - 1$):** Since $f : E \setminus \{O\} \to \mathbb{A}^1$ is finite of degree $m$ and totally ramified at $O$, for $H = P_i^m - f^{d_i} \in K[E]$ the norm $N_{K(E)/K(f)}(H)(v) = \prod_{f(x) = v} H(x) \in K[v]$ has degree $m d_i - j$ and leading coefficient $(-1)^{(m-1)j}(m d_i a_i)^m$ (verified symbolically in [ELLIPTIC_Q6_RESULT.json](../../experiments/cp239_gemini/ELLIPTIC_Q6_RESULT.json)). By Gauss norm / Cauchy's inequality, $m d_i a_i \in \mathcal{O}_K$ with $\log |\sigma(m d_i a_i)| \le C' S^4 \log(2 S (N + 1))$ at every $\sigma : K \hookrightarrow \mathbb{C}$. Backward contraction across $O(S^8 \log(2 S (N + 1)))$ connected intervals forces all $a_i^{(j)} = 0$ ($1 \le j \le m - 1$).
3. **Part B (Liouville vanishing and trace bound):** Write $Z_i = P_i^{m/d_i} = f + c_i + \sum_{j=1}^{m-1} c_{i, j} z^{-j} + v_i f^{-1} + O(z^{-m-1}) \in K((z^{-1})) \subset \mathbb{R}((z^{-1}))$.
   - At every marked slot ($d_i = m$), $P_i - f \in K[E]$ has no pole outside $O$ and is $O(1)$ at $O$, hence is **constant** by Liouville's theorem on $E$; thus **$v_i = 0$ at every mark**.
   - The trace average $T_i(v) := \frac{1}{m} \operatorname{Tr}_{K(E)/K(f)}(P_i^m)(v) \in K[v]$ has degree $d_i$ and exact top coefficients $[v^{d_i}] T_i = 1$, $[v^{d_i - 1}] T_i = d_i c_i$, and $[v^{d_i - 2}] T_i = d_i v_i + \binom{d_i}{2} c_i^2$, because averaging over the $m$ branches $z = \zeta_m^r v^{1/m}$ cancels all intermediate $c_{i, j} z^{-j}$ identically (verified symbolically on $y^2 = x^3 - x + 1$ for $m = 2, d \in \{3, 4, 5\}$ and $m = 3, d = 7$ in [ELLIPTIC_Q6_RESULT.json](../../experiments/cp239_gemini/ELLIPTIC_Q6_RESULT.json)). Since $|T_i(v)| \le B_{\sigma_0}^m$ on $|v| \le 1$, Cauchy's inequality gives $|c_i| \le B_{\sigma_0}^m$ and $|v_i| \le B_{\sigma_0}^{2 m}$.
4. **Part C (Formal Laurent variance-reset stopping):** In $\mathbb{R}((z^{-1}))$, the exact identity $U_{e_i}(Z_i^{d_i/m})^{m/(e_i d_i)} = \prod_j Z'_j{}^{w_{ij}}$ yields $v_i = (B_t v_{t+1})_i - \frac{1}{2} \operatorname{Var}_i(c_{t+1}) - \lambda_{e_i, d_i/m}$ identically (verified symbolically across 10 elliptic $(m, d, e)$ cases), with $\lambda_{e, 1} = (e+1)/(2e^2) \ge 1/(2S)$ at marks. By our Comparator-verified theorem Audit239.z2PartCStopping (local archive), the number of marked connected intervals after the first mark is bounded by $2 S^3 \log(4 S^3 B_{\sigma_0}^{4 m}) \le C'' S^8 \log(2 S (N + 1))$.

Hence the total number of disjoint marked connected intervals satisfies $M(N) \le C_0 S^8 \log(2 S (N + 1))$ uniformly over all $E / K$.

**Step 2 (Self-bootstrapping induction and Tarski–Seidenberg transfer).** Inducting on $r = s + k \le 2 S$ exactly as in Theorem 1 of [Z2_TOTAL_AND_CURVES.md](Z2_TOTAL_AND_CURVES.md) gives $N \le (K_1 S^{10})^{2 S}$ over every real number field $K \subset \mathbb{R}$. For a fixed combinatorial word of length $N > (K_1 S^{10})^{2 S}$, existence of real $(A, B)$ with $4 A^3 + 27 B^2 \ne 0$ and real polynomials $\alpha_{ti}(x), \beta_{ti}(x)$ representing monic $P_{ti} = \alpha_{ti}(x) + y \beta_{ti}(x) \in \mathbb{R}[x, y]/(y^2 - x^3 - A x - B)$ satisfying all array identities is an existential first-order sentence over $\mathbb{Q}$. Tarski–Seidenberg transfers any real solution to $\overline{\mathbb{Q}} \cap \mathbb{R}$, hence to a real number field $K \subset \mathbb{R}$, contradicting Step 1. $\blacksquare$

---

## 3. Multi-Pole Z2 Parts A–B–C (Arbitrary Genus) and Unconditional 2-Pole Laurent Stopping

We now remove the single-pole restriction from Parts B and C of Z2 for **arbitrary genus $g \ge 0$** whenever all poles are real points of $C(\mathbb{R})$.

**Theorem 3 (Multi-Pole Z2 Parts A–B–C via Pole-Weighted Average).** *Let $C$ be a smooth projective connected curve of arbitrary genus $g \ge 0$ over a real number field $K \subset \mathbb{R}$, with real pole set $\Sigma \subset C(K) \subset C(\mathbb{R})$ and $K$-rational local uniformizers $\pi_u$ at each $u \in \Sigma$. Let $P_{ti} \in K(C)^\times$ ($0 \le t \le N$) be an exact array with pole set $\Sigma$, slot sum $s \le S$, source exponents $e_{ti} \ge 2$, and uniform monic normalizations $P_{ti} = \pi_u^{-\omega_u(P_{ti})}(1 + O(\pi_u))$ at every $u \in \Sigma$. Suppose an archimedean Curve-Z1 bound $|f(y)|_\sigma \le 1 \implies |g(y)|_\sigma \le B_\sigma$ holds at every archimedean embedding $\sigma : K \hookrightarrow \mathbb{C}$ (while Theorem 3 of [Z2_TOTAL_AND_CURVES.md](Z2_TOTAL_AND_CURVES.md) supplies $B_v = 1$ unconditionally at every finite place $v$). Then after discarding $O(S^2)$ batches of $O(S^3 \log(2 S B))$ connected intervals, the number of disjoint marked connected intervals is bounded by $O(S^3 \log(2 S B_{\sigma_0}^m))$.*

### Proof
After equalizing pole ratios $\omega_u(P_{ti}) = \rho_u d_{ti}$ ($u \in \Sigma$, $\sum_{u \in \Sigma} \rho_u = 1$) and clearing all fractional orders $\gamma = j / m_u \in (0, 1)$ ($m_u := \omega_u(f) = \rho_u m$) at every pole $u \in \Sigma$ via Proposition 4 of [Z2_TOTAL_AND_CURVES.md](Z2_TOTAL_AND_CURVES.md), expand $Z_i^{(u)} = P_i^{m / d_i}$ at each pole $u \in \Sigma$ in $z_u = f^{1/m_u}$:
\[
 Z_i^{(u)} = f + c_i^{(u)} + \sum_{j=1}^{m_u - 1} c_{i, j}^{(u)} z_u^{-j} + v_i^{(u)} f^{-1} + O(z_u^{-m_u - 1}) \in K((z_u^{-1})) \subset \mathbb{R}((z_u^{-1})).
\]
Define the **pole-weighted average**
\[
 \overline{v}_i := \sum_{u \in \Sigma} \rho_u \, v_i^{(u)} \in \mathbb{R}.
\]
1. **Vanishing at every mark:** At a marked slot ($d_i = m$), $P_i - f$ has no poles outside $\Sigma$ and is $O(1)$ at **every** $u \in \Sigma$. By Liouville's theorem on the compact Riemann surface $C$, $P_i - f$ is identically constant, so $v_i^{(u)} = 0$ for every $u \in \Sigma$, hence **$\overline{v}_i = 0$ at every mark**.
2. **Bounds on every $|c_i^{(u)}|$ and on $|\overline{v}_i|$:** For $H := P_i^m - f^{d_i} \in K(C)$, the characteristic polynomial $\chi_H(v, T) = \prod_{f(x) = v} (T - H(x)) = T^m + \sum_{k=1}^m (-1)^k e_k(v) T^{m-k} \in K[v][T]$ has $|e_k(v)| \le \binom{m}{k}(2 B_{\sigma_0}^m)^k$ on $|v| \le 1$, and the leading coefficients $[v^{k(d_i - 1)}] e_k(v)$ are the elementary symmetric polynomials of $\{d_i c_i^{(u)} \text{ with multiplicity } m_u : u \in \Sigma\}$. By Cauchy's root bound, $|c_i^{(u)}| \le 2 m B_{\sigma_0}^m$ for **every** $u \in \Sigma$ individually. Meanwhile the single trace polynomial $T_i(v) := \frac{1}{m}\operatorname{Tr}_{K(C)/K(f)}(P_i^m)(v) \in K[v]$ averages separately over the $m_u$ branches at each pole $u \in \Sigma$, killing all $c_{i, j}^{(u)}$ identically and yielding
   \[
    [v^{d_i - 2}] T_i(v) = d_i \overline{v}_i + \binom{d_i}{2} \sum_{u \in \Sigma} \rho_u (c_i^{(u)})^2
   \]
   (verified symbolically for $f(t) = t^2 + t^{-1}$ and $d = 6$ in [ELLIPTIC_Q6_RESULT.json](../../experiments/cp239_gemini/ELLIPTIC_Q6_RESULT.json)). Cauchy's inequality on $|v| = 1$ gives $|\overline{v}_i| \le 5 S^3 B_{\sigma_0}^{2 m}$.
3. **Averaged Part C inequality:** Because $\omega_u(P_i) / m_u = d_i / m = r$ is identical at every pole $u \in \Sigma$, the formal Laurent Part C identity gives $v_i^{(u)} = (B_t v_{t+1}^{(u)})_i - \frac{1}{2}\operatorname{Var}_i(c_{t+1}^{(u)}) - \lambda_{e_i, r}$ at every $u \in \Sigma$. Taking the $\rho_u$-weighted average over $u \in \Sigma$ and using $\operatorname{Var}_i(c_{t+1}^{(u)}) \ge 0$ (as all $u \in \Sigma$ are real!) yields
   \[
    \overline{v}_i \;\le\; (B_t \overline{v}_{t+1})_i - \lambda_{e_i, r}.
   \]
   Applying Audit239.z2PartCStopping (local archive) completes the proof. $\blacksquare$

**Theorem 4 (Z2-Laurent — Unconditional Height-Free Stopping for Real 2-Pole Laurent Arrays on $\mathbb{P}^1$).** *There is an absolute constant $K_2 \ge 100$ such that every exact array of real Laurent polynomials $P_{ti} \in \mathbb{R}[t, t^{-1}]$ ($0 \le t \le N$) with poles at $\Sigma = \{0, \infty\}$, degrees $d_{ti} = \omega_\infty(P_{ti}) + \omega_0(P_{ti})$, slot sum $\le S$ ($S \ge 2$), source exponents $e_{ti} \ge 2$, and positive uniform leading normalizations at both $0$ and $\infty$ satisfies $N \le (K_2 S^{10})^{2 S}$.*

*Proof.* On $\mathbb{C}^\times = \mathbb{P}^1 \setminus \{0, \infty\}$ in cylinder coordinates $t = e^{y + 2\pi i x}$ ($y \in \mathbb{R}$), the circle average $\Phi_{ti}(y) = \int_0^1 \frac{1}{d_{ti}} \log|P_{ti}(e^{y + 2\pi i x})|\, dx$ is exact piecewise-linear convex with $\Phi_{ti}(y) = \rho_\infty y + \log|\kappa_\infty|$ for $y \gg 1$ and $\Phi_{ti}(y) = -\rho_0 y + \log|\kappa_0|$ for $y \ll -1$ (exact equality at both ends with no pole-disc pre-pass needed). Vertical tropical descent using Proposition 6 of [Z2_TOTAL_AND_CURVES.md](Z2_TOTAL_AND_CURVES.md) gives archimedean Curve-Z1 ($\log B_\sigma \le C S^3 \log(2 S (N+1))$) in $(2 S + 4) J$ connected intervals. Combining with Theorem 3, self-bootstrapping induction on $r = s + k$, and Tarski–Seidenberg transfer completes the proof. $\blacksquare$

---

## 4. Low-Degree Polynomial Array Obstructions and the $A_{\mathrm{exact}}(S)$ Barrier

Testing whether exact polynomial stopping can be sharpened from $S^{O(S)}$ to $\mathrm{poly}(S)$ uncovers dramatically sharper bounds in low degree:

1. **Proposition 5 (Distinct Real Linear Exclusion, $N = 1$ Impossible).** *Let $P_1, \dots, P_b \in \mathbb{R}[t]$ ($b \ge 1$) be distinct monic linear polynomials $P_i(t) = t + a_i$ with exponents $e_i \ge 2$. Then $\prod_{i=1}^b U_{e_i}(P_i(t))$ always has a simple complex root, so no length-$1$ array with all target multiplicities $\ge 2$ exists.*
   *Proof.* Choose $i_*$ maximizing $a_i$ and let $w_0 := \exp\bigl(\frac{2\pi i \lfloor (e_{i_*} + 1)/2 \rfloor}{e_{i_*} + 1}\bigr)$, which is a root of $U_{e_{i_*}}$ with $\operatorname{Re}(w_0) \le -1/2 < 0$. Set $z_0 := -a_{i_*} + w_0$. For every $j \ne i_*$, $a_j < a_{i_*}$, so
   \[
    |P_j(z_0)|^2 = |w_0 + (a_j - a_{i_*})|^2 = 1 + 2(a_j - a_{i_*})\operatorname{Re}(w_0) + (a_j - a_{i_*})^2 > 1.
   \]
   Since every root of $U_{e_j}$ has modulus $1$, $U_{e_j}(P_j(z_0)) \ne 0$ for all $j \ne i_*$, and $U_{e_{i_*}}$ is separable, so $z_0$ is a simple root of $\prod_i U_{e_i}(P_i)$. $\blacksquare$

2. **Proposition 6 (All-$e = 2$ Quadratic Branch-Halving, $N \le \lfloor \log_2(S / 2) \rfloor$).** *Let $P_{ti}(t) = (t + a_{ti})^2 + b_{ti} \in \mathbb{R}[t]$ ($0 \le t \le N$) be any real monic quadratic array with all source exponents $e_{ti} = 2$ and slot sum $S$ (even allowing arbitrary duplicate polynomials at each date). Then $N \le \lfloor \log_2(S / 2) \rfloor$.*
   *Proof.* For $P(t) = (t + a)^2 + b$, $U_2(P(t)) = Q^-(t) Q^+(t)$ where $Q^\pm(t) = (t + a \pm u)^2 + w^2$ with $u, w > 0$, $u^2 - w^2 = -b - \frac{1}{2}$, and $u w = \frac{\sqrt{3}}{4}$. At any source date $t < N$, choose a polynomial $P_*$ maximizing $a + u$. Its right factor $Q_*^+ = (t + a_* + u_*)^2 + w_*^2$ cannot be a left factor $Q^-$ of any $P'$ at date $t$ (else $u' = \frac{\sqrt{3}}{4 w_*} = u_*$ and $a' - u' = a_* + u_* \implies a' + u' = a_* + 3 u_* > a_* + u_*$), and cannot be the right factor $Q^+$ of any $P' \ne P_*$ (since $w' = w_* \implies u' = u_* \implies a' = a_* \implies b' = b_*$). Hence the total exponent of $Q_*^+$ at date $t + 1$ equals the number of copies of $P_*$ at date $t$, which is at most $\frac{1}{2}$ the total exponent of $P_*$ at date $t$. Iterating halves the extreme exponent at every step; since all source exponents are $\ge 2$, the array terminates in at most $\lfloor \log_2(S / 2) \rfloor$ steps. $\blacksquare$

3. **Proposition 7 (All-Quadratic Strict Shift Drift and Mixed-Degree $N = 1$ Realization).**
   - For any even $e \ge 2$ and any real monic quadratic $P(t) = (t + a)^2 + b$, the factor of $U_e(P(t))$ corresponding to $\theta = \frac{2\pi(e/2)}{e + 1}$ ($\cos\theta \le -1/2$) has squared imaginary root part $w^2 = \frac{1}{2}\bigl(\sqrt{(b - \cos\theta)^2 + \sin^2\theta} + b - \cos\theta\bigr) > \max(0, b + \frac{1}{2})$. Hence in any all-quadratic array with even exponents $e_{ti} \ge 2$, $B_t := \max_i b_{ti}$ satisfies $B_{t+1} > B_t + \frac{1}{2}$ at every step.
   - Over $\mathbb{Q}[t]$, $U_2(t^2 + c)$ factors into two quadratics if and only if $c = -\frac{(u^2 - 1)(u^2 + 3)}{4 u^2}$ ($u \in \mathbb{Q}^\times$), giving $U_2(t^2 + c) = (t^2 + u t + d)(t^2 - u t + d)$ with $d = \frac{u^4 + 3}{4 u^2}$. At $u = 1$, this yields the exact distinct-monic integer $N = 1$ mixed-degree array $U_2(t^2) U_2(t) U_2(t - 1) = (t^2 + t + 1)^2 (t^2 - t + 1)^2$ (note $t^2$ is reducible, whereas actual prime orbits yield irreducible polynomials).

4. **Structural Diagnosis of Balanced Width-Halving:** Plugging $S = b D_* = O(b^3)$ from [THIRD.md](THIRD.md) §1 into Theorem 4 of [Q5_WIDTH_AND_ATG.md](Q5_WIDTH_AND_ATG.md) shows that $A_{\mathrm{exact}}(S) = S^{O(S)} = \exp(O(b^3 \log b))$ only reaches $b \asymp (\log h / \log\log h)^{1/3}$ under brute-force word counting, while using W6's $h^{C_4 S}$ at width $w_1 = 2$ still incurs $D_* = O(b^2)$ from the global transversal budget $\xi \le 1/(40 b)$. Overcoming G3a's $\log T \frac{\log\log T}{\log\log\log T}$ unconditionally therefore genuinely requires **either** compressing $A_{\mathrm{exact}}(S)$ below $\exp(b \log b)$ (e.g. $\mathrm{poly}(S)$ on general curves, eliminating the $k$-induction over distinct source degrees) **or** cutting the width-reduction depth in `F1/F2/P_w` directly.
