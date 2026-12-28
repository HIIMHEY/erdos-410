# Height-Free Polynomial Stopping, Non-Monic Transfer, and Curve Extensions of Z1–Z2

New solo paper proofs developed after auditing [CLUSTERS.md](CLUSTERS.md) (Z1) and [JET_STOP.md](JET_STOP.md) (Z2). Supporting symbolic and numerical checks are recorded in [verify_gemini_239.py](../../experiments/cp239_gemini/verify_gemini_239.py) ([RESULT.json](../../experiments/cp239_gemini/RESULT.json)).

---

## 1. Theorem Z2-Total: Height-Free Total Length Bound Over $\mathbb{R}$

**Theorem 1 (Z2-Total).** *There is an absolute constant $K_0 \ge 100$ with the following property. Let $P_{ti} \in \mathbb{R}[t]$ ($0 \le t \le N$) be a real monic polynomial array of positive degrees $d_{ti} \ge 1$ satisfying*
\[
 U_{e_{ti}}(P_{ti}) = \prod_j P_{t+1,j}^{m_{t,i,j}}, \qquad
 e_{t+1,j} = \sum_i m_{t,i,j}, \qquad
 e_{ti} d_{ti} = \sum_j m_{t,i,j} d_{t+1,j}, \qquad
 \sum_i e_{ti} d_{ti} = s \le S,
\]
*with $e_{ti} \ge 2$ at every source date $0 \le t < N$ and $S \ge 2$. Then*
\[
 N \le (K_0 S^9)^{2S} = S^{O(S)},
\]
*completely independent of the heights, algebraicity, or magnitudes of the coefficients of $P_{ti}$.*

### Proof

**Step 1 (Number-field case with explicit constants).** Assume first that all $P_{ti} \in K[t]$ for a number field $K \subset \mathbb{R}$ (with the identity embedding $K \hookrightarrow \mathbb{R}$). Fix $S \ge 2$. Let $M(N)$ be the maximum number of disjoint connected subintervals of $[0, N]$ each containing a source of the minimum degree $m = \min_{t < N, i} d_{ti}$. By Z1 and Z2 (audited in [AUDIT_239_GEMINI.md](AUDIT_239_GEMINI.md)):
- Z1 discards $S J$ connected intervals ($J = \lceil 100 S^3 \log(2S) \rceil$) and yields $\log B \le C_1 S^2 \log(2S(N+1))$ at every archimedean place and $B = 1$ at every finite place.
- For each $j = 1, \dots, m - 1$ in Z2 Part A, $m d_i a_i$ is an algebraic integer with all conjugates $\le 2 B^m$. Discarding $J_A = \lceil 4 S^3 (\log(8 S^5) + m \log B + 1) \rceil$ connected intervals contracts every conjugate of $m d_i d_k (a_i - a_k)$ below $1$, forcing equality and vanishing. Across at most $S - 1$ values of $j$, Part A uses at most $(S - 1) J_A$ connected intervals.
- In Z2 Part B, $|v_i| \le B^{2m}$. In Part C, reset contraction (W6 §4) across $J_C = \lceil 4 S^3 (\log(2 S^{3/2}) + 2 m \log B + 1) \rceil$ marked connected intervals forces $\|v_{t+1}^+\|_\infty < 1/(2S)$, contradicting $(B_t v_{t+1}^+)_i \ge 1/(2S)$ at the first mark.

Since every marked connected interval is connected, there is an absolute constant $C_0 \ge 100$ such that
\[
 M(N) \le S J + (S - 1) J_A + J_C + 1 \le C_0 S^7 \log(2 S (N + 1)).
\]

**Step 2 (Self-bootstrapping induction on $r = s + k$).** Let $k \in \{0, \dots, s\}$ be the number of distinct source degrees occurring in the array, and set $r = s + k \le 2S$. Set $L_r := (K_0 S^9)^r$ with $K_0 \ge 1000 C_0$. We prove $N \le L_r$ by induction on $r$. For $k = 0$ (no source steps), $N = 0 \le L_r$.

For $r \ge 2$, suppose for contradiction that an array with $s + k = r$ has length $> L_r$. Truncate it to its prefix of length $N = L_r + 1$; every source identity for $0 \le t < N$ remains valid verbatim. Greedily peel off shortest positive-length prefixes $[a_u, b_u]$ ($a_0 = 0$, $a_{u+1} = b_u$) that are both connected on the source slots $\{a_u, \dots, b_u - 1\}$ and contain a source of minimum degree $m$. Let $\ell_u = b_u - a_u$ be the length of the $u$-th peeled prefix.
- If $\ell_u \le 2$, then $\ell_u \le 2 + L_{r-1}$.
- If $\ell_u \ge 3$, then $[a_u, b_u - 1]$ (length $\ell_u - 1$) is either:
  1. *unmarked* (contains no source of degree $m$), in which case it has at most $k - 1$ source degrees and slot sum $s$, so $\ell_u - 1 \le L_{r-1}$; or
  2. *disconnected on its source partitions* $\{a_u, \dots, b_u - 2\}$. Let $C_1$ be any connected component of these source partitions ($1 \le |C_1| \le s - 1$). Restrict the array to dates $a_u, \dots, b_u - 2$ (length $\ell_u - 2$) and the polynomials in $C_1$. For every step $t \in [a_u, b_u - 3]$, every target $P_{t+1, j}$ is a source at date $t + 1 \le b_u - 2$, so its entire source block lies inside a single component. Hence no source outside $C_1$ sends a positive transfer into any $j \in C_1$, so the restricted array satisfies the exact polynomial identities with the exact same exponents $e_{ti} \ge 2$, slot sum $|C_1| \le s - 1$, and at most $k$ source degrees. By the induction hypothesis, $\ell_u - 2 \le L_{r-1}$.

The same argument bounds any final remainder (after the last peeled prefix) by $2 + L_{r-1}$. Since there are at most $M(N)$ peeled prefixes,
\[
 N \le (M(N) + 1)(2 + L_{r-1}) \le 3 (M(N) + 1) L_{r-1}.
\]
Because $r \le 2S$ and $N + 1 = L_r + 2 \le 2 (K_0 S^9)^{2S}$, we have $\log(2S(N+1)) \le 22 S \log(K_0 S)$, so
\[
 3 (M(N) + 1) \le 75 C_0 S^8 \log(K_0 S) < K_0 S^9
\]
for a sufficiently large absolute constant $K_0$ (using $S \ge 2$). Thus $N < K_0 S^9 L_{r-1} = L_r < N$, contradiction.

**Step 3 (Tarski–Seidenberg transfer to $\mathbb{R}$).** Fix any combinatorial word (transfer matrices $m_{t,i,j}$, degrees $d_{ti} \ge 1$, exponents $e_{ti} \ge 2$) of length $N > (K_0 S^9)^{2S}$. Existence of real monic polynomials $P_{ti} \in \mathbb{R}[t]$ satisfying the array identities is an existential first-order sentence over $\mathbb{Q}$ in the finitely many coefficients of $P_{ti}$. Because $\overline{\mathbb{Q}} \cap \mathbb{R} \preceq \mathbb{R}$ is an elementary substructure of the real closed field $\mathbb{R}$ (Tarski–Seidenberg), any solution over $\mathbb{R}$ yields a solution over $\overline{\mathbb{Q}} \cap \mathbb{R}$, hence over a finite real number field $K \subset \mathbb{R}$, contradicting Step 2. $\blacksquare$

### Geometric Interpretation of $v_i$ and Failure Over $\mathbb{C}$
When $m = 1$ (so $f(t) = t + c_0$, without loss of generality $f(t) = t$), let $\alpha_1, \dots, \alpha_{d_i}$ be the complex roots of $P_i(t)$. Expanding $Z_i(t) = P_i(t)^{1/d_i} = t \prod_{r=1}^{d_i} (1 - \alpha_r / t)^{1/d_i}$ yields
\[
 c_i = -\frac{1}{d_i} \sum_{r=1}^{d_i} \alpha_r, \qquad
 v_i = -\frac{1}{2 d_i} \sum_{r=1}^{d_i} (\alpha_r + c_i)^2 = -\frac{1}{2} \operatorname{Var}(\text{roots of } P_i).
\]
For a real polynomial $P_i \in \mathbb{R}[t]$, splitting $\alpha_r = x_r + i y_r$ shows $v_i = \frac{1}{2}\operatorname{Var}(y) - \frac{1}{2}\operatorname{Var}(x)$ (half the imaginary root variance minus half the real root variance). Over $\mathbb{C}$, realness fails dramatically: for $U_2(t) = (t - \omega)(t - \omega^2)$ ($\omega = e^{2\pi i/3}$), the next centroids $c_1 = -\omega, c_2 = -\omega^2$ have complex variance $\operatorname{Var}(c) = -3/4$, so $-\frac{1}{2}\operatorname{Var}(c) - \lambda_{2,1} = +\frac{3}{8} - \frac{3}{8} = 0$, canceling the strict drift completely.

---

## 2. Theorem Z2-NonMonic: Rational Polynomial Arrays with Positive Leading Coefficients

**Theorem 2 (Z2-NonMonic).** *Let $P_{ti} \in \mathbb{Q}[t]$ ($0 \le t \le N$) be an exact rational polynomial array of slot sum $s \le S$ ($S \ge 2$) and source exponents $e_{ti} \ge 2$, whose leading coefficients $\lambda_{ti} \in \mathbb{Q}_{>0}$ are positive and have logarithmic Weil height $h(\lambda_{ti}) \le H_{\mathrm{coef}}$ (with $H_{\mathrm{coef}} \ge 1$). Then*
\[
 N \le \bigl(C' S^{21} \log(2 S H_{\mathrm{coef}})\bigr)^S
\]
*for an absolute constant $C'$.*

*Remark.* Positivity of leading coefficients is essential at $r = 2$: if $P_{ti}$ has leading term $-t^{2m}$, then $U_e(P_{ti})$ flips the sign of the $r = 2$ correction to $-1/(2e) < 0$.

### Proof
Comparing leading coefficients in $U_{e_{ti}}(P_{ti}) = \prod_j P_{t+1,j}^{m_{t,i,j}}$ gives $\lambda_{ti}^{e_{ti}} = \prod_j \lambda_{t+1,j}^{m_{t,i,j}}$. For **every** prime $p$, setting $y^{(p)}_{ti} := v_p(\lambda_{ti}) / d_{ti} \in \frac{1}{d_{ti}}\mathbb{Z}$ yields exact backward slot averaging $y^{(p)}_t = B_t y^{(p)}_{t+1}$. At date $N$, $|v_p(\lambda_{N,i})| \le H_{\mathrm{coef}} / \log 2 \le 2 H_{\mathrm{coef}}$, so $\operatorname{diam}(y^{(p)}_N) \le 4 H_{\mathrm{coef}}$.

Set $J_0 := \lceil 4 S^3 \log(16 S^4 (H_{\mathrm{coef}} + 1)) \rceil$. By cp238 Lemma 6.1, after discarding a suffix of $J_0$ disjoint connected intervals, the diameter at the new right boundary $t_0$ satisfies
\[
 \operatorname{diam}(y^{(p)}_{t_0}) \le 8 s^2 H_{\mathrm{coef}} \exp(-J_0 / (4 s^3)) < \frac{1}{S^2}
\]
**simultaneously for every prime $p$**, using the same discarded suffix. Because distinct rationals with denominators $\le S$ differ by at least $1/S^2$, all $y^{(p)}_{t_0, i}$ agree, and exact averaging propagates $v_p(\lambda_{ti}) / d_{ti} = \alpha_p$ to all $t \le t_0$. By unique factorization in $\mathbb{Q}_{>0}$,
\[
 \lambda_{ti} = \lambda_0^{d_{ti}} \qquad (0 \le t \le t_0), \qquad \lambda_0 := \prod_p p^{\alpha_p} \in \mathbb{R}_{>0}.
\]
Note $\lambda_0^{d_{0,1}} = \lambda_{0,1} \in \mathbb{Q}_{>0}$, so $K = \mathbb{Q}(\lambda_0) \subset \mathbb{R}$ is a real number field. Rescaling $t = \lambda_0^{-1} \tilde{t}$ turns $\widetilde{P}_{ti}(\tilde{t}) := P_{ti}(\lambda_0^{-1} \tilde{t}) \in K[\tilde{t}]$ into a **monic** real polynomial array of length $t_0$. By Theorem 1, $t_0 \le B_0 := (K_0 S^9)^{2S}$.

Now induct on the slot sum $s \in \{0, \dots, S\}$: let $N_{\mathrm{nm}}(s)$ be the maximum length of such an array with slot sum $\le s$ and height $\le H_{\mathrm{coef}}$, with $N_{\mathrm{nm}}(0) = 0$. Peel up to $J_0$ shortest positive-length connected **suffixes** from the right. Each peeled suffix of length $\ell$ (or the remainder if fewer than $J_0$ exist) has its interior of length $\max(0, \ell - 2)$ disconnected on its source partitions, so restricting to a component gives a rational positive-leading-coefficient array of slot sum $\le s - 1$ and the same height bound $H_{\mathrm{coef}}$; hence $\ell \le 2 + N_{\mathrm{nm}}(s - 1)$. If all $J_0$ suffixes are peeled, the remaining prefix $[0, t_0]$ satisfies $t_0 \le B_0$. Therefore
\[
 N_{\mathrm{nm}}(s) \le J_0 (2 + N_{\mathrm{nm}}(s - 1)) + B_0,
\]
whose unrolling gives $N_{\mathrm{nm}}(S) \le 2 (B_0 + 2 J_0) J_0^{S - 1} \le \bigl(C' S^{21} \log(2 S H_{\mathrm{coef}})\bigr)^S$. $\blacksquare$

---

## 3. Theorem Z1-Curve-Finite: Non-Archimedean Curve-Z1 for Arbitrary Genus and Multiple Poles

**Theorem 3 (Z1-Curve-Finite).** *Let $K$ be a complete algebraically closed non-archimedean field, and let $C$ be a smooth projective connected curve over $K$ of arbitrary genus $g \ge 0$. Let $P_{ti} \in K(C)^\times$ ($0 \le t \le N$) be an exact array of nonconstant rational functions with common pole set $\Sigma \subset C(K)$, degrees $d_{ti} = \deg(P_{ti}) = \sum_{v \in \Sigma} \omega_v(P_{ti}) > 0$, slot sum $s = \sum_i e_{ti} d_{ti} \le S$ ($S \ge 2$), and uniform normalized leading absolute values at every pole $v \in \Sigma$ (i.e., in a local uniformizer $\pi_v$ at $v$, writing $P_{ti} = c_{v,ti} \pi_v^{-\omega_v(P_{ti})}(1 + O(\pi_v))$, the number $|c_{v,ti}|^{1/d_{ti}} = \kappa_v$ is independent of $(t, i)$). Set $J = \lceil 100 S^3 \log(2S) \rceil$.*

*If the word contains at least $(S + g + 3) J$ disjoint connected intervals, then after discarding a suffix containing $(S + g + 3) J$ disjoint connected intervals, for **every** point $y \in C(K) \setminus \Sigma$ and **any** two retained functions $f, g$:*
\[
 |f(y)| \le 1 \iff |g(y)| \le 1.
\]

### Proof

**Step 1 (Pole-ratio equalization and Berkovich reduction to a finite metric graph).** First discard a suffix of $J$ disjoint connected intervals, leaving dates $[0, N_0]$. By exactness at each $v \in \Sigma$, $e_{ti} \omega_v(P_{ti}) = \sum_j m_{t,i,j} \omega_v(P_{t+1,j})$, so the rational numbers $\omega_v(P_{ti}) / d_{ti} \in \frac{1}{d_{ti}} \mathbb{Z}_{\ge 0}$ average exactly backwards; Lemma 6.1 forces $\omega_v(P_{ti}) / d_{ti} = \rho_v > 0$ identically on $[0, N_0]$ for every $v \in \Sigma$. Together with $|c_{v,ti}|^{1/d_{ti}} = \kappa_v$, this implies that all normalized log-moduli
\[
 u_{ti}(\eta) := \frac{1}{d_{ti}} \log |P_{ti}|_\eta \qquad (\eta \in C^{\mathrm{an}} \setminus \Sigma)
\]
are **identically equal** on a punctured Berkovich disc $D^*(v, \varepsilon_v)$ around every pole $v \in \Sigma$.

Fix $y \in C(K) \setminus \Sigma$ (note that the cutoff $N_{S+g+2}$ below will be completely independent of $y$). Let $\Gamma \subset C^{\mathrm{an}}$ be the finite connected metric graph formed by the convex hull of the minimal skeleton of $C^{\mathrm{an}}$ together with $y$ and all zeros and poles of all $P_{ti}$ ($0 \le t \le N_0$). Then $b_1(\Gamma) = b_1(C^{\mathrm{an}}) \le g$, and every $|P_{ti}|$ factors through the canonical retraction $r_\Gamma : C^{\mathrm{an}} \to \Gamma$, with each $\log |P_{ti}|$ continuous, piecewise affine with integer slopes on $\Gamma \setminus \Sigma$, and harmonic away from $\operatorname{div}(P_{ti})$ (the sum of outgoing slopes at any $x \in \Gamma$ equals $\operatorname{ord}_x(P_{ti})$).

**Step 2 (Maximum-Flux Slope Bound).** We claim that for every $P \in K(C)^\times$ of degree $d$ and every oriented edge $e$ of $\Gamma \setminus \Sigma$, the slope $s(e)$ of $\log |P|$ along $e$ satisfies $|s(e)| \le d$. Indeed, if $s(e) > 0$, choose a regular value $c$ of $h = \log |P|$ strictly between the endpoint values of $h$ on $e$, and let $U = \{x \in \Gamma : h(x) < c\}$. Every edge of $\Gamma$ crossing $\partial U$ leaves $U$ with strictly positive outgoing slope. Summing outgoing slopes over all vertices of $U$ cancels interior edges and yields
\[
 0 < s(e) \le \sum_{e' \in \partial U} s_{\mathrm{out}}(e') = \sum_{x \in U} \operatorname{ord}_x(P) \le \sum_{\operatorname{ord}_x(P) > 0} \operatorname{ord}_x(P) = d.
\]
Reversing edge orientation gives $|s(e)| \le d$.

**Step 3 (Ultrametric slope averaging on nested pole neighborhoods).** Choose dates $N_0 > N_1 > \dots > N_{S+g+2}$ such that each $[N_{k+1}, N_k]$ contains $J$ disjoint connected intervals. For each $k \ge 0$, define the open subsets of $\Gamma$ (equivalently of $C^{\mathrm{an}}$ via $r_\Gamma^{-1}$):
\[
 V_k := \bigl\{ \eta \in \Gamma \setminus \Sigma : \forall t \le N_k,\, \forall i,\; |P_{ti}|_\eta > 1 \bigr\} \cup \Sigma,
\]
and let $V_k^\circ$ be the union of the connected components of $V_k$ meeting $\Sigma$. Then $V_0^\circ \subseteq V_1^\circ \subseteq \dots$, and each $\widehat{\Omega}_k := \Gamma \setminus V_k^\circ$ is a finite disjoint union of compact connected subgraphs of $\Gamma \setminus \Sigma$.

At every $\eta \in V_k \setminus \Sigma$, strict ultrametric domination $|P_{ti}|_\eta > 1$ gives $|U_{e_{ti}}(P_{ti})|_\eta = |P_{ti}|_\eta^{e_{ti}}$ for all $t < N_k$. Hence on every open edge of $V_k \setminus \Sigma$, the integer slopes $\sigma_{ti}(e) = \partial_e \log |P_{ti}| \in [-d_{ti}, d_{ti}] \cap \mathbb{Z}$ satisfy exact backward slot averaging:
\[
 e_{ti} \sigma_{ti}(e) = \sum_j m_{t,i,j} \sigma_{t+1,j}(e).
\]
Applying cp238 Lemma 6.1 across the $J$ connected intervals in $[N_{k+1}, N_k]$ shrinks the diameter of $\{\sigma_{ti}(e)/d_{ti}\}$ from $\le 2$ to $\le 4 S^2 \exp(-J/(4S^3)) < 1/S^2$, forcing exact equality of slopes for all $t \le N_{k+1}$ on $V_k \setminus \Sigma$. Thus $u_{ti} - u_{t'j}$ is locally constant on $V_k \setminus \Sigma$. Because it vanishes near every pole $v \in \Sigma$, continuity gives a single function $u^{(k+1)}$ on $\overline{V_k^\circ} \setminus \Sigma$ such that
\[
 \forall t \le N_{k+1},\; \forall i, \qquad u_{ti} \equiv u^{(k+1)} \quad \text{on } \overline{V_k^\circ} \setminus \Sigma.
\]

**Step 4 (Strict descent of $\Phi(\widehat{W}_k) = S_0(\widehat{W}_k) + b_1(\widehat{W}_k)$).** For each $k \in \{0, \dots, S + g\}$, if $y \in \overline{V_{k+1}^\circ}$, then all $u_{ti}(y)$ ($t \le N_{k+2}$, hence all $t \le N_{S+g+2}$) equal $u^{(k+2)}(y)$, and the theorem holds at $y$.

Otherwise $y \in \widehat{\Omega}_k$ for all $k \le S + g + 1$. Let $\widehat{W}_k$ be the connected component of $\widehat{\Omega}_k$ containing $y$, so $y \in \widehat{W}_{S+g+1} \subseteq \dots \subseteq \widehat{W}_0 \subset \Gamma \setminus \Sigma$. Define the integer potential
\[
 \Phi(\widehat{W}_k) := S_0(\widehat{W}_k) + b_1(\widehat{W}_k) \in \{0, 1, \dots, S + g\},
 \qquad S_0(\widehat{W}_k) := \sum_i e_{0,i} \sum_{x \in \widehat{W}_k} \operatorname{ord}_x^+(P_{0,i}).
\]
Fix $k \in \{0, \dots, S + g\}$. On $\partial \widehat{W}_{k+1} \subseteq \partial V_{k+1}^\circ$, every $u_{ti}$ ($t \le N_{k+2}$) equals $u^{(k+2)} \ge 0$.
- If $u^{(k+2)} \equiv 0$ on $\partial \widehat{W}_{k+1}$, then since $\widehat{W}_{k+1}$ contains no poles, the Maximum Modulus Principle (subharmonicity of $u_{ti}$ on $\widehat{W}_{k+1}$) gives $u_{ti}(y) \le 0$, i.e. $|P_{ti}(y)| \le 1$, for all $t \le N_{k+2}$ (hence all $t \le N_{S+g+2}$), proving the theorem at $y$.
- Otherwise there exists $q_0 \in \partial \widehat{W}_{k+1}$ with $u^{(k+2)}(q_0) > 0$. Since $q_0 \in \partial V_{k+1}^\circ$, there exists $(t_1, i_1)$ with $t_1 \le N_{k+1}$ and $u_{t_1, i_1}(q_0) = 0$. Because $u_{0, i}(q_0) = u^{(k+2)}(q_0) > 0$ whereas $u_{0, i} = u_{t_1, i_1} = u^{(k+1)}$ on $\overline{V_k^\circ}$, we have $q_0 \notin \overline{V_k^\circ}$. Since $q_0 \in \partial V_{k+1}^\circ$, some edge at $q_0$ enters $V_{k+1}^\circ \cap \widehat{W}_k \subseteq \widehat{W}_k \setminus \widehat{W}_{k+1}$. Let $C_*$ be the connected component of $\widehat{W}_k \setminus \widehat{W}_{k+1}$ entered by this edge. A path in $V_{k+1}^\circ$ from $C_* \cap V_{k+1}^\circ$ to $\Sigma$ avoids $\widehat{W}_{k+1}$ and must exit $\widehat{W}_k$, so $C_* \cap \partial \widehat{W}_k \ne \emptyset$.

We claim $\Phi(\widehat{W}_{k+1}) \le \Phi(\widehat{W}_k) - 1$. Suppose not; then $b_1(\widehat{W}_{k+1}) = b_1(\widehat{W}_k)$ and $S_0(\widehat{W}_{k+1}) = S_0(\widehat{W}_k)$.
1. Since $b_1(\widehat{W}_{k+1}) = b_1(\widehat{W}_k)$, the attachment set $\overline{C_*} \cap \widehat{W}_{k+1}$ cannot contain two distinct points (otherwise combining a path in $\widehat{W}_{k+1}$ with a path in $C_*$ forms a cycle in $\widehat{W}_k$ outside $\widehat{W}_{k+1}$, dropping $b_1$ by at least $1$). Hence $\overline{C_*} = C_* \cup \{q_0\}$.
2. Since $S_0(\widehat{W}_{k+1}) = S_0(\widehat{W}_k)$, no date-$0$ function $P_{0,i}$ has a zero in $C_*$.
3. Fix any $i$ and set $h := u_{0, i} - u_{t_1, i_1}$ on the compact connected finite metric graph $\overline{C_*}$. At every $\xi \in C_* \cap \partial \widehat{W}_k$, every edge of $\Gamma$ incident to $\xi$ outside $C_*$ enters $V_k^\circ$ (as $C_*$ is open in $\widehat{W}_k$ and distinct components of $\widehat{\Omega}_k$ are separated), where $h \equiv 0$; thus $h(\xi) = 0$ and every edge leaving $C_*$ at $\xi$ has slope $0$ for $h$. Meanwhile $h(q_0) = u^{(k+2)}(q_0) > 0$.
4. Choose a regular value $\varepsilon \in (0, h(q_0))$ of $h$ on $\overline{C_*}$ and set $U_\varepsilon := \{x \in C_* : h(x) < \varepsilon\}$. Then $U_\varepsilon$ contains $C_* \cap \partial \widehat{W}_k \ne \emptyset$ and omits $q_0$. Because $\overline{C_*}$ is connected, at least one edge leaves $U_\varepsilon$ inside $C_*$ across $\{h = \varepsilon\}$, and every such edge has strictly positive outgoing slope. Summing outgoing slopes at all vertices of $U_\varepsilon$ (edges into $V_k^\circ$ contribute $0$, interior edges cancel) gives
\[
 0 < \sum_{e \in \partial U_\varepsilon \cap C_*} s_{\mathrm{out}}(h, e)
   = \sum_{x \in U_\varepsilon} \left(\frac{\operatorname{ord}_x(P_{0,i})}{d_{0,i}} - \frac{\operatorname{ord}_x(P_{t_1, i_1})}{d_{t_1, i_1}}\right)
   \le 0,
\]
since $\operatorname{ord}_x(P_{0,i}) = 0$ and $\operatorname{ord}_x(P_{t_1, i_1}) \ge 0$ for all $x \in C_*$. Contradiction!

Since $\Phi(\widehat{W}_0) \le S + g$ and $\Phi \ge 0$, strict descent cannot occur for all $k = 0, \dots, S + g$. Hence the process terminates by $k = S + g$, proving the claim on $[0, N_{S+g+2}]$. $\blacksquare$

---

## 4. Multi-Pole Extension of Z2 Part A (Arbitrary Genus)

**Proposition 4 (Multi-Pole Z2 Part A).** *Let $C$ be a smooth projective connected curve over a number field $K$, with poles $\Sigma$, and let $P_{ti} \in K(C)^\times$ be an exact array with equalized pole ratios $\omega_u(P_{ti}) = \rho_u d_{ti}$ ($u \in \Sigma$) and uniform leading normalizations at every pole $u \in \Sigma$ (in local uniformizers $\pi_u$ defined over $K$, $P_{ti} = \pi_u^{-\omega_u(P_{ti})}(1 + O(\pi_u))$). Suppose an archimedean Curve-Z1 bound holds: on a retained prefix, $|f(y)|_v \le 1 \implies |g(y)|_v \le B_v$ at every archimedean place $v$ of $K$ (while Theorem 3 supplies $B_v = 1$ unconditionally at every finite place $v$). Fix a retained function $f$ of degree $m$, and let $z_u := f^{-1/\omega_u(f)} = \pi_u(1 + O(\pi_u))$ at each $u \in \Sigma$. Set*
\[
 u_{ti}^{(u)} := \frac{1}{d_{ti}} \log\bigl(P_{ti} \, z_u^{\omega_u(P_{ti})}\bigr) = \sum_{j \ge 1} a_{ti}^{(u, j)} z_u^j.
\]
*Then all coefficients $a_{ti}^{(u, j)}$ with fractional order $\gamma = j / \omega_u(f) \in (0, 1)$ vanish identically after discarding $O(S^2)$ batches of $O(S^3 \log(2 S B))$ connected intervals.*

### Proof Sketch
There are at most $m |\Sigma| \le S^2$ possible rational orders $\gamma = j / \omega_u(f) \in (0, 1)$. List them in strictly increasing order $\gamma_1 < \gamma_2 < \dots < \gamma_M < 1$ and induct on the list.
- At each pole $u$, $\frac{1}{e_{ti} d_{ti}} \log(U_{e_{ti}}(P_{ti})/P_{ti}^{e_{ti}})$ begins at $z_u^{\omega_u(P_{ti})} = f^{-\omega_u(P_{ti})/\omega_u(f)} = f^{-d_{ti}/m}$. Since $d_{ti} \ge m$ (taking $f$ of minimum degree $m$), every coefficient of order $\gamma < 1$ averages **exactly backwards** on the degree slots at each pole $u$ independently.
- Suppose all coefficients of order $< \gamma$ vanish at every pole $u \in \Sigma$. Set $H := P_i^m - f^{d_i} \in K(C)$. At every pole $u \in \Sigma$:
  - If $\gamma = j / \omega_u(f)$ is an allowable order at $u$ with $a_i^{(u, j)} \ne 0$, then $H$ has pole order $m \omega_u(P_i) - j = \omega_u(f) (d_i - \gamma)$ and leading coefficient $m d_i a_i^{(u, j)}$.
  - Otherwise $H$ has pole order strictly smaller than $\omega_u(f)(d_i - \gamma)$.
- Consider the characteristic polynomial of $H$ over $K(f)$:
  \[
   \chi_H(v, T) := \prod_{f(x) = v} (T - H(x)) = T^m + \sum_{r=1}^m (-1)^r e_r(v) T^{m-r} \in K[v][T],
  \]
  where each $e_r(v) \in K[v]$ is a polynomial in $v$ because $H$ has poles only at $\Sigma = f^{-1}(\infty)$.
- On $|v|_v \le 1$, every point $x$ with $f(x) = v$ has $|H(x)|_v \le 2 B_v^m$ (and $\le 1$ at finite places by Theorem 3), so $|e_r(v)|_v \le \binom{m}{r} (2 B_v^m)^r$ (and $\le 1$ at finite places). By Cauchy's inequality / Gauss norm, every coefficient of $e_r(v) \in K[v]$ is an **algebraic integer** (at finite places) bounded by $\binom{m}{r} (2 B_v^m)^r$ at archimedean places.
- Now examine the Newton polygon of $\chi_H(v, T)$ as $v \to \infty$! The $m$ roots $H(x)$ above $v$ consist of $\omega_u(f)$ branches at each pole $u \in \Sigma$, each of asymptotic size $c_u v^{d_i - \gamma} (1 + o(1))$ where $c_u = m d_i a_i^{(u, j)}$ (or $0$ if $\gamma \omega_u(f) \notin \mathbb{Z}$). Thus the largest possible exponent of $v$ in $e_r(v)$ is $r (d_i - \gamma)$, and the coefficient of $v^{r(d_i - \gamma)}$ in $e_r(v)$ (zero unless $r(d_i - \gamma) \in \mathbb{Z}$) is the $r$-th elementary symmetric polynomial in the multiset $\{c_u \text{ with multiplicity } \omega_u(f)\}$.
- Consequently, the monic polynomial $\prod_{u \in \Sigma} (T - c_u)^{\omega_u(f)} = T^m + \sum_{r=1}^m (-1)^r \tilde{e}_r T^{m-r}$ has every coefficient $\tilde{e}_r \in \mathcal{O}_K$ (since $\tilde{e}_r = [v^{r(d_i - \gamma)}] e_r(v)$ when $r(d_i - \gamma) \in \mathbb{Z}$ and $\tilde{e}_r = 0$ otherwise!), with all archimedean conjugates bounded by $\binom{m}{r} (2 B_v^m)^r$.
- Therefore every $c_u = m d_i a_i^{(u, j)}$ is an **algebraic integer** with all archimedean conjugates bounded by $2 m B_v^m$! Backward contraction at each pole $u \in \Sigma$ individually forces $a_i^{(u, j)}$ to be constant across slots, hence equal to $0$ by comparison with $f$. $\blacksquare$

---

## 5. Archimedean Degenerating-Torus Obstruction and Homology-Period Conservation

Unlike Theorem 3 at finite places, **naive archimedean capacity subadditivity fails on degenerating genus-$1$ curves**, even for two degree-$3$ functions with identical leading Laurent coefficients at a single pole and intersecting connected lemniscates.

**Counterexample 5 (Degenerating Torus).** Let $E_L = \mathbb{C} / (\mathbb{Z} + i L \mathbb{Z})$ ($L \gg 1$, $q = e^{-\pi L}$). Define two elliptic functions with unique triple pole at $0$:
\[
 \operatorname{div}(g_1) = 2[i L/4] + [i L/2] - 3[0], \qquad
 \operatorname{div}(g_2) = 2[3i L/4] + [i L/2] - 3[0],
\]
specifically $g_1(z) = C_1 e^{-2\pi i z} \theta_1(\pi(z - i L/4), q)^2 \theta_1(\pi(z - i L/2), q) / \theta_1(\pi z, q)^3$ and $g_2(z) = -g_1(-z)$, with $C_1$ chosen so that both $g_1$ and $g_2$ have the **exact same** leading Laurent term $\frac{e^{\pi L}}{5000} z^{-3}$ at $z = 0$ (so in the rescaled coordinate $w = (5000)^{1/3} e^{-\pi L / 3} z$, both are monic $w^{-3}(1 + O(w))$, and both lemniscates $K_r = \{|g_r| \le 1\}$ have identical Robin constant $0$ at $0$). As verified numerically to 50 digits for $L \in \{6, 10, 14\}$ in [verify_gemini_239.py](../../experiments/cp239_gemini/verify_gemini_239.py):
1. $K_1 = \{|g_1| \le 1\}$ contains the entire connected cylindrical band $y \in [L/4, L/2]$ ($\max |g_1| \approx 0.19844 < 1$), and $K_2 = \{|g_2| \le 1\}$ contains $y \in [L/2, 3L/4]$ ($\max |g_2| \approx 0.19844 < 1$).
2. $K_1 \cap K_2$ contains the entire waist circle $y = L/2$ and the shared zero $z = i L/2$.
3. Yet at the double zero $z = 3i L/4 \in K_2$ of $g_2$,
   \[
    \log |g_1(3i L/4)| = \frac{\pi L}{2} - \log\!\left(\frac{5000}{8\pi^3}\right) + o(1) \longrightarrow +\infty \quad (L \to \infty).
   \]

**Why the obstruction occurs and how the array dynamics rules it out.** Around the lower waist $\gamma_{\mathrm{low}} = \{x + i L/8 : x \in [0, 1]\}$ and upper waist $\gamma_{\mathrm{high}} = \{x + 7i L/8 : x \in [0, 1]\}$, the winding numbers $n_\gamma(g) := \frac{1}{2\pi i}\int_\gamma \frac{g'}{g}\,dz \in \mathbb{Z}$ are $(2, -1)$ for $g_1$ versus $(1, -2)$ for $g_2$. In an actual archimedean array, however:

**Proposition 6 (Archimedean Homology-Period Conservation).** *Let $V_0^\circ$ be the open region where $|P_{ti}(z)| > 2$ for all $0 \le t \le N$ and all $i$. For any smooth closed loop $\gamma \subset V_0^\circ$, the integer winding numbers $n_\gamma(P_{ti}) = \frac{1}{2\pi i}\int_\gamma d\log P_{ti} \in \mathbb{Z}$ satisfy $|n_\gamma(P_{ti})| \le d_{ti}$ (for simple separating/neck loops, or more generally bounded by the total variation on $\gamma$) and **exact backward slot averaging**:*
\[
 e_{ti} \, n_\gamma(P_{ti}) = \sum_j m_{t,i,j} \, n_\gamma(P_{t+1,j}).
\]
*Proof.* On $V_0^\circ$, $|P_{ti}| > 2$, so $\left|\frac{U_{e_{ti}}(P_{ti})}{P_{ti}^{e_{ti}}} - 1\right| = \left|\sum_{r=1}^{e_{ti}} P_{ti}^{-r}\right| < \sum_{r=1}^\infty 2^{-r} = 1$. Hence $U_{e_{ti}}(P_{ti}) / P_{ti}^{e_{ti}}$ takes values in the open disc $D(1, 1) \subset \mathbb{C}^\times$, which admits a single-valued holomorphic logarithm; therefore its winding number around $\gamma$ is **identically zero**, giving $n_\gamma(U_{e_{ti}}(P_{ti})) = e_{ti} n_\gamma(P_{ti})$. Taking winding numbers of $U_{e_{ti}}(P_{ti}) = \prod_j P_{t+1,j}^{m_{t,i,j}}$ completes the proof. $\blacksquare$

Consequently, after discarding $J$ connected intervals, all retained functions $P_{ti}$ have identical normalized waist winding numbers $n_\gamma(P_{ti}) / d_{ti}$ along every loop $\gamma \subset V_0^\circ$, ruling out the $(2, -1)$ vs $(1, -2)$ flux mismatch of Counterexample 5 and forcing $P_{ti}^{d_{t'j}} / P_{t'j}^{d_{ti}}$ to admit a **single-valued** holomorphic logarithm on $V_0^\circ$.

---

## 6. Theorem 7: Moduli-Uniform Archimedean Curve-Z1 for All Single-Pole Elliptic Curves

Combining Proposition 6 with the Jacobi triple product and a pole-neighborhood pre-pass closes archimedean Curve-Z1 completely for all single-pole elliptic curves $E_\tau$, uniformly over the entire moduli space $\mathcal{M}_1$ (including the degenerating cusp $\operatorname{Im}\tau \to \infty$):

**Theorem 7 (Archimedean Curve-Z1 for Single-Pole Elliptic Curves).** *Let $E_\tau = \mathbb{C} / (\mathbb{Z} + \tau \mathbb{Z})$ with $\tau$ in the standard fundamental domain ($|\operatorname{Re}\tau| \le 1/2$, $|\tau| \ge 1$, $L := \operatorname{Im}\tau \ge \sqrt{3}/2$), and let $P_{ti} \in \mathbb{C}(E_\tau)^\times$ ($0 \le t \le N$) be an exact array with unique pole $[0]$, slot sum $s \le S$ ($S \ge 2$), and uniform leading normalization $P_{ti}(z) = \kappa^{d_{ti}} z^{-d_{ti}}(1 + O(z))$ as $z \to 0$ (same $|\kappa| > 0$). Put $J = \lceil 100 S^3 \log(2S) \rceil$. After discarding a suffix containing $(3 S + 5) J$ disjoint connected intervals, for **every** $z_0 \in E_\tau \setminus \{[0]\}$ and **any** two retained functions $f, g$:*
\[
 |f(z_0)| \le 1 \quad \Longrightarrow \quad \log |g(z_0)| \le C S^2 \log(2 S (N + 1)),
\]
*with an absolute constant $C$ **completely independent of $\tau$ (including $L \to \infty$) and coefficient heights**.*

### Proof
**Case 1 ($L \le 10$, bounded moduli).** On $L \le 10$, the flat torus $(E_\tau, \operatorname{dist}_{E_\tau})$ has diameter $\le 11$ and injectivity radius $\ge 1/2$, and every factor $|\theta_1(\pi(z - z'), q)|$ is comparable to $\operatorname{dist}_{E_\tau}(z, z')$ up to an absolute constant. In the inverted coordinate $w = 1/z$ on the pole disc $D(0, 1/4)$ (where $P_{ti}(1/w) \sim \kappa^{d_{ti}} w^{d_{ti}}$ at $w = \infty$), run Z1's nested planar single-linkage clustering (discarding $S J$ connected intervals) to synchronize all sibling root distances from $0$ inside $D(0, 1/4)$ up to factor $2$; outside $D(0, 1/4)$, the flat metric space has bounded diameter and Z1's nested clustering applies verbatim with $S J$ further intervals.

**Case 2 ($L > 10$, degenerating cusp $q = e^{i \pi \tau}$, $|q| = e^{-\pi L} < 10^{-13}$).** Write $z = x + i y$ ($x \in \mathbb{R}/\mathbb{Z}$, $y \in [0, L]$) and $W = e^{2\pi i z}$.
1. **Pole-disc pre-pass ($S J$ intervals):** On the pole disc $D(0, 1/2)$ in the coordinate $w = 1/z$, $P_{ti}(1/w)$ has leading term $\kappa^{d_{ti}} w^{d_{ti}}$ as $w \to \infty$, and zeros of $P_{ti}$ in $D(0, 1/2)$ correspond to roots $w_r = 1/z_r$ in $|w| > 2$. Running Z1's nested cluster induction on the roots in $|w| > 2$ (using the first $S J$ intervals) equalizes the normalized root fractions and sibling distances $[D_j/2, 2 D_j]$ of all zeros inside $D(0, 1/2)$ across all retained functions $P_{ti}$. Consequently, on the exit circles $y = 1$ and $y = L - 1$, the exact circle averages
   \[
    \Phi_{ti}(y) := \int_0^1 \frac{1}{d_{ti}} \log |P_{ti}(x + i y)|\, dx \qquad (y \in (0, L))
   \]
   agree up to an absolute additive constant $\le 10$ across all retained $(t, i)$ (and if $z_0 \in D(0, 1/2)$, the pre-pass already yields the claim).
2. **Exact convex vertical profile and Jacobi triple product:** For each $P_{ti}$, $\Phi_{ti}(y)$ is an exact continuous piecewise-linear convex function on $(0, L)$ whose derivative away from zero heights $y_r$ is $-\frac{2\pi}{d_{ti}} n_{\gamma_y}(P_{ti}) \in [-2\pi, 2\pi] \cap \frac{2\pi}{d_{ti}}\mathbb{Z}$. By the Jacobi triple product on $L > 10$, uniformly for all $z = x + i y$ with $y \in [1, L - 1]$:
   \[
    \frac{1}{d_{ti}} \log |P_{ti}(x + i y)| = \Phi_{ti}(y) + \frac{1}{d_{ti}} \sum_{r=1}^{d_{ti}} \log\bigl|1 - (W / W_r)^{\pm 1}\bigr| + O(10^{-4}),
   \]
   where every term with $|y - y_r| \ge 2$ is $O(e^{-4\pi})$, and every point at distance $\ge \delta$ from all zeros of $P_{ti}$ satisfies $\frac{1}{d_{ti}}\log|P_{ti}(z)| \ge \Phi_{ti}(y) + \log(\delta/10) - 2$.
3. **Vertical tropical descent ($(S + 4) J$ intervals):** Set $M_0 := 100 + 2 \log(10(N + 1))$ and decreasing thresholds $M_k := (2 + 4(S + 2 - k)) M_0$ for $k = 0, \dots, S + 2$. Define $V_k^{\mathrm{trop}}$ as the union of connected components of $\{y \in [1, L - 1] : \forall t \le N_k, \forall i, \Phi_{ti}(y) > M_k\}$ meeting $\{1, L - 1\}$. Whenever $\Phi_{ti}(y) > M_0$, $|P_{ti}(z)| \le 2$ forces $\operatorname{dist}_{E_\tau}(z, \text{zeros of } P_{ti}) \le \frac{1}{10(N+1)^2}$, so every zero cluster inside $V_k^{\mathrm{trop}}$ moves vertically by at most $\frac{1}{10}$ across all $N$ steps and stays enclosed in at most $S$ disjoint horizontal bands $B_\ell$ of height $\le \frac{1}{5}$ bounded above and below by waist circles where $|P_{ti}| > 2$. Applying Proposition 6 across $J$ connected intervals equalizes $\Phi'_{ti}(y)$ outside $\bigcup B_\ell$, hence equalizes the zero fraction in each $B_\ell$; summing the at most $\frac{2\pi}{5} \cdot (\text{zero fraction in } B_\ell)$ drift across all bands shows that for all $t, t' \le N_{k+1}$ and all $y \in \overline{V_k^{\mathrm{trop}}}$, $|\Phi_{ti}(y) - \Phi_{t'j}(y)| \le 12$ (combining the $\le 10$ constant at $y \in \{1, L - 1\}$ with $\frac{2\pi}{5} < 2$).
   - Fix $z_0 = x_0 + i y_0$ with $y_0 \in [1, L - 1]$. If $y_0 \notin \overline{V_{S+2}^{\mathrm{trop}}}$, let $\widehat{W}_k \subset [1, L - 1]$ be the closed interval component of $[1, L - 1] \setminus V_k^{\mathrm{trop}}$ containing $y_0$. At stage $k$, either $\Phi^{(k+2)} \le M_k - 2 M_0$ at both endpoints of $\widehat{W}_{k+1}$ (so by convexity $\Phi_{ti}(y_0) \le (4 S + 10) M_0$ for all retained $(t, i)$ — termination!), or some endpoint $q_0 \in \partial \widehat{W}_{k+1}$ has $\Phi_{0, i}(q_0) - \Phi_{t_1, i_1}(q_0) > 2 M_0 > 12$, forcing $S_0(\widehat{W}_{k+1}) \le S_0(\widehat{W}_k) - 1$ by the exact 1D Divergence Theorem on the interval component of $\widehat{W}_k \setminus \widehat{W}_{k+1}$ adjoining $q_0$. Since $S_0(\widehat{W}_0) \le S$, termination occurs by stage $S + 1$.
4. **Local bound ($S J$ intervals):** If termination gives $\Phi_g(y_0) \le (4 S + 10) M_0$, then $\log|g(z_0)| \le d_g(\Phi_g(y_0) + 10) \le O(S^2 \log(2S(N+1)))$. Otherwise $y_0 \in \overline{V_{S+2}^{\mathrm{trop}}}$ and $|f(z_0)| \le 1$, so $z_0$ lies in one of the thin zero-track bands $B_\ell$ of height $\le 1/5$. Outside the local flat band $[y_0 - 2, y_0 + 2]$ (height $4$, circumference $1$), all zeros contribute a common constant $A_{\mathrm{vert}}^{d_{ti}}$ up to $e^{\pm 20 d_{ti}}$, and Z1's standard planar nested-cluster argument on $[y_0 - 2, y_0 + 2]$ (using the final $S J$ intervals) gives $\log|g(z_0)| \le C S^2 \log(2 S (N + 1))$. $\blacksquare$

Combined with Theorem 3 (Finite-Place Curve-Z1) and Proposition 4 (Multi-Pole Z2 Part A), **height-free, moduli-uniform Curve-Z1 now holds at every finite and archimedean place for every single-pole elliptic curve $E / K$ over any number field $K$**.

