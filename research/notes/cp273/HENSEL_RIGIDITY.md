# Quadratic Second-Digit Pullbacks, $l$-adic Hensel Rigidity, and $\Phi_5$ Real-Quadratic Tilt

> **Independent audit.** The later independent audit records counterexamples and qualifications for these claims. [Cp275 report](../cp275/AUDIT_CP273_274.md)

Solo solver paper mathematics, independent review pending. This directly addresses the surviving all-positive orientation ($S = B$) and the sign-descent and translation-wiring restrictions left open in [cp271/JOINT.md](../cp271/JOINT.md), [cp271/COVERS.md](../cp271/COVERS.md), and [cp271/TILT.md](../cp271/TILT.md) (independently audited in [cp272](../cp272/AUDIT_CP269_271.md)). We use the inclusive sum-of-divisors map $\sigma$ with full merged exponents in $\{2, 4\}$ on clean alternating segments avoiding $2, 3, 5$.

---

## 1. Exact Second-Order Quadratic Law for $S = B$ (Theorem A)

Consider a clean low-to-high return $F(p_i) = p_i^2 + p_i + 1 = \prod_j h_j^{B_{ij}}$ with $p_i \equiv -1 \pmod 3$, $p_i \equiv 1 \pmod 5$, $h_j \equiv 1 \pmod 3$, $h_j \not\equiv 1 \pmod 5$, and signed Eisenstein matrix $S$ of $p_i - \omega$ ($\omega^2 + \omega + 1 = 0$, $\delta = \omega - \bar\omega$). Let $c \in \ker_{\mathbb Z}(B^T) \cap \ker_{\mathbb Z}(S^T)$ be any integral vector annihilating both the ordinary matrix $B$ and the signed matrix $S$ (when $S = B$ up to column reversals, this is the entire left kernel $\ker_{\mathbb Z}(B^T)$).

Since $3 \nmid F(p_i)$, each $p_i - \omega$ is coprime to $p_i - \bar\omega$, so for each split prime ideal pair $\mathfrak q_j, \bar{\mathfrak q}_j$ above $h_j$, the valuations in $p_i - \omega$ are $\frac{1}{2}(B_{ij} + S_{ij})$ and $\frac{1}{2}(B_{ij} - S_{ij})$. Thus $c^T B = c^T S = 0$ implies that every finite prime-ideal valuation cancels in $\prod_i (p_i - \omega)^{c_i}$, giving an exact Eisenstein unit identity:
\[
 \prod_i (p_i - \omega)^{c_i} = \zeta \in \mu_6. \tag{1}
\]

**Theorem A.** *Under the clean return hypotheses above, for every $c \in \ker_{\mathbb Z}(B^T) \cap \ker_{\mathbb Z}(S^T)$:*

1. *(Four-term distinctness exclusion.)* If $B_{i_1} + B_{i_2} = B_{i_3} + B_{i_4}$ and $S_{i_1} + S_{i_2} = S_{i_3} + S_{i_4}$, then $\{p_{i_1}, p_{i_2}\} = \{p_{i_3}, p_{i_4}\}$. In particular, no actual distinct-prime realization of the base ($M = 1$) `cp256` template or the base `cp270/CONTROL` graph can carry the all-positive orientation $S = B$ on even a single return.
2. *(Exact mod-$3$ quadratic law, no sum condition.)* With $t_i = (p_i + 1)/3 \in \mathbb Z$ and $y_i = -t_i \bmod 3$ as in [cp271/JOINT.md](../cp271/JOINT.md) §2,
\[
 \sum_i c_i y_i^2 \equiv 0 \pmod 3 \qquad \text{and} \qquad \sum_i c_i t_i \equiv 0 \pmod 9. \tag{2}
\]
3. *(Exact mod-$5$ divisibility and affine quadratic law.)* Put $S_c = \sum_i c_i$ and $y_i = (p_i - 1)/5 \in \mathbb Z$ (matching $d(p_i) \equiv y_i \pmod 5$). Then necessarily $20 \mid S_c$ (so any $c$ with $20 \nmid S_c$ already rules out the return at mod $25$). When $S_c = 20 k$,
\[
 \sum_i c_i y_i^2 \equiv 2 k = 2 \left(\frac{\sum_i c_i}{20}\right) \pmod 5. \tag{3}
\]

### Proof

Write $p_i = -1 + 3 t_i$, so $p_i - \omega = \omega^2(1 + 3\omega t_i)$. Reducing (1) modulo $3$ yields $\zeta \equiv \omega^{2 S_c} \pmod 3$. Since $\mu_6$ injects into $(\mathbb Z[\omega]/3\mathbb Z[\omega])^\times$, we have $\zeta = \omega^{2 S_c}$ exactly, hence
\[
 \prod_i (1 + 3\omega t_i)^{c_i} = 1 \quad \text{in } \mathbb Q(\omega). \tag{4}
\]

*Part 1.* For $c = e_{i_1} + e_{i_2} - e_{i_3} - e_{i_4}$, $S_c = 0$ so $\zeta = 1$ and $(p_{i_1}-\omega)(p_{i_2}-\omega) = (p_{i_3}-\omega)(p_{i_4}-\omega)$ in $\mathbb Z[\omega]$. Equating $1$- and $\omega$-coefficients gives $p_{i_1}p_{i_2} = p_{i_3}p_{i_4}$ and $p_{i_1}+p_{i_2} = p_{i_3}+p_{i_4}$, forcing $\{p_{i_1}, p_{i_2}\} = \{p_{i_3}, p_{i_4}\}$. On base `cp256`, row $1$ of $\ker_{\mathbb Z}(B^T)$ gives $B_8 + B_{13} = B_{10} + B_{12}$ (outputs $\{0,1,2,3,6\}$ on both sides); on base `cp270/CONTROL`, there are $23$ four-term relations such as $B_{L_0} + B_{H_3} = B_{L_1} + B_{H_2}$.

*Part 2.* Expand $(1 + 3\omega t)^c = 1 + 3\omega c t + 9\omega^2 \binom{c}{2} t^2 + 27 \binom{c}{3} t^3 + \cdots$ in $\mathbb Z_3[\omega]$ (valid for all $c \in \mathbb Z$, as $\binom{c}{m} \in \mathbb Z$). Since $27 \binom{c}{3} \equiv 0 \pmod{27}$, multiplying (4) over $i$ modulo $27$ gives
\[
 1 \equiv 1 + 3\omega A_1 + 9\omega^2 \frac{A_1^2 - A_2}{2} \pmod{27}, \qquad A_1 = \sum_i c_i t_i,\quad A_2 = \sum_i c_i t_i^2.
\]
Using $\omega^2 = -1 - \omega$, both $\{1, \omega\}$-coordinates must vanish modulo $27$:
\[
 -9 \frac{A_1^2 - A_2}{2} \equiv 0 \pmod{27}, \qquad 3 A_1 - 9 \frac{A_1^2 - A_2}{2} \equiv 0 \pmod{27}.
\]
The second congruence modulo $9$ gives $3 \mid A_1$, hence $A_1^2 \equiv 0 \pmod 9$. The first congruence then forces $A_2 \equiv 0 \pmod 3$ (and since $t_i \equiv -y_i \pmod 3$, $\sum c_i y_i^2 \equiv 0 \pmod 3$), after which the second forces $A_1 \equiv 0 \pmod 9$.

*Part 3.* From $\prod F(p_i)^{c_i} = 1$ with $F(1 + 5 y_i) = 3(1 + 5 y_i + \frac{25}{3} y_i^2)$: reducing modulo $5$ gives $3^{S_c} \equiv 1 \pmod 5$, so $4 \mid S_c$. Applying $d(u) = (u^4 - 1)/20 \bmod 5$ of [cp271/JOINT.md](../cp271/JOINT.md) §3 gives $\sum c_i (y_i - 1) \equiv 0 \pmod 5$, whereas $\psi(U) = 0$ gives $\frac{1}{3} \sum c_i y_i \equiv 0 \pmod 5$. Comparing gives $5 \mid S_c$, hence $20 \mid S_c$. Write $S_c = 20 k$. Since $5 \mid \sum c_i y_i$, taking $5$-adic logarithms modulo $125$ in $\mathbb Q_5(\omega)$ (where $\alpha = (1-\omega)^{-1} = (2+\omega)/3$ satisfies $\alpha - \bar\alpha = \alpha^2 - \bar\alpha^2 = \delta/3$, and $3^{20} \equiv 1 + 25 \pmod{125}$ gives $\log_5(3^{20}) \equiv 25 \pmod{125}$):
\[
 0 = \log_5\!\left(\prod_i F(p_i)^{c_i}\right) \equiv 25 k + 5 \sum_i c_i y_i - \frac{25}{6} \sum_i c_i y_i^2 \pmod{125},
\]
\[
 0 = \frac{1}{2\delta} \log_5\!\left(\prod_i (R(p_i)/R(1))^{6 c_i}\right) \equiv 5 \sum_i c_i y_i - \frac{25}{2} \sum_i c_i y_i^2 \pmod{125}.
\]
Subtracting the second from the first cancels $5\sum c_i y_i$ and yields $25 k + \frac{25}{3} \sum c_i y_i^2 \equiv 0 \pmod{125}$, hence $\sum c_i y_i^2 \equiv -3 k \equiv 2 k \pmod 5$. $\blacksquare$

---

## 2. Local-Adelic Barrier for Role-Compatible Orientations (Theorem D)

Consider a finite window of clean alternating $\{2, 4\}$ transfers $(A_r, B_r)$ ($r = 1, \dots, s_0$) with signed matrices $S_r$ on the returns $B_r$. Call a partition $\mathcal R = (\mathcal R_{\rm high}, \mathcal R_{\rm low})$ of the high and low vertices **equitable** if, for every date $r$, every high vertex in role $\alpha \in \mathcal R_{\rm high}$ sends the same count $\bar A_{r, \alpha \beta}$ of copies into each low role $\beta \in \mathcal R_{\rm low}$, and every low vertex in role $\beta$ sends the same count $\bar B_{r, \beta \alpha}$ of copies into each high role $\alpha$. Call $S_r$ **role-compatible** with $\mathcal R$ if the indicator vector $\mathbf 1_\beta$ of every low role $\beta \in \mathcal R_{\rm low}$ lies in $\operatorname{im}_{\mathbb Q}(S_r)$ — equivalently, every integral relation $c \in \ker_{\mathbb Z}(S_r^T)$ satisfies $\sum_{i \in \beta} c_i = 0$ for every $\beta \in \mathcal R_{\rm low}$.

On `cp256` (and every $M$-sheet cover of `cp256` with arbitrary bijections), the $3$ high roles $\{0, c, d\}$ (of sizes $M, 5M, 2M$) and $2$ low roles $\{P, Q\}$ (of sizes $4M, 8M$) form an equitable partition; a base sign matrix $S$ passing `TILT` (4) ($u = \mathbf 1_P \in \operatorname{im}_{\mathbb Q} S$) is role-compatible precisely when $\mathbf 1_{12} \in \operatorname{im}_{\mathbb Q} S$ (so $\mathbf 1_Q = \mathbf 1_{12} - \mathbf 1_P \in \operatorname{im}_{\mathbb Q} S$). On `cp270/CONTROL`, $\{A, B, C\}$ and $\{L, D, H, T\}$ form an equitable partition, and $S = B_{270}$ is role-compatible.

**Theorem D (Local-Adelic Barrier).** *Suppose $(A_r, B_r, S_r)$ is equitable and role-compatible for $\mathcal R$. Let $l$ be any prime such that the role-collapsed derivatives $F'(p_\beta), G'(h_\alpha)$ are $l$-adic units at a clean residue tuple (in particular $l = 3$ unconditionally, and $l = 5$ for any role-constant valid mod-$5$ residue tuple). Then for any choice of terminal role representatives $(h_\alpha^{(0)})_{\alpha \in \mathcal R_{\rm high}}$ in $\mathbb R_{>0}$ (respectively $\mathbb Z_l$), the role-collapsed ordinary equations*
\[
 F(p_\beta) = \prod_\alpha h_\alpha^{\bar B_{r, \beta\alpha}}, \qquad
 G(h_\alpha) = \prod_\beta p_\beta^{\bar A_{r, \alpha\beta}}
\]
*have a unique backward solution across the entire window in $\mathbb R_{>0}$ (respectively $\mathbb Z_l$, by Hensel's lemma). Replicating each role value across all vertices in that role solves every ordinary equation and every $\Phi_3$ Eisenstein unit equation $\prod_i R(p_i)^{c_i} = 1$ ($c \in \ker_{\mathbb Z}(S_r^T)$) identically in $\mathbb R$ and in $\mathbb Q_l(\omega)$.*

*Proof.* Uniqueness over $\mathbb R_{>0}$ follows from strict monotonicity of $F, G$ on $(0, \infty)$; over $\mathbb Z_l$ it follows from Hensel's lemma since $F'(p) \equiv -1 \pmod 3$, $G'(h) \equiv 1 \pmod 3$ and $F'(p) \equiv 3 \pmod 5$, $G'(h) \equiv 4/(h-1) \pmod 5$ are units. On the replicated vector, for every $c \in \ker_{\mathbb Z}(S_r^T)$, $\sum_{i \in \beta} c_i = 0$ for each $\beta$, so $\prod_i R(p_{\text{role}(i)})^{c_i} = \prod_\beta R(p_\beta)^0 = 1$ identically. $\blacksquare$

**Consequence.** No pure $\Phi_3$ finite-place *inconsistency* test at any prime $l$ and any precision $l^k$ can ever rule out a role-compatible orientation (including all $62{,}488$ Class-II base sign tables on `cp256`, and all-positive $S = B$). Eliminating them requires **prime distinctness** (Sections 3–4) or **$\Phi_5$ high-phase relations** (Section 5).

---

## 3. General $l$-adic Hensel Rigidity on Equitable Partitions (Theorem B)

Maintain the setup of Section 2 on a window of $s_0$ clean alternating returns $(A_r, B_r, S_r)$ ($r = 1, \dots, s_0$, with $r = s_0$ latest and $n$ terminal high vertices). Fix $l \in \{3, 5\}$ and assume the terminal high residues mod $l$ depend only on high role (automatic at $l = 3$; at $l = 5$, on `cp256` this means $(4, 2^7)$ or $(2, 4^5, 3^2)$ across sheets). Let $W_{\rm role} \subset \mathbb Z_l^n$ be the primitive direct summand of vectors constant on each high role $\alpha \in \mathcal R_{\rm high}$ ($\dim W_{\rm role} = |\mathcal R_{\rm high}|$). Let $D_l$ be the stacked mod-$l$ Jacobian of [cp271/JOINT.md](../cp271/JOINT.md) built from the genuine integral left kernels $\ker_{\mathbb Z}(S_r^T)$ reduced modulo $l$. By Theorem D, $W_{\rm role} \bmod l \subseteq \ker_{\mathbb F_l}(D_l)$ always.

**Theorem B (First-Order $l$-adic Hensel Rigidity).** *Assume $(A_r, B_r, S_r)$ is equitable and role-compatible for $\mathcal R$, with role-constant high residues modulo $l \in \{3, 5\}$, and assume at least one high role $\alpha_* \in \mathcal R_{\rm high}$ has $|\alpha_*| \ge 2$.*

1. *(Terminal sharp rank: finite-window exclusion.)* If
\[
 \operatorname{rank}_{\mathbb F_l}(D_l) = n - |\mathcal R_{\rm high}|, \tag{5}
\]
*then the window has **no actual distinct-prime realization** (no height bound, no width bound, no mixing, no abelian translation wiring, and no stationarity of $S_r$ required).*
2. *(Pushed sharp rank: exponential residence.)* More generally, on an $N$-return interval in which every $s_0$-return subwindow satisfies the above equitable, role-compatible hypotheses, suppose that for a fixed $t \ge 1$ the $t$-step backward mod-$l$ linear transfer $M_{t, l}$ maps $\ker_{\mathbb F_l}(D_l)$ into $W_{\rm role} \bmod l$ on every $s_0$-return subwindow. Then all distinct primes in role $\alpha_*$ at high date $H_{N - m t}$ (with $m = \lfloor (N - s_0)/t \rfloor$) are congruent modulo $l^{m + 1}$, whence
\[
 L_N \ge L_{N - m t} \ge 4 \left(1 + \left\lfloor \frac{N - s_0}{t} \right\rfloor\right) \log l, \qquad N \ll_{s_0, t} 1 + L_N. \tag{6}
\]

### Proof

*Key linearizing lemma ($k \ge 1$).* Suppose at the terminal date $H_{s_0}$ of an $s_0$-return window, the actual primes satisfy $h_v \equiv h_{\text{role}(v)}^{(0)} \pmod{l^k}$ for some $k \ge 1$ and role representatives $h_\alpha^{(0)} \in \mathbb Z_l$. Let $(h_\alpha^{(0), r}, p_\beta^{(0), r}) \in \mathbb Z_l$ be the unique backward role-collapsed orbit of Theorem D. Write $h_v = h_{\text{role}(v)}^{(0)}(1 + l^k \tilde\delta_v)$ with $\tilde\delta_v \in \mathbb Z_l$. Since $F'(p_\beta^{(0), r}), G'(h_\alpha^{(0), r}) \in \mathbb Z_l^\times$ and $F(p + l^k\Delta) = F(p) + l^k F'(p)\Delta + O(l^{2k})$ (and similarly for $G$ and monomial products), Hensel's lemma along the backward transfers shows that at every return $r \in \{1, \dots, s_0\}$, $p_i^{(r)} = p_{\text{role}(i)}^{(0), r}(1 + l^k \tilde\varepsilon_i^{(r)})$ and $h_v^{(r)} = h_{\text{role}(v)}^{(0), r}(1 + l^k \tilde\delta_v^{(r)})$ satisfy the exact linearized Jacobian relations modulo $l^k$:
\[
 \tilde\varepsilon^{(r)} \equiv J_{B, r}^{(0)} \tilde\delta^{(r)} \pmod{l^k}, \qquad
 \tilde\delta^{(r-1)} \equiv J_{A, r}^{(0)} \tilde\varepsilon^{(r)} \pmod{l^k}. \tag{7}
\]
Now fix any $c \in \ker_{\mathbb Z}(S_r^T)$. By role-compatibility, $\sum_{i \in \beta} c_i = 0$ for each $\beta$, so $\sum_i c_i = 0$ and $\prod_i R(p_{\text{role}(i)}^{(0), r})^{c_i} = 1$ in $\mathbb Q_l(\omega)$. At $l = 3$, the unit $U = \prod_i R(p_i^{(r)})^{c_i} = \omega^{\sum c_i} = 1$ already; at $l = 5$, $U^6 = 1$ with $6 \in \mathbb Z_5^\times$. For every $i$ and $z_i = l^k p_{\text{role}(i)}^{(0), r} \tilde\varepsilon_i^{(r)}$,
\[
 \frac{R(p_{\text{role}(i)}^{(0), r} + z_i)}{R(p_{\text{role}(i)}^{(0), r})}
 = 1 + \frac{\delta z_i}{F(p_{\text{role}(i)}^{(0), r}) + z_i(p_{\text{role}(i)}^{(0), r} - \omega)}
 \equiv 1 + l^k \delta \frac{p_{\text{role}(i)}^{(0), r}}{F(p_{\text{role}(i)}^{(0), r})} \tilde\varepsilon_i^{(r)} \pmod{l^{2k}\delta\,\mathbb Z_l[\omega]},
\]
since $F(p) \in \mathbb Z_l^\times$. Writing $u_i = l^k \delta \alpha_i$ ($\alpha_i \in \mathbb Z_l[\omega]$), note that $u_i^2 = -3 l^{2k} \alpha_i^2 \in l^{2k} \delta \mathbb Z_l[\omega]$ (at $l = 3$, $3/\delta = -\delta \in \mathbb Z_3[\omega]$; at $l = 5$, $\delta \in \mathbb Z_5[\omega]^\times$), and $u_i^m \in l^{2k} \delta \mathbb Z_l[\omega]$ for all $m \ge 2$ and $k \ge 1$. Because all binomial coefficients $\binom{c_i}{m}$ (and $\binom{6 c_i}{m}$) are integers, expanding $\prod_i (R(p_i^{(r)})/R(p_{\text{role}(i)}^{(0), r}))^{m_l c_i} = 1$ ($m_3 = 1$, $m_5 = 6$) modulo $l^{2k}\delta$ and dividing by $m_l l^k \delta$ gives
\[
 \sum_i c_i \frac{p_{\text{role}(i)}^{(0), r}}{F(p_{\text{role}(i)}^{(0), r})} \tilde\varepsilon_i^{(r)} \equiv 0 \pmod{l^k}. \tag{8}
\]
Stacking (8) after (7) over $r = 1, \dots, s_0$ produces a $\mathbb Z_l$-matrix $L^{(0)}$ such that: (i) $L^{(0)} \tilde\delta \equiv 0 \pmod{l^k}$, (ii) $W_{\rm role} \subseteq \ker_{\mathbb Z_l}(L^{(0)})$ identically (by equitability and role-compatibility), and (iii) $L^{(0)} \bmod l$ equals $D_l$ up to the unit scalar $-1$ ($l = 3$) or $1/3$ ($l = 5$).

*Proof of Part 1.* We prove by induction on $m \ge 0$ that $h_v \equiv h_{\text{role}(v)}^{(m)} \pmod{l^{2^m}}$ for all $v$. The base case $m = 0$ ($k = 1$) holds by role-constant residues mod $l$. Given $k = 2^m$, (i)–(iii) and $\operatorname{rank}_{\mathbb F_l}(D_l) = n - \dim W_{\rm role}$ imply that the induced map $\bar L^{(m)} : \mathbb Z_l^n / W_{\rm role} \to \mathbb Z_l^r$ is injective modulo $l$, hence has all Smith factors in $\mathbb Z_l^\times$. Thus $L^{(m)} \tilde\delta \equiv 0 \pmod{l^k}$ forces $\tilde\delta \in W_{\rm role} + l^k \mathbb Z_l^n$, i.e. $\tilde\delta_v \equiv \tilde\delta_{\text{role}(v)} \pmod{l^k}$. Updating $h_\alpha^{(m+1)} = h_\alpha^{(m)}(1 + l^k \tilde\delta_\alpha)$ yields $h_v \equiv h_{\text{role}(v)}^{(m+1)} \pmod{l^{2k}}$, completing the induction. Letting $m \to \infty$ forces $h_v = h_w$ in $\mathbb Z_l$ (hence in $\mathbb Z$) for all $v, w \in \alpha_*$, contradicting prime distinctness.

*Proof of Part 2.* Let $m = \lfloor (N - s_0)/t \rfloor$ and set $d_j = N - j t$ for $j = 0, 1, \dots, m$, so every $d_j \ge s_0$ has a full $s_0$-return preceding subwindow. We prove by induction on $j$ that all primes at high date $H_{d_j}$ agree on each high role modulo $l^{j + 1}$. For $j = 0$, this is the mod-$l$ residue hypothesis. Given role-agreement modulo $l^k$ ($k = j + 1 \ge 1$) at $H_{d_j}$, Hensel's lemma along backward transfers preserves role-agreement modulo $l^k$ on all earlier dates, so the key lemma applies to the $s_0$-return subwindow ending at $H_{d_j}$, giving $L^{(j)} \tilde\delta^{(d_j)} \equiv 0 \pmod{l^k}$ and in particular $D_l \tilde\delta^{(d_j)} \equiv 0 \pmod l$. Thus $\tilde\delta^{(d_j)} \bmod l \in \ker_{\mathbb F_l}(D_l)$. Applying $t$ backward linearized transfers (7) modulo $l$ gives $\tilde\delta^{(d_{j+1})} \equiv M_{t, l} \tilde\delta^{(d_j)} \in W_{\rm role} \pmod l$, which upgrades role-agreement at $H_{d_{j+1}}$ from $l^k$ to $l^{k+1}$. At $j = m$, taking any two distinct primes $p \ne q$ in role $\alpha_*$ at date $H_{d_m}$ gives $\max(p, q) \ge |p - q| \ge l^{m + 1}$. Since $L_r$ is nondecreasing and every high prime carries exponent $4$, $L_N \ge L_{d_m} \ge 4 \log(\max(p, q)) \ge 4(m + 1)\log l$, yielding $N \le s_0 + t \cdot \frac{L_N}{4 \log l} \ll_{s_0, t} 1 + L_N$. $\blacksquare$

---

## 4. Second-Order $l$-adic Hensel Rigidity for All-Positive Covers (Theorem C)

When $S_r = B_r$ (all-positive orientation), $D_l = 0$ identically, so Theorem B has rank $0$. On `cp256` (with two low roles $P, Q$), Theorem A and a second-order expansion recover Hensel rigidity cleanly.

**Theorem C (Second-Order Hensel Rigidity for All-Positive Covers of `cp256`).** *Fix $l \in \{3, 5\}$ and consider a window of $s_0$ consecutive clean returns on an $M$-sheet cover of `cp256` ($M \ge 1$, arbitrary time-varying permutations) carrying role-compatible signed matrices $S_r$ (in particular $S_r = B_r$). Let $K_{r, \cap} := \ker_{\mathbb Z}(S_r^T) \cap \ker_{\mathbb Z}(B_r^T)$ and $D_{P, Q} := \operatorname{diag}(\mathbf 1_{4M}, \mathbf 0_{8M})$.*

1. *(Second-order linearization at $k \ge 2$.)* Suppose at the terminal date $H_{s_0}$, all primes satisfy $h_{j, s} \equiv h_{\text{role}(j)}^{(0)} \pmod{l^k}$ with $k \ge 2$. Let $(h_{\text{role}}^{(0), r}, p_{\text{role}}^{(0), r}) \in \mathbb Z_l$ be the backward 5-role collapsed orbit, and let $\mathcal A = \{r \in \{1, \dots, s_0\} : v_l(p_Q^{(0), r} - p_P^{(0), r}) = 1\}$ be the set of **active** returns (where the base first digits satisfy $y_P^{(0), r} \not\equiv y_Q^{(0), r} \pmod l$). Then for every $r \in \mathcal A$ and every $c \in K_{r, \cap}$, the logarithmic perturbations $\tilde\varepsilon^{(r)}$ of (7) satisfy
\[
 \sum_{i \in P, s} c_{i, s} \tilde\varepsilon_{i, s}^{(r)} \equiv 0 \pmod{l^{k - 1}}. \tag{9}
\]
2. *(Quadratic bootstrapping $k \to 2k - 1 \to \infty$.)* Let $L_{\rm comb}^{(\mathcal A)}$ be the $\mathbb Z_l$-matrix stacking the first-order equations (8) over all $r \in \{1, \dots, s_0\}$ together with the second-order equations $K_{r, \cap} D_{P, Q} \tilde\varepsilon^{(r)}$ over $r \in \mathcal A$. Then $W_{\rm rc} \subseteq \ker_{\mathbb Z_l}(L_{\rm comb}^{(\mathcal A)})$ identically. If $\operatorname{rank}_{\mathbb F_l}(L_{\rm comb}^{(\mathcal A)} \bmod l) = 8M - 3$, then no distinct-prime realization exists with $h_{j, s} \equiv h_{\text{role}(j)}^{(0)} \pmod{l^2}$ (bootstrapping $k = 2 \to 3 \to 5 \to 9 \to \cdots \to \infty$ forces integer equality across all sheets and within roles $c, d$).
3. *(Active-return density on the 5-role orbit.)* On the 5-role collapsed orbit of `cp256`, $y_P^{(0)} \equiv y_Q^{(0)} \pmod 3$ occurs at most once in every $3$ consecutive returns (exact period-3 cycle $(2,0) \to (0,2) \to (1,1) \to (2,0)$); at $l = 5$, it occurs at most twice in $8$ returns for $(4, 2^7)$ and at most once in $4$ returns for $(2, 4^5, 3^2)$.
4. *(Unconditional base step $k = 1 \to 2$ on $M = 2$.)* On tested $M = 2$ cyclic covers of `cp256` with $S_r = B_r$, exhaustive $\mathbb Z/2\mathbb Z$-Fourier enumeration over all $3^{15}$ mod-$3$ tuples confirms that Theorem A's quadratic equations $\sum c_{i,s} y_{i,s}^2 \equiv 0 \pmod 3$ over $4$ returns force $k = 2$ ($W_{\rm rc} \bmod 3$) one step earlier with zero non-sheet-constant survivors ([test_m2_and_skip.py](../../experiments/cp273/test_m2_and_skip.py)). Combined with Part 2, this unconditionally eliminates all-positive $S_r = B_r$ on those $M = 2$ covers.

### Proof of Parts 1–2

For $c \in K_{r, \cap}$, role-compatibility gives $\sum_{P, s} c_{i, s} = 0$ and $\sum_{Q, s} c_{i, s} = 0$, so $\prod_{i, s} (p_{\text{role}(i)}^{(0), r} - \omega)^{c_{i, s}} = 1$ in $\mathbb Z_l[\omega]$. By (1), $\prod_{i, s} (p_{i, s}^{(r)} - \omega)^{c_{i, s}} = 1$ (since $S_c = 0 \implies \zeta = 1$). Writing $p_{i, s}^{(r)} - \omega = (p_{\text{role}(i)}^{(0), r} - \omega)\bigl(1 + \frac{l^k p_{\text{role}(i)}^{(0), r} \tilde\varepsilon_{i, s}^{(r)}}{p_{\text{role}(i)}^{(0), r} - \omega}\bigr)$ and expanding modulo $l^{2k}$ in $\mathbb Z_l[\omega]$ (note $p - \omega$ is a unit in $\mathbb Z_l[\omega]$ for $l = 3, 5$ since $F(p) \in \mathbb Z_l^\times$):
\[
 \frac{p_P^{(0), r}}{p_P^{(0), r} - \omega} V_P + \frac{p_Q^{(0), r}}{p_Q^{(0), r} - \omega} V_Q \equiv 0 \pmod{l^k},
\]
where $V_P = \sum_{P, s} c_{i, s} \tilde\varepsilon_{i, s}^{(r)}$ and $V_Q = \sum_{Q, s} c_{i, s} \tilde\varepsilon_{i, s}^{(r)}$. Clearing denominators gives
\[
 p_P^{(0), r} p_Q^{(0), r} (V_P + V_Q) - \omega \bigl(p_P^{(0), r} V_P + p_Q^{(0), r} V_Q\bigr) \equiv 0 \pmod{l^k}.
\]
The $1$-component gives $V_Q \equiv -V_P \pmod{l^k}$ (as $p_P^{(0), r}, p_Q^{(0), r} \in \mathbb Z_l^\times$); substituting into the $\omega$-component yields
\[
 (p_Q^{(0), r} - p_P^{(0), r}) V_P \equiv 0 \pmod{l^k}. \tag{10}
\]
For $r \in \mathcal A$, $v_l(p_Q^{(0), r} - p_P^{(0), r}) = 1$, dividing out $l$ yields (9). If $\operatorname{rank}_{\mathbb F_l}(L_{\rm comb}^{(\mathcal A)} \bmod l) = 8M - 3$, then $L_{\rm comb}^{(\mathcal A)} \tilde\delta \equiv 0 \pmod{l^{k-1}}$ forces $\tilde\delta \in W_{\rm rc} + l^{k-1}\mathbb Z_l^{8M}$, upgrading role-agreement from $l^k$ to $l^{2k - 1}$. Because $k \ge 2 \implies 2k - 1 > k$ and updating $p_{\text{role}}^{(0), r}$ by $O(l^k)$ preserves $v_l(p_Q^{(0), r} - p_P^{(0), r}) = 1$ for every $r \in \mathcal A$, iterating on the same window drives $k \to 2k - 1 \to \infty$ and forces integer equality. $\blacksquare$

*(Remark: The same pushed-rigidity corollary as Theorem B Part 2 applies whenever $(J_A J_B)^t \ker_{\mathbb F_l}(L_{\rm comb}^{(\mathcal A)}) \subseteq W_{\rm rc} \pmod l$ and $k = 2$ holds on each $s_0$-window, upgrading $k \to k + 1$ per $t$ returns when $k \ge 2$!)*

---

## 5. $\Phi_5$ Real-Quadratic Tilt on High-to-Low Steps of `cp256` (Theorem E)

While Theorem D shows pure $\Phi_3$ tests cannot produce an inconsistency on the 5-role collapsed orbit, the high-to-low step $G(h) = \Phi_5(h) = \prod_i p_i^{A_{hi}}$ breaks it immediately at the real quadratic subfield $\mathbb Q(\sqrt 5) = \mathbb Q(\zeta_5)^+$ whenever the $\mathbb Q(\sqrt 5)$ orientation on $A$ is balanced.

In $\mathcal O_{\mathbb Q(\sqrt 5)} = \mathbb Z[\phi]$ ($\phi = (1+\sqrt 5)/2$, $\bar\phi = (1-\sqrt 5)/2$, fundamental unit $\phi$, class number $1$),
\[
 G(h) = G_+(h) G_-(h), \qquad G_+(h) = h^2 + \bar\phi h + 1,\qquad G_-(h) = h^2 + \phi h + 1.
\]
Each quadratic prime $p_i \equiv 1 \pmod 5$ splits into two conjugate prime ideals $\mathfrak P_i, \bar{\mathfrak P}_i$ in $\mathbb Z[\phi]$, giving a signed real-quadratic incidence matrix $R_A$ ($8M \times 12M$, with entries $\pm 1$ on the support of $A_{\rm lift}$). Since $A$ on `cp256` is **bipartite** between $\{0, 5, 6, 7\}$ and $\{1, 2, 3, 4\}$, the vector $a = (+1, -1, -1, -1, -1, +1, +1, +1)^T$ satisfies $a^T A = 0$ (and weight balance $3 + 5 + 6 + 6 = 5 + 5 + 5 + 5 = 20$).

Call a high-to-low step on an $M$-sheet cover of `cp256` **$\mathbb Q(\sqrt 5)$-balanced** if the signed matrix $R_A$ matches $A_{\rm lift}$ up to independent column reversals at each receiving prime $p_{i, s}$ (in particular, the all-positive $\Phi_5$ orientation $R_A = A_{\rm lift}$).

**Theorem E ($\Phi_5$ Real-Quadratic Tilt Exclusion on Arbitrary Covers).** *On an $M$-sheet cover of `cp256` with arbitrary time-varying sheet bijections (no translation wiring or sign condition on $\Phi_3$ returns), the total number of $\mathbb Q(\sqrt 5)$-balanced high-to-low dates is $O(1 + L_N)$, uniformly in $M$ and wiring.*

### Proof

At any $\mathbb Q(\sqrt 5)$-balanced high-to-low date, replicating $a$ across all $M$ sheets gives $\tilde a^T R_A = 0$ over $\mathbb Z$. Unique factorization in $\mathbb Z[\phi]$ and positivity $G_\pm(h) > 0$ yield
\[
 \prod_{s=1}^M \frac{G_+(h_{0,s}) G_+(h_{5,s}) G_+(h_{6,s}) G_+(h_{7,s})}{G_+(h_{1,s}) G_+(h_{2,s}) G_+(h_{3,s}) G_+(h_{4,s})} = \phi^k \quad (k \in \mathbb Z),
\]
and dividing by its $\mathbb Q(\sqrt 5)$-conjugate gives $\sum_{h, s} \tilde a_{h, s} \log(G_+(h_{h,s})/G_-(h_{h,s})) = 2 k \log \phi$.

For all $h \ge 7$, $\log(G_+(h)/G_-(h)) = -\frac{\sqrt 5}{h} + O(h^{-2})$ and $|\log(G_+(h)/G_-(h))| \le \frac{3}{h} \le 6 g_h$, where $g_h = \log(G(h)/h^4) \ge \frac{1}{2h}$. Hence on any sequence of balanced dates with total one-step Euler gain $\sum_{h, s} g_{h, s} \to 0$, we have $\min h \to \infty$ and $|2 k \log \phi| \le 6 \sum g_{h, s} \to 0$, forcing $k = 0$ identically! Now apply [cp271/TILT.md](../cp271/TILT.md) §§1–2 at scale $\sigma = 3$ (the anchor weight $w_0 = 3$, strictly below $w_1 = \dots = w_5 = 5$ and $w_6 = w_7 = 6$). At $w_0 = 3$, $-\log(G_+(h_{0,s})/G_-(h_{0,s})) = (\sqrt 5 + o(1)) Y_{0, s}$, while at $w \in \{5, 6\}$, $|\log(G_+(h)/G_-(h))| = o(Y)$ uniformly. Dividing by $Z_t$ and using $\sum Y^* \le 1/3$ gives
\[
 \sum_{s=1}^M Y^*_{0, s} = o(1).
\]
On the other hand, the high-to-low bipartite graph $A$ of `cp256` is connected, so by [cp271/TILT.md](../cp271/TILT.md) §3, whenever $\|\nu_t - \rho_t\|_1 \to 0$, every type sum $\sum_s Y^*_{h, s}$ converges to $1/160$, contradicting $\sum_s Y^*_{0, s} = o(1)$. Therefore every balanced high-to-low date incurs a uniform lower bound $\sum g_{h, s} + \|\nu_t - \rho_t\|_1^2 \ge \delta_0 > 0$. Summing over the interval via [cp271/TILT.md](../cp271/TILT.md) (2) bounds the total count of such dates by $O(1 + L_N)$, uniformly in $M$ and wiring. $\blacksquare$

*(Limitation: Because $A_{\rm lift}$ is $8M \times 12M$, generic non-balanced $\mathbb Q(\sqrt 5)$ orientations on $A_{\rm lift}$ have $\ker_{\mathbb Z}(R_A^T) = 0$ and evade Theorem E.)*
