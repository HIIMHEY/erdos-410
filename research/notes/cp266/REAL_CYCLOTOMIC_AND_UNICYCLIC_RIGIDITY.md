# Full Primitive Galois Decomposition, Totally Real Cyclotomic Collapse, Unicyclic Holonomy Rigidity, and Width-Free $\Phi_5$-Tree Exclusions (`cp266`)

**Status.** Solo paper mathematics with exact symbolic/numerical verification receipt ([verify_cp266.py](../../experiments/cp266/verify_cp266.py), [RESULT.json](../../experiments/cp266/RESULT.json)); independent review pending. Does **not** yet prove unconditional exponential growth or full Erdős #410. Delivers four interlocking structural advances across both atomic/finite-shape regimes and the completely width-free / diffuse $\{2, 4\}$ regime:
1. removes the squarefree restriction across **all** odd $d \ge 3$ and unlocks the **totally real cyclotomic subfield $K_d^+ = \mathbb{Q}(\zeta_d + \zeta_d^{-1})$** ($n_d^+ > 0$ for every odd $d \ge 5$, including $d = 5$ and non-squarefree $d = 9, 25, 27, 45$), lifting real-subfield kernel vectors directly to $U^{(k)} = 1$ with zero real-unit wraparound;
2. establishes the **exact unicyclic holonomy dichotomy** and **universal $k \le 2$ isolation** ($2(S_{t,\ell}^{\mathcal{A}}|_C)^{-1}$ integral across all even cycles, odd cycles, and weight-$2$ self-loops) whenever exponent-$2$ recipients at an odd prime $\ell \ge 5$ match without real or imaginary kernels, **unconditionally eliminating** the $\ell \ge 5$ multiplier hypothesis of [cp264](../cp264/OMITTED_FACTOR_TORUS_COLLAPSE.md) Corollary 5 and [cp265](../cp265/UNBOUNDED_WIDTH_ATOMIC_COLLAPSE.md) Corollary 4 and ruling out equal quartic shares in $\{2, 4\}$ without `TORUS.md` or $r = 1$;
3. proves **completely width-free** (diffuse-regime $\mu_t = 0$ allowed!) 4-way signed reciprocal-mass equipartition on arbitrary $\Phi_5$-tree components and rules out **all** odd-degree $\Phi_5$-tree components on $v \le 6$ vertices ($K_2, K_{1,3}, K_{1,5}, S_{2,2}$) on every $\{2, 4\}$ date with $p_{\min} > Y_0 = 10^{10}$.

---

## 1. Full primitive Galois decomposition for all odd $d \ge 3$

Let $d \ge 3$ be **any** odd integer (squarefree, prime-power, or arbitrary composite), with prime factorization $d = \prod p^{a_p}$, Galois group $G_d := (\mathbb{Z}/d\mathbb{Z})^\times$, and half-system $\mathcal{U}_d^+ := \{a \in \mathbb{Z} : 1 \le a < d/2,\ \gcd(a, d) = 1\}$ of size $n_d := \varphi(d)/2$. Define the primitive character count
\[
  \psi(d) := \prod_{p \parallel d}(p - 1) \prod_{\substack{p^a \parallel d \\ a \ge 2}} p^{a - 2}(p - 1)^2,
  \qquad
  n_d^- := \frac{\psi(d)}{2},
  \qquad
  n_d^+ := \frac{\psi(d)}{2} - \mathbf{1}_{d\text{ squarefree}}.
\]
Note that $n_d^- \ge 1$ for all odd $d \ge 3$, and $n_d^+ \ge 1$ for **all** odd $d \ge 5$ (for $d = 5$, $n_5^- = 2, n_5^+ = 1$; for $d = 9$, $n_9^- = 2, n_9^+ = 2$).

Define the **primitive odd** and **primitive nontrivial even** $\mathbb{Q}$-subspaces $\mathcal{V}_{d,-}^{\mathrm{prim}}, \mathcal{V}_{d,+}^{\mathrm{prim}} \subseteq \mathbb{Q}^{\mathcal{U}_d^+}$ by extending $w = (w_a)_{a \in \mathcal{U}_d^+}$ to $G_d$ via $w_{-a} = -w_a$ (odd) or $w_{-a} = +w_a$ (even) and imposing:
- for every prime $p$ with $p^2 \mid d$ and every $r \in (\mathbb{Z}/(d/p)\mathbb{Z})^\times$, the fiber-sum condition
  \[
    \sum_{\substack{a \in G_d \\ a \equiv r \bmod (d/p)}} w_a = 0; \tag{1}
  \]
- and for $\mathcal{V}_{d,+}^{\mathrm{prim}}$, also the zero-total-sum condition $\sum_{a \in \mathcal{U}_d^+} w_a = 0$ (which is already implied by (1) whenever $d$ is non-squarefree).

**Theorem 1 (Full Primitive Galois Invertibility).**
For every odd integer $d \ge 3$:
1. $\mathcal{V}_{d,-}^{\mathrm{prim}}$ and $\mathcal{V}_{d,+}^{\mathrm{prim}}$ are $G_d$-invariant $\mathbb{Q}$-subspaces of $\mathbb{Q}^{\mathcal{U}_d^+}$ of dimensions $\dim_{\mathbb{Q}} \mathcal{V}_{d,-}^{\mathrm{prim}} = n_d^-$ and $\dim_{\mathbb{Q}} \mathcal{V}_{d,+}^{\mathrm{prim}} = n_d^+$.
2. The $n_d \times n_d$ sine matrix $M_d := (\sin(2\pi u a / d))_{u, a \in \mathcal{U}_d^+}$ is **injective** on $\mathcal{V}_{d,-}^{\mathrm{prim}} \otimes_{\mathbb{Q}} \mathbb{R}$, and the $n_d \times n_d$ cosine matrix $C_d := (2\cos(2\pi u a / d))_{u, a \in \mathcal{U}_d^+}$ is **injective** on $\mathcal{V}_{d,+}^{\mathrm{prim}} \otimes_{\mathbb{Q}} \mathbb{R}$.

*Proof.* On $\mathbb{C}^{G_d}$, the characters $\chi \in \widehat{G_d}$ form an orthogonal eigenbasis of the Galois Fourier operator $(Tf)(u) := \sum_{a \in G_d} f(a) \zeta_d^{ua}$, with $(T\chi)(u) = \overline{\chi(u)}\tau(\chi)$. By the classical imprimitive Gauss sum formula $\tau(\chi) = \mu(d/f_\chi)\chi^*(d/f_\chi)\tau(\chi^*)$ (where $f_\chi \mid d$ is the conductor of $\chi$ and $\chi^*$ its inducing primitive character), $\tau(\chi) \ne 0$ if and only if for every prime $p$ with $p^2 \mid d$, $v_p(f_\chi) = v_p(d)$—i.e., $\chi$ does not factor through $(\mathbb{Z}/(d/p)\mathbb{Z})^\times$. A function $f \in \mathbb{C}^{G_d}$ is orthogonal to every character factoring through $(\mathbb{Z}/(d/p)\mathbb{Z})^\times$ if and only if every fiber sum (1) vanishes. Hence $\mathcal{V}_{d,-}^{\mathrm{prim}} \otimes \mathbb{C}$ (resp. $\mathcal{V}_{d,+}^{\mathrm{prim}} \otimes \mathbb{C}$) is the direct sum of the 1-dimensional eigenspaces of all odd (resp. nontrivial even) characters $\chi$ with $\tau(\chi) \ne 0$, which is automatically $G_d$-invariant and defined over $\mathbb{Q}$ since $f_{\chi^\sigma} = f_\chi$ for all $\sigma \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$. On each prime-power factor $(\mathbb{Z}/p^a\mathbb{Z})^\times \cong C_{p-1} \times C_{p^{a-1}}$ ($p$ odd), $-1$ lies in $C_{p-1}$, while the conductor-$p^a$ condition for $a \ge 2$ constrains only the $C_{p^{a-1}}$-component (counting $\varphi(p^a) - \varphi(p^{a-1}) = p^{a-2}(p-1)^2$ characters); multiplying by the order-$2$ character of $C_{p-1}$ therefore gives a bijection between odd and even characters with $\tau(\chi) \ne 0$. Thus there are $\psi(d)/2$ odd and $\psi(d)/2$ even characters with $\tau(\chi) \ne 0$, and $\chi_0$ satisfies $\tau(\chi_0) = \mu(d) \ne 0$ iff $d$ is squarefree, establishing (1). Finally, for odd $f$, $(Tf)(u) = 2i(M_d f)(u)$, and for even $f$, $(Tf)(u) = (C_d f)(u)$; since $\tau(\chi) \ne 0$ on every character in $\mathcal{V}_{d,\pm}^{\mathrm{prim}} \otimes \mathbb{C}$, both restrictions are injective. $\square$

---

## 2. Joint imaginary and totally real Torus-Free Scale Collapse in unbounded width

Work in the compact ordered-mass shift-invariant weak-limit setting of [cp265](../cp265/UNBOUNDED_WIDTH_ATOMIC_COLLAPSE.md) §1–2 for arbitrary unbounded-width slow $\sigma$-orbit segments ($L_{N_n}^{(n)} - L_0^{(n)} = o(N_n)$), assuming no Type-II atoms ($\mathcal{A}_t^{\mathrm{II}} = \emptyset$ a.s., so Theorem 1(2) of `cp265` gives exact atomic mass conservation and vanishing finite-cutoff leaks $\tau_i(K_0) \to 0$).

Fix **any** odd integer $d \ge 3$ (not necessarily squarefree). For any $q = p_{t+1,j}^{(k)} > d$ with $q \mid \Phi_d(p_{t,i}^{(k)})$, we have $\operatorname{ord}_q(p_{t,i}^{(k)}) = d$ and hence $q \equiv 1 \pmod d$, so $q$ splits completely in $K_d = \mathbb{Q}(\zeta_d)$ into $\varphi(d)$ prime ideals $\{\sigma_u(\mathfrak{q}_j)\}_{u \in G_d}$ and in the maximal totally real subfield $K_d^+ = \mathbb{Q}(\zeta_d + \zeta_d^{-1})$ into $n_d$ prime ideals $\{\sigma_u(\mathfrak{Q}_j)\}_{u \in \mathcal{U}_d^+}$ of norm $q$ (with $\mathfrak{Q}_j \mathcal{O}_d = \mathfrak{q}_j \overline{\mathfrak{q}_j}$). Moreover $\gcd(p - \zeta_d^a, p - \zeta_d^b) = (1)$ at $q > d$ for all $a \not\equiv b \pmod d$.

For any finite subset $\mathcal{S} \subseteq P_{t,d}^{\mathcal{A}} := \{i \in \mathcal{A}_t : d \mid e_{t,i} + 1\}$, define the **primitive odd** and **primitive even (totally real)** left-kernel spaces:
- $K_{\mathcal{S}, d}^- := \left\{b \in (\mathcal{V}_{d,-}^{\mathrm{prim}})^{\mathcal{S}} : \sum_{i \in \mathcal{S}} \sum_{a \in \mathcal{U}_d^+} b_{i,a} (S_{t,d}^{\mathcal{A}})_{(i,a),(j,u)} = 0 \ \forall (j, u) \in \mathcal{A}_{t+1} \times \mathcal{U}_d^+\right\}$;
- $K_{\mathcal{S}, d}^+ := \left\{b \in (\mathcal{V}_{d,+}^{\mathrm{prim}})^{\mathcal{S}} : \sum_{i \in \mathcal{S}} \sum_{a \in \mathcal{U}_d^+} b_{i,a} (R_{t,d}^{\mathcal{A}})_{(i,a),(j,u)} = 0 \ \forall (j, u) \in \mathcal{A}_{t+1} \times \mathcal{U}_d^+\right\}$, where $(R_{t,d}^{\mathcal{A}})_{(i,a),(j,u)} := v_{\sigma_u(\mathfrak{Q}_j)}(|p_{t,i} - \zeta_d^a|^2) = \nu_{t,i,j,d} \cdot \mathbf{1}_{u \equiv \pm a c_{t,i,j,d}^{-1} \bmod d}$.

Note that by $G_d$-invariance of $\mathcal{V}_{d,\pm}^{\mathrm{prim}}$ (Theorem 1(1)), these kernels coincide with the left kernels of the primitive-block matrices $S_{t,d}^{\mathrm{prim}}|_{\mathcal{S}}$ (having $|\mathcal{S}| n_d^-$ rows) and $R_{t,d}^{\mathrm{prim}}|_{\mathcal{S}}$ (having $|\mathcal{S}| n_d^+$ rows), respectively. In particular, for $d = 5$ ($n_5^+ = 1$, $K_5^+ = \mathbb{Q}(\sqrt{5})$, $\phi = (1+\sqrt{5})/2$), $R_{t,5}^{\mathrm{prim}} = R_{t,5}^{\mathcal{A}}$ is simply the $|P_{t,5}^{\mathcal{A}}| \times |Q_{t+1,5}^{\mathcal{A}}|$ signed integer matrix with entry $+\nu_{t,i,j,5}$ if $c_{t,i,j,5} \equiv \pm 1 \pmod 5$ and $-\nu_{t,i,j,5}$ if $c_{t,i,j,5} \equiv \pm 2 \pmod 5$.

**Theorem 2 (Joint Imaginary + Totally Real Torus-Free Scale Collapse for All Odd $d \ge 3$).**
Assume $\mathcal{A}_t^{\mathrm{II}} = \emptyset$ a.s. Almost surely, for every date $t \in \mathbb{Z}$, every odd $d \ge 3$, and every finite subset $\mathcal{S} \subseteq P_{t,d}^{\mathcal{A}}$:
1. *(Exact $W^{(k)} = 1$ and $U^{(k)} = 1$ lifting without real-unit wraparound.)* Every integral $b \in K_{\mathcal{S},d}^- \cap \mathbb{Z}^{\mathcal{S} \times \mathcal{U}_d^+}$ satisfies
   \[
     W^{(k)} := \prod_{i \in \mathcal{S}} \prod_{a \in \mathcal{U}_d^+} \left(\frac{p_{t,i}^{(k)} - \zeta_d^a}{p_{t,i}^{(k)} - \zeta_d^{-a}}\right)^{b_{i,a}} = 1 \quad \text{in } K_d^\times
   \]
   for all sufficiently large $k$. Every integral $b \in K_{\mathcal{S},d}^+ \cap \mathbb{Z}^{\mathcal{S} \times \mathcal{U}_d^+}$ satisfies
   \[
     U^{(k)} := \prod_{i \in \mathcal{S}} \prod_{a \in \mathcal{U}_d^+} \left((p_{t,i}^{(k)})^2 - 2\cos\!\left(\frac{2\pi a}{d}\right) p_{t,i}^{(k)} + 1\right)^{b_{i,a}} = 1 \quad \text{in } (K_d^+)^\times
   \]
   for all sufficiently large $k$.
2. *(Minimal-scale vanishing and Two-Prime Non-Cancellation in both $K_d$ and $K_d^+$.)* For every nonzero integral $b$ in $K_{\mathcal{S},d}^-$ or $K_{\mathcal{S},d}^+$, letting $\mathcal{E}_1 \prec \cdots \prec \mathcal{E}_m$ ($m = m_d^{\mathrm{size}}(\mathcal{S})$) be the asymptotic prime-scale classes of $\mathcal{S}$ with base ratios $\lambda_i = \lim_k p_{t,i}^{(k)} / p_{t,i_\alpha}^{(k)} \in (0, \infty)$ and $\alpha_0 := \min\{\alpha : b|_{\mathcal{E}_\alpha} \ne 0\}$,
   \[
     \sum_{i \in \mathcal{E}_{\alpha_0}} \frac{b_{i,a}}{\lambda_i} = 0 \qquad (\forall a \in \mathcal{U}_d^+), \tag{2}
   \]
   forcing $|S_{\min}(b)| \ge 2$, $|\operatorname{supp}_{\mathrm{prime}}(b)| \ge 3$, and whenever $|S_{\min}(b)| = 2$, rational limiting ratio $\lambda = r_2 / r_1 \in \mathbb{Q}_{>0}$ with $|r_1 p_{t,i_2}^{(k)} - r_2 p_{t,i_1}^{(k)}| = O(1) + O((p_{t,i_1}^{(k)})^2 / p_{\mathrm{next}}^{(k)})$ (and $p_{\mathrm{next}}^{(k)} \ll (p_{t,i_1}^{(k)})^2$ if $\lambda = 1$).
3. *(Joint Scale-Collapse Rank Bound.)*
   \[
     |\mathcal{S}| - m_d^{\mathrm{size}}(\mathcal{S}) \;\ge\; \max\!\left(\frac{\dim_{\mathbb{Q}} K_{\mathcal{S}, d}^-}{n_d^-},\; \frac{\dim_{\mathbb{Q}} K_{\mathcal{S}, d}^+}{n_d^+}\right) \tag{3}
   \]
   (omitting the second ratio when $d = 3$, where $n_3^+ = 0$). In any finite-shape stationary law of [cp264](../cp264/OMITTED_FACTOR_TORUS_COLLAPSE.md), the identical bound holds with $m_d(T)$ on every subtorus coset $T \subseteq Z_t^{\mathcal{P}^*}$.

*Proof.*
For $K_{\mathcal{S},d}^-$, the proof of [cp265](../cp265/UNBOUNDED_WIDTH_ATOMIC_COLLAPSE.md) Lemma 2 and Theorem 3 goes through verbatim, replacing invertibility of $M_d$ on $\mathbb{R}^{n_d}$ with injectivity of $M_d$ on $\mathcal{V}_{d,-}^{\mathrm{prim}} \otimes \mathbb{R}$ (Theorem 1(2)) and using the basis dimension $n_d^-$ per prime in the scale-class filtration.

For $K_{\mathcal{S},d}^+$ ($d \ge 5$), fix a nonzero integral $b \in K_{\mathcal{S},d}^+ \cap \mathbb{Z}^{\mathcal{S} \times \mathcal{U}_d^+}$. Because $\sum_{a \in \mathcal{U}_d^+} b_{i,a} = 0$ for every $i \in \mathcal{S}$, the leading $(p_{t,i}^{(k)})^2$ factors cancel identically:
\[
  \sigma_u(U^{(k)}) = \prod_{i \in \mathcal{S}} \prod_{a \in \mathcal{U}_d^+} \left(1 - \frac{2\cos(2\pi u a / d)}{p_{t,i}^{(k)}} + \frac{1}{(p_{t,i}^{(k)})^2}\right)^{b_{i,a}} \qquad (\forall u \in \mathcal{U}_d^+).
\]
Set $B_i := \sum_{a \in \mathcal{U}_d^+} |b_{i,a}|$, $B := \sum_{i \in \mathcal{S}} B_i$, and $u_{\min}(\mathcal{S}) := \min_{i \in \mathcal{S}} u_{t,i} > 0$. For all large $k$, $|\sigma_u(U^{(k)}) - 1| \le 5 B / \min_{i \in \mathcal{S}} p_{t,i}^{(k)}$ at every one of the $n_d = \varphi(d)/2$ real embeddings $\sigma_u : K_d^+ \hookrightarrow \mathbb{R}$, so
\[
  \limsup_{k \to \infty} \frac{\log |N_{K_d^+/\mathbb{Q}}(U^{(k)} - 1)|}{L_{T_{n_k}+t+1}^{(n_k)}} \le -\frac{\varphi(d)}{2}\, u_{\min}(\mathcal{S}).
\]
Choose $K \ge 1$ large enough (with $K_0 := \min(K, |\mathcal{A}_{t+1}|)$) that $\sum_{i \in \mathcal{S}} B_i \tau_i(K_0) < \frac{1}{4}\varphi(d) u_{\min}(\mathcal{S})$. For large $k$, every prime ideal $\sigma_u(\mathfrak{Q}_j)$ with $j \le K_0$ has valuation $0$ in $(U^{(k)})$, so the denominator ideal $\mathfrak{B}_+^{(k)} \subseteq \mathcal{O}_{K_d^+}$ of $(U^{(k)})$ is supported solely above primes $q = p_{t+1,j}^{(k)}$ with $j > K_0$. Since each $|p_{t,i}^{(k)} - \zeta_d^a|^2 \mathcal{O}_{K_d^+}$ is divisible by a unique prime ideal above $q$ of norm $q$ to power $\nu_{t,i,j,d}^{(k)} \le m_{t,i,j}^{(k)}$, we have $\limsup_k \frac{1}{L_{T_{n_k}+t+1}^{(n_k)}} \log N_{K_d^+/\mathbb{Q}}(\mathfrak{B}_+^{(k)}) \le \sum_{i \in \mathcal{S}} B_i \tau_i(K_0) < \frac{1}{4}\varphi(d) u_{\min}(\mathcal{S})$. If $U^{(k)} \ne 1$, then $(U^{(k)} - 1)\mathfrak{B}_+^{(k)}$ is a nonzero integral ideal of $\mathcal{O}_{K_d^+}$, giving $1 \le |N_{K_d^+/\mathbb{Q}}(U^{(k)} - 1)| N_{K_d^+/\mathbb{Q}}(\mathfrak{B}_+^{(k)}) < 1$ for large $k$, a contradiction. (Note that this norm bound automatically excludes every nontrivial real unit $u \in \mathcal{O}_{K_d^+}^\times \setminus \{1\}$.) Hence $U^{(k)} = 1$ for all large $k$.

Taking $\log \sigma_u(U^{(k)}) = 0$ using $\log(1 - 2\cos(\theta)/p + 1/p^2) = -\sum_{r=1}^\infty \frac{2\cos(r\theta)}{r p^r}$ yields
\[
  \sum_{i \in \mathcal{S}} \sum_{a \in \mathcal{U}_d^+} b_{i,a} \sum_{r=1}^\infty \frac{2\cos(2\pi r u a / d)}{r (p_{t,i}^{(k)})^r} = 0 \qquad (\forall u \in \mathcal{U}_d^+). \tag{4}
\]
Multiplying by $p_{t,i_{\alpha_0}}^{(k)}$ and letting $k \to \infty$ gives $C_d(\sum_{i \in \mathcal{E}_{\alpha_0}} b_{i,\cdot}/\lambda_i) = 0$. Since $\sum_{i \in \mathcal{E}_{\alpha_0}} b_{i,\cdot}/\lambda_i \in \mathcal{V}_{d,+}^{\mathrm{prim}} \otimes \mathbb{R}$, Theorem 1(2) yields (2). For Two-Prime Non-Cancellation in $K_d^+$, if $\operatorname{supp}_{\mathrm{prime}}(b) = \{i_1, i_2\}$ then (2) forces $\lambda = r_2/r_1 \in \mathbb{Q}_{>0}$ and $b_{i_1,\cdot} = r_1 c$, $b_{i_2,\cdot} = -r_2 c$ ($c \in \mathcal{V}_{d,+}^{\mathrm{prim}} \setminus \{0\}$); picking $u \in \mathcal{U}_d^+$ with $A_u := \sum_a c_a \cdot 2\cos(2\pi u a / d) \ne 0$ (by Theorem 1(2)), $r_1 = r_2 = 1$ forces $p_1^{(k)} = p_2^{(k)}$ by strict monotonicity of $\theta_u(x) := -\sum_{r=1}^\infty \frac{1}{r x^r} \sum_a c_a \cdot 2\cos(2\pi r u a / d)$ for large $x$, while $r_1 \ne r_2$ forces a constant integer $C = r_1 p_2^{(k)} - r_2 p_1^{(k)}$ and makes
\[
  R_+(X) := \prod_{a \in \mathcal{U}_d^+} \big((X - \zeta_d^a)(X - \zeta_d^{-a})\big)^{r_1 c_a} \big((r_2 X + C - r_1 \zeta_d^a)(r_2 X + C - r_1 \zeta_d^{-a})\big)^{-r_2 c_a} \equiv 1,
\]
contradicting that its zeros/poles of maximal absolute imaginary part $\max(1, r_1/r_2) \cdot \max_{c_a \ne 0} \sin(2\pi a/d) > 0$ cannot cancel. Finally, filtering $K_{\mathcal{S},d}^+$ by minimal scale class $\mathcal{E}_\alpha$ as in `cp265` Theorem 3(3)—using that (2) imposes $n_d^+$ independent $\mathbb{R}$-linear constraints on $(\mathcal{V}_{d,+}^{\mathrm{prim}} \otimes \mathbb{R})^{\mathcal{E}_\alpha}$—gives $\dim_{\mathbb{Q}} K_{\mathcal{S},d}^+ \le (|\mathcal{S}| - m_d^{\mathrm{size}}(\mathcal{S})) n_d^+$, yielding (3). $\square$

---

## 3. Unicyclic holonomy dichotomy and universal $k \le 2$ isolation at all odd primes $\ell \ge 5$

Even when $S_{t,\ell}^{\mathcal{A}}$ is square invertible, Theorem 2 adds the totally real block $R_{t,\ell}^{\mathcal{A}}$ ($n_\ell^+ = (\ell - 3)/2 \ge 1$ for every odd prime $\ell \ge 5$). When recipients have exponent $2$, joint nonsingularity of $S_{t,\ell}^{\mathcal{A}}$ and $R_{t,\ell}^{\mathcal{A}}$ rigidly locks the transfer graph and **completely eliminates** the isolating-multiplier hypothesis $k < \varphi(\ell)/\sqrt{2}$ of `cp264` Corollary 5 and `cp265` Corollary 4.

**Theorem 3 (Unicyclic Holonomy Dichotomy and Universal $k \le 2$ Isolation for Exponent-$2$ Recipients).**
Let $\ell \ge 5$ be any odd prime. On a finite atomic core ($0 < |\mathcal{A}_t| < \infty$ a.s., $\mathcal{A}_t^{\mathrm{II}} = \emptyset$, allowing $\omega(a_t) \to \infty$ and arbitrary diffuse mass $1 - \mu_t \in [0, 1)$), suppose at date $t$:
- $r_\ell := |P_{t,\ell}^{\mathcal{A}}| = |Q_{t+1,\ell}^{\mathcal{A}}| =: s_\ell$, and every recipient $j \in Q_{t+1,\ell}^{\mathcal{A}}$ satisfies $\sum_{i \in P_{t,\ell}^{\mathcal{A}}} \nu_{t,i,j,\ell} = 2$ (automatic whenever $e_{t+1,j} = 2$ and all copies of $q_j$ arise from $\Phi_\ell$-factors of $P_{t,\ell}^{\mathcal{A}}$, in particular in every $\{2, 4\}$ or $\{2, \ell - 1\}$ atomic core);
- both $\ker_{\mathbb{Q}}((S_{t,\ell}^{\mathcal{A}})^T) = \{0\}$ and $\ker_{\mathbb{Q}}((R_{t,\ell}^{\mathcal{A}})^T) = \{0\}$ (automatic by Theorem 2 whenever $P_{t,\ell}^{\mathcal{A}}$ has no same-scale pair).

Let $H_t$ be the $\Phi_\ell$-transfer multigraph with vertex set $P_{t,\ell}^{\mathcal{A}}$ and edge set $Q_{t+1,\ell}^{\mathcal{A}}$ (each edge $j$ either joining two distinct vertices $i_1, i_2$ with orientations $c_1, c_2 \in G_\ell$ or forming a weight-$2$ self-loop at $i_1$). Then:
1. *(Exact holonomy dichotomy.)* Every connected component $C$ of $H_t$ is **unicyclic** ($v_C = e_C$), consisting of a unique cycle of length $L \ge 1$ ($L = 1$ denoting a weight-$2$ self-loop) with attached trees. Letting $h_C := \prod_{r=0}^{L-1} c_r^{-1} d_r \in G_\ell$ be the unsigned cycle holonomy (for $L \ge 2$), simultaneous nonsingularity of $S_{t,\ell}^{\mathcal{A}}|_C$ and $R_{t,\ell}^{\mathcal{A}}|_C$ holds **if and only if**:
   - $L = 1$ (weight-$2$ self-loop); OR
   - $L \ge 2$ is **even** and $\operatorname{ord}_\ell(h_C) = \ell - 1$ ($h_C$ is a primitive root mod $\ell$), in which case $|\det_{\mathbb{Z}}(S_{t,\ell}^{\mathcal{A}}|_C)| = 2$; OR
   - $L \ge 3$ is **odd** and $\operatorname{ord}_\ell(h_C)$ is **odd**, in which case $(I + \Pi_{\mathrm{odd}}(h_C))^{-1} = \frac{1}{2}\sum_{m=0}^{\operatorname{ord}_\ell(h_C) - 1} (-\Pi_{\mathrm{odd}}(h_C))^m$.
2. *(Universal $k \le 2$ isolation without determinant assumptions.)* In all three cases, **$2(S_{t,\ell}^{\mathcal{A}}|_C)^{-1}$ has purely integer entries**. Every tree-branch edge $j \in C$ (separating subtree $T_j$ from the cycle) admits a $k = 1$ isolating row combination supported on $T_j$, and every cycle edge or self-loop admits a $k \le 2$ isolating combination supported on $C$. Consequently,
   \[
     u_{t+1,j} \ge (\ell - 1) \min_{i \in T_j} u_{t,i} \quad (\text{tree edge}),
     \qquad
     u_{t+1,j} \ge \frac{\ell - 1}{2} \min_{i \in C} u_{t,i} \quad (\text{cycle edge or self-loop}). \tag{5}
   \]

*Proof.*
For (1), since $\sum_C v_C = r_\ell = s_\ell = \sum_C e_C$, any component with $e_C > v_C$ would force another component $C'$ with $v_{C'} > e_{C'}$, yielding $\ker((S_{t,\ell}^{\mathcal{A}}|_{C'})^T) \ne \{0\}$, contradiction. Hence $v_C = e_C$ for every connected component $C$, so $C$ is unicyclic.

Decompose the $\mathbb{Q}$-regular representation of $G_\ell$ over $\mathbb{C}$ into its $\ell - 1$ characters $\chi \in \widehat{G_\ell}$. Iteratively eliminating tree leaves (each leaf $i$ has a unique incident edge $j$ with unit entry $\chi(c_{i,j}^{-1}) \in \mathbb{Z}[\zeta_{\ell - 1}]^\times$) reduces the $C$-block by unimodular operations over $\mathbb{Z}$ (and hence in every $\chi$-block) to the cycle core:
- For a weight-$2$ self-loop ($L = 1$), the core block in $S_{t,\ell}^{\mathcal{A}}$ is $2 \Pi_{\mathrm{odd}}(c)$, which is always nonsingular with $2(2\Pi_{\mathrm{odd}}(c))^{-1} = \Pi_{\mathrm{odd}}(c)^{-1}$ integral.
- For a simple cycle of length $L \ge 2$ with edges $j_r$ joining $(i_r, c_r)$ and $(i_{r+1}, d_r)$, a row vector $(w_0, \dots, w_{L-1})$ lies in the left kernel of the $\chi$-block iff $w_{r+1} = -w_r \chi(c_r^{-1} d_r)$ for all $r$, reducing to $(1 - (-1)^L \chi(h_C)) w_0 = 0$.
  - **If $L$ is even:** $1 - \chi(h_C) \ne 0$ for all $\chi \in \widehat{G_\ell} \setminus \{\chi_0\}$ iff $\chi(h_C) \ne 1$ for all nontrivial $\chi$, i.e. $\operatorname{ord}_\ell(h_C) = \ell - 1$ (primitive root). Then $\chi(h_C)$ ranges over all $n_\ell = (\ell - 1)/2$ roots of $X^{n_\ell} + 1 = 0$ as $\chi$ runs over odd characters, giving $|\det_{\mathbb{Z}}(S_{t,\ell}^{\mathcal{A}}|_C)| = \prod_{\chi\text{ odd}} |1 - \chi(h_C)| = |1^{n_\ell} + 1| = 2$; hence $2(S_{t,\ell}^{\mathcal{A}}|_C)^{-1}$ is integral by Cramer's rule.
  - **If $L$ is odd:** we require $1 + \chi(h_C) \ne 0$ for all $\chi \in \widehat{G_\ell} \setminus \{\chi_0\}$. Write $\ell - 1 = 2^a b$ ($a \ge 1$, $b$ odd) and $\operatorname{ord}_\ell(h_C) = 2^c d$ ($0 \le c \le a$, $d \mid b$). If $c = 0$ (odd order $r = d$), then $\chi(h_C)$ has odd order for every $\chi$, so $\chi(h_C) \ne -1$ for all $\chi \in \widehat{G_\ell}$; moreover, $P := \Pi_{\mathrm{odd}}(h_C)$ satisfies $P^r = I$ with $r$ odd, giving the exact integral identity $(I + P)\sum_{m=0}^{r-1} (-P)^m = I + P^r = 2 I$, so $2(I + P)^{-1}$—and hence $2(S_{t,\ell}^{\mathcal{A}}|_C)^{-1}$—is purely integral! Conversely, if $c \ge 1$, fix a generator $g$ of $G_\ell$ so $h_C = g^{2^{a-c} m}$ ($m$ odd) and define $\chi(g) := \exp(2\pi i / 2^{a-c+1})$. Then $\chi(h_C) = \exp(\pi i m) = -1$ and $\chi(-1) = \chi(g^{2^{a-1} b}) = \exp(\pi i \cdot 2^{c-1} b)$, which is odd when $c = 1$ (making $S_{t,\ell}^{\mathcal{A}}|_C$ singular) and nontrivial even when $2 \le c \le a$ (making $R_{t,\ell}^{\mathcal{A}}|_C$ singular).

For (2), eliminating leaves from the outer tips of $T_j$ inward yields an exact integer row combination $c^T S_{t,\ell}^{\mathcal{A}} = \mathbf{e}_{(j, u_0)}^T$ ($k = 1$) supported strictly on $T_j$, while $2(S_{t,\ell}^{\mathcal{A}}|_C)^{-1} \in M_{v_C n_\ell}(\mathbb{Z})$ gives $c^T S_{t,\ell}^{\mathcal{A}} = 2 \mathbf{e}_{(j, u_0)}^T$ ($k = 2$) supported on $C$ for every cycle edge or self-loop. Applying the omitted-factor norm bound of `cp265` Corollary 4 ($\tau_i(|\mathcal{A}_{t+1}|) = 0$ since $|\mathcal{A}_{t+1}| < \infty$) yields (5). $\square$

**Corollary 4 (Elimination of the $\ell \ge 5$ Multiplier Hypothesis and Torus-Free Equal-Weight Obstruction in $\{2, 4\}$).**
1. In [cp265](../cp265/UNBOUNDED_WIDTH_ATOMIC_COLLAPSE.md) Corollary 4 (and [cp264](../cp264/OMITTED_FACTOR_TORUS_COLLAPSE.md) Corollary 5) on any $\{2, \ell - 1\}$ atomic core with odd prime $\ell \ge 5$ (including all $\{2, 4\}$ atomic cores), the isolating-multiplier assumption $k < \varphi(\ell)/\sqrt{2}$ for $\ell \ge 5$ is **automatically satisfied** (requiring the $k \le 2$ assumption only when the minimizer lands at $\ell = 3$).
2. On any $\{2, 4\}$ atomic core where the $\Phi_5$-step at date $t$ has no omitted factors (so $\deg_{H_t}(i) = \Omega(G(p_i))$ is odd for every $i \in P_{t,5}^{\mathcal{A}}$, since $p_i \equiv 1 \pmod 3 \implies G(p_i) \equiv 2 \pmod 3$), if $r_5 = s_5$ and $P_{t,5}^{\mathcal{A}}$ has no asymptotic prime-scale ties, then **no connected component $C$ of $H_t$ can have equal quartic log-shares $u_{t,i} \equiv u$** (without `TORUS.md`, $r = 1$, or integer weights).

*Proof.* (1) follows directly from Theorem 3(2) (since $k \le 2 < (\ell - 1)/\sqrt{2}$ for all $\ell \ge 5$). For (2), on every connected component $C$ of $H_t$, exact atomic mass conservation (`cp265` Theorem 1(2)) gives $\sum_{j \in C} 2 u_{t+1,j} = \sum_{i \in C} 4 u_{t,i}$, i.e. $\sum_{j \in C} u_{t+1,j} = 2 \sum_{i \in C} u_{t,i}$. Because every vertex on the unique cycle of $C$ has 2 incident cycle half-edges (or a weight-2 self-loop) yet odd total degree $\Omega(G(p_i)) \ge 3$, $C$ must contain at least one tree-branch edge. If $u_{t,i} \equiv u$ on $C$, then (5) yields $u_{t+1,j} \ge 2 u$ on every cycle edge and $u_{t+1,j} \ge 4 u > 2 u$ on every tree edge, forcing $\sum_{j \in C} u_{t+1,j} > 2 v_C u = 2 \sum_{i \in C} u_{t,i}$, a contradiction. $\square$

---

## 4. Completely width-free $\Phi_5$-tree equipartition and $v \le 6$ tree exclusions

The next theorem requires **no** finite shape, **no** atoms, and **no** stationary limit—it applies directly to every single clean date of **any** $\{2, 4\}$ $\sigma$-orbit of **arbitrary unbounded width $\omega(a_t) \to \infty$**, including the completely diffuse regime ($\mu_t = 0$).

**Theorem 5 (Width-Free $\Phi_5$-Tree Equipartition and Complete $v \le 6$ Exclusion).**
Consider any date $t$ of an actual $\{2, 4\}$ $\sigma$-orbit ($a_{t+1} = \sigma(a_t)$) with $p_{\min}(a_t), p_{\min}(a_{t+1}) > Y$, and let $H_t$ be the full $\Phi_5$-transfer multigraph (vertices $B_t$, edges $A_{t+1}$, every vertex having odd degree $\Omega(G(p_i)) \in \{1, 3, 5, \dots\}$).
1. *(4-way signed reciprocal-mass equipartition on arbitrary trees.)* Let $T$ be any connected component of $H_t$ that is a tree (of arbitrary size $v$), and suppose $\sum_{v \in T} 1/p_v < 0.01$. Then there is a canonical signed orientation $(s_v, c_v) \in \{\pm 1\} \times \{1, 2, 3, 4\}$ along $T$ (with $s_v$ alternating along edges) yielding the exact algebraic integer identity in $\mathbb{Z}[\zeta_5]$
   \[
     \prod_{v \in T : s_v = +1} (p_v - \zeta_5^{c_v}) \;=\; \prod_{v \in T : s_v = -1} (p_v - \zeta_5^{c_v}), \tag{6}
   \]
   and consequently the four signed reciprocal sums $S_c(T) := \sum_{v \in T : c_v = c} s_v / p_v$ ($c \in \{1, 2, 3, 4\}$) satisfy
   \[
     \max_{c, c' \in \{1, 2, 3, 4\}} |S_c(T) - S_{c'}(T)| \;\le\; 10 \sum_{v \in T} \frac{1}{p_v^2}. \tag{7}
   \]
2. *(Complete exclusion of all odd-degree $\Phi_5$-trees on $v \le 6$ vertices.)* For $Y \ge Y_0 := 10^{10}$, **no** connected component of $H_t$ can be a tree on $v \le 6$ vertices (every tree component of $H_t$ must have $v \ge 8$ vertices).

*Proof.*
For (1), because $T$ is a tree (bipartite and acyclic) and $\mathbb{Z}[\zeta_5]$ is a PID, traversing $T$ from a root vertex $v_0$ ($s_{v_0} = +1, c_{v_0} = 1$) assigns $s_v \in \{\pm 1\}$ (alternating across every edge) and unique $c_v \in \{1, 2, 3, 4\}$ so that for every edge $q \in E(T)$ connecting $v$ and $w$, the unique prime ideal $\mathfrak{q}$ above $q$ dividing $(p_v - \zeta_5^{c_v})$ also divides $(p_w - \zeta_5^{c_w})$ to the same multiplicity $1$. Hence the two sides of (6) generate the identical ideal in $\mathbb{Z}[\zeta_5]$, differing by a unit $u \in \mathbb{Z}[\zeta_5]^\times$. Because $G(p) = p^4(1 + O(1/p))$ and $\prod_{s_v = +1} G(p_v) = \prod_{e \in E(T)} q_e = \prod_{s_v = -1} G(p_v)$, we have $\lambda := (\prod_{s_v = -1} p_v)/(\prod_{s_v = +1} p_v) = \exp(O(\sum_{v \in T} 1/p_v))$, whence $|\sigma_a(u) - 1| \le 4 \sum_{v \in T} 1/p_v < 0.05$ at all four embeddings $\sigma_a$. Since every unit $u \in \mathbb{Z}[\zeta_5]^\times \setminus \{1\}$ satisfies $\max_a |\sigma_a(u) - 1| \ge 2\sin(\pi/10) = (\sqrt{5} - 1)/2 > 0.618$, we get $u = 1$, proving (6). Taking $\log$ of $\prod_{s_v = +1} (1 - \zeta_5^{c_v}/p_v) = \lambda \prod_{s_v = -1} (1 - \zeta_5^{c_v}/p_v)$ gives $\log \lambda = -\sum_{c=1}^4 S_c(T) \zeta_5^c + O(\sum_{v \in T} 1/p_v^2) = S_4(T) - \sum_{c=1}^3 (S_c(T) - S_4(T))\zeta_5^c + O(\sum_{v \in T} 1/p_v^2)$; comparing across all embeddings (as $\log \lambda \in \mathbb{R}$) yields (7).

For (2), since every vertex of $T$ has odd degree and $\sum_{v \in T} \deg(v) = 2(|V(T)| - 1)$ is even, $|V(T)|$ is even. The only trees on $v \le 6$ vertices with all odd degrees are $K_2$ ($v = 2$), $K_{1,3}$ ($v = 4$), $K_{1,5}$ ($v = 6$), and the double-star $S_{2,2}$ ($v = 6$). For $Y \ge 10^{10}$, $\sum_{v \in T} 1/p_v \le 6/Y < 0.01$, so (6) holds on each.
- **$K_2$:** $G(p_1) = G(p_2)$ forces $p_1 = p_2$, impossible.
- **$K_{1,3}$:** $p_0 - \zeta_5 = \prod_{k=1}^3 (p_k - \zeta_5^{c_k})$ with $G(p_0) = \prod_{k=1}^3 G(p_k)$, so $p_0 \ge p_1 p_2 p_3 \ge Y^2 p_{\min}$ (hence $1/p_0 \le Y^{-2}/p_{\min}$). By (7), all four sums $A_c := \sum_{k \in \{1,2,3\}: c_k = c} 1/p_k$ agree to within $11/p_{\min}^2$, forcing all four buckets $c \in \{1, 2, 3, 4\}$ to be occupied among only $3$ leaves, impossible.
- **$K_{1,5}$:** $p_0 - \zeta_5 = \prod_{k=1}^5 (p_k - \zeta_5^{c_k})$ with $p_0 \ge \prod_{k=1}^5 p_k \ge p_{\min}^5$. By (7), all four buckets $A_c = \sum_{k \le 5 : c_k = c} 1/p_k$ are nonempty and equal up to $O(1/p_{\min}^2)$, so the five leaves split $(2, 1, 1, 1)$ across $\{1, 2, 3, 4\}$. Up to Galois symmetry, assume $c_1 = c_2 = 1$, $c_3 = 4$, $c_4 = 2$, $c_5 = 3$; then $A_1 = \frac{1}{p_1} + \frac{1}{p_2} = \frac{1}{p_3} + O(p_3^{-2})$, $p_4, p_5 = p_3(1 + O(p_3^{-1}))$, and $p_{\min} = (1 + O(p_3^{-1})) p_3$. Expanding $\frac{1}{-2i}\log \sigma_u(\prod_{k=1}^5 (p_k - \zeta_5^{c_k})/(p_k - \zeta_5^{-c_k})) = O(1/p_0) = O(p_3^{-5})$ for $u \in \{1, 2\}$ and inverting $M_5$ extracts the exact $\sin(4\pi u/5)$ equation
  \[
    \left(\frac{1}{p_4} - \frac{1}{p_5}\right) + \frac{1}{2}\left(\frac{1}{p_1^2} + \frac{1}{p_2^2} - \frac{1}{p_3^2}\right) = O\!\left(\frac{1}{p_3^3}\right).
  \]
  Setting $x_1 := p_3/p_1$, $x_2 := p_3/p_2$ (so $x_1 + x_2 = 1 + O(p_3^{-1})$) and multiplying by $p_3^2$ gives
  \[
    p_5 - p_4 = \frac{1}{2}(1 - x_1^2 - x_2^2) + O(p_3^{-1}) = x_1 x_2 + O(p_3^{-1}) \in \left(0, \frac{1}{4}\right] + O(Y^{-1}),
  \]
  contradicting $|p_5 - p_4| \ge 2$ (distinct odd primes) for $Y \ge 10^{10}$.
- **$S_{2,2}$:** Two adjacent degree-$3$ vertices $p_0, p_0'$ (bridge prime $q_0 > Y$), leaves $p_1, p_2$ on $p_0$ and $p_3, p_4$ on $p_0'$, satisfying $G(p_0) = q_0 G(p_1) G(p_2)$, $G(p_0') = q_0 G(p_3) G(p_4)$, and by (6):
  \[
    (p_0 - \zeta_5^{c_0})(p_3 - \zeta_5^{c_3})(p_4 - \zeta_5^{c_4}) = (p_0' - \zeta_5^{c_0'})(p_1 - \zeta_5^{c_1})(p_2 - \zeta_5^{c_2}). \tag{8}
  \]
  Put $u_k := 1/p_k \in (0, 1/Y)$, $x_0 := 1/p_0 \le \frac{2}{Q} u_1 u_2$, $x_0' := 1/p_0' \le \frac{2}{Q} u_3 u_4$, where $Q := q_0^{1/4} > Y^{1/4} \ge 316$. Up to Galois multiplication $G_5$ and vertex/leaf swaps, $(c_1, c_2; c_3, c_4)$ falls into exactly $16$ canonical orbits (verified in `verify_cp266.py`). Writing $A(z) := (1 - z^{c_3} u_3)(1 - z^{c_4} u_4) \bmod \Phi_5(z)$ and $B(z) := (1 - z^{c_1} u_1)(1 - z^{c_2} u_2) \bmod \Phi_5(z)$ in the basis $\{1, z, z^2, z^3\}$, dividing (8) by $p_0 p_3 p_4$ and eliminating the rational scale $r = p_0' p_1 p_2 / (p_0 p_3 p_4)$ gives
  \[
    |A_k B_0 - B_k A_0| \le 4(x_0 + x_0') \le \frac{10}{Q}(u_1 u_2 + u_3 u_4) =: \varepsilon \qquad (\forall k \in \{1, 2, 3\}). \tag{9}
  \]
  Checking all $16$ orbits against (9):
  1. The $7$ orbits $((1,1),(2,2))$, $((1,1),(2,3))$, $((1,1),(2,4))$, $((1,1),(3,4))$, $((1,1),(4,4))$, $((1,2),(3,4))$, $((1,4),(2,3))$ force $u_{\max} \le O(u_{\max}^2 + \varepsilon)$, impossible for $Y \ge 10^{10}$.
  2. The $6$ orbits $((1,1),(1,2))$, $((1,1),(1,3))$, $((1,1),(1,4))$, $((1,2),(1,3))$, $((1,2),(1,4))$, $((1,2),(2,3))$ force a positive sum of $u_1 u_2, u_3 u_4, u_4, u_2$ (respectively) to be $\le 2\varepsilon$ or $\le \frac{40}{Q} u_1 u_2$, impossible for $Q > 40$.
  3. The $2$ matching-pair orbits $((1,2),(1,2))$ and $((1,4),(1,4))$ force $\max(|u_1 - u_3|, |u_2 - u_4|) \le 4\varepsilon$. If $\min(u_1, u_3) < \frac{1}{2}\max(u_1, u_3)$ or $\min(u_2, u_4) < \frac{1}{2}\max(u_2, u_4)$, then $\max(|u_1 - u_3|, |u_2 - u_4|) \ge \frac{1}{2} u_{\max} \gg 4\varepsilon$; otherwise $u_3 \in [\frac{1}{2} u_1, 2 u_1]$ and $u_4 \in [\frac{1}{2} u_2, 2 u_2]$, so distinctness of odd primes gives $|u_1 - u_3| \ge 2 u_1 u_3 \ge u_1^2$ and $|u_2 - u_4| \ge 2 u_2 u_4 \ge u_2^2$, whence AM-GM yields $4\varepsilon \le \frac{40}{Q}(u_1 u_2 + 4 u_1 u_2) = \frac{200}{Q} u_1 u_2 \le \frac{200}{Q}\max(u_1^2, u_2^2) \le \frac{200}{Q}\max(|u_1 - u_3|, |u_2 - u_4|)$, contradicting $Q > 200$.
  4. The final orbit $((1,1),(1,1))$ reduces (8) directly in $\mathbb{Z}[z]/(\Phi_5(z))$ across all $16$ pairs $(c_0, c_0') \in \{1, 2, 3, 4\}^2$ (checked explicitly in `verify_cp266.py`):
     - $(1, 1)$: both sides have degree $3 < 4$ in $z$, forcing equality in $\mathbb{Z}[z]$ and hence $\{p_0, p_3, p_4\} = \{p_0', p_1, p_2\}$, impossible;
     - $10$ pairs $(1,2),(1,3),(1,4),(2,1),(2,3),(3,1),(3,2),(3,4),(4,1),(4,3)$: the $z^3$-coefficient is strictly sign-definite (nonzero for all $p_k \ge 2$);
     - $(4, 4)$: the $z^3$-coefficient forces $p_3 p_4 = p_1 p_2$, impossible for distinct primes;
     - $(2, 2)$ and $(3, 3)$: eliminating from $z^3, z^0, z^1, z^2$ forces $p_0 = p_0'$, impossible;
     - $(2, 4)$ (and symmetrically $(4, 2)$): the $z^3$-coefficient gives $p_1 p_2 = p_3 + p_4 + 1$, the $z^2$-coefficient gives $p_0 - p_0' = p_1 p_2 + p_3 p_4 - 1 > 0$ (so $p_0 > p_0'$), and dividing the $z^0$-equation $p_0 p_3 p_4 = p_0' p_1 p_2 + p_1 p_2 + p_1 + p_2 - 1$ by $p_0$ forces $p_3 p_4 < 2 p_1 p_2 = 2(p_3 + p_4 + 1)$, impossible for $p_3, p_4 \ge 5$. $\square$

---

## 5. Verification receipt and remaining walls

[verify_cp266.py](../../experiments/cp266/verify_cp266.py) ([RESULT.json](../../experiments/cp266/RESULT.json)) independently certifies:
1. full primitive Galois decomposition dimensions $(n_d^-, n_d^+)$ and nonzero Gram determinants of $M_d|_{\mathcal{V}_{d,-}^{\mathrm{prim}}}$ and $C_d|_{\mathcal{V}_{d,+}^{\mathrm{prim}}}$ across all odd $d \in \{3, 5, 7, 9, 11, 13, 15, 21, 25, 27, 45\}$;
2. the exact unicyclic holonomy dichotomy on both even ($L = 2$) and odd ($L = 3$) cycles across all $h_C \in (\mathbb{Z}/\ell\mathbb{Z})^\times$ for $\ell \in \{5, 7, 11, 13, 17\}$, confirming integrality of $2(S_{t,\ell}^{\mathcal{A}}|_C)^{-1}$ in 100% of nonsingular cases;
3. the exact symbolic identities for $K_{1,5}$ (margin factor $8$) and all $16$ Galois orbits and $16$ $(c_0, c_0')$ pairs of $S_{2,2}$.

**Remaining walls.** Unconditional exponential growth and full Erdős #410 remain open. In finite atomic cores, the remaining multiplier barrier is now localized solely to $\ell = 3$ ($k \ge 3$ isolating multipliers at column-sum $4$), alongside multi-weight ($\ge 3$ weights), singular $\rho \ge 3$, and $r > 1$ / irrational-share components. In the completely diffuse regime ($\mu_t = 0$), Theorem 5 gives the first completely width-free local graph-component exclusions on $H_t$ ($v \ge 8$ for tree components), while larger diffuse components (e.g. trees with $v \ge 8$ or dense $\{2, 4\}$ graphs with $A_{t+1} \ge B_t$) and Type-II atoms remain open.
