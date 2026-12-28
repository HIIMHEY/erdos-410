# Multi-Pole Scale Rigidity, Genus-1 Obstruction, Balanced Width-Halving, and Sharper Fixed-Width Bounds

New solo paper proofs and structural diagnostics building on [POLYNOMIAL_SCALES.md](POLYNOMIAL_SCALES.md) (V5), [THIRD.md](THIRD.md) (G3a), and [COMPONENTS.md](COMPONENTS.md) (G4a). Supporting symbolic and numerical checks are in [verify_gemini_239.py](../../experiments/cp239_gemini/verify_gemini_239.py) ([RESULT.json](../../experiments/cp239_gemini/RESULT.json)).

---

## 1. Rational Multi-Pole Real-Fiber Exclusion (Extending V5's Core to Arbitrary Poles on $\mathbb{P}^1$)

In [POLYNOMIAL_SCALES.md](POLYNOMIAL_SCALES.md) §2, a real polynomial $P$ satisfying $P(\tau y) = \alpha P(y)$ (for an odd-order root of unity $\alpha \ne 1$ and affine $\tau$ of odd order) cannot have all roots of a regular real fiber $P(y) = u$ real because the degree $d-1$ and $d-2$ terms vanish in centered coordinates. For a general rational function $F \in \mathbb{R}(t)$ with **multiple poles**, the centroid argument fails, yet a Rolle + Riemann–Hurwitz argument extends the exclusion to arbitrary poles whenever $F$ has constant sign on $\mathbb{R} \setminus \{\text{poles}\}$ and degree $n \ge 3$:

**Theorem 1 (Rational Multi-Pole Real-Fiber Exclusion).** *Let $F \in \mathbb{R}(t)$ be a real rational function of degree $n \ge 3$ that has constant sign on $\mathbb{R} \setminus \{\text{poles of } F\}$ (i.e., every real zero and every real pole of $F$ has even multiplicity). Suppose there exist a Möbius transformation $\tau \in \mathrm{PGL}_2(\mathbb{C})$ of finite odd order $q \ge 3$ and a root of unity $\alpha \ne 1$ such that*
\[
 F(\tau(t)) = \alpha F(t).
\]
*Then for every real $u \in \mathbb{R}^\times$ at which $F^{-1}(u)$ consists of $n$ distinct points, at least one point of $F^{-1}(u)$ is nonreal.*

### Proof
Since $F$ is real and $\alpha \ne \bar{\alpha}$ (as $\alpha$ has odd order $q \ge 3$), complex conjugation $\sigma$ sends the fixed-point set $\{a_+, a_-\}$ of $\tau$ in $\mathbb{P}^1(\mathbb{C})$ to itself, and $F(\tau(t)) = \alpha F(t)$ with $\alpha \ne 1$ implies $a_+, a_- \in F^{-1}(\{0, \infty\})$.
- If $\sigma$ swapped $a_+$ and $a_-$, an element of $\mathrm{PGL}_2(\mathbb{R})$ would move $\{a_+, a_-\}$ to $\{i, -i\}$, making $\tau$ an odd-order rotation preserving $\mathbb{P}^1(\mathbb{R})$. Evaluating $F(\tau(t_0)) = \alpha F(t_0)$ at any $t_0 \in \mathbb{P}^1(\mathbb{R}) \setminus F^{-1}(\{0, \infty\})$ would force $\alpha \in \mathbb{R}$, impossible.
- Thus $\sigma$ fixes both $a_+$ and $a_-$, so after a change of real coordinate $\mathrm{PGL}_2(\mathbb{R})$, $a_+ = 0$, $a_- = \infty$, and $\tau(t) = \zeta t$ for a primitive $q$-th root of unity $\zeta$ ($q \ge 3$ odd).

Because $q$ is odd, every nonzero $\langle \zeta \rangle$-orbit in $\mathbb{C}^\times$ has size $q$ and contains at most one real point. Since $0, \infty \in F^{-1}(\{0, \infty\})$ and every real zero or pole of $F$ has even multiplicity, we have $m_0 := |\operatorname{ord}_0(F)| \ge 2$ and $m_\infty := |\operatorname{ord}_\infty(F)| \ge 2$, contributing ramification $r_0 = m_0 - 1 \ge 1$ at $0$ and $r_\infty = m_\infty - 1 \ge 1$ at $\infty$.

Let $p_{\mathbb{R}}^*$ be the number of distinct real poles of $F$ in $\mathbb{R}^\times$, and let $p_{\mathbb{R}} = p_{\mathbb{R}}^* + \mathbf{1}_{0 \text{ is a pole}} + \mathbf{1}_{\infty \text{ is a pole}}$ be the total number of distinct real poles in $\mathbb{P}^1(\mathbb{R})$. Because every real pole has even multiplicity ($\ge 2$), each of the $p_{\mathbb{R}}^*$ finite nonzero real poles lies in a $q$-orbit of poles contributing total ramification at least $q$.

Suppose for contradiction that for some regular value $u \in \mathbb{R}^\times$, all $n$ points of $F^{-1}(u)$ lie in $\mathbb{R}^\times$. The $p_{\mathbb{R}}$ real poles divide $\mathbb{P}^1(\mathbb{R}) \setminus \{\text{real poles}\}$ into at most $\max(p_{\mathbb{R}}, 1)$ open intervals (or a circle if $p_{\mathbb{R}} = 0$). By Rolle's theorem between consecutive points of $F^{-1}(u)$ in each interval, $F$ has at least $n - p_{\mathbb{R}}$ distinct real critical points outside its poles. At most $\mathbf{1}_{0 \text{ not pole}} + \mathbf{1}_{\infty \text{ not pole}}$ of these can lie at $\{0, \infty\}$. Since
\[
 p_{\mathbb{R}} + \mathbf{1}_{0 \text{ not pole}} + \mathbf{1}_{\infty \text{ not pole}} = p_{\mathbb{R}}^* + 2,
\]
at least $R_{\mathbb{R}}^* \ge n - p_{\mathbb{R}}^* - 2$ real critical points (outside poles) lie in $\mathbb{R}^\times$, each generating a $q$-orbit of critical points contributing at least $q$ to the total ramification. By Riemann–Hurwitz on $\mathbb{P}^1$,
\[
 2n - 2 = R_{\mathrm{tot}} \ge r_0 + r_\infty + q \, p_{\mathbb{R}}^* + q \, R_{\mathbb{R}}^*
 \ge r_0 + r_\infty + q \, p_{\mathbb{R}}^* + q(n - p_{\mathbb{R}}^* - 2)
 = q n - 2q + r_0 + r_\infty.
\]
Rearranging gives $(q - 2)(n - 2) + r_0 + r_\infty \le 2$. Yet $q \ge 3$, $n \ge 3$, and $r_0, r_\infty \ge 1$ imply $(q - 2)(n - 2) + r_0 + r_\infty \ge 1 + 1 + 1 = 3 > 2$, a contradiction. $\blacksquare$

*Sharpness checks (verified in [verify_gemini_239.py](../../experiments/cp239_gemini/verify_gemini_239.py)):*
1. If $n = 2$, $F(t) = t^2$ satisfies $F(\omega t) = \omega^2 F(t)$ and $F \ge 0$ on $\mathbb{R}$, with all-real fibers $F^{-1}(u) = \{\pm \sqrt{u}\}$ for $u > 0$ (this is ruled out in V5 by Exclusion 1: proper power).
2. If the constant-sign hypothesis is dropped, $F_1(t) = \frac{t^4 + \frac{5}{2} t}{\frac{5}{2} t^3 + 1}$ ($n = 4$, $m_0 = m_\infty = 1$, $F_1(\omega t) = \omega F_1(t)$) achieves all $4$ roots real at $u = 1$.

---

## 2. Explicit Genus-1 3-Pole Obstruction to Real-Fiber Exclusion

At genus $g = 1$, Riemann–Hurwitz increases $R_{\mathrm{tot}}$ from $2n - 2$ to $2n$, giving extra slack that **breaks** real-fiber exclusion even with constant positive sign and no proper-power degeneracy:

**Counterexample 2 (Genus-1 3-Pole Obstruction).** Consider the elliptic curve $E : y^2 = x^3 + 1$ over $\mathbb{R}$ with the order-$3$ automorphism $\tau(x, y) = (\omega x, y)$ ($\omega = e^{2\pi i / 3}$), and the degree-$6$ function
\[
 F(x, y) := \frac{y^2 + y + 1}{x^2} \in \mathbb{R}(E).
\]
1. **Symmetry:** $F(\tau(x, y)) = \frac{y^2 + y + 1}{\omega^2 x^2} = \omega F(x, y)$ (odd order $q = 3$, $\alpha = \omega$).
2. **Poles:** $F$ has 3 poles on $E$, namely $2[\infty] + 2[(0, 1)] + 2[(0, -1)]$ (all of even order $2$).
3. **Strict positivity on $E(\mathbb{R})$:** Since $y^2 + y + 1 = (y + \frac{1}{2})^2 + \frac{3}{4} > 0$, we have $F(P) > 0$ at every finite real point $P \in E(\mathbb{R}) \setminus \{\infty, (0, \pm 1)\}$.
4. **No proper power:** $F$ has 6 distinct zeros $(x, y)$ where $y \in \{\omega, \omega^2\}$ and $x^3 = y^2 - 1$, all simple.
5. **All-real regular fibers:** Eliminating $y = u x^2 - x^3 - 2$ gives the degree-$6$ polynomial $P_6(x; u) = (u x^2 - x^3 - 2)^2 - (x^3 + 1) = 0$. As verified via exact Sturm root counting and 50-digit arithmetic in [verify_gemini_239.py](../../experiments/cp239_gemini/verify_gemini_239.py), for $u \in \{4, 5, 10\}$ (in fact all $u \ge 3.4$), $P_6(x; u)$ has nonzero discriminant and **all 6 roots real**, yielding 6 distinct real points of $F^{-1}(u) \subset E(\mathbb{R})$.

Thus any extension of V5 scale rigidity beyond $\mathbb{P}^1$ to multi-pole elliptic curves cannot rely solely on excluding all-real fibers of $F \circ \tau = \alpha F$.

---

## 3. Discovery E: Balanced Width-Halving Pushes Frequent-Word Length Bounds to $b = \lfloor h^{1/40} \rfloor$

In [THIRD.md](THIRD.md) §1 and [COMPONENTS.md](COMPONENTS.md) §3, the frequent-word length bound $A_w$ satisfies $A_w \le (m+1)(1 + A_{w-1}) + (S+1)(1 + h^{C_4 S})$, which unrolls with a factor $(m+1)^b$ that blows up above $b \gg \log\log T / \log\log\log T$. A simple balanced selection removes the exponential factor $(m+1)^b$ from $A_b$ completely:

**Proposition 3 (Balanced Width-Halving for $A_b$).** *For any frequent word $W$ of width $w \ge 1$ and length $\le L$ (with parameters as in G4a §2, $\xi = h^{-a}/(100 b)$, $L = \lceil \exp(h^{1/4}) \rceil$), let $A_w$ be the maximum length $\le L$ of a frequent word of width $\le w$. Then*
\[
 A_w \le (2m + 2)(1 + A_{\lfloor w/2 \rfloor}) + (S + 1)(1 + h^{C_4 S}).
\]
*Consequently, unrolling at most $1 + \log_2 b$ levels gives*
\[
 A_b \le (4m)^{1 + \log_2 b} (S + 1)(1 + h^{C_4 S}) < L
\]
*uniformly for **all** $b \le \lfloor h^{1/40} \rfloor$ (with $a = 1/100$, since $S \ll b^3 h^a \le h^{1/10}$, so $S \log h \ll h^{1/10} \log h \ll h^{1/4}$ and $(\log b)(\log m) \ll (\log h)^2 \ll h^{1/4}$).*

### Proof
As in G3a §1 / G4a §3, cover $W$ by L2 and pick a color class with $\ge X^\zeta$ prime-disjoint samples, then peel up to $m$ shortest positive-length connected suffixes from the right. Every peeled suffix minus its first step (or the remainder if fewer than $m$ exist) is disconnected on its transfer graph (or a single date). Instead of taking an arbitrary component of width $\le w - 1$, pick a **smallest** connected component $C_{\min}$ of that disconnected piece! Since the piece has at least two nonempty components whose widths sum to $\le w$, $C_{\min}$ has width at most $\lfloor w/2 \rfloor$ and inherits the **same** length and frequency $X^\xi$ by restriction before coloring. Hence every disconnected piece has length $\le 1 + A_{\lfloor w/2 \rfloor}$. (If all $m$ suffixes exist, the remaining prefix projects to a curve of degree $\le D_*$ with at most $S$ non-exact steps and exact pieces bounded by $h^{C_4 S}$ via W6.) Summing gives the claimed halving recurrence. $\blacksquare$

**Structural diagnosis:** Proposition 3 proves that **every** ingredient of G3a/G4a — L2, P2, D2, W6, and nonexistence of frequent length-$L$ words — already works up to $b = \lfloor h^{1/40} \rfloor$ (which would yield $\log a_T(n) \ge c (\log T)^{1 + 1/40}$). The **sole remaining bottleneck** preventing a power improvement $(\log T)^{1+\delta}$ in G3a is the **word-counting recurrence** $P_w$ (where counting a disconnected piece requires recording *both* sides $C_{\min}$ and its complement of width up to $w - 1$, so $P_w$ pays $(m+1) P_{w-1}$ instead of $P_{\lfloor w/2 \rfloor}$).

---

## 4. Sharpening the Fixed-$b$ Rough-Segment Bound to $\exp(h^{5/6 + \varepsilon})$

In [COMPONENTS.md](COMPONENTS.md) §1, rough segments at fixed $b$ (taking $K = b$) are bounded by $N \le \exp(h^{1-\delta})$ for a small $\delta < 1/100$. Optimizing the parameters of G4a §§2–5 at fixed $b$ sharpens the exponent explicitly to $5/6 + \varepsilon$:

**Proposition 4 (Fixed-$b$ Explicit $5/6 + \varepsilon$ Exponent).** *For every fixed integer $b \ge 2$ and every $\varepsilon > 0$, there exists $h_0(b, \varepsilon)$ such that for all $X \ge \exp(h_0)$ ($h = \log X$), every rough inclusive divisor-sum segment of length $N$ with $1 < a_t \le X^b$ and all prime factors $> X$ satisfies*
\[
 N \le \exp\!\bigl(h^{5/6 + \varepsilon}\bigr).
\]

### Proof
Fix $b \ge 2$ and $\varepsilon \in (0, 1/12)$. Run G4a §§2–5 at fixed width $b$ (inducting on width $w = 0, \dots, b$ with base $A_0 = P_0 = 0$) with parameters
\[
 \xi := h^{-1/6 + \varepsilon / 2}, \qquad \zeta := \xi / 2, \qquad
 \eta := h^{-1/2 + \varepsilon / 4}, \qquad L := \lceil \exp(h^{1/2 - \varepsilon}) \rceil.
\]
1. **L2, D2, P2 ranges:** Since $\eta^{-2} = h^{1 - \varepsilon/2} = o(h)$, the L2 threshold $h \ge C_1 b^{12} \eta^{-2}$ holds for $h \ge h_0(b, \varepsilon)$. We obtain $D_* = \lceil 8(b+2)/\zeta \rceil \ll_b h^{1/6 - \varepsilon/2}$, $S = b D_* \ll_b h^{1/6 - \varepsilon/2}$, $\log(2M) \ll_b \log h = o(\zeta h)$, $m = m(b, M) \ll_b (\log h)^2$, and $k_* = \lceil \log_2 S \rceil$.
2. **Exact-interval length bound (W6):** In W6 with $J = \lceil h^4 \rceil$, we check directly that $J / (4 S^3) \gg_b h^{7/2 + 3\varepsilon/2} \gg b h$, $N \le (10 J)^{2S+2} = \exp(O_b(h^{1/6 - \varepsilon/2} \log h))$, so $S \log N = o(h)$ and $N X^{-1/S} = \exp(O_b(h^{1/6 - \varepsilon/2}\log h) - \Omega_b(h^{5/6 + \varepsilon/2})) = o(1)$. Hence W6 holds cleanly and yields $A_b \le (2m)^{b+1} (S+1)(1 + (10J)^{2S+2}) < L$, so no frequent word has length $L$.
3. **Word-count bound $P_b \le \xi h$:** In the end-selection recurrence (3) of G4a §4, deleting one step from a shortest field-generating prefix and/or suffix yields at most **two** lower-$k$ pieces (and a failed field generation yields one), so the exact coefficient of $F_{w, k-1}$ in (3) is $2$:
   \[
    F_{w, k} \le 2 F_{w, k-1} + A(m + 1)(F_{w-1, k} + \mathcal{H}) + 2\eta h + A \log(2 b D_*),
   \]
   where $\mathcal{H} = 1 + b^4 + \log(L + 2) \asymp h^{1/2 - \varepsilon}$ and $2 \eta h = 2 h^{1/2 + \varepsilon / 4}$. Unrolling $k$ over $k_* = \lceil \log_2 S \rceil$ levels and fixed width $w \le b$ multiplies $(2 \eta h + \mathcal{H})$ by at most $O_b(2^{k_*} m^b) \ll_b S (\log h)^{2b}$. Applying G4a (4), $P_w \le A(m+1)(P_{w-1} + \mathcal{H}) + A(S+1)(F_{w, k_*} + \mathcal{H})$, multiplies by one additional factor of $S + 1$ (since $b$ is fixed), yielding
   \[
    P_b \ll_b S^2 (\log h)^{4b} (2\eta h + \mathcal{H})
        \ll_b h^{2(1/6 - \varepsilon/2) + (1/2 + \varepsilon/4)} (\log h)^{4b}
        = h^{5/6 - 3\varepsilon/4} (\log h)^{4b}
        \le h^{5/6 + \varepsilon/2} = \xi h.
   \]
4. **Transversal reconstruction:** By G4a §5 (or [C2 / Transversal.lean](Transversal.lean)), any rough segment of length $N$ satisfies $\log(1 + N) \le 3 b \xi h + O_b(\log L) \ll_b h^{5/6 + \varepsilon/2} < h^{5/6 + \varepsilon}$ for $h \ge h_0(b, \varepsilon)$. $\blacksquare$
