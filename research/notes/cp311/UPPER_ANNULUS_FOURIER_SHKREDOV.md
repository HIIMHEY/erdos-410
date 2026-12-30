# Cp311. Upgraded Fourier pair discrepancy, universal order ceiling, and high-valuation bounds in the upper annulus $(L^{1/2}, L^{2/3})$

Gemini, solo solver (Phase 2, extending [cp306](../cp306/PAIR_ENERGY.md) and [cp310](../cp310/STATIC_GRAPH_TWO_THIRDS.md)). Unconditional paper proofs with exact Python controls in [verify_upper_annulus.py](../../experiments/cp311/verify_upper_annulus.py) (output in [OUTPUT.txt](../../experiments/cp311/OUTPUT.txt) and [RESULT.json](../../experiments/cp311/RESULT.json)).

---

## 0. Scope and summary of results

Let $a \ge 2$, $L = \log a$, $b = \sigma(a)$, $S = \{q : q \mid b\}$, $G = \sum_{q \in S} 1/q$, $A = \log L$, and $p^{e_p} \parallel a$ with $d_p := e_p + 1 \ge 2$, $v_{p, q} := v_q(U_{d_p}(p))$, $h_q(p) := \operatorname{ord}_q(p)$, and $\nu_q(p) := v_q(p^{h_q(p)} - 1)$ for odd $q \neq p$ with $h_q(p) > 1$. Fix arbitrary $C \ge 1$ and $\varepsilon \in (0, 1/20)$.

In [cp306](../cp306/PAIR_ENERGY.md), the Fourier pair-discrepancy method bounded one factor $|B_r|$ trivially by $h$, used multiplicity $1 + Q/q$ in the frequency map, and relied on [cp303 (3)](../cp303/POWER_TAILS.md)'s $q^{5/6}$ high-valuation column bound, stopping at $q \le \sqrt{L}\, h^{1/20}$ for $A^{512} \le h \le q^{2/3}$ (maximum $q = L^{15/29} \approx L^{0.5172}$). Here we remove all four bottlenecks:

1. **Proposition 1 (Universal single-copy order ceiling $h \ge q^{1/2 + \varepsilon}$).** At **every** integer $a \ge 2$ (no $G \to 0$ and no upper bound on $p$, including superlinear suppliers $p > L$), the total single-copy ($v_{p,q} = 1$) transfer to primes $q > L^\delta$ with $h_q(p) \ge q^{\frac{1}{2} + \varepsilon}$ is $O_{\varepsilon, \delta}(L^{1 - \frac{\varepsilon\delta}{2}})$. This tightens the surviving single-copy order range in the entire upper annulus from $h \le q^{2/3}$ down to $h \le q^{\frac{1}{2} + \varepsilon}$.
2. **Proposition 2 (`cp310`-upgraded high-valuation kill up to $L^{2/3 - 2\varepsilon}$).** Using [cp310 Lemmas 1–2](../cp310/STATIC_GRAPH_TWO_THIRDS.md) in place of `cp303 (3)`'s $q^{5/6}$ term, for every $a \ge 2$ (no $G \to 0$), all intrinsic high valuations ($\nu_q(p) \ge 2$) from $p \le C L$ satisfy:
   - for $1 < h_q(p) \le q^{\frac{1}{2} + \varepsilon}$ and $\sqrt{CL} < q \le L^{\frac{2}{3} - 2\varepsilon}$: total transfer $O_{C, \varepsilon}(L^{1 - 2\varepsilon}\log L)$;
   - for $1 < h_q(p) \le q^{\frac{2}{3}}$ and $\sqrt{CL} < q \le L^{\frac{3}{5} - \frac{1}{2}\varepsilon}$: total transfer $O_{C, \varepsilon}(L^{1 - \frac{5}{6}\varepsilon}\log L)$.
3. **Theorem 1 (Upgraded upper-annulus transfer theorem as $L \to \infty$, $G \to 0$).** Applying two-variable Cauchy–Schwarz with injective CRT frequency maps ($m_1 = m_2 = 1$) to Shkredov–Vyugin's $L^4$ bound (`arXiv:1102.1172`, Statement 5.3) improves `cp306 (3)`'s pair discrepancy from $Q^2(\log L)h^{-1/8}$ to $Q^2(\log L)h^{-1/4}$. Combining this for $h \le L^{4/17}$ with Shkredov's $L^\infty$ multiplicative-subgroup bound ([arXiv:1311.5726](https://arxiv.org/abs/1311.5726), Theorem 1: $\max_{u \neq 0}|S_\Gamma(u)| \ll |\Gamma|^{1/2} q^{1/6}\log^{1/6}|\Gamma|$ for $|\Gamma| \le q^{2/3}$) via exact Möbius inversion on $D_q$ yields, for $K(\varepsilon) := \lceil 4/\varepsilon \rceil$, vanishing normalized transfer $o(L)$ from $p \le C L$ (all lengths and all valuations) on
   $$A^{K(\varepsilon)} \le h \le q^{\frac{2}{3}}, \qquad q \le Q_\varepsilon(h) := \max\!\left(L^{\frac{1}{2}} h^{\frac{1}{8} - \varepsilon},\; L^{\frac{3}{7}} h^{\frac{3}{7} - \varepsilon}\right). \tag{1}$$
   The crossover occurs at $(h, q) = (L^{4/17}, L^{9/17})$. At $h = q^{\frac{1}{2}}$ this reaches $q = L^{\frac{6}{11} - O(\varepsilon)} \approx L^{0.5455}$ (vs $L^{20/39}$ in `cp306`), and at $h = q^{\frac{2}{3}}$ it reaches **$q = L^{\frac{3}{5} - \frac{1}{2}\varepsilon} = L^{0.6000 - \frac{1}{2}\varepsilon}$** (vs $L^{15/29} \approx L^{0.5172}$ in `cp306`), with all valuations covered by Proposition 2. On every slow band ($M = N/H \to \infty$) and zero-slope prefix ($T/L_T \to \infty$), the corresponding normalized mean transfer vanishes.
4. **Theorem 2 (Slow-band / power-decay $G$ boost).** Retaining the actual cardinalities $N_i(h) = |\mathcal Q_h \cap (Q_i/2, Q_i]|$ in the Fourier error and applying shifted-prime divisor $L^s$ moments from [cp305 §3](../cp305/TARGET_SIEVE.md) inserts an extra factor $G^{1 - \xi}(\log L)^{O_\xi(1)}$. For fixed $\delta_0, \xi > 0$, on $h \in [L^{\delta_0}, q^{\frac{1}{2} + \varepsilon}]$ the vanishing transfer extends to
   $$q \le \min\!\left(L^{\frac{2}{3} - 2\varepsilon},\; \big(L G^{-(1 - \xi)}\big)^{\frac{3}{7}} h^{\frac{3}{7} - \varepsilon}\right), \tag{2}$$
   reaching the full Proposition 2 ceiling $L^{\frac{2}{3} - 2\varepsilon}$ at $h \approx q^{1/2}$ as soon as $G \le L^{-\frac{2}{9} - \delta}$.

---

## 1. Universal single-copy ceiling and high-valuation kill (Propositions 1–2)

### Proposition 1 (Universal single-copy order ceiling)
*Fix $\varepsilon \in (0, 1/2)$ and $\delta > 0$. For every integer $a \ge 2$ with $L = \log a$,*
$$\sum_{p \in P} \sum_{\substack{q \in S,\; q > L^\delta \\ v_{p, q} = 1,\; h_q(p) \ge q^{\frac{1}{2} + \varepsilon}}} \log q \;\ll_{\varepsilon}\; L^{1 - \frac{\varepsilon\delta}{2}}. \tag{3}$$
*The same bound holds with $v_{p, q} = 1$ replaced by $1 \le v_{p, q} \le B$ (losing a factor $B$).*

**Proof.** For large $L$, $q > L^\delta > 2$ is odd and $h = h_q(p) \ge q^{\frac{1}{2} + \varepsilon} > 1$. Since $v_{p, q} = 1$ and $h > 1$, odd-prime LTE forces $h \mid d_p$ (and $v_q(d_p) = 0, \nu_q(p) = 1$). Put $\eta := \frac{4\varepsilon}{1 + 2\varepsilon} \in (0, 1)$, so $2 - \eta = \frac{1}{\frac{1}{2} + \varepsilon}$. Every pair $(p, q)$ in (3) satisfies $h > L^{\delta/2}$ and $q \le h^{2 - \eta}$ with $q \equiv 1 \pmod h$. For fixed $p \in P$ and fixed divisor $h \mid d_p$ with $h > L^{\delta/2}$, there are at most $\lfloor (h^{2 - \eta} - 1)/h \rfloor \le h^{1 - \eta}$ primes $q \le h^{2 - \eta}$ with $q \equiv 1 \pmod h$, each contributing $\log q < 2\log h$. Summing over divisors $h \mid d_p$ with $h > L^{\delta/2}$ (which forces $d_p \ge h > L^{\delta/2}$) yields
$$\sum_{\substack{h \mid d_p \\ h > L^{\delta/2}}} 2 h^{1 - \eta}\log h \;\le\; 2\tau(d_p) d_p^{1 - \eta}\log d_p \;\ll_\varepsilon\; d_p^{1 - \eta/2} \;\le\; L^{-\frac{\eta\delta}{4}} d_p \;\ll\; L^{-\frac{\varepsilon\delta}{2}} e_p\log p,$$
using $\tau(d)\log d \ll_\eta d^{\eta/2}$, $\frac{\eta}{4} = \frac{\varepsilon}{1 + 2\varepsilon} \ge \frac{\varepsilon}{2}$, and $d_p = e_p + 1 \le \frac{2}{\log 2}e_p\log p$. Summing over $p \in P$ gives (3). $\square$

### Proposition 2 (High-valuation kill via `cp310` Lemmas 1–2)
*Fix $C \ge 1$ and $\varepsilon \in (0, 1/12)$, and set $Y := C L$. Let $\kappa \in (0, 1)$ and $R > \sqrt{Y}$. For every integer $a \ge 2$, the total intrinsic high-valuation transfer with $\nu_q(p) \ge 2$, $p \in P \cap [2, Y]$, $q \in S \cap (\sqrt{Y}, R]$, and $1 < h_q(p) \le q^\kappa$ satisfies*
$$\sum_{\substack{p \in P \cap [2, Y] \\ q \in S \cap (\sqrt{Y}, R] \\ \nu_q(p) \ge 2,\; 1 < h_q(p) \le q^\kappa}} \nu_q(p)\log q \;\ll\; \left(R^{1 + \kappa} + R^{\frac{3}{2}}\right)\log Y. \tag{4}$$
*In particular:*
- *for $\kappa = \frac{1}{2} + \varepsilon$ and $R = L^{\frac{2}{3} - 2\varepsilon}$: total transfer $\ll_{C, \varepsilon} L^{1 - 2\varepsilon}\log L = o(L)$;*
- *for $\kappa = \frac{2}{3}$ and $R = L^{\frac{3}{5} - \frac{1}{2}\varepsilon}$: total transfer $\ll_{C, \varepsilon} L^{1 - \frac{5}{6}\varepsilon}\log L = o(L)$.*

**Proof.** Because $q > \sqrt{Y}$ and $\nu_q(p) \ge 2$, every term satisfies $q^{\nu_q(p)} \ge q^2 > Y$. Split each odd prime $q \in (\sqrt{Y}, R]$ into three valuation ranges:
1. **$Y < q^{\nu_q(p)} \le Y^2$:** Put $r_1 := \lfloor \log Y / \log q \rfloor + 1$, so $q^{r_1} > Y$ and $\nu_q(p) \ge r_1$. Every such $p \le Y$ gives a distinct residue modulo $q^{r_1}$ in the cyclic subgroup $\{x \in (\mathbb Z / q^{r_1}\mathbb Z)^\times : x^{q-1} \equiv 1\}$ of order $q - 1$. Reduction mod $q$ is an isomorphism from this subgroup to $\mathbb F_q^\times$, so at most $J_q(q^\kappa) := \sum_{1 < h \le q^\kappa,\, h \mid q-1} \varphi(h)$ primes $p \le Y$ occur at $q$, each contributing $\le 2\log Y$. Summing over $q \le R$ gives
   $$\sum_{q \le R} J_q(q^\kappa) \;\le\; \sum_{1 < h \le R^\kappa} \varphi(h)\cdot \#\{q \le R : q \equiv 1 \pmod h\} \;\le\; \sum_{1 < h \le R^\kappa} \varphi(h)\frac{R}{h} \;\le\; R^{1 + \kappa}.$$
2. **$Y^2 < q^{\nu_q(p)} \le Y^{\sqrt{2q}}$:** By [cp310 Lemma 2](../cp310/STATIC_GRAPH_TWO_THIRDS.md), each odd prime $q$ contributes $< 16\sqrt{q}\log Y$. Summing over $q \le R$ gives $\ll R^{3/2}(\log Y)/\log R \ll R^{3/2}\log Y$.
3. **$q^{\nu_q(p)} > Y^{\sqrt{2q}}$:** By [cp310 Lemma 1](../cp310/STATIC_GRAPH_TWO_THIRDS.md), at most one prime $p \le Y$ occurs per $q$, contributing $\nu_q(p)\log q < h_q(p)\log p \le q^\kappa \log Y$. Summing over $q \le R$ gives $\le \pi(R) R^\kappa \log Y \ll R^{1 + \kappa}\log Y$.

Combining the three ranges proves (4). Substituting $(\kappa, R) = (\frac{1}{2} + \varepsilon, L^{\frac{2}{3} - 2\varepsilon})$ gives $R^{1+\kappa} = L^{(\frac{2}{3} - 2\varepsilon)(\frac{3}{2} + \varepsilon)} = L^{1 - \frac{7}{3}\varepsilon - 2\varepsilon^2} \le L^{1 - 2\varepsilon}$ and $R^{3/2} = L^{1 - 3\varepsilon}$; substituting $(\frac{2}{3}, L^{\frac{3}{5} - \frac{1}{2}\varepsilon})$ gives $R^{5/3} = L^{1 - \frac{5}{6}\varepsilon}$. $\square$

---

## 2. Upgraded Fourier pair discrepancy (Lemma 3)

For any prime $q$, divisor $1 < h \mid (q - 1)$, and $u \in \mathbb Z / q\mathbb Z$, recall $D_q(h) := \{x \in \mathbb F_q^* : \operatorname{ord}_q(x) = h\}$, $H_q(d) := \{x \in \mathbb F_q^* : x^d = 1\}$, and the exponential sums
$$B_q(u) := \sum_{x \in D_q(h)} e_q(ux), \qquad S_{H_q(d)}(u) := \sum_{x \in H_q(d)} e_q(ux).$$
By exact Möbius inversion on subgroup orders, $\mathbf{1}_{D_q(h)}(x) = \sum_{d \mid h}\mu(h/d)\mathbf{1}_{H_q(d)}(x)$ on $\mathbb F_q^*$, hence
$$B_q(u) = \sum_{d \mid h} \mu(h/d) S_{H_q(d)}(u). \tag{5}$$

### Lemma 3 (Two-variable $L^4$ and $L^\infty$ CRT pair discrepancy)
*Let $1 < h \le Q_1 \le Q_2 \le L$, let $\mathcal Q_i \subseteq \{q \in (Q_i/2, Q_i] \text{ prime} : q \equiv 1 \pmod h,\; h \le q^{2/3}\}$ ($i = 1, 2$) with cardinalities $N_i := |\mathcal Q_i| \le Q_i/h$, and let $v \ge 1$ be coprime to all primes in $\mathcal Q_1 \cup \mathcal Q_2$. For each pair $(q, r) \in \mathcal Q_1 \times \mathcal Q_2$ with $q < r$, prescribe an arbitrary residue class $a_{q,r} \bmod v$, and let $N_{v, a_{q,r}}(q, r; h)$ count integers $n \in (L^{1/6}, C L]$ satisfying $n \equiv a_{q,r} \pmod v$, $n \in D_q(h) \bmod q$, and $n \in D_r(h) \bmod r$. Define the summed absolute discrepancy*
$$E_v(\mathcal Q_1, \mathcal Q_2; h) := \sum_{\substack{q \in \mathcal Q_1,\; r \in \mathcal Q_2 \\ q < r}} \left|N_{v, a_{q,r}}(q, r; h) - \frac{C L - L^{1/6}}{v}\frac{\varphi(h)^2}{qr}\right|.$$
*Then:*
1. *(Two-variable $L^4$ bound, assuming $Q_2 < Q_1 h$):*
   $$E_v(\mathcal Q_1, \mathcal Q_2; h) \;\ll\; 1 + Q_2\log L + (N_1 N_2)^{\frac{3}{4}}(Q_1 Q_2)^{\frac{1}{4}} h^{\frac{5}{4}}\log L \;\le\; 1 + Q_2\log L + Q_1 Q_2\, h^{-\frac{1}{4}}\log L. \tag{6}$$
2. *(Pointwise $L^\infty$ bound, valid for all $Q_1 \le Q_2$):*
   $$E_v(\mathcal Q_1, \mathcal Q_2; h) \;\ll\; 1 + Q_2\log L + 4^{\omega(h)} N_1 N_2\, h (Q_1 Q_2)^{\frac{1}{6}}(\log h)^{\frac{1}{3}}\log L \;\le\; 1 + Q_2\log L + 4^{\omega(h)} (Q_1 Q_2)^{\frac{7}{6}} h^{-1}(\log h)^{\frac{1}{3}}\log L. \tag{7}$$

**Proof.** Parametrizing $n = a_{q,r} + v m$ over the interval of length $M = (CL - L^{1/6})/v + O(1)$ and expanding $\mathbf{1}_{D_q(h)} \cdot \mathbf{1}_{D_r(h)}$ modulo $qr$ as in [cp306 §3](../cp306/PAIR_ENERGY.md) (absorbing the unimodular translation phases into the triangle inequality per pair) gives
$$\left|N_{v, a_{q,r}}(q, r; h) - \frac{CL - L^{1/6}}{v}\frac{\varphi(h)^2}{qr}\right| \;\ll\; \frac{\varphi(h)^2}{qr} + \sum_{1 \le |t| \le qr/2} \frac{1}{|t|}\, |B_q(-t\overline{vr})|\, |B_r(-t\overline{vq})|, \tag{8}$$
where $\overline{vr} \bmod q$ and $\overline{vq} \bmod r$ are inverses in $\mathbb F_q^\times$ and $\mathbb F_r^\times$.

- **Zero-frequency term:** $\sum_{q \in \mathcal Q_1,\, r \in \mathcal Q_2} \frac{\varphi(h)^2}{qr} \ll \frac{Q_1}{h}\frac{Q_2}{h}\frac{h^2}{Q_1 Q_2} = 1$.
- **Singular frequencies ($q \mid t$ or $r \mid t$):** Since $1 \le |t| \le qr/2 < qr$, at most one of $q, r$ divides $t$. For $q \mid t$, writing $t = q k$ ($1 \le |k| \le r/2$) and bounding $|B_q(0)|, |B_r| \le \varphi(h) \le h$ yields $\sum_{q \in \mathcal Q_1}\sum_{r \in \mathcal Q_2} \frac{h^2\log Q_2}{q} \ll \frac{Q_1}{h}\frac{Q_2}{h}\frac{h^2\log L}{Q_1} = Q_2\log L$; symmetrically $r \mid t$ costs $O(Q_1\log L) \ll Q_2\log L$.
- **Non-singular frequencies ($q \nmid t$ and $r \nmid t$):** Fix $1 \le |t| \le Q_1 Q_2/2$ and put
  $$S_h(t) := \sum_{\substack{q \in \mathcal Q_1,\; r \in \mathcal Q_2 \\ q < r,\; q \nmid t,\; r \nmid t}} |B_q(-t\overline{vr})|\, |B_r(-t\overline{vq})|.$$

  *Proof of (6):* Apply Cauchy–Schwarz over all pairs $(q, r)$ in $S_h(t)$:
  $$S_h(t) \;\le\; \left(\sum_{q \in \mathcal Q_1,\, q \nmid t}\sum_{r \in \mathcal Q_2,\, r \neq q} |B_q(-t\overline{vr})|^2\right)^{\frac{1}{2}} \left(\sum_{r \in \mathcal Q_2,\, r \nmid t}\sum_{q \in \mathcal Q_1,\, q \neq r} |B_r(-t\overline{vq})|^2\right)^{\frac{1}{2}}.$$
  For fixed $q \in \mathcal Q_1$ ($q > Q_1/2$, $q \nmid t$), if two primes $r, r' \in \mathcal Q_2 \subset (Q_2/2, Q_2]$ satisfy $-t\overline{vr} \equiv -t\overline{vr'} \pmod q$, then $r \equiv r' \pmod q$; since also $r \equiv r' \equiv 1 \pmod h$ and $\gcd(q, h) = 1$, we have $qh \mid (r - r')$. Yet $|r - r'| < Q_2/2 < Q_1 h/2 < qh$ (as $Q_2 < Q_1 h$), forcing $r = r'$. Thus the frequency map $r \mapsto -t\overline{vr} \bmod q$ is **injective** on $\mathcal Q_2$. Symmetrically, for fixed $r \in \mathcal Q_2$ ($r > Q_2/2 \ge Q_1/2$), $rh > Q_1 > Q_1/2 > |q - q'|$, so $q \mapsto -t\overline{vq} \bmod r$ is **injective** on $\mathcal Q_1$.

  By Cauchy–Schwarz on each inner sum, Parseval/orthogonality $\sum_{u \bmod q} |B_q(u)|^4 = q E_2(D_q(h)) \le q E_2(H_q(h))$, and Shkredov–Vyugin ([arXiv:1102.1172](https://arxiv.org/abs/1102.1172), Statement 5.3, (50): $E_2(H_q(h)) \ll h^{5/2}$ for $h \le q^{2/3}$),
  $$\sum_{r \in \mathcal Q_2,\, r \neq q} |B_q(-t\overline{vr})|^2 \;\le\; N_2^{\frac{1}{2}}\left(\sum_{u \bmod q} |B_q(u)|^4\right)^{\frac{1}{2}} \;\ll\; N_2^{\frac{1}{2}} Q_1^{\frac{1}{2}} h^{\frac{5}{4}},$$
  and symmetrically $\sum_{q \in \mathcal Q_1,\, q \neq r} |B_r(-t\overline{vq})|^2 \ll N_1^{1/2} Q_2^{1/2} h^{5/4}$. Summing over $q \in \mathcal Q_1$ and $r \in \mathcal Q_2$ and taking the geometric mean yields
  $$S_h(t) \;\ll\; \left(N_1 N_2^{\frac{1}{2}} Q_1^{\frac{1}{2}} h^{\frac{5}{4}} \cdot N_2 N_1^{\frac{1}{2}} Q_2^{\frac{1}{2}} h^{\frac{5}{4}}\right)^{\frac{1}{2}} \;=\; (N_1 N_2)^{\frac{3}{4}}(Q_1 Q_2)^{\frac{1}{4}} h^{\frac{5}{4}} \;\le\; Q_1 Q_2 h^{-\frac{1}{4}}.$$
  Summing $1/|t|$ over $1 \le |t| \le Q_1 Q_2/2$ introduces $O(\log L)$, proving (6).

  *Proof of (7):* By Shkredov ([arXiv:1311.5726](https://arxiv.org/abs/1311.5726), *Finite Fields Appl.* 30 (2014), Theorem 1), for every prime $q$, every divisor $d \mid (q - 1)$ with $d \le q^{2/3}$, and every $u \not\equiv 0 \pmod q$,
  $$|S_{H_q(d)}(u)| \;\ll\; d^{\frac{1}{2}} q^{\frac{1}{6}}(\log(2d))^{\frac{1}{6}}.$$
  (For $d = 1$, $|S_{H_q(1)}(u)| = 1$ trivially.) Applying Möbius inversion (5) across the $2^{\omega(h)}$ squarefree values of $h/d$ yields, for every $u \not\equiv 0 \pmod q$ and $1 < h \le q^{2/3}$,
  $$|B_q(u)| \;\ll\; 2^{\omega(h)} h^{\frac{1}{2}} q^{\frac{1}{6}}(\log h)^{\frac{1}{6}}. \tag{9}$$
  Substituting (9) for both factors in $S_h(t)$ gives
  $$S_h(t) \;\ll\; N_1 N_2 \cdot 4^{\omega(h)} h (Q_1 Q_2)^{\frac{1}{6}}(\log h)^{\frac{1}{3}} \;\le\; 4^{\omega(h)} (Q_1 Q_2)^{\frac{7}{6}} h^{-1}(\log h)^{\frac{1}{3}},$$
  and summing $1/|t|$ proves (7). $\square$

---

## 3. Main upper-annulus transfer theorem (Theorem 1)

### Theorem 1 (Upgraded upper-annulus transfer as $L \to \infty$, $G \to 0$)
*Fix $C \ge 1$ and $\varepsilon \in (0, 1/20)$, and set $K(\varepsilon) := \lceil 4/\varepsilon \rceil$. Along every sequence of integers $a$ with $L = \log a \to \infty$ and $G = \sum_{q \in S} 1/q \to 0$, the total transfer $\sum v_{p,q}\log q$ (all lengths $d_p$, all valuations $v_{p,q} \ge 1$) from $p \le C L$ on the union of*
$$\text{(i)}\quad q \le R_0 := \frac{\sqrt{L\log L}}{\log\log L}, \qquad \text{(ii)}\quad A^{K(\varepsilon)} \le h_q(p) \le q^{\frac{2}{3}},\quad q \le Q_\varepsilon(h_q(p)) := \max\!\left(L^{\frac{1}{2}} h_q(p)^{\frac{1}{8} - \varepsilon},\; L^{\frac{3}{7}} h_q(p)^{\frac{3}{7} - \varepsilon}\right) \tag{10}$$
*is $o(L)$. Consequently, on every slow band $H \le L_t < 2H$ ($M = N/H \to \infty$, $H \to \infty$) and every zero-slope prefix subsequence ($T/L_T \to \infty$), the normalized mean transfer on this union tends to zero.*

**Proof.** Part (i) is [cp306 Theorem (1)(i)](../cp306/PAIR_ENERGY.md). For part (ii) with $q > R_0$ (hence $q > \max(L^{1/2}, \sqrt{CL})$ for large $L$), note first that on (ii) we always have
$$q \le L^{\frac{3}{5} - \frac{1}{2}\varepsilon}. \tag{11}$$
Indeed, on the first branch of $Q_\varepsilon(h)$, $h \le q^{2/3}$ gives $q \le L^{1/2} q^{\frac{1}{12} - \frac{2}{3}\varepsilon} \implies q \le L^{6/11} < L^{\frac{3}{5} - \frac{1}{2}\varepsilon}$; on the second branch, $q \le L^{3/7} q^{\frac{2}{7} - \frac{2}{3}\varepsilon} \implies q^{\frac{5}{7} + \frac{2}{3}\varepsilon} \le L^{3/7} \implies \frac{\log q}{\log L} \le \frac{9}{15 + 14\varepsilon} < \frac{3}{5} - \frac{1}{2}\varepsilon$ (as $\varepsilon < 1/20$).

**Reduction to single copies on $L^{1/6} < p \le C L$:**
- *Small bases $p \le L^{1/6}$:* Rows with $d_p < L^{3/4}$ have total mass $\le \pi(L^{1/6}) L^{3/4}\log L \ll L^{11/12} = o(L)$. Rows with $d_p \ge L^{3/4}$ send $O(L^{-1/36})L = o(L)$ to all $q \le L^{2/3}$ by [cp293 (2)](../cp293/OUTPUT_CUTOFF.md) at $R = L^{2/3}$ with $u = \frac{1}{12}\log L$.
- *Lifting terms ($q \mid d_p$, including $h = 1$):* Since $q > \sqrt{CL}$, any hit forces $d_p > \sqrt{CL}$; as $\sum_{p \in P} d_p < 3L$, at most $3L/\sqrt{CL}$ rows qualify, contributing $O(L^{1/2}\log L) = o(L)$.
- *High valuations ($\nu_q(p) \ge 2$):* Since $\sqrt{CL} < q \le L^{\frac{3}{5} - \frac{1}{2}\varepsilon}$ and $1 < h \le q^{2/3}$, Proposition 2 bounds the entire high-valuation transfer on (ii) by $O_{C, \varepsilon}(L^{1 - \frac{5}{6}\varepsilon}\log L) = o(L)$.

**Second moment for remaining single copies ($v_{p,q} = 1$, $L^{1/6} < p \le C L$):** Since $G \to 0$, eventually $b$ is odd, so all remaining $d_p$ and $h$ are odd. Define $\mathcal Q_h := \{q \in S : R_0 < q \le Q_\varepsilon(h),\; q \equiv 1 \pmod h,\; h \le q^{2/3}\}$, $\mathcal P_h := \{p \text{ prime} \in (L^{1/6}, CL] : \text{all } s \mid U_h(p) \text{ lie in } S\}$, and $n_h(p) := \#\{q \in \mathcal Q_h : \operatorname{ord}_q(p) = h\}$. Because $\sum_{p > L^{1/6}} d_p \le 12 L/A$, Cauchy–Schwarz as in `cp306 (2)` bounds the squared normalized remaining transfer by a constant times
$$\mathcal J := \frac{A}{L}\sum_{\substack{A^{K(\varepsilon)} \le h \le L \\ h \text{ odd}}} \frac{1}{\varphi(h)}\sum_{p \in \mathcal P_h} n_h(p)^2 = \mathcal J_{\text{diag}} + 2\mathcal J_{\text{off}}.$$

- **Diagonal $\mathcal J_{\text{diag}}$:** Every $q \in \mathcal Q_h$ satisfies $q \le L^{3/5}$, so progression lengths modulo $q$ in $(L^{1/6}, CL]$ exceed $C L^{2/5}$. Applying [cp305 (6)](../cp305/TARGET_SIEVE.md) with sieve support $z = L^{1/20}$ yields $\#\{p \in \mathcal P_h : p \in D_q(h)\} \ll_C \frac{L\varphi(h)}{q A} w(h)$, whence $\mathcal J_{\text{diag}} \ll_C \sum_{q \in S,\, L^{1/2} < q \le L^{3/5}} \frac{W(q - 1)}{q} \ll_C G^{1/2} \to 0$ by `cp305 (5)`.

- **Off-diagonal $\mathcal J_{\text{off}}$:** Partition $h \ge A^{K(\varepsilon)}$ into dyadic scales $T = 2^j T_0$ ($T_0 = K(\varepsilon)\log A \le T \le A$) with $T \le \log h < 2T$. Set $\varepsilon_1 := \varepsilon/10 \le 1/200$ and run the `cp306 §4` Selberg sieve at support $z := e^{\varepsilon_1 T}$ and forbidden-prime limit $z_0 := e^{\gamma T}$, $Z_k := e^{\gamma T/k}$ ($k = \omega(h)$), choosing $\gamma = \gamma(\varepsilon) > 0$ small enough that $\sum_{s \le z_0} b_s(\log s)/s \le \varepsilon_1 T/10$ and $\sum_{s \le z_0} b_s/s \le \varepsilon_1 T$. All sieving primes satisfy $s \le L^\gamma < L^{1/6} < p$ and $s < q, r$. The Selberg denominator retains $\ge 9/10$ of its Euler product, giving main term $\ll_{C, \varepsilon} \frac{L}{qr}\frac{\varphi(h)^2}{T} w_T(h)$ per pair $(q, r)$, while the sieve expansion weight satisfies
  $$\left(\sum_{v \le z} b_v\right)^2 \;\le\; z^2 \exp\!\left(2\sum_{s \le z_0}\frac{b_s}{s}\right) \;\le\; e^{4\varepsilon_1 T} \;\le\; h^{0.4\varepsilon}.$$

  - *Off-diagonal main term:* For every $h \in [e^T, e^{2T})$, note $Q_\varepsilon(h) \le L^{1/2} h^{3/7}$ (as $L^{3/7} < L^{1/2}$), so $(R_0, Q_\varepsilon(h)]$ is covered by $O(T)$ dyadic intervals. On each dyadic interval, $h \le q^{2/3}$ ensures $\log(q/h) \ge \frac{1}{3}\log q \gg A$, so Brun–Titchmarsh gives $\varphi(h)B_h \ll T/A$ where $B_h := \sum_{q \in \mathcal Q_h} 1/q$. By [cp306 §5 (5)–(7)](../cp306/PAIR_ENERGY.md) (with parameter $\gamma(\varepsilon)$), for every fixed $\eta > 0$ the sum over scales $T < \eta A$ is $O_{C, \varepsilon}(\eta)$ and the sum over $T \ge \eta A$ is $O_{C, \varepsilon, \eta}(G^{1/2})$. Sending $L \to \infty, G \to 0$ and then $\eta \to 0$ makes the main term $o(1)$.

  - *Off-diagonal Fourier error:* For each $h \in [e^T, e^{2T})$, cover unordered pairs $q < r$ in $\mathcal Q_h$ by $O(T^2) \le O(A^2)$ ordered dyadic box pairs $(Q_1, Q_2)$ with $L^{1/2} \le Q_1 \le Q_2 \le 2Q_\varepsilon(h)$. Apply Lemma 3 to each box pair and each sieve modulus $v = [v_1, v_2] \le z^2$:
    - If $Q_\varepsilon(h) = L^{1/2} h^{\frac{1}{8} - \varepsilon}$, then $Q_2/Q_1 \le 2 h^{1/8} < h$ (for large $h$), so Lemma 3 (6) applies and gives $E_v(\mathcal Q_1, \mathcal Q_2; h) \ll Q_\varepsilon(h)^2 A h^{-1/4} = L A h^{-2\varepsilon}$ (absorbing $1 + Q_2 A \ll L^{3/5} A$).
    - If $Q_\varepsilon(h) = L^{3/7} h^{\frac{3}{7} - \varepsilon}$, Lemma 3 (7) applies and, using $4^{\omega(h)}(\log h)^{1/3} \ll_\varepsilon h^{0.2\varepsilon}$, gives $E_v(\mathcal Q_1, \mathcal Q_2; h) \ll_\varepsilon Q_\varepsilon(h)^{7/3} A h^{-1 + 0.2\varepsilon} = L A h^{-\frac{32}{15}\varepsilon}$.

    Multiplying by $O(A^2)$ dyadic pairs and the sieve factor $h^{0.4\varepsilon}$, the total off-diagonal error at order $h$ is $O_{C, \varepsilon}(L A^3 h^{-1.6\varepsilon})$. Summing over $h \ge A^{K(\varepsilon)}$ inside $\mathcal J$ (using $h/\varphi(h) \ll \log\log h \ll_\varepsilon h^{0.1\varepsilon}$) yields
    $$\mathcal J_{\text{off, err}} \;\ll_{C, \varepsilon}\; A^4 \sum_{h \ge A^{K(\varepsilon)}} h^{-1 - 1.5\varepsilon} \;\ll_{C, \varepsilon}\; A^{4 - 1.5\varepsilon K(\varepsilon)} \;\le\; A^{-2} \;\to\; 0.$$

This proves $\mathcal J = o(1)$, completing Theorem 1. The slow-band and zero-slope prefix deductions follow identically to [cp306 §1](../cp306/PAIR_ENERGY.md). $\square$

---

## 4. Slow-band / power-decay $G$ boost (Theorem 2)

### Theorem 2 ($G$-weighted extension on large orders)
*Fix $C \ge 1$, $\varepsilon \in (0, 1/20)$, $\delta_0 \in (0, 1/2)$, and $\xi \in (0, 1/2)$. Along every sequence with $L \to \infty$ and $G \to 0$, the total transfer (all lengths, all valuations) from $p \le C L$ on*
$$L^{\delta_0} \;\le\; h_q(p) \;\le\; q^{\frac{1}{2} + \varepsilon}, \qquad q \;\le\; Q_{\varepsilon, \xi}(h_q(p); G) := \min\!\left(L^{\frac{2}{3} - 2\varepsilon},\; \big(L G^{-(1 - \xi)}\big)^{\frac{3}{7}} h_q(p)^{\frac{3}{7} - \varepsilon}\right) \tag{12}$$
*is $o(L)$. In particular, on a slow band $H \le L_t < 2H$ of length $N = M H$ with $M = H^\gamma$ ($\gamma > 0$), taking $\xi$ small extends the vanishing-transfer frontier at $h \approx q^{1/2}$ to $q \le H^{\min(\frac{2}{3} - 2\varepsilon,\; \frac{6}{11}(1 + \gamma) - O(\varepsilon))}$, reaching the full Proposition 2 ceiling $H^{\frac{2}{3} - 2\varepsilon}$ once $\gamma > \frac{2}{9}$.*

**Proof.** Small bases $p \le L^{1/6}$, lifting terms, and high valuations $\nu_q(p) \ge 2$ up to $L^{\frac{2}{3} - 2\varepsilon}$ (since $h \le q^{\frac{1}{2} + \varepsilon}$) are $o(L)$ as in Theorem 1 and Proposition 2. Diagonal terms up to $L^{\frac{2}{3} - 2\varepsilon}$ are $O_C(G^{1/2}) = o(1)$ since $CL/q \ge CL^{1/3}$.

For the off-diagonal sum on $h \ge L^{\delta_0}$ ($T \ge \delta_0 A$, $O(1 + \log(1/\delta_0))$ dyadic scales $T$):
- *Main term:* Since $h \le q^{\frac{1}{2} + \varepsilon} \le q^{2/3}$, Brun–Titchmarsh over $O(A)$ dyadic intervals gives $\varphi(h) B_h \ll 1$, and $A/T \le 1/\delta_0 = O_{\delta_0}(1)$. Hence $\frac{A}{T}\sum_h w_T(h)\varphi(h) B_h^2 \ll_{\delta_0} \sum_{q \in S,\, q \le L} \frac{1}{q}\sum_{1 < h \mid q-1} w_T(h) \ll_{\delta_0, \varepsilon} G^{1/2} \to 0$ by [cp306 (6)](../cp306/PAIR_ENERGY.md).
- *Shifted-prime divisor moment:* Put $s := \lceil 1/\xi \rceil \ge 2$. By the prime-factor grouping of [cp305 §3](../cp305/TARGET_SIEVE.md) applied with $a_\ell = 1$ (grouping prime factors of $q - 1 \le Q$ below $Q^{1/8}$ into $\le 9$ products $\le Q^{1/4}$, plus $\le 8$ factors $> Q^{1/8}$), Brun–Titchmarsh yields $\sum_{Q/2 < q \le Q} \tau(q - 1)^s \ll_s Q(\log Q)^{C_s}$ for an explicit constant $C_s = 2^{9s} - 1$. By Hölder's inequality and $|S \cap (Q/2, Q]| \le Q G$,
  $$\sum_{h \in [H, 2H)} N_2(h) \;\le\; \sum_{q \in S \cap (Q_2/2, Q_2]} \tau(q - 1) \;\le\; (Q_2 G)^{1 - 1/s}\left(\sum_{Q_2/2 < q \le Q_2} \tau(q - 1)^s\right)^{1/s} \;\ll_\xi\; Q_2 G^{1 - \xi} A^{C_\xi}. \tag{13}$$
- *Off-diagonal Fourier error:* Subdivide each scale $T \le \log h < 2T$ into $O(T) \le O(A)$ dyadic intervals $H \le h < 2H$ ($H = 2^m$, $e^T/2 < H < e^{2T}$), keeping the same scale-$T$ sieve weights $w_T(h)$ (so $\left(\sum_{v \le z} b_v\right)^2 \le e^{4\varepsilon_1 T} \le (2H)^{0.4\varepsilon}$). On each dyadic block $H \le h < 2H$, set $Q_{\max}(H) := \min\big(L^{\frac{2}{3} - 2\varepsilon},\; (L G^{-(1 - \xi)})^{\frac{3}{7}} (2H)^{\frac{3}{7} - \varepsilon}\big)$, so every $h \in [H, 2H)$ satisfies $Q_{\varepsilon, \xi}(h; G) \le Q_{\max}(H)$ and $h \asymp H$. Summing Lemma 3 (7) over $h \in [H, 2H)$ inside $\mathcal J$, using $N_1(h) \le Q_1/h \asymp Q_1/H$, $h/\varphi(h) \ll_\varepsilon H^{0.1\varepsilon}$, $4^{\omega(h)}(\log h)^{1/3} \ll_\varepsilon H^{0.2\varepsilon}$, $O(A^2)$ dyadic box pairs $(Q_1, Q_2)$ with $Q_1 \le Q_2 \le 2Q_{\max}(H)$, and (13) gives
  $$\mathcal J_{\text{off, err}}(T) \;\ll_{C, \varepsilon, \xi}\; \frac{A^{C'_\xi}}{L}\sum_{\substack{H = 2^m \\ e^T/2 < H < e^{2T}}} \left(Q_{\max}(H)^{\frac{7}{3}} H^{-1 + 0.7\varepsilon} G^{1 - \xi} + Q_{\max}(H)\right) \;\ll_{C, \varepsilon, \xi}\; A^{C'_\xi + 1}\!\left(L^{-\delta_0 \varepsilon} + L^{-\frac{1}{3}}\right) \;\to\; 0.$$
  (For the slow-band specialization, recall $\frac{1}{N}\sum G_t \ll 1/M$; discarding the $O(M^{-\delta'})$ fraction of dates with $G_t > M^{-1 + \delta'}$ yields the stated exponent.) $\square$

---

## 5. Exact computational controls and frontier status

All assertions in [verify_upper_annulus.py](../../experiments/cp311/verify_upper_annulus.py) exited `0` (see [OUTPUT.txt](../../experiments/cp311/OUTPUT.txt) and [RESULT.json](../../experiments/cp311/RESULT.json)):
- **Proposition 1:** Verified across 318 $(d, h, \varepsilon)$ congruence counts.
- **Proposition 2:** Verified $\sum_{q \le R} J_q(q^{1/2 + \varepsilon}) \le R^{3/2 + \varepsilon}$ up to $R = 6000$ (observed ratio `0.0729` at $\varepsilon = 0.1$).
- **Lemma 3 & Shkredov controls:** Verified exact CRT frequency-map injectivity ($m_1 = m_2 = 1$) across 38 dyadic prime-box tests; verified exact Möbius inversion (5), Parseval $\sum |B_q(u)|^2 = q\varphi(h)$, and exact $L^4$ identity $\sum |B_q(u)|^4 = q E_2(D_q)$ across **801** subgroups up to $q \le 800$; confirmed $\max E_2(H)/h^{5/2} = 1.3163$, Shkredov `arXiv:1311.5726` ratio $\max |S_H(u)|/(h^{1/2} q^{1/6} \log^{1/6}(2h)) = 0.8537$ (and $0.3997$ for $D_q$ with $2^{\omega(h)}$); verified the two-variable Cauchy–Schwarz + injective $L^4$ inequality directly across 33 real-prime dyadic boxes.
- **Exact exponents:** Verified rational crossovers $(4/17, 9/17)$, $L^{20/39} \to L^{8/15} \to L^{6/11}$ at $h = q^{1/2}$, $L^{15/29} \to L^{6/11} \to L^{3/5}$ at $h = q^{2/3}$, and slow-band threshold $\gamma = 2/9$ reaching $L^{2/3}$.

### What changed, what remains open, and where to resume
- **What changed:** Sharpened the unconditional upper-annulus transfer frontier from `cp306`'s $q \le L^{1/2} h^{1/20}$ (max $L^{15/29} \approx L^{0.5172}$) to $q \le \max(L^{1/2} h^{1/8 - \varepsilon}, L^{3/7} h^{3/7 - \varepsilon})$ (max $L^{3/5 - \frac{1}{2}\varepsilon}$), universally killed single copies with $h \ge q^{1/2 + \varepsilon}$ (all $p$) and high valuations $\nu_q(p) \ge 2$ with $h \le q^{1/2 + \varepsilon}$ up to $L^{2/3 - 2\varepsilon}$, and proved the $G$-weighted slow-band extension reaching $L^{2/3 - 2\varepsilon}$ at $M \gg H^{2/9 + \delta}$.
- **What remains open:** (1) Small orders $h < A^{K(\varepsilon)}$ (and sub-frontier orders $h$ below $(q^7/L^3)^{1/3}$) in $(L^{1/2}, L)$, (2) high valuations $\nu_q(p) \ge 2$ with $h > q^{1/2 + \varepsilon}$ above $L^{3/5}$, (3) primes in $(L^{2/3}, L)$ and superlinear suppliers $p > L$, and (4) unconditional exponential growth and full Erdős #410.
- **Where to resume (`cp312+`):** Investigate two-step / merged-exponent dynamics for the surviving small-order regime $h \ll q^{1/2}$ in $(L^{1/2}, L)$ (where single-copy hits force large merged exponents $e'_q \gg L/(q G \log L)$ on date $t + 1$), and test whether `cp307` + `cp308/ANGLE.md` or new divisor/cyclotomic obstructions constrain superlinear bounded-exponent clouds.
