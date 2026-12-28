# Cp247. Unconditional Cyclotomic Shared-Divisor Bounds and Universal Two-Supplier Injections

Unconditional solo paper deductions extending the two-supplier injections of [cp239/QUADRATIC.md](../cp239_draft/QUADRATIC.md) (Q1) and [cp239/Q5_WIDTH_AND_ATG.md](../cp239_draft/Q5_WIDTH_AND_ATG.md) (Prop. 2) to **all** prime cyclotomic indices $\ell = e + 1 \ge 3$ and arbitrary shared composite divisors, using zero `abc` or class-number assumptions.

---

## 1. Theorem 1 — Universal Two-Supplier Larger-Receiver Injection (All Exponents)

**Theorem 1 (Unconditional).** *Let $e \ge 2$ be any even integer such that $\ell = e + 1$ is prime, let $1 < p_1 < p_2$ be multiplicatively independent integers (in particular, distinct primes $p_1 < p_2$), and let $q \ne \ell$ be a prime dividing both $U_e(p_1)$ and $U_e(p_2)$. Set $m = \lfloor \sqrt{\ell} \rfloor$. Then*
$$p_2 \;>\; q^{\frac{1}{2 m}}. \tag{1}$$
*More sharply, there exist nonzero integers $a, b$ with $1 \le |a|, |b| \le m$ such that either $q \mid (p_1^{|a|} - p_2^{|b|})$ (giving $p_2^m > q$) or $q \mid (p_1^{|a|} p_2^{|b|} - 1)$ (giving $p_2^{2m} > p_1^{|a|} p_2^{|b|} > q$).*

*Proof.* Since $q \mid \Phi_\ell(p_1), \Phi_\ell(p_2)$ and $q \ne \ell$, both $p_1, p_2$ are primitive $\ell$-th roots of unity in $\mathbb{F}_q^\times$. Thus $p_2 \equiv p_1^k \pmod q$ for some $k \in \{1, 2, \dots, \ell - 1\}$. If $k = 1$, then $q \mid (p_2 - p_1)$, so $p_2 > q > q^{1/(2m)}$ (with $a = 1, b = -1$). Otherwise $2 \le k \le \ell - 1$. Consider the $(m + 1)^2 > \ell$ residues $u + v k \pmod \ell$ for $0 \le u, v \le m$. By the pigeonhole principle, two distinct pairs $(u_1, v_1) \ne (u_2, v_2)$ give the same residue mod $\ell$. Put $a = u_1 - u_2$ and $b = v_1 - v_2$; then $(a, b) \ne (0, 0)$, $|a|, |b| \le m < \ell$, and $a + b k \equiv 0 \pmod \ell$. Since $\ell$ is prime and $k \not\equiv 0 \pmod \ell$, neither $a$ nor $b$ can be $0$. Consequently
$$p_1^a p_2^b \equiv p_1^{a + b k} \equiv 1 \pmod q.$$
- If $a$ and $b$ have the same sign (say $a, b > 0$): $q \mid (p_1^a p_2^b - 1)$. Since $p_1, p_2 \ge 2$, $p_1^a p_2^b - 1 > 0$, so $p_2^{2m} > p_1^a p_2^b > q$.
- If $a$ and $b$ have opposite signs (say $a > 0, b < 0$, write $b' = -b > 0$): $q \mid (p_1^a - p_2^{b'})$. Multiplicative independence of $p_1, p_2$ guarantees $p_1^a \ne p_2^{b'}$, so $0 < |p_1^a - p_2^{b'}| < \max(p_1^a, p_2^{b'}) \le p_2^m$, forcing $p_2^m > q$ (stronger than $p_2^{2m} > q$). $\blacksquare$

*Comparison:* Checking all residues $k \in \{1, \dots, \ell - 1\}$ directly gives exact sharp exponents for small primes: at $\ell = 3$ ($e = 2, m = 1$) we get $p_2 > q^{1/2}$ (refined to $p_2 > q$ in Q1 via $p_1 + p_2 + 1$); at $\ell = 5$ ($e = 4, m = 2$), every $k \in \{1, 2, 3, 4\}$ yields either opposite signs with $\max(|a|, |b|) \le 2$ ($k = 1, 2, 3$) or $a = b = 1$ ($k = 4$), recovering $p_2 > q^{1/2}$ (`Q5` Prop. 2); at $\ell = 7$ ($e = 6, m = 2$), checking all $k \in \{1, \dots, 6\}$ gives $p_2 > q^{1/3}$ (sharpening the general $q^{1/(2m)} = q^{1/4}$); for large prime $\ell = e + 1$, (1) compresses the trivial bound $q^{1/e}$ to $q^{1/(2\sqrt{e+1})}$ using only **two** suppliers (complementing `Q5` Prop. 2b, which uses $\lfloor \log_2(e+1) \rfloor + 1$ suppliers).

---

## 2. Theorem 2 — Cyclotomic Conjugation Bound for Composite Shared Divisors

**Theorem 2 (Unconditional, no class-number assumption).** *Let $\ell = e + 1 \ge 3$ be an odd prime, and let $2 \le p_1 < p_2$ be distinct integers. For each prime $q \ne \ell$ dividing $\gcd(\Phi_\ell(p_1), \Phi_\ell(p_2))$, there are unique prime ideals $\mathfrak{q}_1, \mathfrak{q}_2 \mid q$ in $\mathbb{Z}[\zeta_\ell]$ dividing $(p_1 - \zeta_\ell)$ and $(p_2 - \zeta_\ell)$ respectively, and a unique $\sigma = \sigma(q) \in \operatorname{Gal}(\mathbb{Q}(\zeta_\ell)/\mathbb{Q})$ such that $\sigma(\mathfrak{q}_2) = \overline{\mathfrak{q}}_1$. For every $\sigma \in \operatorname{Gal}(\mathbb{Q}(\zeta_\ell)/\mathbb{Q})$, set*
$$G_\sigma := \prod_{\substack{q \ne \ell \\ \sigma(q) = \sigma}} q^{\min(v_q(\Phi_\ell(p_1)),\, v_q(\Phi_\ell(p_2)))}.$$
*Then*
$$\boxed{\;G_\sigma \;\le\; \big(2(p_1 + p_2 + 1)\big)^{e / 2}.\;} \tag{2}$$
*In particular, for every single prime power $q^k \mid \gcd(\Phi_\ell(p_1), \Phi_\ell(p_2))$ ($q \ne \ell$, $k \ge 1$),*
$$q^k \;\le\; \big(2(p_1 + p_2 + 1)\big)^{e / 2} \qquad \text{and hence} \qquad p_2 \;\ge\; \frac{1}{4}\, q^{2 k / e}. \tag{3}$$

*Proof.* Since $q \mid \Phi_\ell(p_i)$ and $q \ne \ell$, $q \equiv 1 \pmod \ell$ splits completely in $\mathbb{Z}[\zeta_\ell]$ into $e = \ell - 1$ distinct prime ideals. For $a \not\equiv 1 \pmod \ell$, $(p_i - \zeta_\ell) - (p_i - \zeta_\ell^a) = \zeta_\ell(\zeta_\ell^{a-1} - 1)$ has norm $\ell$, coprime to $q$, so $(p_i - \zeta_\ell)$ is divisible by a unique prime ideal $\mathfrak{q}_i$ over $q$, with $v_{\mathfrak{q}_i}(p_i - \zeta_\ell) = v_q(N(p_i - \zeta_\ell)) = v_q(\Phi_\ell(p_i))$.

Fix $\sigma \in \operatorname{Gal}(\mathbb{Q}(\zeta_\ell)/\mathbb{Q})$ with $\sigma(\zeta_\ell) = \zeta_\ell^a$ ($1 \le a \le \ell - 1$), and put $\alpha := (p_1 - \zeta_\ell)(p_2 - \zeta_\ell^a) \in \mathbb{Z}[\zeta_\ell]$. For every $q$ with $\sigma(q) = \sigma$ and $m_q = \min(v_q(\Phi_\ell(p_1)), v_q(\Phi_\ell(p_2)))$, the real prime ideal $\mathfrak{p}_q^+ := \mathfrak{q}_1 \overline{\mathfrak{q}}_1$ (which has absolute norm $N_{\mathbb{Q}(\zeta_\ell)/\mathbb{Q}}(\mathfrak{p}_q^+) = q^2$ and is fixed by complex conjugation) satisfies $(\mathfrak{p}_q^+)^{m_q} \mid (\alpha)$. By conjugation invariance, $(\mathfrak{p}_q^+)^{m_q} \mid (\alpha - \bar{\alpha})$. Since the ideals $\mathfrak{p}_q^+$ for distinct primes $q$ are pairwise coprime,
$$I_\sigma := \prod_{\sigma(q) = \sigma} (\mathfrak{p}_q^+)^{m_q} \;\Big|\; (\alpha - \bar{\alpha}), \qquad N_{\mathbb{Q}(\zeta_\ell)/\mathbb{Q}}(I_\sigma) = G_\sigma^2.$$

We verify $\alpha - \bar{\alpha} \ne 0$:
$$\alpha - \bar{\alpha} = -p_1(\zeta_\ell^a - \zeta_\ell^{-a}) - p_2(\zeta_\ell - \zeta_\ell^{-1}) + (\zeta_\ell^{a+1} - \zeta_\ell^{-(a+1)}).$$
Since $\{\zeta_\ell, \zeta_\ell^2, \dots, \zeta_\ell^{\ell - 1}\}$ is a $\mathbb{Q}$-basis of $\mathbb{Q}(\zeta_\ell)$:
- If $a = \ell - 1$, $\alpha - \bar{\alpha} = (p_1 - p_2)(\zeta_\ell - \zeta_\ell^{-1}) \ne 0$ as $p_1 < p_2$.
- If $a = 1$, for $\ell = 3$ we get $-(p_1 + p_2 + 1)(\zeta_3 - \zeta_3^{-1}) \ne 0$; for $\ell \ge 5$, the coefficient of $\zeta_\ell$ is $-(p_1 + p_2) \ne 0$.
- If $a = \ell - 2$ ($\ell \ge 5$), $\alpha - \bar{\alpha} = p_1(\zeta_\ell^2 - \zeta_\ell^{-2}) - (p_2 + 1)(\zeta_\ell - \zeta_\ell^{-1}) \ne 0$.
- For all other $a \in \{2, \dots, \ell - 3\}$ ($\ell \ge 7$), $a, -a, a+1, -(a+1)$ are all distinct from $1 \pmod \ell$, so the coefficient of $\zeta_\ell$ is $-p_2 \ne 0$.

Thus $\alpha - \bar{\alpha} \in \mathbb{Z}[\zeta_\ell] \setminus \{0\}$. For every complex embedding $\tau : \mathbb{Q}(\zeta_\ell) \hookrightarrow \mathbb{C}$, $|\tau(\alpha - \bar{\alpha})| \le 2 p_1 + 2 p_2 + 2 = 2(p_1 + p_2 + 1)$. Taking norms over all $e$ embeddings gives
$$G_\sigma^2 = N(I_\sigma) \le |N_{\mathbb{Q}(\zeta_\ell)/\mathbb{Q}}(\alpha - \bar{\alpha})| \le \big(2(p_1 + p_2 + 1)\big)^e,$$
proving (2). Since a single prime $q$ belongs to one $\sigma = \sigma(q)$ and $2 \le p_1 \le p_2 - 1$ implies $2(p_1 + p_2 + 1) \le 4 p_2$, (3) follows immediately. $\blacksquare$

*Remark:* At $\ell = 3$ ($e = 2$), (2) recovers $G_{\sigma_1} \mid (p_1 + p_2 + 1)$ and $G_{\sigma_2} \mid (p_2 - p_1)$. At $\ell = 5$ ($e = 4$), (3) implies that two distinct quartic suppliers $p_1 < p_2$ sharing $q^2$ must satisfy $p_2 \ge q / 4$ (compared with $p_2 > \sqrt{q}$ for $q^1$), and sharing $q^3$ forces $p_2 \ge q^{3/2} / 4$ (ruling out any two nearby quartic triple-power suppliers unconditionally, and even far smaller ones). For any fixed $p_1 \approx p_2$, no single Galois match $\sigma$ can account for more than half the log-mass of $\Phi_\ell(p_1)$.
