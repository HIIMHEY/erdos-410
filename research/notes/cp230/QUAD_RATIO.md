# Quadratic square-ratio, mod-$5$/mod-$7$, and $U_9$ cyclotomic obstructions

All three elementary Diophantine and modular theorems in this note are **formally verified** in CP230.lean (local archive, `research/Research410/Lemmas/CP230.lean`) and bundled into the protected Comparator specification Audit230.completeExclusion (local archive, `research/notes/cp230/Challenge.lean`). Together they destroy the width-$(2, 4)$ complete-coverage barrier $R^4 q^{10} \leftrightarrow S_1^2 S_2^2 S_3^2 S_4^2$ of cp229 COLLAPSE §3 (local archive, `research/notes/cp229/COLLAPSE.md`) and supply the exact arithmetic obstructions closing the unconditional 9-term $Y_1$-rough complete-coverage exclusion in COMPLETE_EXCLUSION.md (local archive, `research/notes/cp230/COMPLETE_EXCLUSION.md`).

## 1. The Pell square-ratio bound (`CP230.quadSquareRatio`)

**Theorem 1 (`CP230.quadSquareRatio`).** *Let $p_1, p_2, m \in \mathbb{N}$ satisfy $m \ge 8$ and*
\[
 p_2^2 + p_2 + 1 = m^2 (p_1^2 + p_1 + 1).
\]
*Then*
\[
 p_1^2 + p_1 + 1 < m, \qquad \text{and hence} \qquad (p_1^2 + p_1 + 1)^3 < p_2^2 + p_2 + 1.
\]

**Proof.** Set $A = 2 p_2 + 1$ and $B = 2 p_1 + 1$, so that $A^2 + 3 = m^2 (B^2 + 3)$ and $A > m B$. Put $d = A - m B \ge 1$. Expanding $(m B + d)^2 + 3 = m^2 B^2 + 3 m^2$ gives
\[
 2 d m B + d^2 + 3 = 3 m^2. \tag{1}
\]
Two immediate consequences follow from (1):
1. $2 d B < 3 m$, hence $4 d^2 B^2 < 9 m^2$;
2. $m \mid (d^2 + 3)$ with $d^2 + 3 > 0$, hence $d^2 \ge m - 3$.

Combining (1) and (2) gives $4(m - 3) B^2 < 9 m^2$. If $p_1^2 + p_1 + 1 \ge m$, then $B^2 = 4(p_1^2 + p_1 + 1) - 3 \ge 4 m - 3$, yielding
\[
 4(m - 3)(4 m - 3) < 9 m^2 \iff 7 m^2 - 60 m + 36 < 0.
\]
For $m \ge 8$, $7 m^2 - 60 m + 36 = 7(m - 8)^2 + 52(m - 8) + 4 \ge 4 > 0$, contradiction. Thus $p_1^2 + p_1 + 1 < m$, and multiplying by $m^2$ yields $(p_1^2 + p_1 + 1)^3 < m^2 (p_1^2 + p_1 + 1) = p_2^2 + p_2 + 1$. $\square$

**Sharpness at $m = 7$.** The threshold $m \ge 8$ is **exact**: at $m = 7$, $(p_1, p_2, m) = (2, 18, 7)$ satisfies
\[
 18^2 + 18 + 1 = 343 = 7^2 \cdot 7 = 7^2 (2^2 + 2 + 1),
\]
where $p_1^2 + p_1 + 1 = 7 = m$. For $m \in [8, 80]$, exact search in replay.py (local archive, `research/experiments/cp230/replay.py`) finds $(p_1, p_2, m) = (1, 22, 13)$ ($507 = 13^2 \cdot 3$, $3 < 13$) and $(3, 68, 19)$ ($4693 = 19^2 \cdot 13$, $13 < 19$), both strictly satisfying $p_1^2 + p_1 + 1 < m$.

### Immediate destruction of the `cp229` sharpness barrier

Recall the width-$(2, 4)$ symbolic barrier from cp229 COLLAPSE §3 (local archive, `research/notes/cp229/COLLAPSE.md`): $a_{2t} = R^4 q^{10} \leftrightarrow a_{2t+1} = S_1^2 S_2^2 S_3^2 S_4^2$, with $F(S_j) = S_j^2 + S_j + 1 = q^j R$ for $j = 1, 2, 3, 4$ and $q > Y_1 \ge 8$. Applying Theorem 1 to the pair $(S_1, S_3)$ with $m = q \ge 8$ (since $F(S_3) = q^2 F(S_1)$) forces
\[
 q R = F(S_1) < q \implies R < 1,
\]
an immediate contradiction (similarly $(S_2, S_4)$ forces $q^2 R < q$). More generally, whenever two quadratic packets $F(p_1) = q^{a_1} R^b$ and $F(p_2) = q^{a_2} R^b$ share the same $R$-exponent $b$ and have same-parity exponents $a_1 < a_2$ with $q \ge 8$, Theorem 1 with $m = q^{(a_2 - a_1)/2} \ge q \ge 8$ forces
\[
 a_1 + b r < \frac{a_2 - a_1}{2} \implies b r < \frac{a_2 - 3 a_1}{2} \qquad \left(r := \frac{\log R}{\log q}\right), \tag{2}
\]
uniformly for **all** $f \ge 6$ without any upper bound on $f$.

## 2. Mod-$5$ and mod-$7$ three-quadratic obstructions (`CP230.mod5Mod7ThreeQuad`)

**Theorem 2 (`CP230.mod5Mod7ThreeQuad`).** *Let $s_1, s_2, s_3, k \in \mathbb{N}$.*
1. *If $s_1 \equiv s_2 \equiv s_3 \equiv 1 \pmod 5$, then $(s_1^2 + s_1 + 1)(s_2^2 + s_2 + 1)(s_3^2 + s_3 + 1) \neq k^2$.*
2. *If $s_1 \equiv s_2 \equiv s_3 \equiv 1 \pmod 7$, then $(s_1^2 + s_1 + 1)(s_2^2 + s_2 + 1)(s_3^2 + s_3 + 1) \neq k^2$.*

*Proof.* If $s_j \equiv 1 \pmod 5$, then $s_j^2 + s_j + 1 \equiv 3 \pmod 5$, so the product is $\equiv 3^3 = 27 \equiv 2 \pmod 5$, a quadratic non-residue mod $5$ (squares mod $5$ are $0, 1, 4$). If $s_j \equiv 1 \pmod 7$, then $s_j^2 + s_j + 1 \equiv 3 \pmod 7$, so the product is $\equiv 3^3 = 27 \equiv 6 \pmod 7$, a quadratic non-residue mod $7$ (squares mod $7$ are $0, 1, 2, 4$). $\square$

In COMPLETE_EXCLUSION.md (local archive, `research/notes/cp230/COMPLETE_EXCLUSION.md`), Theorem 2 eliminates all transitions $a_{t-1} \to a_t = S_1^2 S_2^2 S_3^2$ in which all three primes $S_1, S_2, S_3$ divide $U_5(\cdot)$ rows (all $\equiv 1 \pmod 5$) or all divide a $U_7(q_0)$ row (all $\equiv 1 \pmod 7$), since $a_{t+1} = F(S_1) F(S_2) F(S_3)$ must be a square.

## 3. Cyclotomic split obstructions for $U_9(p)$ (`CP230.u9Elimination`)

For any $p \ge 1$, the $9$-term repunit splits algebraically as
\[
 U_9(p) = \sum_{j=0}^{8} p^j = (p^2 + p + 1)(p^6 + p^3 + 1) = A \cdot B, \qquad A = p^2 + p + 1,\quad B = (p^3)^2 + p^3 + 1.
\]
Neither factor is a square (since $n^2 < n^2 + n + 1 < (n+1)^2$ for every $n \ge 1$), and since $p^3 \equiv 1 \pmod A$ gives $B \equiv 3 \pmod A$, we have $\gcd(A, B) \mid 3$; in particular $\gcd(A, B) = 1$ whenever $3 \nmid U_9(p)$.

**Theorem 3 (`CP230.u9Elimination`).** *Let $p \ge 1$ and let $q, R$ be primes.*
1. *If $q \neq R$ and $3 \nmid q R$, then $U_9(p) \neq q^2 R$.*
2. *If $p \equiv s \equiv 1 \pmod 5$ and $U_9(p) = q R$, then $s^2 + s + 1 \neq q R^2$.*

*Proof.*
1. Suppose $A B = q^2 R$ with $3 \nmid q R$. Then $3 \nmid A$, so $\gcd(A, B) = 1$ with $A, B > 1$. The prime $R$ divides exactly one of $A, B$. If $R \mid A$, then $\gcd(B, R) = 1$ forces $B \mid q^2$, so $B \in \{q, q^2\}$; $B = q$ forces $A = q R$, contradicting $\gcd(A, B) = 1$, while $B = q^2$ contradicts $(p^3)^2 + p^3 + 1 \neq \square$. The case $R \mid B$ is symmetric, contradicting $p^2 + p + 1 \neq \square$.
2. Suppose $A B = q R$ with $q, R$ prime and $p \equiv s \equiv 1 \pmod 5$. Since $A, B > 1$ and $q, R$ are prime, $\{A, B\} = \{q, R\}$. Because $p \equiv 1 \pmod 5$, both $A \equiv 3 \pmod 5$ and $B \equiv 3 \pmod 5$, hence $q \equiv R \equiv 3 \pmod 5$. Then $q R^2 \equiv 3^3 \equiv 2 \pmod 5$, whereas $s^2 + s + 1 \equiv 3 \pmod 5$ — contradiction. $\square$

In COMPLETE_EXCLUSION.md (local archive, `research/notes/cp230/COMPLETE_EXCLUSION.md`), Theorem 3 closes the final surviving $(4, 4) \to (2, 2, 8)$ predecessor regime across all five possible $(2, 2, 8) \to \{R^4 q^f, R_1^4 R_2^4\}$ transitions.
