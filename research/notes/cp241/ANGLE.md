# Cp241. A shared prime can be removed from two quadratic packets before taking radicals

Solo paper result, no formal work. The construction and quality bounds are unconditional. Finiteness and the resulting orbit exclusion below use the rational abc inequality as a separate external input. This attacks an obstruction to the exponential target. It does not establish that every slow trajectory exhibits the obstruction.

## 1. A signed valuation bound

Write $F(x)=x^2+x+1$ and $\rho=\sqrt{-3}$ with positive imaginary part. For positive integers $x$ put
\[
 z_x=(2x+1+\rho)/2,\qquad N(z_x)=F(x).
\]
Use the ring $\mathbb Z[(1+\rho)/2]$. At each prime $q\ne3$ dividing any such norm, the two primes over $q$ are distinct and conjugate. Indeed $-1/2+\rho/2$ satisfies $X^2+X+1=0$, with two distinct roots modulo $q$ when $F(x)=0\bmod q$, and $q$ is odd. The factors $z_x,\bar z_x$ cannot share a prime over $q$, since their difference is $\rho$. Choose one prime over each $q$ as positive, and let $v_{x,q}$ be the valuation of $z_x$ there minus that at its conjugate. Then $|v_{x,q}|=v_q(F(x))$. The choice of orientation is common to all rows. Only ideal factorizations are needed.

For any finite list of inputs $x_i$ with $3\nmid F(x_i)$ and nonzero integral weights $b_i$ set
\[
 d_q=\sum_i b_i v_{x_i,q},\quad N=\prod_q q^{|d_q|},\quad
 R=\prod_{d_q\ne0}q,\qquad \delta=\sum_i |b_i|/x_i .
\]
Assume $d$ is nonzero and $\delta<1/2$. There is a primitive positive integer triple $a+b=c$ satisfying
\[
 N\le c\le 4N,\qquad c\gg\delta^{-2},\qquad
 \operatorname{rad}(abc)\ll c\,R\,\delta .                              \tag{1}
\]
Constants are absolute and there is no bound on the list length.

To see this, multiply $z_{x_i}^{b_i}$ for positive weights and $\bar z_{x_i}^{-b_i}$ for negative ones. At every split prime remove the common rational power, the smaller of the two valuations. This divides the product in the ring and keeps its argument. The result is $(A+B\rho)/2$ with integers $A,B$, norm $N$, and no rational prime divisor in the ring. Its argument in absolute value is at most $\sum_i |b_i|\arctan(\sqrt3/(2x_i+1))\le\delta$. If $B=0$ the valuations would be symmetric. Hence $A B\ne0$, $|B|\le 2\sqrt N\,\delta/\sqrt3$, $|A|\le2\sqrt N$.

Use $A^2+3B^2=4N$, dividing by $g=\gcd(A^2,3B^2)$. Since $3\nmid N$, $3\nmid A$. No odd prime divides both $A,B$, and $N$ is odd. Thus $g=1$ or $4$, with $4$ possible when $A,B$ are both even. The radical is at most $6|AB|R$. Together these estimates prove (1).

A single common prime can always be canceled in the two-row setting. Take distinct inputs $x,y$, a common prime $Q\ne3$ and multiplicities $m=v_Q(F(x)), n=v_Q(F(y))$. Take weights of magnitudes $n/\gcd(m,n)$ and $m/\gcd(m,n)$ with signs giving $d_Q=0$. If both multiplicities are bounded and $\min(x,y)$ grows, the signed vector cannot be zero. Otherwise the argument vanishes for all large pairs, giving for some bounded positive integers $i,j$
\[
 i\arctan(\sqrt3/(2x+1))=j\arctan(\sqrt3/(2y+1)).
\]
The denominators $X=2x+1,Y=2y+1$ are comparable. Multiplying the expansion by $XY/\sqrt3$ gives $iY-jX=O_{i,j}(1/X)$, hence zero. The function $\arctan(t)/t$ is strictly decreasing for $t>0$ by averaging its strictly decreasing derivative kernel $1/(1+t^2)$. Thus $X=Y$, a contradiction.

The bound (1) gives an auxiliary inequality under integer abc. For every $\epsilon>0$,
\[
 \log(1/\delta) \le \log R+\epsilon\log N+O_\epsilon(1).              \tag{2}
\]
In particular for bounded multiplicities one can use $\log\min(x,y)$ on the left up to an additive constant and $R\le\operatorname{rad}(F(x)F(y))/Q$. It is essential that the prime is absent from the radical even when the original packets share it with **different multiplicities**. The usual norm of the ratio of the two packets can retain that prime.

## 2. The repaired pattern

Let $P,Q,D$ be three distinct primes above 3. Suppose two distinct positive integers $x,y$ satisfy
\[
               F(x)=P^2 Q D^5,\qquad F(y)=P Q^2 D^7.                \tag{3}
\]
Let $h=\log\max(P,Q)$, $k=\log\min(P,Q)$, $l=\log D$. Cancel the larger of $P,Q$ using weights of magnitudes one and two. At the remaining prime among $P,Q$ the residual valuation has magnitude either three or five. Thus the vector is nonzero even without the two-input argument. At $D$ its magnitude is at most nineteen. Consequently
\[
 \log N\le 5k+19l,\qquad\log R\le k+l.
\]
Using $\log x=\tfrac12\log F(x)+O(1)$ and likewise for $y$,
\[
 \log\min(x,y)-(k+l)
   \ \ge\ \tfrac12 h+\tfrac32 l-O(1)
   \ \ge\ \tfrac3{38}\log N-O(1).
\]
Indeed the twice-logarithms of the packets' square roots are $2\log P+\log Q+5l$ and $\log P+2\log Q+7l$, each at least $h+2k+5l$. This uses $h\ge k$. For sufficiently large $h+l$, $\delta\le3/\min(x,y)<1/2$. The triple in (1) therefore satisfies
\[
 \log c\ \ge\ 2\log\min(x,y)-O(1),\qquad
 \log\operatorname{rad}(abc)\ \le\ (35/38)\log c+O(1).              \tag{4}
\]
All steps to (4) are elementary. In particular a sequence of unbounded solutions of (3) would produce infinitely many primitive triples of quality greater than $1.08$ since $38/35>1.08$.

Using **only rational abc** in (4) proves finiteness of (3). The input is the [classical inequality](https://raw.githubusercontent.com/openai/math/d8a83e95f278/lean/ComparatorChallenges/ClassicalABC.lean) covered by the [external check report](https://math.mit.edu/~drew/abc/). We keep this dependency explicit. No new local verifier verdict is claimed.

Equation (3) is the pair of full quadratic packets in [cp231 §1.2](../cp231/BARRIER_AND_SLOPE.md), including the changing matrices of [cp235 SWITCH](../cp235/SWITCH.md). This eliminates their large arithmetic realization under the stated input. It needs neither the third packet nor the next transition. Arbitrary additional suppliers at all three receivers and unrelated prime powers elsewhere are allowed. Even a row with full exponent $e$ such that $3\mid(e+1)$ can be tested using just its intrinsic divisor $F(x)$, provided the displayed factorizations hold for those intrinsic factors. The rest of that row stays present in any subsequent transfer.

In particular, along a zero-slope subsequence the frequency of dates containing (3) tends to zero under this input. All remaining solutions use bounded source primes, each charged by its positive Euler gain. Unconditionally, any positive limiting frequency forces the infinite family of triples in (4). A symbolic trajectory with the recorded local congruences is unchanged. This refutes the inference that the older pair tests exhaust the consequences of rational abc for this pattern.

## 3. A uniform family, scope and checks

Replace $5,7$ in (3) by **any** integers $u,v\ge3$, allowed to vary. The same argument gives a gap $\tfrac12h+(\min(u,v)/2-1)l-O(1)$ against a log norm at most $5k+3\max(u,v)l$. If $\max(u,v)\le C\min(u,v)$ with fixed $C\ge1$, the ratio of the gap (before its bounded error) to this upper bound is at least $\min(1/10,1/(18C))$. This proves the same finiteness result under rational abc even with those variable exponents. The conclusion concerns the exact quadratic packet factorizations. A large additional factor **inside** either $F$ increases $R$ and can invalidate the gain.

The shared valuation at each split place is the input to this calculation. Compare [cp151](../cp151/QUADRATIC_SOURCE_SIEVE.md) on single Eisenstein factorizations, [cp213](../cp213/COUNTS.md) on power classes and [cp231 repairs](../cp231/REPAIRS.md) on the orientation of previous paired tests. No size ordering of $x^{e+1},y^{f+1}$ is needed. A squarefree incidence tree with residual support larger than both sources can pass (2). Repeated exact date patterns are not assumed.

[Exact tests](../../experiments/cp241/test_rotation.py) and [receipt](../../experiments/cp241/RESULT.json) use Python 3.12.13. From the problem folder the command was

    .\computation\.venv\Scripts\python.exe -I -B research/experiments/cp241/test_rotation.py 20000 research/experiments/cp241/RESULT.json

The output file is opened exclusively. Use a fresh destination for replay. There were 108,510 incidences of an unordered pair of distinct primes $5\le x,y\le20000$ both $2\bmod3$ with a common prime, allowing multiple incidences per pair. The exact tests cover both conjugations, the norm after canceling the designated prime, the sine bound and the triple arithmetic, with explicit radical divisibility checked for small triples. The tests before full removal of content use a possibly larger norm. The cone test checks the six rays with both assignments of $5,7$ separately. No experiment establishes an asymptotic exclusion.

