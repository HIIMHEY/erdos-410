# A quantitative version of prime spacing using a single potential

Solo paper proof. This replaces the spacing induction in Lemma 6.2 of [the completed paper](../../../paper/cp238/spacing.tex) and [cp235 §1](../cp235/SPACING.md). It tracks unbounded slot counts. Only the earlier fixed-parameter result has been used in the accepted Lean development.

## S1. A finite inequality

Let $s\ge1$ and $Y_0,\ldots,Y_N\in\mathbb R^s$. At step $t<N$, $B_t$ averages on an arbitrary partition of the slots. Assume
\[
 Y_t=B_tY_{t+1}-u_t,\qquad u_t\ge0.
\]
Let $D$ sum $|Y_{t+1,i}-Y_{t+1,j}|$ over all steps and ordered pairs in a common block. Write $U=\sum_t\|u_t\|_1$, $V=\sum_i|Y_{N,i}-Y_{0,i}|$. Then $V\le D+U$ by the triangle inequality, applied blockwise.

Fix one real $P$. Choose any collection of slot-step pairs $(t,i)$ satisfying $|Y_{t,i}-(p-P)|\le1$ for some prime $p$ depending on the pair. Put $W=\sum_{\rm chosen}\min(1,u_{t,i})$. Then, for every $B\ge1$, there is an effective absolute $C_0$ such that
\[
             BW\le 10D+V+B s\exp(C_0\exp B).                      \tag{1}
\]
Consequently if $W>0$,
\[
 W\le 2s\exp\left(C_0\exp(1+2(10D+V)/W)\right).                   \tag{2}
\]
In particular if $K$ marked steps have a witness with $u_{t,i}\ge c$, $0<c\le1$, and $D+U\le CK$, then
$K\le (2s/c)\exp(C_0\exp(1+22C/c))$ (the case $K=0$ is immediate). Even with $s\to\infty$ one cannot have $K/s\to\infty$ at fixed $c,C$. No connectivity, upper bound on unmarked time, or restriction on absolute prime size is needed. The cost assumption matters.

## Proof of (1)

Let $E$ be the union of the intervals $[p-P-2,p-P+2]$ over primes. Define $m(x)$ as the supremum over bounded intervals of positive length containing $x$ of the fraction covered by $E$. This is positive everywhere and at most one. Define
\[
 f(x)=(B+\log m(x))_+,\qquad \Phi(x)=\int_0^x f(v)\,dv.
\]
The use of a logarithm of a maximal function is inspired by Coifman and Rochberg, [Another characterization of BMO, §II, Proposition 2](https://www.researchgate.net/publication/245421156_Another_Characterization_of_BMO). Here is the entire estimate needed.

On a bounded interval $I$ of positive length $h$, let $a=\inf_I m>0$. The mean density on $3I$ (same centre, length $3h$) is at most $a$. An interval containing some $x\in I$ that leaves $3I$ has length at least $h$. Extending it to cover $I$ at most doubles its length, so its density is at most $2a$. Thus for $\lambda>2a$,
\[
       |\{x\in I:m(x)>\lambda\}|\le 3|E\cap 3I|/\lambda .
\]
Indeed one may enlarge witness intervals slightly to be open while retaining the strict inequality. For a compact subset take a finite cover and greedily keep disjoint intervals, longest first. The triples of the kept intervals cover the subset and their original lengths sum to at most $|E\cap 3I|/\lambda$. Inner regularity gives the bound. This argument also shows measurability using open superlevel sets.

With $f_*=(B+\log a)_+$ one obtains
\[
    \int_I(f-f_*)\le\int_I\log(m/a)
       \le h\left(\log 2+9\int_{\log2}^\infty e^{-u}du\right)< 6h .
\]
For any block with entries $y_i$, mean $z$, and diameter $h>0$, use its range for $I$. Subtracting the line of slope $f_*$ gives
\[
 \left|\sum_i(\Phi(y_i)-\Phi(z))\right|\le 6\,(\#\text{block})\,h
       \le 6\sum_{i,j}|y_i-y_j|.
\]
The last comparison follows by using the two extreme entries for every $i$. At $h=0$ the defect vanishes. Each nonnegative shift increases $\Phi$ in the forward comparison from $Y_{t,i}$ to $(B_tY_{t+1})_i$. On a chosen pair the first $\min(1,u_{t,i})$ units of this shift lie in $E$, where $f=B$ almost everywhere. Summing gives $BW\le 6D+\sum_i(\Phi(Y_{N,i})-\Phi(Y_{0,i}))$.

We include an elementary uniform prime estimate. An interval of length $h\ge 3$ contains $\ll h/\log h$ primes with an effective absolute constant. For large $h$ put $z=\lfloor h^{1/8}\rfloor$, sum over squarefree integers up to $z$, and set $G=\sum_r1/\varphi(r)\ge\sum_{n\le z}1/n$ by grouping all reciprocals by radical. Let $y_r=\mu(r)/(\varphi(r)G)$, $\lambda_d=d\sum_{d\mid r}\mu(r/d)y_r$. Thus $\lambda_1=1$, $|\lambda_d|\le d$ and $\sum_{r\mid d}\lambda_d/d=y_r$, with summation over $d$ in the last formula. Every prime $>z$ contributes one to the sum over integers in the interval of $(\sum_{d\mid n}\lambda_d)^2$. Counting multiples and writing $\gcd(d,e)=\sum_{r\mid d,e}\varphi(r)$ gives an upper bound
\[
 h\sum_r\varphi(r)y_r^2+O(z^4)=h/G+O(z^4).
\]
Add the at most $z$ small primes. This proves the estimate including intervals crossing zero.

In particular $|E\cap I|\le C_1 h/\log h$ for $h\ge 3$ uniformly in $P$. Take $R=\exp(C_0\exp B)$ with $C_0$ sufficiently large. On intervals of length $h\ge R$, any witness leaving $3I$ has density below $e^{-B}$ by the uniform estimate. Integrating the same covering inequality now gives
\[
 \int_I f\le\int_0^B 3|E\cap3I| e^{B-u}du
           \le 9C_1 h e^B/\log h\le h.
\]
On shorter intervals $\int_I f\le BR$. Applying both bounds to the intervals between each pair of endpoint values gives (1), with slack. Take $B=1+2(10D+V)/W$ for (2).

## Scope and checks

* The linear dependence on $s$ is necessary for general slots. With $s$ singleton blocks, start all values at $p-P$ for one prime and increase just one previously untouched slot by 1 at each of $s$ steps. Then $W=s$, $D=0$, $V=U=s$. This is an abstract recurrence.
* The argument also covers arbitrary nonnegative real block masses on a finite set by replacing means and sums by weighted versions. In the defect term one must then use the sum over blocks of block mass times diameter. The unweighted pair comparison need not persist for vanishing endpoint masses. The endpoint term uses total mass. No lower bound on individual atom weights is needed for the inequality with that defect.
* If the shifts have either sign, the same proof for chosen positive shifts adds $B\sum_{t,i}(u_{t,i})_-$ on the right of (1). This permits a quantified error on open systems but does not permit ignoring external transfers. The union defining $E$ can use a finite collection of $m_0$ translates, replacing $C_0$ by $m_0 C_0$.
* Applying this directly to all prime logs without normalizing the shifts would usually lose the necessary separation. In cp238 one first has to reach a common scale $P$ and bound the expense $D$. The bound here removes the recursive spacing threshold, leaving those two obligations.
