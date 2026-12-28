# Cp243. A width-independent residence inequality with three explicit exceptions

Solo paper argument, pending independent review. The main inequality is unconditional. Suppressing the last exception via rational abc is a separate conditional step.

## 1. Statement

Use the notation of [SPREAD](SPREAD.md). For $t=0,\ldots,N$ put
\[
 z_t=\frac{\sum_{e_i\notin\{2,4,6\}} e_i}{s_t},\qquad
 j_t=\frac{4}{s_t}\#\{i:e_i=4,\ \exists q\text{ prime},\
             q^3\mid U_4(p_i),\quad |p_i/q-1|<1/100\}.
\]
In $j_t$ one may require that $q$ has full exponent six on the next date. Use $j_N=0$ when making that restriction. Define the current-date quantity
\[
             b_t=\sum_i |n_i-e_i|\big(\log p_i+L_t/s_t\big).
\]
Then with an absolute implied constant every interval satisfies
\[
 \boxed{\displaystyle N\ll 1+L_N+\sum_{t<N} b_t+\sum_{t\le N}(z_t+j_t).} \tag{1}
\]
The $b_t$ term can be replaced by $C_t+\mathbf1_{\exists i:n_i\ne e_i}$ from SPREAD. The exceptional terms have different units. $C_t$ and $b_t$ are measured in log size. The other terms are fractions or indicators.

Thus if a fixed seed fails exponential growth, on every witnessing prefix sequence at least one of the three exceptional averages has positive limsup. The same holds for intervals with $N/H\to\infty$ lying below log height $2H$. In particular, if the total $b_t$ is $o(N)$ and the mean $z_t$ tends to zero, the mean $j_t$ is bounded away from zero. This gives unbounded primitive triples of abc quality at least $1.24$. All three exceptions still need control for a proof of exponential growth.

## 2. Nearby suppliers

Call a transfer near if $|p/q-1|<1/100$. Work with odd prime labels above 100 at the input and output. For $e=2,4,6$ the contributing base has order $e+1$ modulo its receiving prime $q$, as the index is prime and $q>e+1$.

There are at most $e-1$ distinct near suppliers with the same exponent $e$. Indeed the short interval of lifts contains at most one representative in each residue class. If all $e$ roots were represented, the sum of the even integers $p-q$ would be $-1$ modulo $q$ by the coefficient of degree $e-1$ in $U_e$. Its absolute value is less than $6q/100$, so the sum would equal $-1$, which is impossible. In general the same argument works for any number of even exponents considered one at a time with $q>e+1$ and relative tolerance less than $1/(2e)$, using all the roots of $U_e$ if they occur. It bounds different bases and must not be applied to copies.

A near quadratic supplier has multiplicity one. The only other possibility by size would be $U_2(p)=q^2$, strictly between consecutive squares. For the quartics there is a new restriction,
\[
    \#\{p\text{ near }q:q^2\mid U_4(p)\}\le1.                        \tag{2}
\]
For suppose $p,r$ are different such primes. The four powers $p,p^2,p^3,p^4$ are distinct modulo $q$ and give all four roots of $U_4$ modulo $q^2$. Each root modulo $q$ has at most one lift by nonvanishing of the derivative. The case $r=p\bmod q$ is excluded by the interval. Thus either $pr\equiv1$, $p^2\equiv r$ or $r^2\equiv p$ modulo $q^2$. In the first case $pr-1$ is strictly between $q^2/2$ and $3q^2/2$, so equals $q^2$, contrary to parity. In the second case $p^2-r$ lies in the same interval and gives the same contradiction. The third is symmetric. This proves (2). The argument also shows for any fixed odd prime index that two different nearby roots modulo $q^2$ cannot be linked by inversion or by squaring in either direction.

If no near quartic supplier at $q$ sends three or more copies, the quartics together therefore send at most four near copies. The quadratics together send at most one. A receiver of full exponent six cannot have an exponent-six supplier on a triple of dates avoiding seven, since that would give $q\equiv1\bmod7$ and $7\mid U_6(q)$. The analogous exclusions hold at four and two for five and three.

## 3. Summing all obligations

Let $A_t,B_t,D_t^*$ denote the fractions of prime copies at date $t$ with exponents two, four and six. They sum with $z_t$ to one. For $0\le t<N$ let $r_t$ be the fraction of all output copies whose source row has $n_i=e_i$ but whose transfer is not near. By (2) of SPREAD with fixed tolerance $1/200$,
\[
                         \sum r_t\ll L_N+\sum C_t.
\]
Put $w_t=1$ if any input row changes count, if any of the three dates $t,t+1,t+2$ has a prime at most 100, or if $t+2>N$. Use $w_t=0$ otherwise. Apart from count changes the total charge is $O(1+L_N)$ by the fixed Euler cost at every small prime, allowing the last two boundary dates. Write $E_t=r_t+w_t+z_t+j_t$.

On a step with $w_t=0$ every input row sends as many copies as it had, hence the sampling denominator is identical on both dates. At most $E_t$ of the output copies, as a fraction, are outside the near transfers from $\{2,4,6\}$ with the indicated quartic triples discarded. Keep the actual receiving exponents when discarding. The bounds in §2 imply
\[
 \begin{split}
     D_{t+1}^*&\le6E_t,\\
     B_{t+1}&\le(4/3)(E_t+D_t^*),\\
     A_{t+1}&\le E_t+B_t+D_t^*.
 \end{split}                                                        \tag{3}
\]
Indeed every six needs at least one exceptional copy, every four needs at least three copies from sixes or exceptions, and every two takes all copies from other types or exceptions. When $w_t=1$ the inequalities hold trivially, even with different denominators. They thus include every date. Summing in the displayed order, allowing one boundary unit for each fraction, gives $N\ll1+\sum E_t+\sum z_t$. Apply SPREAD and $\mathbf1_{\exists i:n_i\ne e_i}\le b_t/\log2$ to obtain (1).

## 4. The remaining triple power

For any prime instance in $j_t$,
\[
  1+(p-1)U_4(p)=p^5,\qquad
  \operatorname{rad}\big(p(p-1)U_4(p)\big)
        \le p(p-1)U_4(p)/q^2 \ll p^4 .
\]
The triple is primitive. Its quality is at least $5/4-o(1)$ as $p\to\infty$. A positive lower mean $j_t$ under vanishing mean logarithmic gain requires unbounded $p$ since each fixed prime has zero frequency. Assuming rational abc gives a bound on all these $p$, so their dates cost $O_{\rm abc}(1+L_N)$. This would remove $\sum j_t$ in (1). Without abc, the unrestricted (1) is proved as written. In particular on intervals with $n_i=e_i$ and all exponents in $\{2,4,6\}$ and no such triple, $N\ll 1+L_N$ unconditionally, regardless of the width. The same conclusion holds with $b_t$ of total $O(1+L_N)$ and the two exceptional fractions of sufficiently small average.

## 5. Scope and controls

The parity test at $q$ differs from the rising-prime argument of [Q1](../cp239_draft/QUADRATIC.md) and the injection for bases below $\sqrt q$ in [Q5](../cp239_draft/Q5_WIDTH_AND_ATG.md). It works on both sides of $q$. Counting only distinct suppliers would miss the repeated quartic lift in (2). In particular a statement that all near suppliers have multiplicity one does not follow from parity. Removing a contributing copy does not reduce the clock used at the next date.

The alternating [cp093 cover](../cp159/COVERS.md) changes the number of copies on individual rows. [Leka's pair](../cp157/POSITIVE_DIRECTION.md) has the same total multiplicity at its two dates but changes individual row counts. The [cp231 pattern](../cp231/BARRIER_AND_SLOPE.md) also changes counts and includes high exponents. None invalidates (1). The obstruction in [cp160](../cp160/TWO_STEPS.md) permits a row to return to its own prime through a different exponent. No descent or exclusion of such returns is assumed.

If one exponent $n_i\ne e_i$ occurs on almost every date, the indicator version may be vacuous. The spread estimate still records the actual sizes at scale $p_i^{e_i/n_i}$ with no such indicator. The open task is to deal with the transfers at unequal scales and with arbitrarily many distinct exponent types.
