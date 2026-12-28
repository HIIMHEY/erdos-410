# A power improvement with a local bound on the number of components

G4a. Unpublished solo paper argument, awaiting audit of the moving-parameter lemmas. This gives an unconditional dichotomy. The larger growth estimate alone requires the indicated component hypothesis. It also gives another derivation of the unconditional scale of [G3a](THIRD.md). In particular the argument does not rely on V1 or V3–V7.

## 1. Statement on rough intervals

There are absolute constants $C,h_0>0$ and $0<\delta<1/100$ with the following property. Let $b\ge2$ and $1\le K\le b$ be integers, $X\ge2$, $h=\log X\ge h_0$, and suppose
\[
                      h\ge(2b)^{CK}.
\]
Let $R=\lfloor h^{1/2}\rfloor$. Consider any actual inclusive divisor-sum segment of $N$ steps with all terms greater than one and at most $X^b$, and all their prime factors greater than $X$. Use the full transfer graph of [cp238 §2](../../../paper/cp238/transfers.tex), with one vertex per prime at each date, edges for positive transfers, and components taken after forgetting directions. Suppose every subinterval of $R$ steps has at most $K$ components. Then
\[
                         N\le\exp(h^{1-\delta}).
\]
There is no assumption that these components match from one window to the next.

Two inheritance rules are essential. Any subword inherits the local condition with the same $K$. On a disconnected subword, any partition of its components into two nonempty collections gives two actual words. Each inherits the condition with $K-1$ since each collection meets every date and the other occupies at least one component in **each** of its $R$-step subintervals. When $K=1$ a disconnected subword has length less than $R$. We can use the family for $K=0$ defined just by length $<R$. The logarithm of its number of words at any one length is $O((R+1)b^4)$ by direct enumeration of ordered lists and individual transfer matrices.

## 2. Uniform parameters

Take two absolute constants $a>0$ small and $C$ large, in that order. Use
\[
 \xi=\frac{h^{-a}}{100b},\quad \zeta=\xi/2,\quad \eta=h^{-1/3},
 \qquad D_*=\lceil8(b+2)/\zeta\rceil,\quad S=bD_*,
 \qquad L=\lceil\exp(h^{1/4})\rceil.
\]
Use [L2](LIFT.md) at the **same** $\eta$ for every cover, including the initial cover. Its condition $h\ge C_1 b^{12}\eta^{-2}$ follows for large $C,h_0$. Its degree $M$ has $\log(2M)\ll b(\log(2b)+\log h)$. Put $m=m(b,M)$ from [P2](MIXING.md). Then
\[
 m+1\le (2b)^{C_2}(1+\log h)^2,\qquad
 S\ll b^3 h^a.
\]
P2 only uses the finite bounds on actual masses and the degree in [P1](PAIR.md). In particular it does not require the smaller range of $b$ in the preamble of MIXING. Take $a<1/100$ and $C>1000$ large enough so that $h\ge(2S)^{20}$, $\eta\le\zeta/8$ and $\log(2M)\le\zeta h/20$. The hypotheses of [D2](DIMENSION.md) hold on a projected curve with $X^\zeta$ distinct array points, since the number of coordinates is at most $b(1+L)<X$. The numerical thresholds in [F1](FIELDS.md) §§3–4 and [F2](TRANSLATIONS.md) are satisfied, since their logs are $O(b\log(2b)+\log(2D_*))$ for the sample counts and $\zeta h$ dominates those quantities. In F1 use F2 for the map count, so the old bound W5 on leading changes is unnecessary. The resulting log count for two fixed generating block curves is $O(\log(2bD_*))$ apart from recording join bijections. These invocations use the actual common projection, the full real word equations and the original individual exact curve, as in G3a §2.

For later bookkeeping, for each fixed absolute $c$ one can make
\[
           K\log\big((2b)^c(1+\log h)^c\big)\le\epsilon\log h
                                                               \tag{1}
\]
for any prescribed fixed $\epsilon>0$ by increasing $C,h_0$. The part with $b$ is immediate. For the other part use the decrease of $\log(1+v)/v$ at $v=\log h\ge CK\log(2b)$ and $K\le b$. This costs $O_c((1+\log C)/C)$ after division by $\log h$. Also $k_*=\lceil\log_2 S\rceil\le C_3(1+\log(2b)+a\log h)$ with an absolute $C_3$.

## 3. A long frequent word is impossible

Frequent means $X^\xi$ prime-disjoint realizations. Cover a frequent word of length $\le L$ by L2 and keep one class with at least $X^\zeta$ disjoint samples. Remove up to $m$ shortest connected suffixes as in G3a §1. Except for their first steps they are disconnected or single dates. If the removals fail, the unused portion has the same alternatives. If they succeed, any remaining prefix projects to a curve by P2. D2 bounds its degree by $D_*$. Its total weighted pole order increases at each nonexact step, so there are at most $S$ such steps. Separate them to obtain at most $S+1$ intervals of exactness with positive integer weights of total at most $S$. This is the sum over **all** places as in F1 §1.

Use [W6](TWO_SAMPLES.md) on each exact interval, with any two of the retained disjoint realizations. Its length bound is $h^{C_4 S}$ for an absolute $C_4$. For $A_j$ the maximum frequent length through $L$ with local parameter $j$, taking zero if necessary, the inheritance rules give
\[
 A_0\le R,\qquad
 A_j\le (m+1)(1+A_{j-1})+(S+1)(1+h^{C_4 S}).
\]
The disconnected parts use their original samples restricted before coloring. From (1),
$\log(1+A_K)\ll\log h+S\log h=o(h^{1/4})$. Thus no frequent word has length $L$.

## 4. Counting the frequent words

Let $P_j$ be the maximum log count of frequent words with parameter $j$, at a given length through $L$, maximized over those lengths. Let $F_{j,k}$ denote the analogous log count with $X^\zeta$ disjoint samples on an exact curve of degree $\le D_*$ and total pole sum $\le2^k$. Use zero log count for empty families, and put $\mathcal H=1+b^4+\log(L+2)$. Then
\[
 P_0,F_{0,k}\le C_5(R+1)b^4,\qquad F_{j,0}=0.
\]
At total one a positive-length exact word is impossible because of the initial even exponents. At length zero there is at most one word. From §3, for an absolute $A\ge2$ independent of $a,C$,
\[
 P_j\le A(m+S+2)(P_{j-1}+F_{j,k_*}+\mathcal H).
                                                               \tag{2}
\]
The two disconnected parts, step positions and bijections all fit these costs. As in G3a §2 the end selection gives
\[
 F_{j,k}\le A F_{j,k-1}+A(m+1)(F_{j-1,k}+\mathcal H)
                      +2\eta h+A\log(2bD_*).                     \tag{3}
\]
To recall the selection, take a shortest field-generating prefix, then $m$ shortest connected pieces from the left. From the right take $m$ shortest connected suffixes and then the shortest generating suffix. Failed field generation or removing the last needed step of a generating block gives a projection of index at least two, hence halves the total pole sum. These are at most a constant number of pieces. Shortest connected pieces less one step and failed connected selections cost two restricted words at parameter $j-1$ or one date. In the successful case use just two L2 covers, one per end. Each word has a color pair with $\ge X^{\zeta/2}$ remaining samples. With padding on the right of each generating block, P2 projects the common representations to curves. The intersections on that many points identify the individual and common projected curves by [cp238 §10](../../../paper/cp238/real.tex). The generating condition identifies their fields with each individual field. The right padding supplies a common pole for the middle by exactness and reachability, since $m\ge b$. F2 and F1 §§3–4 give the last count in (3). No projections to common curves are inferred solely from the local component condition.

Each branch in expanding (3) has at most $K$ reductions of $j$ and $k_*$ reductions of $k$. Including the number of branches by multiplying the coefficients by two, the total cost is at most
\[
 (4A)^{k_*+1}\big(4A(m+2)\big)^{K+1}
 \big(C_5(R+1)b^4+\mathcal H+2h^{2/3}+A\log(2bD_*)\big).
\]
In expanding (2) use in addition the multiplier $(2A(m+S+2))^{K+1}$. **One must avoid paying $S$ at every reduction**, since $S$ includes $h^a$. More precisely, counting the disconnected parts and exact parts additively in §3 gives the sharper version
\[
         P_j\le A(m+1)(P_{j-1}+\mathcal H)
                        +A(S+1)(F_{j,k_*}+\mathcal H).
                                                               \tag{4}
\]
Use (4), which needs only the multiplier $(2A(m+2))^{K+1}\cdot 2A(S+1)$ instead. This pays the pole sum factor once. By (1) and the bound for $k_*$ the logarithms of all the multipliers divided by $\log h$ are $O_A(a)+O_A((1+\log C)/C)+o(1)$. The last parenthesis in the displayed expansion has log at most $(2/3+o(1))\log h$ for large $C$, using $b\le h^{1/C}$. First take $a$ small, then $C,h_0$ large, obtaining $P_K\le h^{4/5}\le\xi h$. No precision loss is imposed on the samples after a reduction.

## 5. Packing and reconstruction inside the restricted family

The prefix argument of [G4](GROWTH.md) now bounds any prime-disjoint family of the restricted length-$L$ segments by $X^{3\xi}$, since $\log L+b^4=o(\xi h)$. The union $P$ of all primes in a maximal such family has size at most $b(L+1)X^{3\xi}$ and meets every **restricted** length-$L$ segment. This is a different hypothesis from the one in the verified [C2](VERIFICATION.md), so its formal verdict is not invoked for this extension.

To see that its proof works, start from any subsegment of $bL$ steps in a single restricted word. If the known and residual parts first share a prime by delay $L$, use that prime at that delay exactly as in [C2](COPY.md). Otherwise the parts evolve separately through delay $L$ and the nonunit residual is a union of entire components on these dates, because there are no transfers crossing between coprime lists at successive dates. Its $R$-step windows inherit the local condition. It therefore supplies a hit of $P$. At a collision date the parts can still be overlapping after the move of one copy, which simply permits another delay-zero move. At every restart the **whole** actual suffix still satisfies the local condition. The usual cap and budget give at most $b$ moves. This gives
\[
 N+1\le bL+\big(1+(L+1)(|P|+b)\big)^b,
 \qquad \log(1+N)\le 3b\xi h+O(b\log(L+2)+b\log(2b)).
\]
This is less than $h^{1-\delta}$ for $\delta=a/2$ after increasing $h_0$. No assumption about arbitrary suborbits outside the restricted family is needed.

## 6. Consequence at a slow height

Let $T$ be large, $X=\lfloor T^{1/4}\rfloor$, $h=\log X$ and $b,K$ as above. If $a_T\le X^b$, then every block of $Q=\lceil 2\exp(h^{1-\delta})\rceil$ steps in the prefix contains either a prime $\le X$ on an included date or an entire $R$-step interval with more than $K$ components. There are $O(1+Xbh)$ dates of the former type by the gain bound (allow the final date). Taking disjoint blocks with disjoint endpoints gives at least $T^{1-o(1)}$ disjoint intervals of the latter type, all primes $>X$ on each such interval. Here the quantitative lower bound is $\lfloor(T+1)/(Q+1)\rfloor-O(1+Xbh)$, so the $o(1)$ is uniform in the chosen parameters.

For each fixed $K$, a global bound of $K$ on the component counts at this window length for all sufficiently large prefixes would consequently imply $\log a_T\gg_K(\log T)^{1+1/(CK)}$ by taking $b=\lfloor h^{1/(CK)}/2\rfloor$. The same conclusion holds with at most $T^{1-\epsilon}$ disjoint exceptional intervals for some fixed $\epsilon>0$. This is a conditional implication with an orbit hypothesis. Unconditionally one can take $K=b$ since the width is at most $b$, recovering the order $\log T\log\log T/\log\log\log T$ by the parameter calculation of G3a. For $K<b$, the actual disconnected intervals consist of independent sigma trajectories for $R$ steps and can merge later. Neither the absence of these intervals nor their positive lower density has been proved. The condition is not a restriction on the number of global connected components alone.
