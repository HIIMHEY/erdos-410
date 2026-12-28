# Uniform growth with an exponent of order log log T divided by log log log T

**G3a. New unconditional solo paper argument, subject to review.** For an absolute $c>0$, all sufficiently large integers $T$, and every integer $n>1$, the inclusive sum of divisors satisfies
\[
       \boxed{\quad \log(\sigma^{[T]}(n))\ \ge\
            c\,\log T\,\frac{\log\log T}{\log\log\log T} .\quad}     \tag{T}
\]
The cutoff is independent of $n$. This improves the scales in [G](GROWTH.md) and [S](SECOND.md). It is weaker than $(\log T)^{1+\epsilon}$ for fixed $\epsilon>0$, and the exponential stepping-stone is still open. Only the [reconstruction theorem](VERIFICATION.md) of this work has a protected Lean verdict.

## 1. Preparations

Use the full transfer word, connectivity, realization and prime-disjoint conventions from [the cp238 paper](../../../paper/cp238/transfers.tex) and the parameters of [MIXING](MIXING.md). In particular $b\to\infty$, $h=\log X\ge b^{C b}$, $\xi=1/(100b)$, $\zeta=\xi/2$, $D_*=\lceil8(b+2)/\zeta\rceil$, $S=bD_*$, $L=\lceil\exp(h^{1/4})\rceil$. The absolute constant $C$ can be chosen sufficiently large for all steps together. A frequent word has at least $X^\xi$ prime-disjoint samples. Counts are for unlabelled words with consistent orderings at joins. Throughout $L\le X^{1/8}$.

The argument uses [L2](LIFT.md) with its [local rank estimate](LOCAL_RANK.md), [P1](PAIR.md) with the polynomial bound P2, the degree reduction [D2](DIMENSION.md), weighted length W4 with [S1](SPACING.md), and field recovery [F1](FIELDS.md) with W5. The estimates of GROWTH and SECOND for smaller ranges of $b$ are unnecessary.

### One reduction for every frequent word

Use L2 at $\eta_0=\xi/4$ and choose a class of $\ge X^\zeta$ samples. Its variety has degree $\le M_0=M(b,\eta_0)$ from L2. From the right take $m_0=m(b,M_0)$ successive shortest connected suffixes of positive length, or stop when impossible. The number $m_0$ is polynomial in $b$. Each such suffix with its first step deleted is disconnected or a single date. If the procedure stops early, the remainder is also disconnected or a date. A disconnected piece can be split into two nonempty smaller-width words, each inheriting the original frequency $X^\xi$ by restriction before coloring.

If all $m_0$ suffixes are present and a prefix remains, its projection is a curve of degree $\le M_0$ by P2. The coordinates on the projected curve are the actual prime coordinates in that prefix. They carry at least $X^\zeta$ distinct integral points by disjointness. As $b(L+1)<X$ and $\log M_0=O(b\log b)$, D2 applies and gives degree $\le D_*$. On this curve let $s_t$ be the sum of the pole orders of each date over all places with multiplicities $e_{ti}$. By [cp238 §5](../../../paper/cp238/poles.tex) and F1 §1,
\[
         1\le s_t=\sum_i e_{ti}\delta(P_{ti})\le S .
\]
It is nondecreasing and increases strictly at every step which fails pole equality anywhere, since every row inequality at each place has the same direction. There are at most $S$ such steps. Separate them individually. Every remaining interval is exact, with positive integer weights $\delta(P_{ti})$ and total at most $S$. No bound on the number of places of the original higher-dimensional variety was used.

### Long words are infrequent

Write $A_w$ for the maximum length $\le L$ of any frequent word of width $\le w$, with zero for an empty family. By W4 a remaining exact piece has length at most $\exp(h^{1/10})$ since the actual prime powers on its samples give the full blocks and the cap at every source date. By the preceding reduction
\[
          A_w\le(m_0+1)(1+A_{w-1})+(S+1)(1+\exp(h^{1/10})).
\]
Starting at $A_0=0$ gives $\log(1+A_b)\le h^{1/10}+O(b\log b)<\log L$ for large $b$. Thus a frequent word cannot have length $L$.

## 2. Counting the shorter words

Use log counts at least zero (take the count or 1, whichever is larger) maximized over any one length at most $L$. Write $P_w$ for this log count for frequent words of width $\le w$. Write $F_{w,k}$ for words of width $\le w$ with an exact representation on a curve of degree at most $D_*$ in array coordinates, $\ge X^\zeta$ prime-disjoint samples, and total $s_E\le 2^k$ as in F1. Put $k_*=\lceil\log S/\log 2\rceil=O(\log b)$. Empty width or $k=0$ gives zero log count. For $k=0$ there can be no positive-length word because an initial even exponent is at least two. At length zero the only possibility has one exponent 1. There is no reliance on an absence of zero-step words.

Since a cut, boundary identification or individual step has log count $O(\mathcal H)$ with $\mathcal H=1+b^4+\log(L+2)$, as in G1 of the first draft, the reduction above yields, for some absolute integer $a$,
\[
             P_w\le b^a(\mathcal H+P_{w-1}+F_{w,k_*}).             \tag{7}
\]
The disconnected pieces and the exact curve pieces use different frequency thresholds. They do not require any extra division of the frequency exponent as $w$ decreases.

Fix $\epsilon\le\zeta/2$, put $\eta=\epsilon/32$, $M=M(b,\eta)$ from L2, and $m=m(b,M)$ from P2. Whenever the range of L2 holds, $\log M\le\zeta h/20$ and $m$ is polynomial in $b$ as checked below, one has
\[
 F_{w,k}\le A F_{w,k-1}+A(m+1)(F_{w-1,k}+\mathcal H)
                   +2\eta h+h^{1/3},\qquad k\ge1,                 \tag{8}
\]
with an absolute constant $A$.

In fact in the end selection of §G2 of [the first draft](GROWTH.md) choose the shortest prefix generating the **field** of the individual representation, followed by $m$ shortest connected positive-length pieces. From the right choose $m$ shortest connected suffixes before choosing the shortest field-generating suffix. All steps have shared endpoint dates. A block that fails to generate the field projects to an exact curve with total at most $2^{k-1}$ by F1 §1. This includes a nonempty remainder when a required field-generating block is unavailable, or what is left after deleting one step from a shortest such block of positive length at the relevant end. A disconnected piece splits into two words of width $\le w-1$ and total separately at most $2^k$ by the same section. This covers failed padding, and each shortest connected piece less one step unless it reduces to a date. One-date costs are included in $\mathcal H$. Thus failed cases and all outer records for successful cases fit under the first two terms in (8), with fixed factors for choices of failure, lengths, cuts, permutations and unions. The number of lower-$k$ pieces is bounded by an absolute constant.

Fix the successful ends with orderings and apply L2 separately to the two ends, selecting a pair of classes for each word with at least $X^{\zeta/2}$ samples. There are at most $X^{2\eta}$ color pairs, and in each nonempty group one common representation per end. By P2 the projection to the designated generating block is a common curve of degree at most $M$, since the padding is on its right. The individual block projection is a curve of degree $\le D_*$. Its shared points with the common curve exceed $2MD_*+M+D_*$ by the sample threshold, forcing equality by Lemma 10.1. Hence both common block curves have degree at most $D_*$. The middle goes from the first date of the left generating block to the first date of the right one. A pole at the first coordinate of its last list is common to all the middle functions by exactness of the individual representation and the right padding with $m\ge b$, as in Proposition 5.3. The block projections generate the whole individual function field by selection, so F1 counts the possible identifications and middle words with log cost at most $h^{1/3}$. This proves (8) after the bounded joins already allowed in the outer records.

## 3. Precision and growth

To obtain $P_b\le\xi h$ from (7) it suffices to request $F_{w,k_*}\le\epsilon_0 h$ for each width, where $\epsilon_0=\xi/(10b^a)^{2b+2}$ and $C$ is large enough to absorb $(10b^a)^{2b+2}\mathcal H$. In (8) request lower $k$ at precision $\epsilon/(8A)$ and smaller width at $\epsilon/(8A(m+1))$. There are at most $k_*$ decreases of $k$ and $b$ width decreases along any branch. If $\log(1/\epsilon)\le b^2$, then $\log M=O(b^3)$ and $m\le b^{a'}$ for some absolute $a'$ by P2. Thus $\log(1/\epsilon)=O(b\log b)$ initially and at every node up to and including a putative first failure of that test. No failure is possible for large $b$.

In particular there is a fixed $C_2$ with $\eta^{-1}\le b^{C_2 b}$ at every call. Choose $C$ large compared to $C_2$, $a$ and the constant required in W5. Then L2 applies everywhere, $\log M\le\zeta h/20$, and $A(m+1)\mathcal H+h^{1/3}=o(\epsilon h)$ uniformly. Each request follows by induction. Equation (7) now gives the asserted $P_b$ bound.

Exactly as in G4, the first small group of each prefix path in a disjoint family gives packing bound $X^{3\xi}$ at length $L$. A maximal family supplies a set of at most $b(L+1)X^{3\xi}$ primes meeting every such segment. Use [C2](COPY.md). Each individual rough segment of length $N$ satisfies
\[
      N+1\le bL+(1+(L+1)(b(L+1)X^{3\xi}+b))^b<X^{1/4}
\]
for large $b$, since $3b\xi=3/100$ and $b\log(L+2)=o(h)$. All these steps use the full input-independent family, never an assumption on typical orbit samples.

Finally let $X=\lfloor T^{1/4}\rfloor$ and $b=\lfloor c_0\log\log T/\log\log\log T\rfloor$ for $0<c_0<1/(2C)$. Then $C b\log b\le\log h$ eventually. If $a_T(n)\le X^b$, every block of $X$ consecutive source dates contains a prime at most $X$ since $X-1$ rough steps are impossible. Each disjoint block gains at least $1/(2X)$ in log height, so $L_T\ge\lfloor T/X\rfloor/(2X)>bh$, impossible. This proves (T).

**What still limits the estimate.** The real inverse and local-rank arguments already admit small powers of $h$ in $b$ at moderate precision. The losses here instead include the successive width reductions, the number of possible changes of leading classes, and the prime-spacing threshold. A polynomial-in-$b$ change to just one of these would not alone give a fixed power improvement in $\log T$.
