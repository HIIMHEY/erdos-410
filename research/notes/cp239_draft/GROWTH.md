# A moving exponent for iterates of the inclusive divisor sum

**Status**. Unconditional solo paper argument, subject to further audit. Only the fixed-degree cp238 theorem has protected acceptance. Neither the exponential stepping-stone nor either polarity of #410 follows from this bound.

Let $\log_j$ denote the $j$th iterated natural logarithm, used only at sufficiently large arguments. There is an absolute $c>0$ such that for **all** sufficiently large integers $T$ and **every** integer $n>1$,
\[
          \log(\sigma^{[T]}(n))\ \ge\
                c\log T\,\frac{\log_3 T}{\log_4 T}.               \tag{G}
\]
The scale is smaller than $(\log T)^{1+\epsilon}$ for any fixed $\epsilon>0$. The proof quantifies the construction in Gabriel Chan's [completed cp238 paper](../../../Erdos410_Uniform_Superpolynomial_Growth.pdf). New ingredients and parameter checks are in [COVER](COVER.md), [SPACING](SPACING.md), [DIMENSION](DIMENSION.md), [WEIGHTS](WEIGHTS.md) and the counting argument below. See D2 for the use of [Binyamini, Cluckers and Novikov, Theorem 1](https://arxiv.org/pdf/2302.04209#page=2). This is a draft research record. No claim of external priority or formal verification is made.

## G1. Scope and elementary counting

Use all the parameters in WEIGHTS. We work for $b\to\infty$ with $h=\log X\ge \exp(b^{C b})$, increasing the absolute constant $C$ once to cover the estimates below. The symbols $\xi,\zeta,D_*,L,J_0$ are fixed within this proof by $b,X$ and are never reset on decreasing the width. Words are the unlabelled words of Definition 2.1. Quantities counting words use a fixed length between 0 and $L$, with maxima over those lengths. Let
\[
    \mathcal H=1+\log(L+2)+b^4,\qquad k_*=D_*+1.
\]
One-date words, one-step words, boundary bijections, a length choice and a choice of a cut each have log count $O(\mathcal H)$ by the definitions (there are at most $b^2$ matrix entries in $[0,b]$). Concatenating $m$ pieces costs $O((m+1)\mathcal H)$ in addition to the sum of their log counts, allowing markers and the number of pieces if there are at most $m$ of them. Here and below zero length keeps a date, and an empty choice of a list of pieces costs one possibility. Use logs of counts enlarged to at least one.

Let $P_w$ bound the log count of words of width $\le w$ admitting $\ge X^\xi$ prime-disjoint samples. Let $F_{w,k}$ be the maximum log count for width $\le w$ admitting an **exact** representation on an irreducible affine curve of degree $\le D_*$ with $\ge X^\zeta$ prime-disjoint samples, having rank at most $k$ (dimension of the span of the coordinate functions and 1). We may retain a representation in its original coordinates on restriction. Equivalently project to its coordinate lists, taking the image closure. Lemma 4.2 bounds degree, Proposition 5.3 descends exactness, and nonconstant coordinates guarantee dimension one. Thus the $F$ property passes to subwords and to individual disconnected components, also to unions of components, without reducing $\zeta$. The curve rank is at most $k_*$ by D2. Set $P_0=F_{0,k}=F_{w,0}=0$.

As in W2, cut an individual frequent word at fewer than $J_0$ exceptional steps, and remove up to $b$ shortest connected suffixes on each exact interval. Each of those suffixes costs one step and a disconnected word or a date. Disconnected words split into two nonempty smaller-width parts, each retaining the original $\xi$ samples in the sense of the threshold $X^\xi$. An exact remaining prefix with the full padding has the $F_{w,k_*}$ property by D2–D3. Without enough padding the remainder is disconnected or one date. Consequently one may take
\[
       P_w\le A b J_0\big(\mathcal H+P_{w-1}+F_{w,k_*}\big)           \tag{4}
\]
with an absolute $A$. No $\xi$-frequency is inferred from a curve carrying only the smaller exponent $\zeta$.

## G2. Rank induction without repeated spanning blocks

For $0<\epsilon\le\zeta/2$ set $\eta=\epsilon/32$, $J=J(b,\eta)$ from D1 and $m=bJ$. Assume that D1 applies and $\log D(b,\eta)\le\eta h/10$. We will use this recursion only when $\epsilon^{-1},m\le h^{o(1)}$. With an absolute $A$ as large as necessary,
\[
 F_{w,k}\le
       A F_{w,k-1}
        +A(m+1)(F_{w-1,k_*}+\mathcal H)
        +2\eta h+h^{1/4+o(1)}, \quad 1\le k\le k_* .               \tag{5}
\]
The little-oh in the last term is uniform, independent of $\eta$ in the indicated range. Here is a proof spelling out the modified end selection relative to [§11](../../../paper/cp238/count.tex).

Words of smaller rank already satisfy the first alternative in the count. Choose a rank-$k$ representation for each remaining word. Take the shortest prefix spanning it (rank $k$), followed by $m$ shortest positive connected prefixes of the unused part in succession. From the right take $m$ shortest connected suffixes of what remains, followed in reverse order by the shortest spanning suffix of the remainder. All cuts share boundary dates. There are just two spanning blocks, each with padding to its right. If a requested spanning block is unavailable the entire unused word has lower rank. If a connected piece is unavailable the unused word is disconnected or a single date. Deleting the last step of a shortest spanning prefix, unless already a single date, gives lower rank. Deleting the last step of a shortest connected prefix gives a disconnected word or a single date. The reverse rules hold for suffixes. A disconnected word costs at most $2F_{w-1,k_*}$ because a disjoint union needs no boundary identification. Thus the cost of failed selections, or of recording the two successful ends with all cuts, is at most the first two terms of (5), allowing absolute factors for unions. In particular the lower-rank log count has a multiplier independent of $m$.

For successful selections fix the two end records including orderings, length, and the bijection if the ends touch. As in §11 classify the chosen samples by two D1 colors of the ends, losing at most $2\eta h$ in log count. Each word is assigned one pair retaining at least $X^{\zeta/2}$ samples. Within a nonempty such group there is a common representation on each end of degree $\le D(b,\eta)$, since even the samples of one word in that color include two differing everywhere. By D3 the projection to the **single** spanning block on each end is a curve. This also works on the right, with the right block followed in forward time by all its padding. On each individual curve the projection to this same block is a curve of degree $\le D_*$. The common and individual projections share $\ge X^{\zeta/2}$ distinct points, more than $2D_*D(b,\eta)+D_*+D(b,\eta)$ for all sufficiently large $b$. Lemma 10.1 makes them identical. In particular the two common block curves actually have degree at most $D_*$.

Choose affine bases from the two blocks, including the constant 1 in the spans. The reconstructions are inverse to the coordinate projections on the block curves. On an individual representation both bases span the entire space of its prime functions and 1. Hence the change of affine basis identifies the two fixed curves, and all intermediate functions are affine on the right curve. They satisfy the identities by pullback and exactness descends. At the first date of the right block choose a pole of its first prime function. By lifting it to the individual representation and using the right padding, every function between the first dates of the two blocks has that pole by Proposition 5.3. The middle has positive length because of the left padding. The retained points in the new right coordinates are distinct integer points, and prime values at them give actual samples. Thus W3 applies with degree $D_*$, including the recovery of the transfer matrices up to permutation. The portions outside these first dates are already in the records. Boundary identifications cost $O(\mathcal H)$. This proves (5).

## G3. Checking the scales

For (4) it is enough to prove $F_{w,k_*}\le\epsilon_0 h$ for all $1\le w\le b$, where, for example,
\[
       \epsilon_0=\frac{\xi}{(10 A b J_0)^{2b+2}} .
\]
Indeed $(10AbJ_0)^{2b+2}=h^{o(1)}$, $\mathcal H=h^{1/4+o(1)}$, and iteration gives $P_b\le\xi h$ for large $b$.

Starting at each request for $F_{w,k}\le\epsilon h$, request lower rank at $\epsilon/(8A)$ and smaller width at rank $k_*$ at $\epsilon/(8A(m+1))$. These suffice by (5) if the ancillary estimates hold. To check that they do, let $u=\log(b/\epsilon)$. Initially $u=O(b^4\log b)$ by D1. At a rank descent it increases by at most a constant. At a width descent it is multiplied by at most $C_3 b^2$ by the explicit formula for $J$ in D1, regardless of whether the asymptotic estimates there have yet been justified. There are at most $b$ width descents and at most $(b+1)k_*$ rank descents. Thus **all** nodes have
\[
       u\le (C_3 b^2)^b\left(O(b^4\log b)+O((b+1)k_*)\right)
                 \le b^{C_4 b}
\]
for an absolute $C_4$. Choose $C>C_4+10$. This entails $\epsilon^{-1},m,\log D(b,\eta)\le h^{o(1)}$ uniformly and $h\ge(b/\eta)^{C_5 b^2}$ for any required fixed $C_5$, so D1 and the intersection checks apply. The overhead terms $A(m+1)\mathcal H+h^{1/4+o(1)}$ are $o(\epsilon h)$ uniformly. Since $2\eta\le\epsilon/16$, (5) proves every request by induction. The number of nodes need not be inserted as an extra factor because each parent has already paid the multipliers of its children. This proves $P_b\le\xi h$.

## G4. Packing and growth

A disjoint family of length-$L$ segments has cardinality $\le X^{3\xi}$ for large $b$. Use the prefix tree of [Lemma 12.1](../../../paper/cp238/conclusion.tex) with threshold $\lfloor X^\xi\rfloor$. The initial lists and branching factor have logs $O(b^4)$. Large nodes at each level number at most $X^\xi$ by G3, and W2 gives no large leaf. Counting the first small group of each sample costs at most $\exp(O(b^4))(1+L X^\xi)X^\xi\le X^{3\xi}$. Apply C1 with $q\le b(L+1)X^{3\xi}$. It gives
\[
     \log(1+N)\le 3b\xi h+O(b^3\log(2b)+b\log(L+2))<h/4.
\]
In particular no rough segment has $X^{1/4}$ steps in this joint range. This conclusion is uniform in the seed. No assumption of frequent returns of a particular prime enters the argument.

For a large integer $T$ put $X=\lfloor T^{1/4}\rfloor$, $h=\log X$, $b=\lfloor c_1\log_3 T/\log_4 T\rfloor$ with $0<c_1<1/(2C)$. Then $Cb\log b<\log\log h$ eventually, giving the required $h\ge\exp(b^{Cb})$. If $a_T(n)\le X^b$, each consecutive block of $X$ source dates through $T-1$ includes a prime $\le X$ since otherwise it has $X-1$ rough steps. Thus $L_T\ge \lfloor T/X\rfloor/(2X)>bh$ by the Euler factor at such a prime, a contradiction. Therefore $L_T>bh$, giving (G) with, for instance, $c=c_1/10$.

## G5. Verification scope and limitations

This proof requires the explicit coloring estimates, the uniform rational-point input, the quantitative spacing potential, the chronological reconstruction and the restricted number of rank calls in (5). Simply substituting a moving $b$ in cp238 would give none of those checks. All uses of primary results of the paper are finite identities, finite bounds with cited parameters, or arguments reproved in quantitative form. The use of the geometry is for actual samples, even when their words are compared after dropping labels. Symbolic cycles with correct leading balances and modular tests do not supply these samples. The inequality holds also when seeds vary. Long odd-square windows with growth slower than exponential are still compatible with it.
