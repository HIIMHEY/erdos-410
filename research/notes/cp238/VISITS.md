# Recovering a future integer from one prime and a few exceptional dates

Use [cp237 RANK §1](../cp237/RANK.md). Work with a single actual interval of an inclusive-sigma orbit above one, all primes \(>X\), all integers \(\le X^B\), \(b=\lceil B\rceil\). The following counting argument does not require common transfer words.

## 1. Forward propagation

Start at any prime p at date t and follow all outgoing edges, keeping the full powers of every reached prime. Write \(D_j\) for their product at delay j, initially \(p^e\). Then
\[
 D_{j+1}=\sigma(D_j) E_j,\qquad
 E_j\ge1,\qquad \operatorname{rad}(E_j)\mid\operatorname{rad}(\sigma(D_j)).
\]
Indeed the reached set at the next date comprises exactly the primes in \(\sigma(D_j)\). Outside rows can supply further powers of those primes. There are at most b dates with \(E_j>1\) over the entire horizon. Each multiplies \(D_j\) by more than X, and \(D_j\le X^B\). At any such date the extra exponents are in \(\{0,\ldots,b\}\) on at most b known primes. Thus for a given p and horizon l, there are at most
\[
    b\sum_{s=0}^b\binom ls (b+1)^{bs}
\]
possible traces \(D_0,\ldots,D_l\), with the usual convention for \(s>l\). This uses deterministic factorization and all intermediate exponents, regardless of the number of steps between external contributions.

If \([t,t+l)\) contains b disjoint connected segments, then \(D_l=a_{t+l}\). Otherwise no earlier reachable set was a whole date. In each connected segment some edge would enter the reachable set from outside, because no edge leaves and otherwise both colors persist disconnected. This would supply b distinct extra factors \(>X\) on top of \(D_0>X\), impossible. Strict increase of the orbit now bounds the number of such t carrying a given p by \(O_b((l+1)^b)\), uniformly in p. The last assertion would fail for an unrestricted concatenation of separate samples. This is stronger than just counting descendants over a bounded number of dates.

## 2. A consequence at a hypothetical first failing width

Fix B. Suppose arbitrarily large X admit rough intervals as above of \(\lfloor X^\delta\rfloor\) steps for some \(\delta>0\). Choose the least maximum width w for which such a sequence exists with *some* fixed positive exponent at this B. Shorten to \(\delta\le1/8\). In these intervals one plus the maximum disconnected length is \(R=X^{o(1)}\). Otherwise a component of a disconnected subinterval of power length, taken with all its powers, would be a rough interval of smaller width by [cp236 GROWTH §1](../cp236/GROWTH.md). Take the maximum as zero when there is no disconnected transition. If \(w=1\), every segment of positive length is connected directly.

Apply §1 with \(l=bR\), allowing \(bR\) end dates separately. Every prime occurs on at most \(X^{o(1)}\) dates, uniformly in the prime. In particular any sample of \(X^{\epsilon+o(1)}\) starts, \(\epsilon>0\), of paths of length \(X^{o(1)}\) has a subfamily of cardinality \(X^{\epsilon+o(1)}\) using **disjoint sets of primes between different paths**. Each path involves \(X^{o(1)}\) primes and any of their occurrences belongs to at most one plus the path length possible starts, so greedy deletion costs \(X^{o(1)}\) per path.

## 3. Consequence for low-count pieces

In that setting consider a family of \(X^{\epsilon+o(1)}\) distinct starts of windows of common length \(l=X^{o(1)}\) with at most \(X^{\epsilon/3}\) distinct full transfer words. Use one coherent numbering per word. First pass to disjoint prime sets by §2. Group by word and by boxes of side \(X^{-\kappa}\) of the terminal log primes for \(\kappa=\epsilon/(5b)\). There are at most \(X^{\epsilon/3+b\kappa+o(1)}\) groups. Apply [cp237 RANK §§2–3](../cp237/RANK.md). The number and degrees of components in each group are bounded by constants depending only on b and \(\epsilon\). Components with fewer than \(X^{\epsilon/4}\) samples carry only a negligible fraction in total, since \(1/3+1/5+1/4<1\). On each retained component **every** prime coordinate is nonconstant, including the terminal ones, by disjointness. The degree vectors therefore give positive integer weights of bounded total on all but boundedly many cuts, without any need for a fixed connection time.

By [cp235 SPACING](../cp235/SPACING.md) each such piece has length at most a fixed power of \(\log X\). Hence the original common length must also be bounded by a fixed power depending only on b and \(\epsilon\). Equivalently, in this minimal-width setting there must be more than \(X^{\epsilon/3}\) distinct words among that many samples once the length exceeds a sufficiently large fixed power of \(\log X\). This does not exclude such complexity at a power of log X. [SATURATION](SATURATION.md) gives a different extra constraint on the same components.
