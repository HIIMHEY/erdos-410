# A larger uniform rate from pairs and local ranks

**G2a. Solo paper proof, review pending.** There is an absolute $c>0$ such that, for every sufficiently large $T$ and **all** $n>1$,
\[
             \log a_T(n)\ge c(\log T)(\log\log T)^{1/20}.           \tag{S}
\]
This supersedes the scale in [G](GROWTH.md). It remains below $(\log T)^{1+\epsilon}$ for every fixed $\epsilon>0$. Protected acceptance of the [transversal lemma](VERIFICATION.md) covers only the final reconstruction input. The parameter-dependent proof has no independent formal verdict.

### Parameter checks

Throughout take $b\to\infty$, $h=\log X\ge \exp(b^{20})$. Use $\xi,\zeta,D_*,S,J_0,D_0,L$ from [WEIGHTS](WEIGHTS.md), and $\mathcal H,k_*$ from [G1](GROWTH.md). Here and throughout this note $h^{o(1)}$ is uniform on this **larger** range of $b$. The statement in WEIGHTS about arbitrary fixed powers of $b$ inside an exponential is replaced by the explicit bounds below.

* [D1](DIMENSION.md) at $\eta_0=\xi/4$ gives $\log J_0\ll b^2\log b$, $\log D_0\le h^{o(1)}$. D2 and D3 apply unchanged.
* Replace $b^{100}$ in $Z$ of W1 by $b^{14}$. We have $S=O(b^3)$, $7040 S^4=O(b^{12})$, $\log(4^S\log Z)\ll b^{14}+\log\log h=o(\log h)$. Thus the spacing upper bound still contradicts $K\ge Z$, the relative prime errors tend uniformly to zero, and W1 and W2 hold. This only uses [S1](SPACING.md) with its absolute constants.
* In W3 one can take $\log A=O(D_*^4)=O(b^8)$ by counting polynomials of degree at most $D_*^2$ with coefficient log bound $O(D_*^2)$. In (6.1) it suffices to take $M_{\rm av}=O((bD_*)^3(b^8+\log h))$ with a suitable absolute constant. The determinant in §8 has size $\le(D_*+1)^2$ and log height bound $O((D_*+1)^3(bh+\log(D_*+1)))$. The log of the bound for $K_s$ in W3 is $O(b^3(\log b+\log\log h))=o(\log h)$, uniformly by monotonicity of $\log u/u$ for $u=\log h\ge b^{20}$. The thresholds in §10 have log $O(b\log b)$ by their formulas. The W3 log count is therefore still at most $h^{1/4+o(1)}$.

### Improved counting recursion

Keep (4) in G1 with exactly the same interpretation and proof. In (5), at each call take $\eta=\epsilon/32$ and use the coloring of [L1](LOCAL_RANK.md) for each end. Let $M$ be the degree cap in that lemma. Replace $m=bJ$ in (5) by
\[
         m=b\left\lceil b^{2b}(1+\log(b^2 M))\right\rceil .
\]
Take the very same shortest spanning blocks and pads, with this number of connected segments on each side. By [P1](PAIR.md) the common end projection to the spanning block is a curve, whether or not the end representation is exact. The individual rank-$k$ curves agree with these projections by Lemma 10.1, since $\log M=O(b\log(b/\eta))$ and the retained sample count is $\ge X^{\zeta/2}$. The rest of the proof of (5) is unchanged. In particular the right padding contains at least $b$ connected segments for the individual common-pole test. The map count uses the individual degree $D_*$.

Here $\eta\ge\exp(-b^6)$ is available at **every node**. To see this, use (4) and begin the requests at $\epsilon_0=\xi/(10AbJ_0)^{2b+2}$ as in G3. Initially $u=\log(b/\epsilon_0)=O(b^3\log b)$. Up to any first failure of $\eta\ge\exp(-b^6)$ one has $\log(m+1)=O(b\log b)$ by the new formula. Therefore each width decrease adds $O(b\log b)$ to $u$, and each rank decrease adds $O(1)$. Through $b$ width descents and $(b+1)k_*=O(b^3)$ rank descents this gives $u=O(b^3\log b)$ even at the proposed first failure. This is impossible for large $b$. Hence $\epsilon^{-1},m,J_0^{O(b)}\le h^{o(1)}$. The same induction proves $P_b\le\xi h$, and the prefix and packing argument in G4 gives no rough segment of $X^{1/4}$ steps. The accepted C2 may be used in place of C1 with $|P|\le b(L+1)X^{3\xi}$.

Finally take $X=\lfloor T^{1/4}\rfloor$ and $b=\lfloor(\log\log T)^{1/20}/2\rfloor$. Then $b^{20}\le\log h$ for large $T$. With the cap $a_T(n)\le X^b$ every $X$ consecutive source dates carry a prime at most $X$ somewhere. The same disjoint-block gain as in G4 exceeds $bh$. Thus $L_T>bh$ and (S) follows. This argument uses a growing exponent only after proving its joint range. It gives a necessary condition for a zero-slope subsequence, not an exclusion of that subsequence.
