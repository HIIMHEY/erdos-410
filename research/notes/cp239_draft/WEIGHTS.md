# Quantitative single-word bound and the count for fixed curves

Solo paper deductions W1–W3. Use [D1–D3](DIMENSION.md), [S1](SPACING.md) and the numbering and definitions of the [cp238 paper](../../../Erdos410_Uniform_Superpolynomial_Growth.pdf). All estimates in this note are uniform for integers $b\to\infty$ and $h=\log X\ge \exp(b^{C b})$, for any sufficiently large fixed absolute $C$. A quantity bounded by $h^{o(1)}$ means its positive logarithm divided by $\log h$ tends to zero uniformly in this range. In particular $\exp(b^A)$ and $(\log h)^{b^A}$ are both $h^{o(1)}$ for each **fixed** $A$. For the latter use that $\log u/u$ decreases eventually with $u=\log h\ge b^{Cb}$. All changes of exponents below are in the estimates. The proofs do not invoke any of the qualitative asymptotic conclusions of cp238 with a moving parameter.

Set $\xi=1/(100b)$, $\zeta=\xi/2$, $D_*= \lceil 8(b+2)/\zeta\rceil$, $S=bD_*$. Let $R_0,J_0,D_0$ be from D1 at $\eta_0=\xi/4$. Then $J_0,\log D_0\le h^{o(1)}$. In particular $D_0\le X^{\zeta/20}$. On an exact curve of degree $\le D_*$, if a pole occurs on all the functions, its positive orders furnish weights of total at most $S$, by the row equalities. We will obtain this situation by projection.

## W1. Weighted length

With the hypotheses of Proposition 7.1, $1\le s\le S$ slots, and $k\le S$ allowed weights, let
\[
 Z=\left\lceil\exp\big(\exp(b^{100})\log h\big)\right\rceil,\qquad
 n_{s,0}=n_{0,k}=1,\qquad n_{s,k}=Z\,n_{s-1,k}n_{s,k-1}.
\]
Then the length is $< n_{s,k}$. The largest log threshold is at most $4^S\log Z=h^{o(1)}$, by the binomial recurrence for the exponent of $Z$ (it equals $\binom{s+k}s-1$).

Here are the details because uniformity is essential. Induct on $s+k$. The zero cases permit no positive-length system. Truncate to $N=n_{s,k}$, if possible. Write $m$ for the least allowed weight. Mark the steps with at least one slot of this weight. Each $n_{s,k-1}$ consecutive steps have a mark, and each $n_{s-1,k}$ consecutive steps are connected on the slots, by restriction in the two inductions as in [§7](../../../paper/cp238/weights.tex). Thus the number $K$ of marks is at least $Z n_{s-1,k}$. Split into three consecutive pieces after the first and second groups of $\lfloor K/3\rfloor$ marks. The second and third pieces each contain at least $Z/5$ disjoint connected strings. The row difference estimate of Lemma 6.1 gives terminal contraction to diameter at most $X^{-b-2}$ on either piece, since
\[
 2S^2 bh\exp(-Z/(20S^3))<X^{-b-2}.
\]
For one slot the diameter is zero.

Put $a=\bar x_0$, $P=\exp(ma)\le X^b$. Pulling back from the end through the third piece, and using the stochasticity and the shift bound $2/X$, gives $|x_{t,i}-a|\le(4N+1)/X$ on the first two pieces including their last boundary. It follows that $P\ge X/2$ by any minimum-weight mark there. On those pieces each source prime is $P^{\omega/m}\exp(O(SN/X))$. In $Y_t=mP(x_t-a\mathbf1)$ the shifts are between $1/(2S)$ and $2$ for weight $m$, by (7.2), and at most $4X^{-1/S}$ for heavier weights using $P\ge X/2$. Since $\log N\le h^{o(1)}$, their total over the two pieces is at most $3SK$. Pull back from the end of the second piece through that piece. Its scaled terminal contraction gives diameter at most $mPX^{-b-2}$ from the unshifted part. The accumulated shifts give diameter at most $6SK$ more, and the mean moves by at most $3K$ from zero. Thus on the first piece, including its last boundary, $|Y_{t,i}|\le 12SK$. At a minimum-weight slot,
\[
       |p-P-Y_{t,i}|\le 2(12SK)^2/P<1.
\]
Equation (6.3) bounds the ordered pair cost there by $24S^3K+6S^2K$. Hence $D+U\le 40 S^3 K$ on this piece in S1. It contains at least $K/4$ marks. By S1 with $c=1/(2S)$ and $C'=160 S^3$,
\[
          K/4\le 4S^2 \exp(C_0\exp(1+7040 S^4)).
\]
This is smaller than $Z/4$ for large $b$ since $S=O(b^3)$. The contradiction proves W1.

## W2. One word

Put $L=\lceil\exp(h^{1/4})\rceil$. A word of length $L$ cannot have $X^\xi$ pairwise prime-disjoint samples. In fact all such frequent words of length $\le L$ have log length at most $h^{o(1)}$.

Indeed, take a D1 class with at least $X^\zeta$ samples. Cut at its fewer than $J_0$ exceptional steps, leaving at most $J_0$ exact intervals. On one such interval take successively from the right the shortest connected suffix of positive length, up to $b$ times. If fewer than $b$ are available, the remainder is disconnected or has zero length. Each removed piece with its first step deleted is disconnected or has zero length. If all $b$ are available, the remaining prefix (if nonempty) projects to a curve by D3. Its projected points remain distinct by prime-disjointness. D2 reduces its degree from $\le D_0$ to $\le D_*$, since its number of coordinates is $\le b(L+1)< X$. By exactness on the individual interval, any pole on one projected coordinate lifts to the interval and forces poles on **all** projected coordinates by Proposition 5.3 and the right padding. Exactness descends. Use that pole for the weights in W1 on the prefix.

For clarity, the lengths of the disconnected pieces admit a recursion independent of the counting proof. Write $A_w$ for the maximum length of such frequent words of width $\le w$ and length $\le L$, with empty maximum zero. Every disconnected word can be restricted to a smaller-width component while retaining frequency. It follows that $A_0=0$ and
\[
          A_w\le J_0\big(1+n_{S,S}+(b+1)(1+A_{w-1})\big).
\]
Consequently $\log(1+A_b)\ll b\log(2bJ_0)+\log(1+n_{S,S})=h^{o(1)}$. The prefix case did not require continuing width induction with a smaller sample exponent.

## W3. Two fixed curves

In Corollary 10.4 take $r\le D_*+1$, $D\le D_*$, length $\ell\le L$, requiring at least $X^{\zeta/2}$ sample points for each representation and the same common-pole hypotheses as in that corollary. Then the logarithm of the number of word and map pairs, with 1 added before taking the logarithm, is at most $h^{1/4+o(1)}$.

Indeed the thresholds $T$ and covering count $B$ in §10 are at most $\exp(b^{O(1)})$. In Lemma 8.2 the displayed determinant bound gives height at most $h b^{O(1)}$ for every leading coefficient. The gap above zero for the normalized height classes can be taken at least $\exp(-b^{O(1)})$. To see this, for degree $d\le D^2$ and height $\le1$, the coefficient bound of Lemma 8.1 gives at most $\exp(O(D^4))$ algebraic numbers in total. Call an integer upper bound $A$. A nontorsion element of degree $\le D^2$ has $A+1$ distinct positive powers of exponents through $A+1$, all of degree $\le D^2$, so its height exceeds $1/(A+1)$. Divide by $D^2$ for normalized classes. The same $A$ bounds the number of representatives per class of degree $\le D$ by ratios of representatives.

Thus Lemma 9.2 works with $M\le b^{O(1)}(1+\log h)$ connected strings. The slots have $s\le bD$, and its explicit change bound $(2s(M+1))^s$ is $h^{o(1)}$. Substituting into the record count in Lemma 9.3 gives log count at most
\[
 K_s\log(1+\ell s^s)+s(K_s+1)A\log(1+b\ell)\le h^{1/4+o(1)} .
\]
Rigidity and real recovery multiply the count only by $Ds B(r,D)$ by §§9–10. This proves W3. The restriction to the original smaller curve degree, even after auxiliary recolorings of the ends, will be essential.
