# Mixing and spacing at a variable number of slots

Solo paper arguments P2, W4, W5. These improve [P1](PAIR.md) and [W1–W3](WEIGHTS.md) in three different places. Let $b$ tend to infinity, $h=\log X$, $\xi=1/(100b)$, $\zeta=\xi/2$, $D_*=\lceil8(b+2)/\zeta\rceil$, $S=bD_*=O(b^3)$, $L=\lceil\exp(h^{1/4})\rceil$. In this note assume $h\ge b^{C b}$ for a sufficiently large absolute constant $C$. All subsequent choices of $C$ can be made together. We use the finite estimates in [the completed paper](../../../Erdos410_Uniform_Superpolynomial_Growth.pdf).

## P2. Polynomially many connections suffice at bounded log degree

P1 holds with the number of disjoint connected pieces replaced by
\[
  m(b,\Delta)=\lceil 20b^4\log(2b)\rceil
           \lceil 2b(1+\log(b^2\Delta))\rceil+b .
\]
Here is a direct proof of the sharpening. Take the actual terminal log masses of the realization divided by their sum as a probability column $w$ and propagate it backwards by $F$. At all dates each entry is $\ge 1/b$, since propagated unnormalized masses dominate actual log masses by the nonnegative row gains, each actual mass is $\ge h$, and terminal total is at most $bh$. Each positive edge in the corresponding coupling has weight $F_{ij}w'_j\ge1/b^2$.

For one column index $j$ at the end of a group propagate its indicator backwards as conditional probabilities. At a step average with the row probabilities $F_{ij}w'_j/w_i$ (with the column index here running over the next layer). Its mean for the changing weights stays equal to the final weight of the designated index. Its weighted variance drops by the sum of squared deviations times the coupling weights. On a connected segment of any length the drop is at least $1/(2b^4)$ times the ending variance. Indeed split the ending values at a gap of size at least their range divided by $b$. Until some row averages both sides all preimages remain on their respective sides. No crossing would disconnect the segment. The crossing costs at least the gap squared times $1/(2b^2)$ by the two entries from opposite sides, and the variance is at most range squared. This is the unperturbed case of the calculation of [cp236 §2](../cp236/LINKED.md).

After $\lceil20b^4\log(2b)\rceil$ connected pieces the variance is at most $(2b)^{-10}$ and every individual deviation is $\le\sqrt b(2b)^{-5}$. Thus, writing $A$ for the product in P1 over the group, $A_{ij}w'_j/w_i$ differs from $w'_j$ by at most $w'_j/2$ for every $i,j$. Every column of $A$ therefore dominates $w/2$. In (P) the diagonal loss factor is at least $\sum_i w_i^2/4\ge1/(4b)$. More precisely the displayed deviation is $\le w'_j/4$, so the factor is $\ge9/(16b)>1/(2b)$. Repeating the groups proves P2 as in P1. The final $+b$ is harmless and ensures the original individual reachability criterion as well.

## W4. Weighted length with the full block sizes retained

Use the slot construction of §7 for an actual realized word with positive integer weights of constant total $s\le S$. Thus a source block has $e\omega$ slots, each slot has the same prime and exponent there, and any nonzero intersection of consecutive blocks has size at least the weight of the later block. These extra hypotheses are important here. Any interval restricted to a connected component of its **source partitions on the slots** has the same properties at source dates and their successive intersections. For the last vector allow arbitrary entries in $[0,bh]$. At every source date of a subsystem the number of blocks is at most $b$ and the sum of the exponents is at most $b$.

The length is less than $L^{o(1)}$, in fact at most $\exp(h^{1/10})$ for large $b$. Use
\[
 Z=\lceil\exp(\exp(C_1 b)\log h)\rceil,\quad
 n_{s,0}=n_{0,k}=1,\quad
 n_{s,k}=Z n_{\lfloor s/2\rfloor,k}\,n_{s,k-1},
\]
where $C_1$ is a sufficiently large absolute constant. Only positive slot counts are considered. The exponent of $Z$ at $(s,k)$ satisfies the binomial recurrence with first index $1+\lfloor\log_2 s\rfloor$, where $\log_2$ in this formula is base two. Its log is $O((\log(2S))^2)$ for $k\le S$. Hence $\log n_{S,S}\le\exp(C_1 b+O(\log^2(2S)))\log h=h^{o(1)}$ uniformly here. The induction threshold is monotone. If a string of source partitions is disconnected it has a component of **at most half** the slots, so the smaller first index suffices. If $s=1$ there is no disconnection.

Suppose $N=n_{s,k}$ steps are available. Mark every minimum-weight source **block**, with minimum $m$ of the allowed set. There are $Q\ge Z n_{\lfloor s/2\rfloor,k}$ marks by the weight induction. Split the dates after first reaching $Q/3$ and $2Q/3$ marks, respectively. Overshoots are at most $b$, hence each of the three pieces has at least $Q/4$ marks and at least $Q/(4b)$ steps. By slot induction the last two pieces each have at least $Z/(5b)$ disjoint connected strings. The two unshifted contractions used in W1 still reach diameter $\le X^{-b-2}$, since $Z/(20bS^3)\gg bh+\log(2S^2 bh)$. The first contraction gives
\[
    |x_{t,i}-a|\le(4N+1)/X,\quad a=\bar x_0,\qquad P=\exp(ma)\ge X/2
\]
over the first two pieces, and $P\le X^b$. In particular $s a=\sum e_i\log p_i\le b^2 h$ by the block hypotheses. For an actual system the stronger $sa\le bh$ holds by the cap and also holds in every restriction or truncation, since the remaining initial blocks are a subset of a single actual date. **Include this sum bound at every source date in the induction.** It gives
\[
                              s/m\le 2b.                             \tag{6}
\]
The induction never needs a bound on the sum at a truncated terminal date.

Use $Y=mP(x-a\mathbf1)$ and $u=mPd$ as in W1. Each marked block contributes between $m/2$ and $2m$ to the shift sum, with each of its shifts between $1/(2e)$ and $2/e$. Indeed its size is $em$ and the shift is $(1+o(1))/e$. Other slots have shifts at most $4X^{-1/S}$. The total shift $U$ on the first two pieces is at most $3mQ$. At any date of the first piece, including its end, the unshifted product from the end of the second has range at most $mP X^{-b-2}$. Its sum is the sum of the entries of $Y$ at that later boundary, which lies between 0 and $U$ by the initial zero mean. A vector of range $\delta$ and sum in $[0,U]$ has one-norm at most $U+2s\delta$. Subtracting transported shifts therefore gives
\[
                    \|Y_t\|_1\le 2U+2s m P X^{-b-2}\le 7mQ.
\]
In particular $|p-P-Y_{t,i}|\le1$ at every marked slot in the first piece by Taylor's formula and $\log N=o(h)$. For that piece write $D$ for the ordered pair cost of S1 and $V$ for its endpoint one-norm difference. By (6.3) of the paper and $F(Y)\le2s\|Y\|_1$, we have $D\le20s mQ$ and $V\le14mQ$.

At each block in this piece, the entries being averaged come from whole or partial **next source** blocks, each nonempty part having at least $m$ slots. The two extreme values, if different, therefore each occur at least $m$ times. In S1 the diameter comparison improves to
\[
       m\,(\#\text{block})\,\operatorname{diam}\le
                    \sum_{i,j\text{ in block}} |Y_{t+1,i}-Y_{t+1,j}|.
\]
Thus (1) of [SPACING](SPACING.md) holds with $10D/m$ in place of $10D$. Marking all slots of minimum-weight blocks in the first piece gives $W\ge m Q/8$. By (6),
\[
      (10D/m+V)/W\le 8(200s/m+14)\le 3400 b.
\]
Take $B=1+6800 b$ in S1. Then $Q\le16(s/m)\exp(C_0\exp B)$, impossible for $C_1=10000$ and large $b$. This proves the induction. The estimate cannot be applied to arbitrary weighted averaging data without the intersection multiplicities.

## W5. Height changes counted by width

In W3 the log count is at most $h^{1/3}$ in this new range if $C$ is sufficiently large. The degree and height gap estimates of SECOND still give $M_{\rm av}=b^{O(1)}(1+\log h)$ connected averaging strings for equality of classes. The number of representatives of a single class can be bounded by a polynomial in $D_*$ instead of the very crude height count. Two representatives differ by a root of unity of degree at most $D_*^2$. Its order $q$ has $\varphi(q)\le D_*^2$ by cyclotomic irreducibility, and $\varphi(q)\ge\sqrt{q/2}$ by the prime power formula, so there are $O(D_*^8)$ choices.

Count the changing steps of the fixed-slot height vector using **word width** $w\le b$. A connected word interval gives connected partitions on the slots if one includes both endpoint partitions, by the nonempty intersections describing the edges. Include the final partition in each contraction, since its averaging fixes the final vector. Shared endpoint averages may be duplicated by idempotence. Thus $M_{\rm av}$ disjoint-in-steps connected word intervals force equality of all entries at their beginning and no changes earlier. Remove shortest connected suffixes from the right, stopping after that many or upon failure. On deleting the first step of one such suffix, the remainder is disconnected or a date. A disconnected interval splits into at most $b$ subsystems on disjoint slot sets of smaller word width, each inheriting separation and the same norm bound. Slot identities are kept. The number of changes is at most the sum of their counts. Thus it is bounded recursively by
\[
 K_0=0,\quad K_w=M_{\rm av}+b(M_{\rm av}+1)K_{w-1}.
\]
This also bounds width one. We get $\log(1+K_b)=O(b(\log b+\log(1+\log h)))$. For any prescribed $\delta>0$, increasing $C$ makes this $\le\delta\log h$ uniformly, by monotonicity of $\log(1+u)/u$ for $u=\log h\ge Cb\log b$. Take $\delta=1/40$. The record bound in W3 now gives log count at most $h^{1/3}$ since $\log L\le2h^{1/4}$, $S,D_*$ are polynomial in $b$, and the number of representatives per class is polynomial as well. The $O(b\log b)$ log threshold for real recovery is harmless.
