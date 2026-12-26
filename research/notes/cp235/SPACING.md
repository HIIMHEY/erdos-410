# Bounded integer weights cannot persist through a long rough interval

Continuation of [SHARED](SHARED.md). All results here are unconditional paper claims pending independent review.

## 1. A discrete spacing lemma

Take s slots and a finite string \(Y_t\in\mathbb R^s\), with
\(Y_t=B_t Y_{t+1}-b_t\), where the matrices average within arbitrary partitions of these slots, and \(b_t\ge0\) entrywise. Put
\[
 D_t=\sum_{C\ {\rm block\ of}\ B_t}\ \sum_{\{u,v\}\subset C,\ u\ne v}
         |Y_{t+1,u}-Y_{t+1,v}|,\qquad
 J_t=D_t+\|b_t\|_1 .
\]
Count unordered pairs once. Mark K source dates, at each of which some slot u satisfies \(b_{tu}\ge c>0\) and \(Y_{tu}\) is within 1 of \(p-P\) for a prime p. The translate P is the same real number throughout. If \(\sum_t J_t\le C_0 K\), then K is bounded in terms of \(s,c,C_0\) alone. The number of unmarked dates is immaterial.

Indeed the mean is nondecreasing forward, increases by at least \(c/s\) at each mark, and has range at most \(C_0 K/s\). For any fixed A the number of marked dates with diameter at most A is \(o(K)\) uniformly as \(K\to\infty\). At such dates the mean lies within \(A+1\) of a translated prime, so each prime accounts for boundedly many marks. The primes in an arbitrary interval of length \(O(K)+2A+2\) number \(o(K)\) uniformly. To see this, sieve by a fixed primorial M, allowing its prime factors separately. The upper proportion is at most \(\varphi(M)/M\) in the limit, which tends to zero as the cutoff increases by divergence of the harmonic series and the finite Euler product.

Induct on s. For one slot the diameter test suffices. For larger s, cut into consecutive chunks of L marks each, leaving a remainder. Start each chunk at its first mark and end just after its last, ignoring gaps if desired. At least \(K/(2L)-1\) chunks have total J at most \(2C_0 L\). Choose L fixed so large that \(L/s\) exceeds every smaller-slot bound with cost constant \(2s C_0\) and the same c. If such a chunk is disconnected, choose a component containing the witnessing slots of at least \(L/s\) marks (fix one witness at each mark first). Project onto this component. All averaging blocks remain intact and the cost only decreases. This contradicts induction. For a connected chunk the diameter at its first mark is at most \(6s C_0 L\). In fact a slot changes by at most \(J_t\) at a step, and slots meeting in an averaging block differ at the following date by at most \(D_t\). Pull both values back to the start and sum along a path of at most \(s-1\) edges. This gives a positive proportion of marks with a fixed diameter bound, impossible as \(K\to\infty\).

A convenient way to pay for J uses \(F(Y)=\sum_{u<v}|Y_u-Y_v|\). For \(B_t\), interblock pair sums do not increase by convexity and the within-block terms disappear. Hence
\[
 \sum_t D_t\le F(Y_{\rm end})-F(Y_{\rm start})+(s-1)\sum_t\|b_t\|_1. \tag{5}
\]

## 2. Reduction to these marked dates

Use the slot representation and notation in SHARED. We prove the assertion even for abstract slots subject to (2) there, with every source block of size \(ew\) carrying \(x=(\log p)/w\), \(d=\log(U_{e+1}(p)/p^e)/(ew)\), \(X<p\le X^B\). The terminal vector may be any vector in \([0,Bh]^s\) with \(h=\log X\). For a terminal vector without prime labels use the same variance contraction directly on that vector, or truncate one step earlier. At a genuine endpoint with labels use (3)–(4). No distinctness of primes between blocks is needed.

Fix S. Use induction on the number \(s\le S\) of slots and the number k of allowed weights in a subset of \(\{1,\ldots,S\}\). Set
\[
 D(s,0)=D(0,k)=0,\qquad D(s,k)=D(s,k-1)+D(s-1,k)+2 .
\]
No nonempty string is needed in the empty cases. We prove that for sufficiently large X there cannot be \(N=\lceil h^{D(s,k)}\rceil\) source steps. Longer strings can be truncated. The bounds are monotone in both arguments. The fixed B can be increased to at least 2.

Let m be the least allowed weight. Mark the K dates having some slot of weight m. By induction every run avoiding m has length less than \(\lceil h^{D(s,k-1)}\rceil\), so \(K\gg h^{D(s-1,k)+2}\). Every segment of length \(\lceil h^{D(s-1,k)}\rceil\) is connected, since otherwise a smaller component inherits the hypotheses. This is automatic for one slot. Split the N steps into three successive pieces with approximately a third of the K marks in each. Thus the second and third pieces each contain \(\gg h^2\) disjoint connected segments.

Write \(a=\bar x_0\), \(P=\exp(ma)\le X^B\); the upper bound holds since all initial weights are at least m. Throughout the first two pieces, including the start of the third, we have
\[
 x_{tu}=a+O_{S,B}(N/X).                                             \tag{6}
\]
Indeed pull the terminal vector back using (4) on the third piece. The shifts in (2) change any entry by at most \(2N/X\) by stochasticity, and the mean moves by at most the same amount. At a marked slot (6) gives \(P\ge X/2\) for large X. Every prime in these two pieces is \(P^{w/m}(1+O_{S,B}(N/X))\), as \(N\) is a fixed power of h up to rounding.

Scale \(Y_t=mP(x_t-a\mathbf1)\) and \(b_t=mP d_t\). At each weight-m slot
\[
 b_{tu}=(1+o(1))/e ;
\]
at every heavier slot \(b_{tu}=O_S(X^{-1/S})\). This follows from \(\log(U_{e+1}(p)/p^e)=1/p+O(p^{-2})\), uniformly for positive e. Total shift over the first two pieces is \(O_S(K)\), with \(N X^{-1/S}=o(1)\). The mean of Y starts at zero. Pull back from the start of the third piece again, using the second piece for (4). The unshifted terminal diameter after scaling is at most \(mP X^{-B-2}\); the shifts now cost at most \(O_S(K)\). Thus **all** entries throughout the first piece, including its endpoint, satisfy \(|Y_{tu}|=O_S(K)\). This second use of contraction is needed when \(P\gg X\).

At every marked slot in the first piece,
\[
 p=P\exp(Y_{tu}/P)=P+Y_{tu}+O_S(K^2/P)=P+Y_{tu}+o(1).
\]
Hence the spacing lemma applies with \(c=1/(2S)\). Its cost hypothesis follows from (5), the diameter bound at the end of the first piece and the shift sum. There are \(\asymp K\) marks in the first piece, a contradiction. This proves the theorem.

## 3. Consequences and quantifiers

All constants can depend on S and B. The proof does not let S grow with X. Positive rational weights normalized to have total one and drawn from a fixed finite list work after clearing denominators once. Exact real weights with no lower bound on their nonzero increments are not covered. For a fixed finite word, terminal weights may be set to one and rational weights propagated backwards, but the common denominator can grow with the word. This distinction is essential.
