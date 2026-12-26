# Uniform superpolynomial growth for the inclusive divisor sum

**Cp238, consolidated solver submission for verification.** This is a paper proof candidate. Its main estimate in §9 is awaiting independent scrutiny. Only the reduction of §1 has a Lean proof here. The eight earlier notes in this directory preserve the exploratory version. This version specifies the entire argument, including the inputs from cp235 and cp237. It uses no conjectural hypotheses.

For a natural number \(n>1\) put \(a_0(n)=n\) and \(a_{t+1}(n)=\sigma(a_t(n))\), where \(\sigma\) sums all positive divisors, including the input itself.

**Theorem submitted.** For each \(d\in\mathbb N\) there is \(T_0(d)\) such that
\[
             T^d<a_T(n)\qquad(T\ge T_0(d),\ n>1).
\]
Increasing the degree gives uniform divergence of the ratio to any fixed power, including any real power. This leaves the [original question](../../../reference/410.lean) open. Even a growth rate \(\exp(\sqrt T)\) satisfies the displayed bounds while its \(T\)-th root tends to one.

## 1. An exact finite formulation

**Window assertion.** For every \(B\in\mathbb N\) and all sufficiently large integers X depending only on B, if \(m>1\) and \(a_X(m)\le X^B\), some \(a_i(m)\), \(0\le i<X\), has a prime divisor at most X.

The theorem implies this by excluding the premise. Conversely take \(B=8d\), \(X=\lfloor T^{1/4}\rfloor\), and suppose \(a_T(n)\le T^d\). For large T,
\[
 B\le X,\qquad X^4\le T<(X+1)^4\le X^8,\qquad a_T(n)\le X^B.
\]
The orbit is strictly increasing since both 1 and the input are divisors. Apply the assertion at every start i with \(i+X\le T\). At the indicated date the divisors \(a\) and \(a/p\) give a growth factor at least \(1+1/X\). Thus \(X a_{i+X}\ge X a_i+a_i\). Summing over X successive such blocks at multiples of X gives \(a_{i+X^2}\ge2a_i\) when the endpoint is available. Summing X doubling increments gives \(a_{i+X^3}\ge X a_i\). Iterating B times fits since \(BX^3\le T\), giving \(a_T\ge X^B n>X^B\), impossible. This includes \(d=0\). See [CP238Growth.lean](../../Research410/Lemmas/CP238Growth.lean).

We will prove a stronger interval assertion. Fix an integer \(b\ge2\), let \(H=\log X\), \(X>2\), and call a finite actual orbit interval *rough* if every term, including both endpoints, is at most \(X^b\) and every prime divisor of every term exceeds X. Length counts transitions. We show the maximum such length is \(X^{o(1)}\), meaning less than \(X^\epsilon\) for every fixed \(\epsilon>0\) eventually. For the window assertion take \(b=\max(B,2)\) and use only dates \(0,\ldots,X-1\). These give \(X-1\) transitions if the conclusion fails. The endpoint X is only used for the size cap.

## 2. Transfers and visits

Write a date as \(\prod_i p_i^{e_i}\) with distinct primes and full positive exponents. With q the next prime list and \(e'_j\) its exponents, record
\[
             U_e(p_i):=1+p_i+\cdots+p_i^e\quad(e=e_i),\qquad
             U_{e_i}(p_i)=\prod_j q_j^{m_{ij}},\qquad
             \sum_i m_{ij}=e'_j.                                            \tag{1}
\]
Here \(U_e\) is indexed by degree, so it is \(U_{e+1}\) in the earlier notes. These equalities are multiplicativity and unique factorization. Each row and column is nonempty. Each sum of exponents is at most b. Every source exponent is even because the next term is odd. The last date can have odd exponents.

A *word* records all exponent lists and matrices, modulo renumbering independently at each date using the same permutation for both incident matrices. This leaves a finite alphabet of ordered transitions for fixed b. When concatenating unlabelled pieces one needs at most \(b!\) identifications at a shared date. The width is the largest number of distinct prime factors at a date. Connect successive layers by the positive matrix entries. Connectivity means connectivity of the undirected graph on the whole segment. Connected segments counted together must be disjoint in steps and can share endpoints. Every component meets every date. The product of its prime powers is itself a rough orbit by (1), so a disconnected segment splits into at most b orbits of strictly smaller width.

**Reachability.** In a segment containing b disjoint connected segments, every prime at its start reaches every prime at its end along forward edges. To see this, start with one prime and at each date multiply the full powers of its descendants into \(D_j\). Then
\[
             D_{j+1}=\sigma(D_j)E_j ,
\]
where \(E_j\) is supported on primes of \(\sigma(D_j)\) and consists of the contributions of outside rows to the reached columns. When \(E_j>1\), it exceeds X. This can happen fewer than b times since \(D_0>X\), all other steps increase size and \(D_j\le X^b\). Once a whole date is reached all subsequent dates are reached. Otherwise both colors persist throughout, no edge goes from reached to unreached, and every connected segment needs an incoming edge from outside, hence an \(E_j>1\). This proves the assertion.

**Visits.** If the claimed length bound fails, choose the smallest width w admitting rough intervals of length at least \(X^\delta\) for some fixed \(\delta>0\) on an unbounded sequence of X. Shorten to \(\lfloor X^\delta\rfloor\) transitions, decreasing \(\delta\) first to at most \(1/8\). Write R for one plus the longest positive disconnected length in each interval, using zero for the longest if there is none. Then \(R=X^{o(1)}\) along the sequence. Indeed any power-sized disconnected stretch would give a smaller-width counterexample along a subsequence.

Fix a numerical prime p and take \(l=bR\). Starting at any occurrence of p with l further steps available, the initial exponent and the times and exponents of the extra factors determine the trace of \(D_j\), by unique factorization. Each extra factor is specified by at most b exponents in \(\{0,\ldots,b\}\) on an already known prime list. There are at most
\[
             b\sum_{s=0}^b {l\choose s}(b+1)^{bs}
\]
possible traces. Reachability gives \(D_l\) equal to the entire future term. Distinct starting dates give distinct future terms by strict growth on this one orbit. Counting the last l dates separately, every prime therefore occurs on at most \(X^{o(1)}\) dates, uniformly in p.

Consequently, for any fixed A, windows of length \(L=\lceil H^A\rceil\) in this interval contain a family of \(X^{\delta-o(1)}\) windows with pairwise disjoint sets of primes. In a greedy selection a chosen window has at most \(b(L+1)\) primes, each occurs at most \(X^{o(1)}\) times, and an occurrence belongs to at most \(L+1\) windows. This is the only place we require all windows to be sampled from one orbit.

## 3. Bounded dimension for matching words

Take any fixed \(\kappa>0\) and realizations of the same ordered rough word of length \(\le X^{1/8}\), possibly from different orbits. Assume the logs of corresponding final primes differ by at most \(X^{-\kappa}\). Then the affine dimension of the arrays of **all** prime coordinates is bounded in terms of \(b,\kappa\) alone.

Here is a real-variable version of [cp237 RANK §2](../cp237/RANK.md). At each date use masses \(h_i=e_i\log p_i\), and let \(F_{ij}=m_{ij}/e'_j\), a nonnegative column-stochastic matrix. With primes now denoting next-date data, (1) gives
\[
  h_i+\rho_{e_i}(h_i)=(Fh')_i,\qquad
  \rho_e(x)=\log\big(1+\sum_{\nu=1}^e\exp(-\nu x/e)\big).
\]
The left side as a function of \(h_i\) is strictly increasing from zero to infinity. Within distance one of a reference realization each \(\rho_e\) and its derivatives through any fixed order are \(O(1/X)\), by differentiation and \(e\le b\). Vary the terminal masses linearly from the reference to another sample with displacement vector u of norm \(\|u\|_1\le bX^{-\kappa}\). Solve backwards along this line. A next displacement of norm at most \(1/2\) admits a solution within distance one in each coordinate, by the intermediate value theorem. The inverse derivative bound and the column sums bound the new 1-norm by \((1+C_b/X)\) times the next. Their product over the word is \(1+o(1)\). This proves existence throughout, and strict increase identifies the actual samples at the endpoints.

For each fixed \(k\ge1\), the k-th derivative in the line parameter has 1-norm \(O_{b,k}(\|u\|_1^k)\) at every date. For \(k=1\) use the preceding product estimate. For \(k>1\), differentiating k times leaves \(1+\rho'_e\) times the k-th derivative on the left after moving all lower terms to the right. Every lower term contains a higher derivative of \(\rho_e\) and a product of derivatives whose orders sum to k. By induction the total forcing per step is \(O_{b,k}(\|u\|_1^k/X)\). The terminal derivative is zero, giving the bound by summation. At parameter zero these derivatives are homogeneous polynomials in u of degree k by the same recursion, with coefficients common to all samples. This reasoning concerns one fixed finite k at a time.

Each prime divided by its reference value is the exponential of its mass change divided by its exponent. Its Taylor polynomial through order d is therefore a polynomial in u of total degree at most d with remainder \(O_{b,d}(X^{-\kappa(d+1)})\) at parameter one. Take \(\kappa(d+1)>3b\) and \(M={b+d\choose d}\). The polynomial part of the matrix of normalized columns including 1 has rank at most M. In a minor of size \(2M\) each nonzero term after multilinear expansion by columns uses at least M error columns. The remaining entries are bounded. Undoing the normalization gives a determinant
\[
                 O_{b,d}(X^{2Mb-\kappa(d+1)M})=o(1)
\]
which is integral, hence zero. If there are fewer rows or columns the same rank bound is automatic. The argument requires no relation between starting dates of different realizations.

**Algebraic consequence.** Work over \(\mathbb C\). On the affine span in dimension at most \(R_0=2M\), the prime coordinates are affine functions. Impose all equations (1), using at most \({R_0+b\choose b}\) polynomial equations by taking a basis of their linear span. The sum of degrees of the irreducible components is at most \(D=b^{\binom{R_0+b}b}\), independent of word length. In particular, some irreducible component contains at least a fraction \(1/D\) of the samples. For samples disjoint in primes between samples, every prime coordinate on such a component is nonconstant as soon as it contains two samples.

We use the usual Bézout inequality, with degree summed over distinct irreducible components. One can intersect projective closures successively and discard components at infinity. For a hypersurface of degree d cutting an irreducible variety properly, the projective sections have total degree at most d times the original degree, by the hypersurface section formula with positive multiplicities. A component contained in the hypersurface is kept once. See [Cesaratto, von zur Gathen and Matera §2](https://arxiv.org/pdf/1307.1633#page=3) for the degree conventions. A polynomial of degree m on an irreducible affine curve of degree D thus vanishes identically if it vanishes at more than mD distinct points.

The closure of a linear projection onto a curve has degree at most the degree of the original irreducible variety. A general hyperplane of the target cuts that curve in its degree many distinct points, all in the image since the image is dense and constructible by [Chevalley’s theorem](https://stacks.math.columbia.edu/tag/054K) for this morphism of affine varieties of finite type. A dense constructible subset of an irreducible curve contains a nonempty open subset. The preimage section has at least one component for each such point, and total degree at most the original degree. Likewise on a dimension-r variety V, any r algebraically independent affine functions give a finite extension of their rational function field of degree at most \(\deg V\). Indeed after localizing the target by one nonzero polynomial the coordinate algebra is generated by a primitive element with monic separable equation and invertible discriminant. Choose a primitive linear combination of generators and clear the denominators of the equation and of the generator expressions in its power basis. Independence over the fraction field ensures there are no more relations. The generic fibers then have that many distinct points and are linear sections.

## 4. Controlling all poles at once

On an irreducible component V of dimension at most \(R_0\) and degree at most D carrying samples, let \(P_{ti}\) be its affine prime functions. They are nonzero in \(E=\mathbb C(V)\). For a normalized discrete valuation v of E trivial on \(\mathbb C\), set \(\ell_v(f)=\max(0,-v(f))\) for nonzero f and \(\ell_v(0)=0\). Write
\[
 S_t(v)=\sum_i e_{ti}\ell_v(P_{ti}).
\]
For each row \(e_i\ell_v(P_i)\le\sum_j m_{ij}\ell_v(P'_j)\). If the source has a pole, the highest term of its monic polynomial dominates, and otherwise the left side vanishes. Summation shows \(S_t(v)\) is nondecreasing.

**Simultaneous equality.** There are at most \(J_0=\binom{R_0+b}b\) steps where any of these inequalities is strict for any v. In the space W of restrictions of polynomials of degree at most b in the ambient coordinates put
\[
 V_t^*=\{f\in W:\ell_v(f)\le S_t(v)\ \text{for every v}\}.
\]
These are increasing linear subspaces. For each v the product of the full powers of exactly the coordinates having a pole at v at date t has degree at most b, attains \(S_t(v)\), and meets every other valuation bound, by subadditivity. Thus any strict increase forces a dimension jump. Equal sums give rowwise equality. Delete these exceptional edges and call the intervening intervals exact. This bound is simultaneous even though the witnessing product may depend on v.

We record two elementary field facts. Given a nonconstant affine coordinate g on V, fill it out to a transcendence basis using other affine coordinates and let k be the field generated over \(\mathbb C\) by the other basis elements. Extend the infinity valuation of \(k(g)\) to E and normalize it. This gives a pole on g, trivial valuation on k, and pole order at most D for **every** affine coordinate P. Indeed if P has a pole it is transcendental over k and \([E:k(P)]\le D\) by §3. The ramification index is the pole order and is bounded by that degree. If f and g are independent we may insist that f belongs to k.

For the extension used here, the integral closure of the discrete valuation ring in a finite separable extension is finite, and its localizations over the maximal ideal give the required discrete valuations. Their ramification indices times residue degrees sum to the extension degree. See [Stacks, 09E8](https://stacks.math.columbia.edu/tag/09E8). In particular over \(\mathbb C\) on a curve a nonconstant affine coordinate has at most D poles, each of order at most D and with residue field \(\mathbb C\). A discrete valuation on a finitely generated subfield extends to E up to positive integer scaling, by first adjoining a transcendence basis with the minimum valuation on polynomial coefficients (multiplicative by reduction of unit-content polynomials), then using the finite extension result. Hence exactness descends to the image closure of a coordinate projection retaining the rows in question.

**Two consequences on an exact interval with all coordinates nonconstant.**

1. Choose one valuation as above for each coordinate of the final date. Sum their pole orders to get integer weights \(w_{ti}\). They are positive on the final date and thus everywhere by (1) and exactness. They satisfy
\[
              e_i w_i=\sum_j m_{ij}w'_j,\qquad
              \sum_i e_i w_i=s\le b^2D.                                  \tag{2}
\]
This gives weights even on a disconnected interval.
2. Take the prefix of dates from which at least b disjoint connected segments remain inside the exact interval. Its coordinates **jointly** have transcendence degree at most one. Indeed if two retained coordinates f and g are independent, take v with g a pole and f in the trivially valued field as above. Then \(S_t(v)\) is constant and positive. At least one final prime function has a pole. Every retained vertex reaches it by §2. Along a positive edge a target pole forces a source pole by row equality, a contradiction at f. Transcendence degree at least two would provide an independent pair among the generating coordinates. Therefore any nonempty retained prefix projects to an irreducible curve, with degree bounded by D. The same reachability argument shows that **any** positive total of pole orders on an exact interval gives a pole at every retained vertex.

This version of [SATURATION](SATURATION.md) replaces its mixing estimate by reachability. It also gives (2) without choosing a common generic pencil for partial products.

## 5. A length bound when integer weights exist

We give the details because applying this only to a fixed repeated word would leave the argument incomplete. Fix b and an upper bound S on s in (2). Every rough word admitting (2) has length bounded by a fixed power of H. This is the spacing argument of [cp235](../cp235/SPACING.md).

Give prime i a block of \(e_iw_i\) slots from a common set of s slots. Send \(m_{ij}w'_j\) slots of i to j. Equation (2) and the column sums allow coherent identifications across every date. Let \(B_t\) average over the blocks of date t. In each slot of i put
\[
        x_{tu}=\frac{\log p_i}{w_i},\qquad
        d_{tu}=\frac{\log(U_{e_i}(p_i)/p_i^{e_i})}{e_i w_i}.
\]
Taking logs in (1) gives \(x_t=B_t x_{t+1}-d_t,\ 0<d_{tu}\le 2/X\). We prove the bound for these recurrences even if the final vector is arbitrary in \([0,bH]^s\). Source slots must carry the stated prime data including the specified block sizes. This formulation allows restriction to fewer slots and truncation.

**Averaging.** A string of partitions is connected on slots when the union of its block cliques is connected. This definition uses only source partitions. On real vectors a connected product contracts standard deviation by a factor \(\theta_s<1\) for \(s>1\). Split the initial entries at a largest gap, at least the range divided by \(s-1\). Before the first averaging block meeting both sides, the two sets stay in their original intervals. That block loses at least the squared gap divided by \(2s\) in variance by the contributions of two entries. All other averages are nonexpansive and initial variance is at most squared range. The zero range and one-slot cases are immediate. Applying this to the coordinate unit vectors shows that products containing M disjoint connected strings have row distances in 1-norm at most \(C_s\theta_s^M\). In particular \(C_{S,b}H\) such strings send any vector in \([0,bH]^s\) to diameter at most \(X^{-b-2}\) for a sufficiently large constant. This is the shared-label variance calculation of [cp235 SHARED](../cp235/SHARED.md), proved here by expansion.

**Spacing lemma.** Suppose \(Y_t=B_tY_{t+1}-u_t\) with \(u_t\ge0\). Let \(D_t\) be the sum of \(|Y_{t+1,i}-Y_{t+1,j}|\) over unordered pairs within current blocks and \(J_t=D_t+\|u_t\|_1\). Mark K source dates. At each fix one slot with shift at least \(c>0\) whose source value is within one of \(p-P\) for a prime p and a common real P. If \(\sum_t J_t\le C K\) then K is bounded solely in terms of \(s,c,C\).

The mean increases by at least \(c/s\) at each mark and ranges over length at most \(CK/s\). For fixed A, only \(o(K)\) marks can have diameter at most A. For those marks the mean is within \(A+1\) of a translated prime, each such prime accounting for boundedly many marks. Any interval of length \(O(K)+O(1)\) contains \(o(K)\) primes uniformly. Indeed sieve by a fixed primorial Q, allowing its prime factors separately, and then let Q increase. The surviving proportion \(\varphi(Q)/Q\) tends to zero since its reciprocal dominates longer and longer partial harmonic sums by the finite Euler product.

For \(s=1\) this proves the lemma. Otherwise induct on s. Divide the marks into consecutive groups of L, ignoring a final remainder. Use all steps from the first through the last mark of each group. At least \(K/(2L)-1\) groups cost at most \(2CL\) each. Choose L fixed so \(L/s\) exceeds every smaller-slot bound with constants \(c,2sC\). If one such group is disconnected, a component contains the designated slots of at least \(L/s\) marks. Restrict to it, retaining these marks. The cost condition holds with \(2sC\), contradicting induction. In a connected group the diameter at its first mark is at most \(6sCL\). Each slot changes by at most \(J_t\) at step t, and two slots in one block differ by at most \(D_t\) at the next date. Pull back to the beginning and add along a path of at most \(s-1\) edges. This gives a positive proportion of marks with bounded diameter, proving the lemma.

For use below, put \(F(Y)=\sum_{i<j}|Y_i-Y_j|\). Interblock contributions cannot increase on averaging by convexity, and within-block contributions disappear. Thus
\[
           \sum_t D_t\le F(Y_{\rm end})-F(Y_{\rm start})
                         +(s-1)\sum_t\|u_t\|_1.                           \tag{3}
\]

**Application.** Induct on the number s of slots and the number k of allowed weights in a subset of \(\{1,\ldots,S\}\). Put
\[
 D(s,0)=D(0,k)=0,\qquad
 D(s,k)=D(s,k-1)+D(s-1,k)+2 .
\]
This local notation for exponents is unrelated to the degree bound D in §3. For \(s,k\ge1\) no string of \(N=\lceil H^{D(s,k)}\rceil\) steps exists at sufficiently large X. We only consider nonempty sets of slots. Longer strings can be truncated. Let m be the minimum allowed weight and mark the K dates having a weight-m slot. Runs avoiding m have length less than \(\lceil H^{D(s,k-1)}\rceil\), vacuously when \(k=1\). Hence \(K\gg H^{D(s-1,k)+2}\). Every segment of \(\lceil H^{D(s-1,k)}\rceil\) steps is connected on slots, by restricting to a smaller component otherwise, using monotonicity of the exponents. For one slot connectivity is automatic.

Split the string in thirds by **number of marks**. The second and third pieces each contain \(\gg H^2\) disjoint connected strings. Set \(a=\bar x_0,\ P=\exp(ma)\le X^b\). Throughout the first two pieces, including the start of the third,
\[
                    x_{tu}=a+O_{S,b}(N/X).
\]
Indeed the entire third piece contracts the unshifted terminal vector to diameter at most \(X^{-b-2}\). Shifts change each entry by at most \(2N/X\) and the mean moves by at most this much. At a marked slot this forces \(P\ge X/2\). All source primes in these two pieces are \(P^{w/m}(1+O_{S,b}(N/X))\).

Now set \(Y=mP(x-a\mathbf1),\ u=mP d\). At a marked slot of weight m the shift is \((1+o(1))/e\), and at any heavier slot it is \(O_S(X^{-1/S})\), since \(\log(U_e(p)/p^e)=1/p+O(p^{-2})\). The shift sum over both pieces is \(O_S(K)\). Use contraction **again**, this time from the start of the third piece through the second. At and before the end of the first piece the unshifted scaled diameter is at most \(mP X^{-b-2}\) and the scaled shifts cost \(O_S(K)\). The scaled mean starts at zero and moves by \(O_S(K)\). Hence \(Y=O_S(K)\) there even when \(P\gg X\).

In the first piece, at every weight-m slot,
\[
                 p=P\exp(Y_{tu}/P)=P+Y_{tu}+O_S(K^2/P)=P+Y_{tu}+o(1).
\]
The spacing lemma applies with \(c=1/(2S)\), using (3) and the final diameter bound for this piece. Its number of marks is comparable to K, which tends to infinity, a contradiction. This completes the induction.

**Single-word corollary.** For fixed \(b,\xi>0\), there is A such that no one word of length \(\lceil H^A\rceil\) has \(X^\xi\) rough samples disjoint in primes between samples. Fix a numbering and group by boxes of mesh \(X^{-\kappa}\) on terminal log primes, with \(b\kappa<\xi/4\). There are at most \(X^{b\kappa+o(1)}\) boxes. The largest group yields a component as in §3 carrying at least \(X^{\xi/2}\) samples for large X. The bounded number of cuts in §4 leaves intervals with (2) and \(s\le b^2D\). The sum of their lengths and the cut edges is bounded by a fixed power of H. All constants here precede the choice of A because §3 works up to length \(X^{1/8}\), eventually above any fixed power of H. Choose A strictly larger than the resulting exponent.

## 6. Counting identifications between two curves

Fix \(A,\eta>0\). All lengths in §§6–8 are at most \(L=\lceil H^A\rceil\). All bounds on dimensions and degrees are fixed, but curves may vary with X.

Fix two irreducible affine complex curves \(C_-,C_+\) in their affine spans, of bounded degree and dimension. Fix ordered lists of nonconstant affine functions and their exponents giving an initial date on \(C_-\) and a final date on \(C_+\). Denote the products of the indicated powers by \(A_-,A_+\). Fix a positive length l. Consider middle words of that length represented as follows.

* An isomorphism \(\phi:C_+\to C_-\) is the restriction of an affine isomorphism of spans. The initial list is pulled back by \(\phi\). All intermediate lists are nonconstant affine functions on \(C_+\). All equations (1) hold identically there.
* Each candidate has at least \(X^\eta\) distinct points on \(C_+\) giving actual rough samples. The ambient coordinates on \(C_+\) take integer values there. In §8 we take an affine coordinate basis from the prime arrays of a fixed terminal block.
* Fix a pole v of a fixed final coordinate f. All middle functions including both boundary lists have poles at v for every candidate.

We claim there are \(X^{o(1)}\) maps, uniformly in these data. Fix a common degree bound D. At v use a parameter z with \(f=z^{-d}\), d its pole order. In the completed valuation ring one can take a d-th root of the unit of \(1/f\) recursively, since the residue field is \(\mathbb C\) and the characteristic is zero. Write \(P=\lambda z^{-w}(1+O(z))\) for each prime function. All expansions are formal, \(1\le w\le D\).

**Arithmetic of the leading coefficients.** The degree of each \(\lambda\) over \(\mathbb Q\) is bounded and its absolute logarithmic Weil height is \(O(H)\). Indeed f and P have a relation of bidegrees at most D, since the degrees over \(\mathbb C(f)\) and \(\mathbb C(P)\) of the field generated by both are at most D by §3. The irreducible bivariate relation has exactly these bounds by Gauss's lemma. Evaluate the columns \(f^iP^j,\ 0\le i,j\le D\), at the samples. They are integral of size at most \(X^{2bD}\). A nonzero kernel vector with integer entries of size \(X^{O(1)}\) exists by taking a maximal independent column set, one dependent column and solving by minors. Its polynomial vanishes identically on the curve by the \(2D^2\) zero bound. The terms of maximal \(di+wj\) give a nonzero polynomial in \(\lambda\) since their j's are distinct. This bounds the degree, and the height bound follows by bounding conjugates and multiplying by the leading integer coefficient to obtain an algebraic integer.

Use the rational vector space \(G=\overline{\mathbb Q}^{\,*}/\mu_\infty\) in additive notation, normed by logarithmic Weil height. The triangle inequality and rational homogeneity follow from the place formula and product formula, see [Allcock and Vaaler §1](https://arxiv.org/pdf/0808.1038#page=2). At bounded algebraic degree, nonzero classes have norm bounded below by a positive constant. Indeed degree and height bounds bound all primitive minimal polynomial coefficients by the elementary symmetric functions and the Mahler measure, giving finiteness. Height zero gives torsion by applying finiteness to all powers. No bounded degree for a joint number field is used.

**Counting changes.** The top terms of (1) give
\[
             e_i w_i=\sum_j m_{ij}w'_j,\qquad
             \lambda_i^{e_i}=\prod_j(\lambda'_j)^{m_{ij}}.
\]
Make the common slots of §5, fixing the final ordering first and assigning slots backwards. Their number \(s=\sum_i e_i w_i\le bD\) is fixed by the final list. Put \(x_{tu}=[\lambda_i]/w_i\) in each slot of i. Then \(x_t=B_t x_{t+1}\) exactly in G. Distinct values at one date have distance at least a fixed c, since a quotient of the two corresponding roots of orders at most D has bounded degree. Each entry has norm \(O(H)\).

The product estimate of §5 and the triangle inequality give diameter \(O_s(H\theta_s^M)\) after M disjoint connected strings in backward order, with constants also depending on the degree bounds. For \(M=\lceil C(1+\log H)\rceil\) this is less than c with C large. At such a date all entries coincide and all earlier averages leave the vector fixed. There are at most \(O_s((1+\log H)^s)\) steps with \(x_t\ne x_{t+1}\) in fixed slot names. To prove it induct on s, with zero changes on one slot. Peel shortest connected suffixes from the right until M are removed or the remainder is disconnected. Each peeled piece without its leftmost step is disconnected or empty. Each disconnected piece, including any such remainder, splits into at most s systems of fewer slots to which induction applies. Charge one extra step per peeled piece. If M were removed, the entire prefix left over has no changes. This proves the bound.

It suffices to record the positions and partitions of the changing steps, since the final vector is known. The number of records is at most
\[
          \exp\!\big(O((1+\log H)^s\log(2+L))\big)=X^{o(1)}.
\]
Each record contains only \(O((1+\log H)^s)\) different classes of entries. At a simple pole \(w=1\), each class permits boundedly many actual leading coefficients because their pairwise quotients are roots of unity of bounded degree. Record their multiplicities from zero to \(bl\). It follows that there are \(X^{o(1)}\) possible values of
\[
                       J=\sum_{t<l}\ \sum_{i:w_{ti}=1}\lambda_{ti}^{-1}.
\]
This counts an unordered sum and needs no bound on the number of ways to place individual roots of unity along the word.

**Determination of the map.** In the common parameter z, telescoping the row identities gives
\[
         \frac{A_+}{A_-\circ\phi}
          =\prod_{t<l}\prod_i(1+P_{ti}^{-1}+\cdots+P_{ti}^{-e_{ti}})
          =1+Jz+O(z^2).
\]
The image place is a pole of \(A_-\), one of at most bD choices by §4. At such a place fix a parameter u and write \(A_-=a u^{-s}(1+r u+O(u^2))\), since the total pole order must be s. Write \(u\circ\phi=c z(1+h z+O(z^2))\). The first coefficient of \(A_+\) gives \(a c^{-s}\) and thus at most s choices of c. Its first relative correction is \(rc-sh+J\), fixing h once J and c are known.

Two maps with these same data coincide. Composing with the inverse gives an automorphism of \(C_+\) fixing v and acting on z by \(z+O(z^3)\). Its pullback is locally finite on the affine coordinate ring, since restrictions of polynomials of degree at most any fixed bound form a finite dimensional invariant space. If its first difference from z is \(c_k z^k,\ k\ge3\), the pullback minus identity sends a series of nonzero order m to one of order \(m+k-1\), with leading coefficient multiplied by \(m c_k\). A coordinate-ring element of order not divisible by \(k-1\) would give iterates of strictly increasing distinct orders never hitting zero. These are linearly independent, impossible. Such an element must exist because fractions of this ring form the field and its normalized value group is \(\mathbb Z\). Identity on the completed field implies identity on the original field. This proves the map count.

## 7. Recovering the transfers from one map

The real points of the fixed terminal curve in its bounded-dimensional affine coordinates have boundedly many connected components. Here are details ensuring uniformity. A curve of degree D in affine dimension r is set-theoretically defined by equations of degree at most D. For \(r\ge3\), to separate a point off the projective closure take a codimension-two linear space through that point disjoint from the curve. First cut the curve to finitely many points by a hyperplane through the chosen point, then avoid the finite set with another. Project to a plane with a codimension-three center in this space missing the point. The projection is regular on the curve and its closed image misses the projected point. The image is a point or a plane curve of degree at most D by the linear-section argument of §3. Pull back a separating equation. Dimensions one and two are immediate. Dehomogenize, take a basis of the equation space and use real and imaginary parts on real points. [Milnor, Theorem 2](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Milnor1.pdf#page=1) bounds the sum of the Betti numbers by \(D(2D-1)^{r-1}\), in particular bounding the number of connected components. Equivalently we only need to distinguish the simultaneous signs of the finitely many output functions over all candidates under comparison. These signs partition the real locus into open-and-closed subsets. Their nonempty indicators are independent in degree-zero cohomology, giving the same upper bound.

Select for each candidate a component carrying at least a fixed fraction of its samples. Fix this choice and one map. Each P is a rational affine function in the terminal embedding coordinates. Indeed its own samples span the affine space, as a proper hyperplane contains at most D points of the curve. Solving on an affine basis of integer points with integral P-values gives rational coefficients. All output functions are nonzero everywhere on the real curve. Each occurs to a positive power in a row, and for even e the polynomial \(1+x+\cdots+x^e\) is strictly positive on \(\mathbb R\), including at \(x=1\). Every output function is therefore positive on the chosen component by its own samples.

Evaluate the functions of one candidate on another's actual samples in this component. They are rational. The final values are common integers. By backward induction in (1), all the preceding values are integers as well, since a rational root of a monic integer polynomial is integral. Primality at the competing samples has not been assumed.

Compare two candidates A and B. Their initial lists agree identically including full exponents. Suppose this holds at some date up to a fixed permutation. At A's samples the product of the next B outputs with full powers is the same as for A by multiplying the rows. Each B output y is a positive divisor, hence a monomial in the actual next A primes q with nonnegative exponents of sum at most b. Among a bounded number of possibilities one occurs on more than \(bD\) points, so \(y=\prod_i q_i^{\beta_i}\) identically by §3. Nonconstancy rules out the empty monomial. Reverse the roles using B's samples. Composing both monomial descriptions and evaluating on an actual sample gives the identity exponent matrix by unique factorization, in both orders. Two nonnegative integral matrices inverse on both sides must be permutation matrices. Indeed they give inverse bijections of the additive monoids of nonnegative exponent vectors and preserve their indecomposable nonzero elements, precisely the unit vectors. Unique factorization in each row at A's samples now identifies the transfer matrices and their column sums. This propagates a coherent matching to the end. So for each fixed map and component there is at most one unlabelled middle word, with only boundedly many choices of boundary identifications.

## 8. How many words can have many samples?

For fixed integer \(b\ge2\) and fixed \(A,\xi>0\) the number of unlabelled words of length at most \(\lceil H^A\rceil\), each having at least \(X^\xi\) rough samples with pairwise disjoint prime sets **within that word**, is \(X^{o(1)}\). Samples for different words may overlap. We prove this by induction on maximum width w, for all fixed positive exponents \(\xi\) at each width. Width zero is empty.

**Few connected segments.** At width w disconnected words have subpower count by the induction hypothesis applied to each component, with at most b components. Their lengths agree and the components are combined by disjoint union, with no per-date ordering needed. A word with at most any fixed number of step-disjoint connected segments also costs \(X^{o(1)}\) choices. Peel shortest connected prefixes of positive length, sharing boundary dates. Each such prefix minus the last step is disconnected or one date. The last step and its identification cost a bounded factor. When peeling ends the remainder is disconnected or one date. The same proof works backwards for suffixes. Throughout the proof a bounded number of cuts and joins costs \(X^{o(1)}\), since lengths and cut locations have only \(O(1+H^A)\) choices and each join has bounded cost.

**Pass to curves.** Suppose the count is at least a fixed positive power of X on a sequence. For each word choose a coherent numbering and a largest terminal log box as in §5 with \(b\kappa<\xi/4\). On a component of §3 carrying at least \(X^{\xi/2}\) samples apply §4. Cut at the bounded number of exceptional edges. In each exact interval retain the dates from which b connected segments remain. The omitted suffix starting at the first excluded date has fewer than b connected segments. Allow one joining edge. If all dates were excluded the entire interval has this small count of segments. Every nonempty retained portion projects to an irreducible curve of bounded degree and dimension, and exactness descends. Each still has the chosen disjoint samples, which are distinct on projection since at least one date is kept.

Consider now the class of words of width at most w and length at most L having \(X^{\xi/3}\) or more disjoint samples on an irreducible curve in array coordinates of degree at most D and affine dimension at most \(R_0\), with (1) and exactness for every discrete valuation. Every coordinate varies. These conditions descend under projection to any nonempty contiguous subword by §§3–4. The preceding bounded decomposition shows the class has at least a fixed positive power of X many words along a subsequence. Otherwise all the original words would have subpower count. Define the rank of a representation to be the dimension of the linear span of 1 and all prime coordinate functions on the curve. Choose the smallest r for which representations of rank r occur for at least \(X^\gamma\) distinct words, for some \(\gamma>0\) along a subsequence. Fix one such representation per word. All words admitting smaller rank in this class have subpower count by minimality. Rank and width are separate inductions. The lower width induction is available with exponent \(\xi/3\).

**Fix end words.** Choose \(\rho>0\) with \(2b\rho<\min(\gamma/4,\xi/12)\). The dimension and degree bounds \(R',D'\) in §3 for mesh \(X^{-\rho}\) are now fixed. Choose a fixed integer \(J_1>\binom{R'+b}b\).

From the left take a shortest prefix block of rank r on the chosen curve. It may be a single date. If longer, removing its last step yields a lower rank subword, hence there are only subpower choices for this block. Attach a padding to its right by peeling b shortest connected prefixes successively. Each costs subpower by the disconnected-piece argument (remove the last edge). Repeat until there are \(J_1\) groups of block followed by padding. From the right of the still unused part take b shortest connected suffixes successively as padding, **then** take a shortest full rank suffix of the remaining part as block. Repeat \(J_1\) times. In forward order both constructions put the padding on the right of its own block. Neighboring pieces share boundary dates and no steps.

If a required rank block is unavailable the remainder has smaller rank. If a required connected piece is unavailable the remainder is disconnected or a single date. In either failure case the entire word is specified by boundedly many subpower choices. Discard these words. There are only subpower choices of both ends with marked boundaries, and of the total length. Fix these, retaining \(X^{\gamma-o(1)}\) words or more. Use common coherent numberings on the ends, allowing bounded choices when the ends touch. For clarity, relabelling a fixed end acts by a coordinate permutation on that end, so ranks and equations are preserved. If both ends meet at a date, handle the at most \(b!\) identifications separately.

**Fix common curves.** In each of the remaining words group the samples by the pair of terminal log boxes of its two fixed ends, of side \(X^{-\rho}\). There are at most \(X^{2b\rho+o(1)}\) such pairs. Take a most populated pair within each word and then a common pair across words. At least \(X^{\gamma/2}\) words retain at least \(X^{\xi/5}\) samples apiece. This uses only two boxes per sample, regardless of how many blocks were chosen.

Apply §3 to the combined sample arrays on each end separately. On each side the ordered word and terminal box agree across the entire collection. The resulting varieties have at most \(D'\) components each. Select a component pair containing a fraction at least \(1/(D')^2\) of the samples of each word, then fix the same pair for a fraction at least \(1/(D')^2\) of the words. Here sample counts can include repeats across words. Within each surviving word the \(X^{\xi/6}\) or more samples are still disjoint. Thus every coordinate varies on the selected components.

On each end at least one whole block with its padding is exact on the common component by the choice of \(J_1\). The block projects onto a curve in the sense of image closure by §4, since its padding supplies b connected segments. Call the two fixed curves \(C_-,C_+\). Each individual word curve projects onto precisely these curves in the respective block coordinates. Its projected curves have bounded degrees and share at least \(X^{\xi/6}\) distinct points with the respective common curves. Distinct irreducible curves cannot do this by Bézout (or use the separating equations of §7). Both projections of the individual curve are affine isomorphisms on spans, since each block has full rank r. Concretely, all omitted coordinate functions are affine combinations of the block coordinates. The projections therefore have closed images and affine inverses on the curves.

Use the middle between the first dates of the two selected blocks. It has positive length because the left block is followed by a nonempty padding. The outside parts are fixed. On the right curve choose as embedding coordinates a basis of affine coordinates from the right block, and choose one pole of a prime function at its first date. Pulling back through the affine inverse gives a valuation on each individual word curve. On that curve **the whole word** is exact. Its total at this valuation is positive. Every middle date, including the final one, has at least b connected segments remaining because of the right padding. Hence all middle functions have poles there by §4. The bounds of §§6–7 apply with \(\eta=\xi/6\), taking the larger degree bound if necessary. There are subpower many possible middle words. Boundedly many endpoint identifications recover all the full words, contradicting the surviving positive power. This proves the count.

## 9. Conclusion

Suppose the rough interval bound fails, and take \(w,\delta\) as in §2. Fix \(\xi=\delta/4\), then choose A by the single-word corollary in §5. Select at least \(X^{\delta-o(1)}\) disjoint-in-primes sample windows of length \(L=\lceil H^A\rceil\) from the one orbit. Form their tree of unlabelled prefixes, rooted above the one-date descriptions. A prefix class has a unique parent by truncation and boundedly many children, because one edge and the matching at a single layer determine an extension. Each node counts sample windows passing through it, retaining multiplicities.

Stop each sample at its first node with count below \(X^{\delta/2}\). Such a node exists by §5 by the time the prefix has L steps. The distinct stopping nodes partition the samples and each holds fewer than \(X^{\delta/2}\), so there are at least \(X^{\delta/2-o(1)}\) of them. Bounded branching gives as many distinct parents up to a constant. Discard the virtual root. Every such parent represents a distinct word of length at most L with at least \(X^{\delta/2}\) samples disjoint in primes within that word. The parents need not form an antichain. This contradicts §8, even with the smaller exponent \(\xi\).

Thus the rough interval bound, the window assertion and the stated uniform polynomial domination follow. The proof uses full consecutive orbits. No statement about a fixed finite obstruction at all heights, exponential growth, or the limit in Erdős #410 is deduced.
