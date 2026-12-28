# Cp240. Real inverse branches in a stationary sequence of integral curves

Unconditional paper proof, solo, audit pending. No Lean work. The logarithm is natural. Write $\Omega$ for the number of prime factors with multiplicity, $\omega$ for the number of distinct primes, and $U_e(x)=\sum_{i=0}^e x^i$. Use the inclusive divisor sum throughout.

## 1. Claim

Take arbitrarily long consecutive intervals $I_j$ on actual orbits from integers above one, even with changing starting values. Assume the mean of $\log(\sigma(a)/a)$ over the interval tends to zero. Order the distinct primes increasingly at each date.

If the distributions of $\Omega(a)$ on the intervals are tight, the proportion of dates with a given number $w$ of distinct primes whose ordered tuple belongs to any fixed algebraic curve over $\mathbb Q$ in $\mathbb A^w$ tends to zero. This includes $w=1$. Tightness means $\lim_{K\to\infty}\limsup_j \Pr_{I_j}(\Omega>K)=0$. The same conclusion holds for any finite list of curves and any orderings, by taking permutations.

More precisely, in any stationary subsequential law below, the event that a date has finite $\Omega$ and lies on a fixed curve has zero intersection, up to null sets, with the event that every date of the past has finite $\Omega$. We use neither bounded support of the law nor a bound on the degrees of the curves arising from increasingly long windows. For a fixed seed, failure of the positive lower exponential rate supplies such intervals by taking prefixes. The conclusion alone leaves open both escape of $\Omega$ and algebraic dimension at least two.

## 2. What is retained

Choose an origin uniformly from $I_j$. Record at each integer offset the integer $\Omega$ in its one-point compactification, the ordered list of full exponents, and the complete transfer matrices
\[
 U_{e_{ti}}(p_{ti})=\prod_j p_{t+1,j}^{m_{tij}},\qquad \sum_i m_{tij}=e_{t+1,j}.
\]
Use padded arrays of nonnegative integers in the same compactification. Record also truth bits for all rational polynomial equalities on all finite lists of prime coordinates, using dummy values at missing indices and outside the sample. The orderings are consistent on overlaps. This is a compact metrizable product, and any weak subsequential limit is shift invariant by the two boundary errors. A finite value of $\Omega$ fixes a finite range of shapes. Each bounded prime has vanishing frequency by its fixed positive gain. Even dates and odd nonsquares have vanishing frequency by parity, allowing one boundary date. See [cp239 R2](../cp239_draft/RESIDENCE.md). Thus at all dates with finite $\Omega$, the tuple is nonempty, the exponents are even, and on windows with finite $\Omega$ all the displayed identities hold in the recorded equality type.

For almost every path each finite cylinder specifying finitely many true or false equality tests and finite shapes around it is realizable by actual samples with all the occupied primes in that window arbitrarily large. Indeed the countably many basic clopen cylinders of probability zero can be removed, and each positive-probability cylinder meets each fixed roughness test eventually. Diagonalize to realize the whole type in the sense of eventual truth for each fixed test. In particular on a finite window of finite shapes the true polynomials form a prime ideal over $\mathbb Q$ by evaluation on this sequence. Its zeros define an irreducible locus with Zariski dense integral samples by finite generation and eventual failure of every test outside the ideal. Each prime coordinate is nonconstant. Restriction to subwindows gives dominant projections by contraction of ideals. Dimension and the exact ideal are measurable since the ideals are countable in number and defined by countably many bits.

The event of having no infinite $\Omega$ at times $t\le 0$ agrees almost surely with the invariant event of having no infinite $\Omega$ anywhere. Otherwise some finite date would be the first infinite one, which has probability zero by stationarity. Restrict to this invariant part. The dimension of a single-date locus is nondecreasing in time because every earlier coordinate is integral over the next coordinate ring by the monic rows. Its distribution is stationary, so it is a.s. constant along a path (test all integer thresholds). Restrict further to the invariant part with dimension one. Every finite window now has dimension one, again by integrality over its last date. It suffices to rule out a probability law on this part.

## 3. Integral curves and their maps

For a finite interval $I$ let $C_I$ be the smooth projective model of its locus. It is geometrically irreducible, since a dense set of rational points on a characteristic-zero irreducible curve meets the smooth locus and conjugate distinct geometric components can meet only at finitely many points. The model has real points. By [Alvanos, Bilu and Poulakis, Theorem 1.2](https://arxiv.org/pdf/0907.2097#page=2), applied over $\mathbb Q$ to the affine array with its infinitely many integral points, the genus is zero, with either one point at infinity or two conjugate real points at infinity over a real quadratic field. Here infinity is the union of the pole sets of the coordinate functions. Every coordinate has a pole and is rational over $\mathbb Q$, hence has the entire infinity set as its poles, with equal orders in the two-point case. A projection $C_I\to C_J$ for a subinterval $J$ is a nonconstant morphism of smooth projective curves. The inverse image of the infinity set is exactly the infinity set, by taking any shared coordinate.

On a single-pole model choose a real polynomial parameter with pole at infinity. The coordinates and all maps between these models are polynomials. On a two-pole model choose a real parameter with poles of the array at $0,\infty$. Maps between two such models have the form $z\mapsto c z^k$ for $c\in\mathbb R^\times$, $0\ne k\in\mathbb Z$, by their zero and pole sets. In particular each component of $\mathbb R^\times$ maps onto a component.

On each model every coordinate after the first date is nonzero at every real finite point by the incoming row identity and $U_e(x)>0$ for real $x$ and even $e$. Thus it is positive on the component with the positive samples. In the single-pole case this is the whole real affine line. Put $A_t=\prod_i p_{ti}^{e_{ti}}$ as a function. Wherever the inputs at date $t$ are positive,
\[
 A_{t+1}=\prod_i U_{e_{ti}}(p_{ti})\ \ge\ \prod_i(1+p_{ti}^{e_{ti}})\ \ge\ 1+A_t .
\]
Consequently a lift of a fixed finite terminal point through $r$ preceding steps on a component with these signs forces $A_{\rm terminal}\ge r-1$. The first step is discarded so no sign at the initial date is needed.

If a two-pole block occurs, use it as the fixed terminal block and extend arbitrarily far to the left. All these extensions have two poles. Fix one finite point in each of the terminal block's two real affine components. Each extension has a component with positive samples, and that component maps onto one of the two components. The value of $A_{\rm terminal}$ is thus bounded by the larger of two fixed values, a contradiction. This works path by path. Hence all remaining blocks have a single pole.

## 4. A fold forces a strictly increasing sequence of integers into the past

For a one-pole block $I$ let $S_I=\sum_i e_{ti}\deg_I p_{ti}$ for any date in $I$. It is positive and independent of the date by the row identities and the column sums. For $J\subset I$,
\[
 S_I=\deg(C_I\to C_J)\,S_J .
\]
Write $s_t=S_{\{t\}}$. Fix any terminal time $b$ and consider the projection deleting the first date from $[t,b]$ for $t<b$.

If this projection has even degree, at least one first-date coordinate on $C_{[t,b]}$ has odd degree. Otherwise all first-date coordinates are positive near both real ends, since they have even degree and are positive on an unbounded sequence of samples. All later coordinates are already positive. The even-degree projection polynomial takes the same value at two distinct parameters arbitrarily far out on opposite ends. The later tuples then agree. Each first label is uniquely determined by the next tuple among positive reals since $U_e$ is strictly increasing there. This gives the same affine array at distinct parameters for infinitely many fibers, impossible since normalization is one-to-one away from finitely many points.

If such an odd-degree first coordinate occurs, adding the preceding date makes that coordinate positive on the whole real line, hence of even degree. The new projection deleting the preceding date must therefore have even degree. Induction backwards shows that for every $u\le t$ the first date of $[u,b]$ has an odd-degree coordinate and the projection deleting it has even degree. In particular the projection $C_{[u,b]}\to C_{\{u\}}$ has odd degree, since its degree divides the odd coordinate degree. Hence
\[
 v_2(s_u)=v_2(S_{[u,b]})\ \ge\ 1+v_2(S_{[u+1,b]})\ \ge\ 1+v_2(s_{u+1}).
\]
A stationary sequence of finite nonnegative integers cannot tend to infinity into the past with positive probability. For each $K$ this event has probability at most $\Pr(v_2(s_0)>K)$ by Fatou's lemma, and then let $K$ increase. Taking the countable union over $t,b$ excludes all even projections almost surely.

Every projection deleting a first date therefore has odd degree and maps the real affine line onto the real affine line. Fix any finite real point of $C_{\{0\}}$. It lifts to every $C_{[-r,0]}$, contradicting the estimate $A_0\ge r-1$ there. This proves the claim.

## 5. Scope and checks

This argument uses the positive inverse of the complete rows, as in [cp238 real recovery](../../../paper/cp238/real.tex), with a new use of real surjectivity and the two-adic order of the total degree. No sample count or common curve over different words is required. The finite data are taken from a stationary equality law. A particular path need not itself have positive probability. The argument only uses the integral curve theorem on one fixed window at a time.

The one-variable identity $U_2(x)=x^2+x+1$ illustrates an even projection with a negative branch. Dropping the first sign restriction is essential. Iterating a polynomial inverse such as $x\mapsto x^2+1$ can sustain repeated folds on short windows, but lacks conservation of $S_I$ at constant full exponents. Leka's finite pair has no stationary past. Symbolic matrices as in [cp235 SWITCH](../cp235/SWITCH.md) supply neither Zariski dense integral points nor exact polynomial identities. The higher-dimensional case lacks the single real parameter and the two-pole classification. Width or exponent tightness has not been inferred from cp238.

