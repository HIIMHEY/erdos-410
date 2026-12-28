# A proof using only the externally checked abc statements

Solo Solver, 14 December 2026. This replaces the two uses of the general height inequality in MOVING.md §§1–2 (local archive) with two narrower results. It gives all the arithmetic conclusions of that file. It also gives the more general statement in §4 below. The steps after the external inputs are paper proofs.

## 1. The external statements and their status

I checked the source of the [classical abc challenge](https://github.com/openai/math/blob/0a7d702ba75d/lean/ComparatorChallenges/ClassicalABC.lean#L42-L53) and the [sharp higher abc challenge](https://github.com/openai/math/blob/0a7d702ba75d/lean/ComparatorChallenges/SharpHigherABC.lean#L29-L59) at the commit used in [Andrew Sutherland's MIT report](https://math.mit.edu/~drew/abc/). The challenge statements in that report and these two source files agree for the declarations used here. The report records that ClassicalABC, EffectiveABC and SharpHigherABC passed all its checks, including both Comparators. It also records a failure in both Comparators for MinimalFourTermException due to a difference between proofs of an auxiliary type-class proposition. No computation or minimality of an exceptional set is used here. The report identifies Lean 4.34.1 and Mathlib d13f23b7. It covers the standard axioms and two kernel replays of 1,189 modules. This is external verification of those challenge statements. I did not repeat that replay in the local #410 installation.

Use the ordinary integer bound A of RELEASE.md (local archive). For the second input, specialize OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc to \(n=3,\ b=1,\ u=1\), both fields \(\mathbb Q\). The ratio field has relative degree one. The relative ramification term is zero and the base cost is one. We obtain for each \(\epsilon>0\) a nonzero homogeneous polynomial \(P\in\mathbb Q[T_0,T_1,T_2]\) and a constant \(C\). At a primitive nonzero-entry integer tuple summing to zero, with first entry one and \(P\) nonvanishing on its first three entries, we have
\[
       \log\max_i |a_i|\le (1+\epsilon)
                 \log\operatorname{rad}\left(\left|\prod_i a_i\right|\right)+C.       \tag{1}
\]
Indeed at each finite place the coordinate 1 has order zero. The radical test in the declaration asks whether the coordinate orders differ, hence counts exactly a prime dividing the product, once. The projective height has no finite part and the degree normalization is one. A bound for all nondegenerate four-term sums without the polynomial exception would be stronger than the statement we use.

## 2. A dominant four-term parametrization

For integers \(x,y>1\) use the tuple
\[
                 (1,\ x-1,\ x(y-1),\ -xy).
\]
It sums to zero and has maximum absolute entry \(xy\). Its product has radical \(\operatorname{rad}(xy(x-1)(y-1))\). The polynomial
\[
                         P(1,X-1,X(Y-1))
\]
is **not identically zero**. Homogeneity makes dehomogenization at the first coordinate injective in each degree. The next substitution has a rational inverse \(X=1+T_1,\ Y=1+T_2/(1+T_1)\). No arithmetic point with \(x>1\) requires division by zero. This dimension check is necessary. An extra term could place a superficially similar parametrization entirely in an exceptional hypersurface.

Consequently outside a fixed algebraic curve, writing \(H=\log(xy)\),
\[
 \begin{split}
 H/(1+\epsilon)
    &\le \log\operatorname{rad}(xy)+\log\operatorname{lcm}(x-1,y-1)+O_\epsilon(1),\\
 \log\gcd(x-1,y-1)
    &\le \log\operatorname{rad}(xy)+\epsilon H+O_\epsilon(1).
 \end{split}                                                         \tag{2}
\]
The expression uses the lcm because the prime set of the product of the two differences is its prime set. The last display is valid even for powers sharing factors to high multiplicity.

## 3. Removing exceptional curves by classical abc

Here is the marked-curve step in detail. This is the Belyi argument used in the implication from abc to the radicalized inequality for curves. Compare [van Frankenhuijsen (2007)](https://www.sciencedirect.com/science/article/pii/S0022314X07000753) and [Vojta's lectures, §31, Theorem 31.1 and Proposition 31.2](https://math.berkeley.edu/~vojta/cime/cime.pdf#page=107).

Suppose an infinite sequence of coprime \(x,y>1\) with both tending to infinity and \(\log\operatorname{rad}(xy)=o(H)\) lies on a fixed proper algebraic subset of the affine plane. As in MOVING.md §2 (local archive), restrict to a fixed curve, lift to its smooth projective normalization \(C\) over \(\mathbb Q\), and take the reduced set \(B\) of zeros and poles of the coordinate functions. Write \(N(B,Q)\) for the log product of distinct primes at which the rational point \(Q\) meets this set. Work outside finitely many bad places throughout. Then \(N(B,Q)\le\log\operatorname{rad}(xy)+O(1)=o(H)\).

Choose a finite Belyi map \(f:C\to\mathbb P^1\) over \(\mathbb Q\) carrying \(B\) into \(0,1,\infty\), unramified elsewhere on the target. The reduced inverse image \(B'\) of these three marks contains \(B\). By Riemann–Hurwitz,
\[
                  K_C+B'\sim f^*(K_{\mathbb P^1}+[0]+[1]+[\infty]).
\]
The right side has height \(h(f(Q))+O(1)\). For \(f(Q)=u/v\) in lowest terms, \(N(B',Q)=\log\operatorname{rad}(|uv(u-v)|)+O(1)\). This follows by extending the fixed morphism and its marked fibers outside a finite set of primes. The three absolute values \(|u|,|v|,|u-v|\) form a coprime abc triple in some order. Discard the finite preimages of the marks. Applying A, and using \(N(B'-B,Q)\le h_{B'-B}(Q)+O(1)\) for this effective divisor, gives
\[
      h_{K_C+B}(Q)\le N(B,Q)+\delta h(f(Q))+O_\delta(1) .             \tag{3}
\]
For the inequality on the effective divisor, the untruncated sum of nonarchimedean local heights dominates the count outside the fixed bad places. The remaining local heights are bounded below on the complement of its support.

If \(\deg(K_C+B)>0\), its height dominates positive multiples of both \(H\) and \(h(f(Q))\) up to constants. This follows by subtracting the respective pullback divisors from sufficiently large multiples of \(K_C+B\) on the curve. Take \(\delta\) small enough and fixed in (3). This contradicts \(N(B,Q)=o(H)\). The remaining case is genus zero with two marks. The two functions are multiplicatively dependent modulo constants. A fixed \(x^a y^b\) with \(ab\ne0\) cannot be constant on these coprime pairs, since the absolute numerator or denominator in reduced form is at least \(x^{|a|}\). This also treats moving composite bases.

## 4. Result and limits

With the two externally checked abc inputs we have proved on paper
\[
 \boxed{\quad (x,y)=1,\quad H=\log(xy)\to\infty,\quad
     \log\operatorname{rad}(xy)=o(H)\quad\Longrightarrow\quad
     \log\gcd(x-1,y-1)=o(H).\quad}                                    \tag{4}
\]
Indeed failure gives a subsequence with both \(\log x,\log y\) at least a fixed positive fraction of \(H\). At a fixed sufficiently small tolerance (2) forces that subsequence into one fixed proper exceptional set, ruled out by §3. This proves (1) of MOVING.md by taking \(x=p^E,y=r^F\). In particular no unverified general higher-dimensional Vojta inequality is needed for the new applications.

Using height **sum** matters. Take \(x=2^E\) for odd \(E\to\infty\), \(y=3^{\varphi(2^E-1)}\). The modulus is coprime to 3. Euler's theorem makes \(x-1\mid y-1\), and both exponents diverge. Replacing \(H\) by the smaller of the two heights in (4) is false. Dropping coprimality entirely would permit \(x=y=2^E\).

An estimate uniform over all numbers of factors in the product of MOVING.md §3 (local archive) does not follow by summing the pair bound. Each height is charged once per other factor. Changing the number of summands also changes the polynomial and constants in the sharp higher abc input. The problem of many overlapping suppliers is still open here.
