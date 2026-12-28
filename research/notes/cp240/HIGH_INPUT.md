# An additional reduction using abc over fixed fields

**Separate external-input result.** This is a paper implication of abc over $\mathbb Q$ and fixed real quadratic fields. It is kept separate from the unconditional [curve argument](CURVE_RETURN.md). I have not independently verified the external proofs. No general Vojta or higher-dimensional exception theorem is used.

## 1. Statement

Under this input, the conclusion of §1 of CURVE_RETURN holds for any fixed finite **exponent pattern** and any fixed curve without any tightness assumption elsewhere. In particular a zero-slope sequence has vanishing frequency of all bounded powers of one prime, and of two-prime states with bounded exponents and any given nonzero polynomial relation between the primes. This uses the order of the quantifiers. No curve common to arbitrary tuples in a growing alphabet is claimed.

In fact, for each fixed target pattern of even exponents and each fixed target curve, the source exponents of an odd square mapping into this target family are uniformly bounded once all primes at both dates exceed a fixed threshold depending on the family. Such predecessors belong to a finite union of curves with a finite list of shapes, allowing a finite exceptional set. We can iterate this statement an arbitrary **fixed** number of times with a threshold depending on the depth.

## 2. Input and normalization

Use $h(X:Y:Z)\le(1+\epsilon)\operatorname{rad}(X:Y:Z)+O_{\epsilon,K}(1)$ for nonzero entries in $K$ with $X=Y+Z$. The height is absolute logarithmic projective height. The radical counts finite places with unequal orders, weighted by log norm divided by the absolute degree. This is the $n=2$, $P=1$, $F=E=K$, $b=u=1$ case of [SharpHigherABC at the checked commit](https://raw.githubusercontent.com/openai/math/d8a83e95f278/lean/ComparatorChallenges/SharpHigherABC.lean). The relative charge vanishes and the base cost is constant. [Sutherland's 15 December report](https://math.mit.edu/~drew/abc/) records external checks of this challenge. The application here is a separate derivation. The older [cp179](../cp179/FOUR_TERMS.md) used $n=3$ for general intersections of two long packets.

## 3. One packet on an integral curve

Suppose $C$ is a fixed geometrically irreducible affine curve over $\mathbb Q$ with infinitely many distinct integral sample points. Let $R$ be a fixed nonconstant polynomial in its affine coordinates over $\mathbb Q$. Suppose on a sequence of such samples
\[
 R=U_e(p),\qquad e\to\infty,\qquad p\to\infty\text{ through primes}.
\]
In particular $R\to\infty$, $\log p=o(\log R)$. We claim its pole divisor on the smooth completion has degree one.

Use the same integral curve theorem as in [§3](CURVE_RETURN.md). In the one-point case the normalization has a rational parameter $z$ with the pole at infinity. After a fixed scaling, $z$ takes integer values at all nonsingular integral samples. Indeed each regular function of the affine normalization is integral over the original rational coordinate ring. Clear denominators in its monic equation after scaling the variable, and use rationality at the samples. Write $R=a(z+c)^D+B(z)$ with $a\ne0$, $a,c$ rational and $\deg B\le D-2$ if $D\ge2$, by matching the top two coefficients. Use
\[
 p^{e+1}=(p-1)a(z+c)^D+\big(1+(p-1)B(z)\big).
\]
The final term is nonzero eventually. Failure would require $B(z)=-1/(p-1)$, impossible for a nonconstant polynomial along $|z|\to\infty$, or for a constant as $p\to\infty$.

Clear fixed denominators in all three terms. If their gcd is $g$, the primitive height is at least $D\log |z|-\log g-O(1)$. Bounding the primes in the last term by its size after the same division, the radical is at most
\[
 \log p+\log(p-1)+\log|z+c|+
       \log\big(|1+(p-1)B(z)|/g\big)+O(1)
 \le (D-1)\log|z|-\log g+O(\log p+1).
\]
Only primes above the fixed coefficients and $p$ could have been lost in the numerator of the last term. This contradicts the input with fixed sufficiently small $\epsilon$, since $\log g\ge0$.

In the two-point case let $K$ be the fixed real quadratic field splitting the poles. Use a parameter $z$ with those points at $0,\infty$, so $\bar z=c/z$ with fixed $c\in\mathbb Q^\times$ under conjugation. The functions $z,z^{-1}$ have bounded denominators on the integral samples, by the same integrality argument over $K$. Thus they are units outside fixed places. The rational function $R$ is a Laurent polynomial with exponents between $-D$ and $D$, both extreme coefficients nonzero by conjugation, $D\ge1$. In one embedding let $Z=|z|\to\infty$ along a subsequence, exchanging the two poles if needed. Write $a$ for its top coefficient. Use
\[
 X=p^{e+1},\quad Y=(p-1)a z^D,\quad W=X-Y=1+(p-1)(R-a z^D).
\]
In the first embedding $|W|\ll p Z^{D-1}$, in the other $|W|\ll p Z^{D}$, with $W\ne0$ because its second embedding has $Y=O(p Z^{-D})$. Also $X\asymp p Z^D$. After multiplying all terms by one fixed integer to make them integral, write $G$ for their common ideal divisor (the sum of the three principal ideals), $g=\tfrac12\log N G\ge0$. The projective height is at least $D\log Z-g-O(1)$. The radical outside fixed primes and the divisors of $p(p-1)$ is bounded by the normalized log norm of the integral last term divided by $G$. It follows that the radical is at most $(D-\tfrac12)\log Z-g+O(\log p+1)$. The uniform positive gap as a fraction of $\log Z$ again contradicts abc. This excludes the two-pole case altogether.

## 4. Incoming rows and the linear exception

If the claimed constants $B,Y$ do not exist, choose successive samples with minimum prime on both dates and maximum incoming exponent tending to infinity. Pass to an irreducible component carrying infinitely many distinct samples. All target coordinates diverge. The sum of target exponents bounds the number of incoming rows, and all their transfer entries are bounded by the target exponents. Pass to fixed matrices, with each source exponent either fixed or tending to infinity. Adjoin the source primes of the fixed-exponent rows to the target coordinates. This is finite over the target by monicity. Pass to a component carrying infinitely many samples, again an integral curve.

For a diverging exponent at $p$ apply §3 on the enlarged curve to its prescribed target monomial $R$. All factors have positive pole degree with the same pole support. Thus the only possibility is a single target prime $q$ to the first power with pole degree one on a one-pole curve. It needs a second supplier since its total exponent is even. A bounded-exponent supplier is impossible. Indeed $q$ is a real linear polynomial in the parameter and vanishes somewhere on the real line, whereas the supplying row is $U_f(P)$ with $P$ a real polynomial and $f$ positive even. Its factorization is a polynomial identity, impossible at that zero. Thus another diverging-exponent supplier $r$ must also supply just $q$. Put $d=e+1$ and $h=1+v_r(a)$ on the source. Then
\[
 (r-1)p^d-(p-1)r^h=r-p.
\]
All terms are nonzero by distinctness. Their primitive height is $\ge\log q-O(\log(pr))$ since the gcd divides $r-p$. Their radical costs $O(\log(pr))=o(\log q)$, impossible by rational abc. This proves the rough form.

Adjoining all bounded predecessors now gives finitely many finite maps over the target curve, so the one-date projections lie on a finite list of curves or points. For every fixed backward depth take the successive finite lists and maximum of all roughness requirements. On the zero-slope intervals failure of any of these finitely many tests has density zero. In the stationary law almost every occurrence of the chosen target therefore has finite $\Omega$ at every past offset, by countable intersection. Apply [§2 of CURVE_RETURN](CURVE_RETURN.md). This proves the density assertion without assuming tightness elsewhere.

## 5. Boundaries

No uniformity over growing patterns, fields or degrees was used. The exceptional linear packet possibility matters, for instance $R(z)=z$ imposes no height restriction on the values of $U_e(p)$. Nonconstant coordinates and large source primes in the rough version are sufficient. The theorem does not give tightness or dimensional collapse in a zero-slope law. The unconditional stationary argument and this additional external-input step have distinct dependencies.

