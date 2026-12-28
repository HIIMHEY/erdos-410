# Where the investigation paused after Z1

Z2. Candidate proof outline from the last working interval, written down for review at the operator's request to wrap up. No independent check, Lean verdict or global growth conclusion. Read [CLUSTERS](CLUSTERS.md), [TWO_SAMPLES](TWO_SAMPLES.md) and [cp238 §6](../../../paper/cp238/spacing.tex) first. The main question is whether one can replace the factor $h$ in the required number of connected intervals by a polynomial in $S$ and $\log(2+N)$ in a useful generality.

## Candidate local claim

Take a monic polynomial array as in Z1 over a number field, with all its coefficients real in the working embedding and $e_i\ge2$ at each source. All conjugates remain monic and satisfy the identities. Suppose the minimum degree among sources is $m$. Mark a source of degree $m$. The proposed bound for the number of disjoint connected subintervals **each containing a mark** is $S^{O(1)}\log(2+N)$ with an absolute exponent. There is no initial dependence on the heights of the coefficients. It is a statement about the polynomial identities. For an actual word with rational polynomials, one would first have to arrange the monic hypothesis, for example on a prefix where all normalized absolute leading classes have synchronized, using positivity of leading coefficients of the positive-date polynomials. The field may be enlarged by a common root in this normalization.

### A. The first $m-1$ coefficients

Provisionally assume many marked connected intervals, leaving marked intervals to the left after each backward cut. Remove the padding of Z1. Fix a minimum degree polynomial $f$ at a mark as far left as needed, for example a mark in the very first designated interval. In the formal branch at infinity use $z=f(t)^{1/m}=t+O(1)$, and for a polynomial $P_i$ of degree $d_i$ set
\[
               u_i=d_i^{-1}\log(P_i/z^{d_i})
\]
with formal constant term zero. Up to order $z^{-(m-1)}$ the coefficients average exactly backwards on the degree slots since $\log(U_{e_i}(P_i)/P_i^{e_i})$ starts in order $d_i\ge m$. Use retained dates that are sources of the original word.

Induct over $j=1,\ldots,m-1$. After all previous orders vanish on a retained prefix, put $a_i=[z^{-j}]u_i$. The polynomial $H=P_i^m-f^{d_i}$ has leading coefficient $md_i a_i$ in degree $md_i-j$ if $a_i\ne0$. On the lemniscate $|f|\le1$ its norm is at most $2B^m$ at infinity and one at finite places by Z1. This bounds the absolute value of its leading coefficient by the same number. Indeed $\prod_{f(t)=v}H(t)$ is a polynomial in $v$ with leading coefficient up to sign $\operatorname{lc}(H)^m$, by the resultant or by factoring $H$. Apply the disc bound to this product on $|v|\le1$ and take $m$th roots. Use Cauchy's inequality or the Gauss norm over the algebraically closed local field. This works at every conjugate.

Thus $md_i a_i$ is an algebraic integer and its conjugates have log absolute value at most $O(S^3\log(2S(N+1)))$. Apply the same backward contraction as in Z1 at every archimedean embedding, discarding $S^{O(1)}\log(2S(N+1))$ more connected pieces. For any two slots at the new boundary, $m d_i d_k(a_i-a_k)$ is an algebraic integer with every conjugate smaller than one in absolute value. Hence the two coefficients coincide. Exact averaging propagates equality unchanged to the left. The marked $f$ gives value zero there. This proves the induction if the padding is reserved as stated.

### B. The second correction and its bound

Write $Z_i=P_i^{m/d_i}$ as formal Laurent series with positive leading choice in $z$. On this prefix
\[
       Z_i=f+c_i+\sum_{j=1}^{m-1}c_{i,j} z^{-j}+v_i f^{-1}
                           +O(z^{-m-1}).
\]
All coefficients are real. On a marked slot $Z_i=P_i$ and $P_i-f$ is a polynomial bounded at infinity, hence constant. In particular $v_i=0$ at every mark.

The coefficients $c_i,v_i$ have absolute value at most $\exp(S^{O(1)}\log(2S(N+1)))$. To see this, take the average of $P_i^m=Z_i^{d_i}$ over the $m$ roots of $f(t)=v$. This is a polynomial in $v$ of degree $d_i$, bounded by $B^m$ on the unit disc by Z1. Its coefficients at degrees $d_i-1,d_i-2$ are $d_i c_i$ and $d_i v_i+\binom{d_i}{2}c_i^2$, respectively. Indeed averaging the expansions at the $m$ branches removes noninteger powers of $v$. Terms involving $c_{i,j}$ have no contribution at these orders since the first correction is already relative order $1/v$. If $d_i=1$ then $m=1$ and $v_i=0$ directly.

### C. The sign to check

For a source of degree $d$, put $r=d/m$ and let $G$ be the geometric mean of the next $Z$'s on its degree slots. The exact relation is $F_{e,r}(Z_i)=G$ in the notation of W6. At absolute order $z^{-m}=f^{-1}$ its left side has coefficient $v_i+\lambda_{e,r}$, with
\[
 \lambda_{e,1}=(e+1)/(2e^2),\qquad
 \lambda_{e,2}=1/(2e),\qquad
 \lambda_{e,r}=0\ \text{otherwise}.
\]
For $r=1$ use $e\ge2$ in the binomial expansion. The other corrections have orders $Z_i^{1-kr}$, $k\ge1$, and expanding in the bounded perturbation of $f$ cannot make a term with $1<r<2$ contribute at order $f^{-1}$. On the right the coefficient is the average of the next $v$'s minus half the variance of the next $c$'s on the block, by the logarithm expansion. In particular
\[
            v_i=(B_t v_{t+1})_i-\tfrac12\operatorname{Var}_{i}(c_{t+1})
                          -\lambda_{e,r}.
\]
Thus $v_t^+\le Q_t B_t v_{t+1}^+$ with $Q_t$ killing marked slots, while at a marked slot $(B_t v_{t+1}^+)_i\ge 1/(2S)$. Use the reset contraction of W6 §4 through $S^{O(1)}\log(2S(N+1))$ marked connected strings after the first mark. The bound from B would make the last inequality impossible at that first mark. In booking these cuts, first discard the $SJ$ strings from the right, then one batch per lower order in A, and finally use the remaining strings for this reset comparison. Only a polynomial number times the indicated logarithm is required.

## Limits and first audit

The prospective gain is that the strict sign is read at infinity and the norm estimate is from spatial clusters, with no integer spacing on the scale $X$ needed for this local lemma. Check Z1 for actual root conservation across nested groups at all embeddings. Then check the passage from the top coefficient of $H$ to simultaneous vanishing, and the two trace coefficients and variance sign in B–C. If valid, quantify the induction on disconnected substrings and missing minimum weights separately. A count of marked connected strings alone does not control all time. A further problem is to treat a positive-genus curve or multiple poles, where roots cannot just be clustered in a common parameter plane. Those cases occur in the current global proof and cannot be dropped. Even a completed polynomial-case proof here would leave the exponential target open.
