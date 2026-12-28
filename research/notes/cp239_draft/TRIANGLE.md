# Counting by the first different factorization

**J2. Solo paper lemma.** Fix $b,\ell,k,M\ge1$, two ordered exponent lists at dates $0,\ell$ and common polynomial boundary lists of numerical values in $\mathbb Q[u_1,\ldots,u_k]$ of degrees at most $M$. Consider unlabelled words of length $\ell$ with sum of exponents $\le b$ at each date, even source exponents, each supplied with one array of rational polynomials of degrees at most $M$ with these boundary lists. For each word require one parameter $u_w\in\mathbb Q^k$ at which it is an actual prime realization. Suppose all transfer identities of all arrays are valid at all chosen parameters, and that all chosen parameters lie in a connected real set $U$ on which all those identities hold. Then the number of these words is at most
\[
                         \binom{k+4(b+1)^2(\ell+1)M}{k}.
\]
The hypothesis on $U$ may be replaced by positivity of all positive-date functions at all the chosen parameters plus the identities there. No lower bound on the number of samples of one word is needed. This result applies to a common algebraic locus of parameters from J1 when full identities have been established on the locus.

## Proof

Every positive-date entry is nonzero on $U$ since it occurs in a product equal to $U_e$ of a real value and $e$ is even. It is positive there by connectedness and its own sample. At the parameter of a competitor, every value is rational, and the terminal list gives integers. Reverse monicity gives integers at all dates.

For word $w$ take the polynomial $B_w$ equal to the product, over all dates, of all factors $Y_i-1$ and all differences $Y_i-Y_j$ for $i<j$ in that date's list. It has degree at most $4(b+1)^2(\ell+1)M$ and is nonzero at $u_w$. If $B_w(u_v)\ne0$, the $w$ entries at $u_v$ are distinct integers greater than one at each date.

Order words lexicographically by the sequence of pairs
\[
                    \left(\sum_i e_{ti},\ w_t\right)
\]
in increasing time, using the number of vertices as the second entry. Break ties arbitrarily. At $u_v$ the initial entries agree. Whenever input lists and exponents match at a date, the products of all outputs with full multiplicities agree. At $v$'s realization each $w$ output is therefore a nonempty monomial in the $v$ output primes. Counting prime copies with multiplicity shows the first number for $w$ is at most the first for $v$ at the new date. Equality makes every $w$ output prime. Distinctness, the common product and unique factorization then force the same prime list and exponents up to permutation. The individual row products recover the two matrices with the very same identification on the preceding list. Continue until a strict inequality occurs, or obtain the same unlabelled word. Thus for distinct words $B_w(u_v)\ne0$ implies $w<v$. In fact the second entry of each pair is unnecessary with the distinctness factors included.

The matrix $B_w(u_v)$ is triangular with nonzero diagonal. Its rank cannot exceed the dimension of the indicated polynomial space, proving the bound. The nonvanishing test for ones is essential, since a candidate making an extra unit would invalidate the first inequality in this argument.

## A special consequence for charts

If the identities hold on a common real algebraic set cut out by polynomials of degrees $\le R$, one can multiply the bound by $R(2R-1)^{k-1}$ for $R\ge2$ using Milnor's Theorem 2 as in L2. Even if the set is defined by the whole list of transfer equations their degrees are at most $bM$. Thus the log count under this shared condition is at most
\[
                 O(k(\log(2bM)+\log(2+\ell)+\log(2k))).
\]
This has the right scale for a small power of $h$ in $b$ with J1. The shared condition still needs proof for a covering with few such sets. An arbitrary family of equation tests of bounded degree with one separate successful parameter per system need not have a common locus, as witnessed by $u=c$ for varying integers $c$. The lemma gives no word count if cross-evaluation of the equations is missing.
