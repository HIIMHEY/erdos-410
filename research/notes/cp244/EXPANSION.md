# Cp244. Growth of a selected set of full powers, or an algebraic relation

Conditional on the rational specialization of sharp higher abc with its polynomial exceptional set. Solo paper argument. All other steps are elementary. This uses a consequence of arithmetic tensor geometry rather than a direct tensor construction. No local verifier claim.

## 1. Local result

At a date $a$ of the inclusive orbit assume $a,\sigma(a)$ are odd squares and $\sigma(a),\sigma^{[2]}(a)$ are coprime to three. Select an ordered list of $k$ distinct full powers $p_i^{e_i}\parallel a$ and write
\[
 x_i=\log p_i,\quad h_i=e_i x_i,\quad X_i=p_i^{e_i+1},\quad H=\sum_i h_i .
\]
Let $Q(I)$ denote all primes dividing at least one $U_{e_i}(p_i)$ for $i\in I$. Write $f_q=v_q(\sigma(a))$ for the full receiving exponent and
\[
 D(I)=\sum_{q\in Q(I)} f_q\log q,\qquad R(I)=\sum_{q\in Q(I)}\log q.
\]
The implications below allow arbitrary other primes in both dates. All errors can be measured against the **selected** height.

For each fixed $k\ge1,\ \eta>0$ there are a nonzero polynomial $P\in\mathbb Q[Z_1,\ldots,Z_k]$ and a constant $C$, depending just on $k,\eta$, such that unless $P(X_1,\ldots,X_k)=0$, simultaneously for every $I\subseteq\{1,\ldots,k\}$,
\[
 \begin{split}
 R(I)&\ge \sum_{i\in I}(e_i-1)x_i-\eta\sum_{i\in I}h_i-C,\\
 D(I)&\ge\sum_{i\in I}(c_{e_i}-\eta)h_i-C,\\
 c_2&=2,\qquad c_e=2-2/e\quad(e\ge4).
 \end{split}                                                        \tag{1}
\]
In particular all $c_e\ge3/2$. For $k=1$ one can use $P=1$ and only ordinary rational abc. There is no bound on the individual exponents. There is no claim of uniformity in $k$.

For the full list, the outside log mass received at these columns is exactly
\[
      D([k])-H-\sum_{i=1}^k\log(U_{e_i}(p_i)/p_i^{e_i}).
\]
Thus when (1) applies the outside contribution is at least $\sum_i(c_{e_i}-1-\eta)h_i-O_{k,\eta}(1)$. The rows generating it can come from many size scales. The calculation does not identify any particular outside supplier.

## 2. The exceptional set and the radical

Use $n=m+1$, $b=u=1$, both fields rational, in [the SharpHigherABC statement](https://raw.githubusercontent.com/openai/math/d8a83e95f278/lean/ComparatorChallenges/SharpHigherABC.lean). The [external check report](https://math.mit.edu/~drew/abc/) covers the challenge statement. This deduction is separate. The method extends [cp179 §2](../cp179/FOUR_TERMS.md) beyond one pair. For $m$ positive inputs $Z_i>1$ write $B_0=1$ and $B_i=\prod_{j\le i}Z_j$. Use the primitive tuple
\[
                 (1,B_1-B_0,\ldots,B_m-B_{m-1},-B_m).
\]
Its projective height is $\log B_m$. Its radical is exactly $\log\operatorname{rad}(\prod_i Z_i(Z_i-1))$, since the first coordinate is one. All entries are nonzero. The base cost equals one and the relative charge vanishes. A nonzero homogeneous exceptional polynomial in the first $m+1$ coordinates stays nonzero after setting the first coordinate to one. Substituting $B_i-B_{i-1}$ gives a nonzero polynomial in the $Z_i$ since this map has rational inverse by successive partial sums and ratios.

For $I$ of size $m$, use $Z_i=X_i$ in the order of the sublist. Since $X_i-1=(p_i-1)U_{e_i}(p_i)$, the radical is at most $2\sum_{i\in I}x_i+R(I)$. The left side of the inequality is $\sum_{i\in I}(e_i+1)x_i$. Dividing by $1+\epsilon$ and using $(e_i+1)/e_i\le3/2$ gives the first bound in (1) with error at most $(3\epsilon/2)\sum_{i\in I}h_i+O_{k,\epsilon}(1)$. Take the product of the finitely many exceptional polynomials over all nonempty sublists as polynomials in the $k$ input variables. This product is nonzero.

Let $I_2$ be the quadratic inputs in $I$. Every receiver is at exponent at least two, and those touched by $I_2$ are at exponent at least four. In fact they are one modulo three by multiplicative order, and exponent two would emit three at the next update. Therefore
\[
                         D(I)\ge2R(I)+2R(I_2).
\]
Apply the first bound to both lists with $\epsilon$ sufficiently small in terms of $\eta$, for instance $\epsilon=\eta/10$. This gives the coefficients in (1). The use of the second radical is significant. Charging the quadratic output simply by its raw packet log divided by four loses half of its extra contribution.

## 3. Consequences valid at arbitrary width

* Fix $k$ and $\delta>0$. At all sufficiently large such dates any selection of $k$ rows carrying more than $(2/3+\delta)\log a$ must satisfy the one fixed nonzero polynomial in the $X_i$. Indeed $D([k])\le\log\sigma(a)=\log a+O(\log(1+\log a))$. Choose $\eta$ so that $(3/2-\eta)(2/3+\delta)>1$. If all selected rows are quadratic, replace $2/3$ by $1/2$. This says nothing about $k$ rows with negligible total mass unless their own recipient union is small.
* The exceptional equality forces a uniform bounded comparison. There are distinct monomials in $P$ with absolute terms comparable to within a factor equal to the number of terms, by using the largest term in the zero sum and one other term. Thus for some nonzero integral vector $b$ from a fixed finite list,
\[
                 \left|\sum_i b_i (e_i+1)\log p_i\right|\le C'_{k,\eta}.
\]
No uniform constant follows for arbitrary changing $k$. A relation in leading logarithms alone is weaker than the exact polynomial equality.
* Start with any set of full powers of sufficiently large total log size and follow **all** descendants, with merged exponents, through a segment of such updates. Fix $K$ and $1<\rho<3/2$. At each step where the selected set has at most $K$ rows and avoids the corresponding exceptional polynomial, its log size multiplies by at least $\rho$. Take $\eta<3/2-\rho$ and a common initial threshold for the fixed finite list of constants. At every other step it still increases, by the full product rule of [cp238 §2](../../../paper/cp238/transfers.tex). Hence between selected heights $H_0,H_b$ the total number of the expanding steps is at most $\log(H_b/H_0)/\log\rho$. No long consecutive string is needed. On a band with upper log height $2H_*$ this is $O_{K,\rho}(\log(2H_*))$. Large descendant sets or exact polynomial dependencies are the alternatives. Counting many starting sets independently would double count the same columns.

## 4. Controls

One repeated prime within the selected product contributes just once to $R(I)$ even if supplied many times. In contrast every outside contribution to a touched column enters $D(I)$. The one-row restriction on the radical permits many suppliers with distinct or lightly overlapping outputs. A sparse incidence tree can pass all tests on small sublists. A complete finite orbit word also need not give algebraically generic tuples. The polynomial in (1) is essential, and varying the exponents varies the substitution $X_i$ into it. The count of inputs in the theorem is fixed before passing to a limit. The hypotheses on the three dates hold on a fraction tending to one on zero-slope prefixes by [cp239](../cp239_draft/RESIDENCE.md).
