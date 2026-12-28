# Cp259. Choosing a different partial divisibility comparison at every date

New solo paper proof, pending independent review. The question of allowing sparse failures comes from [backlands420, ff49acc, part (b)](https://github.com/backlands420/erdos-410-sigma-orbit-divisibility/blob/ff49acc811a7761b724e7c72ee5e8b71aae02c30/README.md#L20-L26). The argument here uses [cp027's fixed-pair rigidity](../cp027/rational-abundancy.md) and [cp028's lag observation](../cp028/finite-height.md). The new issue is that the target chosen for the next date need not be the successor of the current target. A stationary graph of comparisons resolves this alignment problem.

## 1. The criterion

Consider any sequence of actual inclusive divisor-sum intervals \(x_0,\ldots,x_K\) with \(x_0>1\) and \(K\to\infty\), including changing starts. Write
\[
   L_i=\log x_i,\quad g_i=L_{i+1}-L_i,\quad
   v(i,j)=\frac{x_i}{\gcd(x_i,x_j)} \quad(i<j).
\]
For \(K-o(K)\) of the indices \(0\le i<K\) choose **one** later date \(i<f(i)\le K\), arbitrarily and afresh for each interval. Suppose, summing only over these choices, that
\[
             \sum_i (f(i)-i)=O(K), \qquad
             \sum_i\log v(i,f(i))=O(K).                          \tag{1}
\]
Then
\[
                      (L_K-L_0)/K\longrightarrow+\infty .         \tag{2}
\]
For prefixes of one seed chosen for every sufficiently large \(K\), this proves the full root limit for that seed. For a subsequence of cutoffs the conclusion is only on that subsequence.

No compatibility between the choices, one-to-one matching, or bound on the number of predecessors is assumed. For fixed \(d\), one may omit all failed divisibilities and the end effects, recovering the external sufficient condition. More generally one may allow \(v(i,i+d)\le B\) off \(o(K)\) dates, or even bounded average log loss on the retained dates. The fixed-lag implication with no exceptional set and bounded mean log loss follows from cp028. Large losses on the omitted dates are unrestricted here.

## 2. Fixed-pair rigidity at arbitrary distance

For fixed rationals \(r,r'>1\) consider any two orbit positions \(i<j\) with
\[
              x_j/x_i=r,\qquad x_{j+1}/x_{i+1}=r'.
\]
Every \(p\) in the finite support of \(r\) has bounded \(v_p(x_i)\), in terms of the pair alone. To recall the proof, put \(d_p=v_p(r)\ne0,\ e_p=v_p(x_i)\) on that support. Cancellation of the identical Euler factors gives
\[
        \frac{r'}r=\frac{s(x_j)}{s(x_i)}
                =\prod_p\frac{p^{e_p+1}-p^{-d_p}}{p^{e_p+1}-1},
                    \qquad s(x)=\sigma(x)/x.
\]
If the bound failed, take a sequence where the exponents on a nonempty subset \(U\) tend to infinity and the others are fixed. The product over \(U\) is constant, hence one by taking the limit. Cross multiply and expand. The constant coefficient is nonzero by unique factorization, since \(\prod_{p\in U}p^{-d_p}\ne1\). Every other retained term is a nonzero fixed coefficient times a nonempty product of numbers \(p^{e_p+1}\), hence grows in absolute value. Take a minimal zero subsum containing the constant, keeping its index set fixed on a subsequence. After moving and normalizing by the constant this gives a nondegenerate linear equation in the fixed finite-rank group of \(U\)-units in each coordinate. Finiteness follows from [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2), or directly for a single variable. This contradicts divergence of every nonconstant term in that subsum. The use here is qualitative at each fixed pair of rational values. It does not assert a bound uniform in those values.

## 3. Stationary comparisons

Suppose (2) fails and pass to a subsequence with \(\sum g_i=O(K)\). Choose a uniform time in \([0,K)\), record all integer offsets, and take a two-sided stationary weak limit. Record the chosen positive lag (infinity if omitted), every prime exponent at each date and the reduced rational ratio at every pair of distinct ordered dates \(i<j\). Use the one-point compactifications of the countable discrete sets, with outside data padded by infinity. This gives a compact metrizable product. Shift invariance follows from the two endpoint errors. Almost every path can be realized as a limit of actual centered windows by a countable base and diagonal extraction. At any fixed finite test, each specified finite discrete value stabilizes literally along the realizations. We may take the origins arbitrarily far from the endpoints.

The lag \(D_i\) is finite almost surely and has finite mean by (1), first truncating and using the vanishing proportion of omissions. Set \(F(i)=i+D_i\). The rational label at \(i,F(i)\) is finite almost surely. In fact the reduced denominator is tight by (1). Restricting to lags at most \(m\), the sum of log ratios on those edges is at most \(m\sum g_i\), since any step is covered at most \(m\) times. Take \(m\) large first and then use Markov on the retained ratios. Together these facts give tightness on the discrete rationals. The mean logarithmic denominator on selected edges in the limit is finite by truncation. For example first restrict to bounded lag and a finite list of ratios and then increase both cutoffs.

The graph on \(\mathbb Z\) has directed edges \(i\to F(i)>i\). Two vertices in the same undirected component have a common forward descendant. Indeed this property is an equivalence relation because forward paths are unique, and holds for the endpoints of every edge. Ratios between any two dates in the same component are finite rational labels, computed by multiplying or dividing the finitely many edge ratios up to a common descendant. For increasing dates these ratios strictly exceed one. This follows by eventual exact equality at every used edge in actual samples. It is essential that convergence be discrete on the finite labels.

At a cut, say \(0\), the expected number of edges \(i\le0<F(i)\) is \(\sum_{j\ge0}\Pr(D_0>j)=\mathbb E D_0<\infty\). Hence every cut has finitely many crossings almost surely. There are only finitely many components. For any finite list of distinct components, a far enough right cut has a crossing from each. The probability that the total number exceeds \(m\) is therefore bounded by \(\Pr(\#\text{crossings at }0>m)\), using stationarity and the eventual bound to the right. Let \(m\) increase. Each component is unbounded below almost surely. Otherwise the finite nonempty set of minima of lower-bounded components would have a first element, impossible under a stationary law.

## 4. Aligning the shifted comparisons

Call a vertex persistent here if it has infinitely many ancestors, including indirect ones. Such vertices exist. Infinitely many dates to the left must use one of the finitely many edges crossing 0, so some crossing has infinitely many ancestors. Each persistent vertex has a persistent successor and at least one persistent immediate predecessor, since indegrees are finite. In fact it has exactly one. By translation invariance the expected number of persistent predecessors of zero is
\[
    \sum_{j\ge1}\Pr(-j\text{ persistent},F(-j)=0)
       =\sum_{j\ge1}\Pr(0\text{ persistent},D_0=j)
       =\Pr(0\text{ persistent}).
\]
Thus no vertex has two such predecessors almost surely. The persistent vertices form disjoint two-sided increasing paths. There is at most one per component, by coalescence. The probability that zero is persistent is positive by countability and stationarity.

We may condition on the invariant event that there are at most \(m\) components, taking a fixed finite \(m\) large enough that persistence at zero still has positive probability. On each persistent path group its vertices \(i\) by the component of \(i+1\). There are at most \(m\) groups per path. Every nonempty group is unbounded in both directions almost surely. Otherwise across all paths and groups the first or last elements would form a nonempty finite stationary set. All these predicates are measurable by countably many finite path tests.

For persistent \(i\) let \(J(i)\) be the next vertex of the same group on its path. The map sends the persistent vertices bijectively to themselves and is translation equivariant. Under conditioning further on zero being persistent, the data rooted at \(J(0)\) have the same law as those at zero. For a nonnegative observation, sum over destinations \(j\) of zero, translate by \(-j\) and use the unique preimage of zero. This proves the assertion for the whole marked path, and in particular stationarity of the prime exponents under this move.

Both ratios \(r=x_{J(0)}/x_0\) and \(r'=x_{J(0)+1}/x_1\) in the limiting data are finite and strictly above one. The first comparison is along the persistent path. The second holds because the two successors in **ordinary time** belong to the same component. No bound on the second ratio in mean is needed.

The mean log denominator of \(r\) is finite. It is at most the sum of the individual log denominators along the path from zero to \(J(0)\). Each persistent edge is used in at most \(m\) such path segments when all persistent starting vertices are considered, once for each group on its path. By summing nonnegative costs over ordered pairs of segment starts and edge starts and translating, the expected charge sent from zero equals that received at zero before the final conditioning. The latter is at most \(m\) times the expected log denominator of the selected edge there. Divide by the positive probability of persistence.

## 5. The contradiction

For each fixed prime \(p\), if \(\Delta_p=v_p(r)\ne0\), the two endpoint exponents are finite by Section 2 applied to the pair \(r,r'\) on actual approximants. This holds simultaneously by countability. If \(\Delta_p=0\), the endpoint exponents agree even if infinite. The difference of exponents truncated at \(M\) thus tends to \(\Delta_p\), with its positive and negative parts increasing separately to those of \(\Delta_p\). Its expectation is zero by the stationarity under \(J\). Monotone convergence gives
\[
                     \mathbb E(\Delta_p)_+=\mathbb E(\Delta_p)_- .
\]
Summing with weights \(\log p\) by nonnegativity gives equal expected log numerator and log denominator for \(r\). The latter is finite, whereas \(r>1\) almost surely. This contradiction proves (2).

The proof does not invoke cp238. It requires a finite mean waiting time to obtain the finite crossing structure and finite mean negative log variation to conclude at the last step. Tight rational labels alone do not justify the summation.
