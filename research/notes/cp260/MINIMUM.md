# Cp260. A repeated prime forced by a missing direction at the smallest weight

Solo paper candidate, independent audit pending. Use all hypotheses and notation of [WEIGHTED_GERMS](WEIGHTED_GERMS.md), in particular a fixed denominator \(S\) for the log fractions, a connected component and invertible transfers. Put \(m=\min_{t,i}l_{ti}\). Use \(D_t\) in the normalized space \(H_t\) as in that note. Call a label free here when \(b_{ti}\in D_t\), equivalently its coordinate axis lies in \(\mathbb R l_t+D_t\). This refers only to the tangent directions at infinity.

**Theorem.** Almost surely, if some minimum-weight label is not free, there are two dates \(t<v\) at which the very same minimum-weight prime occurs in the equality type, at labels \(i,j\), with
\[
          e_{ti}=e_{vj}\big(1+P[t,v]_{ij}\big),\qquad
          P[t,v]=E_t A[t,v]E_v^{-1}.                               \tag{4}
\]
The matrix \(P\) is the column-stochastic transfer product. In particular equality of the exponents implies absence of any directed path from the earlier label to the later one. The larger exponent can be at most twice the smaller. A more precise conclusion below identifies the last two occurrences within a class of linear functionals. The statement is about simultaneous actual samples, with no claim of a single infinite arithmetic realization of the limiting path.

## 1. Linear functionals in time

Transport covectors \(f_t\in D_t^*\) by \(f_{t+1}=f_t B_t\), using inverses for the other direction. Mark the covector \(\lambda_{ti}\) of each minimum-weight label. Mark separately the finite frequencies of the exponential polynomials \(P_t(y)\) in WEIGHTED_GERMS (3), with the sign convention \(\exp(-f_t y)\). Here \(P_t(y)\) denotes a normal coefficient and \(P[t,v]\) always denotes the matrix in (4). If no minimum-weight label is nonfree there is nothing to prove. Restrict to the invariant event of failure, so \(m_*=m\).

There is almost surely no minimum mark with covector zero. Otherwise at every such occurrence the actual prime satisfies
\[
                    p_{ti}=a_t^{m/S}+O(1)
\]
by the graph estimate, since the tangent term vanishes. Some fixed bound on this error occurs with positive probability by countability and stationarity. This contradicts the spacing argument of [cp257 §4](../cp257/STATIONARY_ERRORS.md). Indeed along any fixed window in the samples the scale \(a_t^{m/S}\) has bounded positive increments, bounded below at these marks, since every label has weight at least \(m\) and every leading coefficient tends to one. A window with linearly many such marks would require linearly many distinct primes in an interval of length at most a fixed constant times the window length. The sieve by a fixed product of small primes in that proof excludes this for sufficiently large fixed windows.

On \(H_t\) use the norm of \(E_t x\) in the cp257 norm \(\sum_i v_i^2/s_{ti}\) under a square root. Each \(A_t\) contracts weakly. Products on these spaces tend to zero in operator norm on extending either end of a fixed interval to infinity. To see this, (3) in TORUS and the bounded denominator give a finite word with norm at most \(1/2\) somewhere on almost every path. All finite words and endpoint weights are countable. Every such occurring contraction recurs arbitrarily far in both directions by stationarity. Use disjoint copies and the intervening weak contractions. This also applies to the restrictions \(B_t\).

It follows that a nonzero transported covector has norm tending to zero in the future and to infinity in the past. The coordinate covectors have a uniform upper bound at fixed \(S\). Thus each class of minimum marks at the same transported covector has a first occurrence, ordering by time and then label index. It also has a last occurrence almost surely. Indeed let every minimum mark send one unit to the first occurrence in its class. Expected total received per date equals expected total sent, by summing nonnegative terms over all relative time differences and translating. The latter is bounded by \(S\). Thus no date receives infinitely many units almost surely, and there are countably many dates.

For a fixed class, write \(c_t\) for the vector coefficient of its frequency in \(P_t(y)\), zero when absent. Comparing coefficients in WEIGHTED_GERMS (3) gives
\[
          c_t=\bar A_t c_{t+1}
                 -\sum_{i:\ (t,i)\ {\rm in\ the\ class}}\bar b_{ti}. \tag{5}
\]
The \(c_t\)'s vanish strictly after the last mark, and also up to and including the first mark. Indeed where the equation is homogeneous, invertibility propagates a nonzero coefficient throughout the corresponding tail. Along returns to a fixed marked germ with a fixed finite frequency list, the transported nonzero covector eventually leaves that list in both directions. This gives the assertion. A class consisting of a single mark therefore has \(\bar b_{ti}=0\). Some nonfree minimum forces at least two occurrences in its class.

## 2. Comparing the last two marks

Take the last two marks \((t,i),(v,j)\) of a nonsingleton class. First allow \(t=v\). Put \(b=v+1\) and use the convention \(A[t,t]=I\). In the exact equations write \(g_{rk}=\log(U_{e_{rk}}(p_{rk})/p_{rk}^{e_{rk}})\). Iterating the log equations gives
\[
 \log p_{ti}=A[t,b]_{i,*}\log p_b
       -\sum_{r=t}^{b-1}\sum_k A[t,r]_{ik}g_{rk}/e_{rk}.             \tag{6}
\]
Subtract the analogous identity for \((v,j)\). The row difference \(d=A[t,b]_{i,*}-A[v,b]_{j,*}\) kills \(l_b\) by the weights, and kills \(D_b\) by equality of transported covectors. Its contribution is \(d N_b\), of order \(O(z_b^m)\) on the terminal germ. All the gains are \(O(z_b^m)\) for the fixed window. Hence on actual samples the two primes differ by \(O(1)\), since each is asymptotic to \(z_b^{-m}\). The difference stabilizes to an integer \(C\) by the equality tests for the finitely many possibilities. The exact identity \(p_{ti}=p_{vj}+C\) consequently holds on the joint algebraic locus, and thus on the normalized sample germ.

At order \(z_b^m\) and frequency \(f_b\) the coefficient of \(\log(1+C/p_{vj})\) is exactly \(C\). In the right side of the difference of (6), the term \(d N_b\) contributes zero there by (5) after the last occurrence. Each \(g_{rk}\) contributes at that order only for minimum weight, with exponential \(\exp(-\lambda_{rk} B[r,b] y_b)\) and coefficient one. Here \(B[r,b]\) denotes the product on the planes. The stated frequency thus picks out only occurrences in the class, without dropping any suppliers. If there are several marks on the last date, take any two on that date. Then \(C=1/e_{vj}-1/e_{vi}\), strictly between \(-1\) and \(1\). This would force equal primes on the same date, impossible.

If there are several occurrences on the penultimate occupied date, one must take care with this computation. For a mark \((t,i)\) there and the unique last mark \((v,j)\), the other marks at \(t\) contribute zero to row \(i\) because \(A[t,t]=I\). Thus in all cases \(t<v\) now,
\[
             C=-\frac1{e_{ti}}-\frac{A[t,v]_{ij}}{e_{vj}}
                        +\frac1{e_{vj}}
               =\frac1{e_{vj}}-\frac{1+P[t,v]_{ij}}{e_{ti}} .
\]
Since \(0\le P[t,v]_{ij}\le1\) and both exponents are finite and at least two, this lies strictly between \(-1\) and \(1\). Hence \(C=0\), giving (4) and also uniqueness on the penultimate occupied date.

## 3. A no-repetition case

If the full exponent of a prime appearing at two different dates is always the same in the equality type, all minimum labels are free. Indeed a repeated label with this property repeats its entire output packet at the given lag, by unique factorization in actual samples. Every recipient is shared at that lag as well, and iteration repeats every reached label with the same exponent. The positive-mass convergence of cp258 RETURN and the finite denominator imply that a sufficiently long fixed product from the earlier occurrence has strictly positive entries. Thus the entire earlier descendant date is copied, with full powers, at the later date. This implies divisibility of a component integer by the earlier one, impossible because the ratio at the fixed positive lag tends to one and exceeds one. All these arguments use only fixed windows in the chosen component.

The same conclusion follows if repeated labels have equal exponents by the order test. For example if only two fixed prime values of \(e+1\) occur, every receiving prime is one modulo the incoming index and cannot itself use that index. At two appearances of the same prime the incoming indices cannot be different since it would then be one modulo both. This last example also has a direct exclusion by cp258 when the ordinary transfers are invertible and the signed matrices are invertible. In the specific two and four case cp259 gives other obstructions.

## 4. Limits and failed shortcuts

The formula in §2 includes the contribution of the last gain to the first expression in (6). Omitting its coefficient \(A[t,v]_{ij}/e_{vj}\) would give the wrong restriction. Even with that coefficient, distinct dates permit equality of the actual prime. Neither invertibility nor connectivity implies positivity of every short product.

For the smallest **nonfree** weight \(m_*>m\) the normal estimate in WEIGHTED_GERMS and the finite frequency argument of §1 still apply. At a date with a free axis, zero frequency for an active label is impossible because that free axis gives \(b_{rk}\in D_r\) with nonzero entries in all other coordinates at its date, and the global absence of a zero-frequency mark at other dates needs a separate argument. More precisely zero-frequency active marks themselves form a single persistent frequency to which the contracting covector argument does not apply. One must have a free coordinate at the marked date or otherwise exclude the zero frequency.

Also the sum in (6) can contain lower-weight gains at intermediate dates even though they have no normal projection at their own dates. They can prevent the bounded integer gap when the marks are on different dates. A same-date comparison at the last occupied date does not incur that error, since both terms there can be compared on that date's own graph. These issues prevent a direct induction to all weights.
