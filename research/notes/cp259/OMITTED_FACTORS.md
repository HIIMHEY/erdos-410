# Cp259. When a projection of a signed packet matrix preserves all row dependencies

Unconditional solo paper argument. Use the ideal notation of [cp258](../cp258/CYCLOTOMIC_GROWTH.md). Fix an odd \(d\ge3\), set \(n=\varphi(d)\), and work in \(K=\mathbb Q(\zeta_d)\). Use a fixed finite list of sources with \(d\mid(e_i+1)\). At each sample partition the prime factors of their \(\Phi_d(p_i)\) into retained and omitted rational primes, keeping all prime ideals above each retained prime. For integral coefficients \(c_{ia}\) put
\[
 W=\prod R_{p_i,a}^{c_{ia}},\qquad
 \delta=\sum_{ia}|c_{ia}|/p_i,\qquad
 D=\prod_{ia}\left(\prod_{q\ \mathrm{omitted}} q^{v_q(\Phi_d(p_i))}\right)^{|c_{ia}|}.
\]
Assume the combination cancels on the retained ideal columns. Then either \(W=1\) or
\[
                              (4\delta)^n D\ge1 .
\]
Indeed every conjugate of \(W\) is at distance at most \(4\delta\) from one by telescoping on the unit circle. Its denominator ideal has norm at most \(D\), by the norms of the original numerator and denominator factors at the omitted primes. The denominator of \(W-1\) divides that of \(W\). For nonzero \(W-1\) its absolute norm is at least \(1/D\).

In particular if the least source has log at least \(\alpha L\) with \(\alpha>0,\ L\to\infty\), and the omitted factors have total log \(o(L)\) counting all copies, then every fixed relation on the retained columns lifts to an exact relation on all columns for sufficiently late samples. At a fixed limiting shape, choose a rational basis of the left kernel and clear denominators to get equality of the full and projected kernels. With unbounded shapes this argument still works on any specified combination meeting the displayed strict inequality in the opposite direction, with its true coefficient cost.

Thus at a finite stationary shape the rows from positive log shares lose no rank upon restriction to positive-share recipients. Every negligible recipient has log \(o(L)\), and there are finitely many labels and copies at this fixed step. Conversely, no negligible source feeds a positive recipient by the ordinary row size bound. No inference from a symbolic projection to an actual trajectory is being made.

**Limitation.** A projected expression isolating a retained prime does not cancel all the retained columns. In that situation the argument gives no right to delete the omitted factors. For instance the full row for \(p=11,\ d=3\) has \(133=7\cdot19\), so projection onto 19 isolates that column even though the original single row cannot isolate it. In an asymptotic isolation attempt, the quotient denoted by \(\gamma\) in cp258 can have growing height \(o(L)\) after projection. Its roots of separately bounded degree are not thereby in one fixed number field. A fixed-target invocation of Roth as in cp258 would need more information. This note does not assert a new bound for those approximations.
