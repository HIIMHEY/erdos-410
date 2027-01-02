# CP343 · How much height can be occupied by concentrated odd values?

[Supplier lists](STATIC_SUPPLIERS.md) · [Exact controls](CHECKS.md). Solo paper result pending independent review. Write \(L_t=\log a_t\) and \(g_t=L_{t+1}-L_t\).

## 3. Covering the possible heights

Fix \(x>0,\ y\ge0,\ \rho>0\) with \(\sigma_*=\rho+3y/2<1\), and \(s_*=o(\log H/\log\log H)\). Mark **odd** dates \(t\ge1\) with \(H\le L_t<2H\) at which some list \(S\) of at most \(s_*\) primes satisfies
\[
        W_S(a_t)\le H^\rho,\qquad
        \prod_{q\in S:\ q>H^y} q\le H^x .                          \tag{9}
\]
For example one prime up to \(H^x\) can be accompanied by an arbitrary allowed list of smaller primes up to \(H^y\). When \(y=0\) the condition bounds the product of all selected primes. Take the parameters fixed as \(H\to\infty\).

For each fixed \(\sigma_*<\tau<1\), **all possible marked heights for every input** lie in a common union of at most \(H^{x+o(1)}\) intervals of length \(H^{\tau+o(1)}\). Each interval can be specified from a finite list of full predecessor powers. In particular, if \(x+\sigma_*<1\), even covering all possible inputs uses a vanishing fraction of the height band.

Indeed \(H/2\le L_{t-1}<2H\) for large \(H\) by the harmonic sum bound. Apply (6) of the supplier proof with prime size parameter \(\max(x,y)\). Every row of mass at least \(H^\tau\) has
\[
       e\ge H^{2(\tau-\rho)/3-o(1)},\qquad
       h>H^y
\]
by (4) and (2). Thus it is assigned to the part \(S^+\) above \(H^y\). There are at most \(\lfloor H^x\rfloor\) possible such sets by unique factorization of their products. For a fixed \(S^+\), the possible heavy bases belong to the union of the \(B_q(H)\) over that set. Each pair \((p,q)\) permits absence or at most \(4s_*\) candidate lengths. Even allowing redundant choices, there are at most
\[
                    (1+4s_*)^{O_{x,y,\rho,\tau}(s_*)}=H^{o(1)}
\]
possible sums \(C\) of heavy row masses (one assigned pair per row). By (6) and \(g_{t-1}\le\log(1+2H)\), the actual \(L_t\) belongs to \([C,C+O((1+s_*)H^\tau)]\). This proves the covering statement. There is a heavy row, so in using (9) one may discard any unused primes and still have an occupied prime at most \(H^x\).

## 4. Applying the cover to one increasing orbit

For marks in one band of a single orbit let \(\mathcal T\) be their dates. Uniformly in the starting value and the length visited,
\[
 \boxed{\quad
       \sum_{t\in\mathcal T}g_t\le H^{x+\sigma_*+o(1)},\qquad
       |\mathcal T|\le H^{2x+\sigma_*+o(1)} .\quad}                 \tag{10}
\]
The disjoint intervals \([L_t,L_{t+1})\) for the marks fit in the cover enlarged to the right by \(\log(1+2H)\). Sum their lengths and let the fixed exponent \(\tau\) decrease to \(\sigma_*\) in the limsup. Also \(g_t\ge\log(1+H^{-x})\ge H^{-x}/2\) by the occupied prime. This proves (10). For a single selected prime the elementary gain alone would give \(O(H^{1+x})\) visits, so the count improves when \(x+\rho<1\).

A neighborhood estimate uses the same total length only once. Take fixed \(b,c\ge0,\ c\le\sigma_*\). Among marked dates, the number within \(\lfloor H^c\rfloor\) dates of any iterate divisible by a prime \(\le H^b\) is
\[
                         \le H^{x+\sigma_*+b+c+o(1)}.              \tag{11}
\]
The nearby dates may lie outside the band. Up to that distance from it all heights are below \(3H\), since \(O(H^c)\) gains each bounded by \(\log(1+3H)\) cannot cross from \(2H\) to \(3H\). Enlarge the covering intervals on both sides by \((1+H^c)\log(1+3H)\), including the outgoing gain. Their total length remains at most \(H^{x+\tau+o(1)}\). Each nearby small-prime date consumes at least \(H^{-b}/2\) of that length, and can witness at most \(1+2\lfloor H^c\rfloor\) marks. This proves (11) with the same limiting convention. For example, when \(x+\sigma_*+b+c<1\), all but \(o(H)\) marks have an entire such neighborhood free of those primes. With \(b>0\), every date before the right endpoint of such a neighborhood is an odd square, by parity at the next date.

For a fixed seed, use the marking conditions with \(H\) replaced by \(L_t\), width \(\le C(\log L_t)^r\) for fixed \(C,\ 0\le r<1\), and the same \(x,y,\rho\). On prefix lengths \(T\to\infty\) where at least a fixed positive fraction of \(t<T\) are so marked,
\[
                         L_T\ge T^{1/(2x+\sigma_*)-o(1)}.         \tag{12}
\]
For each arbitrarily small fixed \(\epsilon>0\), the dyadic bands up to \(L_T\) obey (9) with \(x,y,\rho\) enlarged by \(\epsilon\), since \(H\le L_t<2H\). Sum the bounds by a geometric series and absorb the fixed initial omission. Then take the limit in \(\epsilon\). If \(x+\sigma_*<1\), (11) also gives only \(o(L_T)\) marks near the stated small primes for fixed positive \(b,c\) with \(c\le\sigma_*\) and \(b+c<1-x-\sigma_*\), using slightly enlarged exponents as needed.

As a concrete range, let \(y=0,\ x=1/2,\ \rho=3/10\). For a single selected prime, (7) permits this size. The marks account for at most \(H^{4/5+o(1)}\) total gain and \(H^{13/10+o(1)}\) dates. A fixed positive density along a sequence of prefixes forces \(L_T\ge T^{10/13-o(1)}\) along it. For \(b=c=1/12\) the exceptional count in (11) is \(H^{29/30+o(1)}\) or smaller.

These are upper bounds on occupation for a particular profile. An orbit could spend most of its time outside that profile or spend many low-gain dates inside the short covering intervals. No positive lower exponential rate follows. The estimates give a precise condition on the surroundings of a frequently recurring concentration without assuming that all those dates have the same label or exponent.
