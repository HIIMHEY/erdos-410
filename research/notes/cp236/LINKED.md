# Linked readings and strict order of matching prime transfers

Solo Solver. Paper argument, pending independent audit. Use the notation of
[cp235](../cp235/RECURRENCE.md) throughout. A word remembers the ordered full exponents
and all the integers \(m_{ij}=v_{q_j}(\sigma(p_i^{e_i}))\), with one consistent ordering
at a shared date. Put \(F_{ij}=m_{ij}/e'_j\). Its columns sum to one. A component
here is a sequence of nonempty sets of indices with no edges crossing to its
complement in either direction. Its integer therefore evolves by inclusive sigma
on its own. Write \(h_i=e_i\log p_i\), \(L=\sum h_i\) in that component and
\(g_i=\log(\sigma(p_i^{e_i})/p_i^{e_i})\). Then
\[
 h_t=F_t h_{t+1}-g_t,\qquad L_{t+1}-L_t=\sum_i g_{ti}.
\]
All primes exceed \(X\), all integers are at most \(X^B\), \(B\ge2\) fixed.
Set \(H=\log X\). Numbers of rows, exponents and column denominators are bounded by B.

## 1. An actual linked tensor calculation

Use the finite placed tensor rules in [Simultaneous adelic comparison, §§1.1–1.2](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L114-L220)
and the idea of attaching a further reading with the preceding ones retained
([§§C1–C2](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L2367-L2476)).
Here the objects are ordinary finite tensors at distance one. We compute their
increments directly, with no use of cone limits, a global existence theorem or a
Diophantine corollary.

Give each edge \(ij\) a positive mass \(b_{ij}\) on the support, total M. Put
\(w_i=\sum_j b_{ij}\), \(u_j=\sum_i b_{ij}\).
The later vertices carry bounded real values \(z_j\). Let
\(y_i=\sum_j b_{ij}z_j/w_i\). Sample an edge with probabilities \(b/M\),
then a sign s with probabilities \((1\pm\epsilon z_j)/2\).
First take rational data and sufficiently small rational \(\epsilon\).
For n divisible by a common denominator, take the set A of strings of triples
with these exact frequencies. At point 0 retain the full string a. At point 1
read any sublist D of its three coordinates. The tensor is
\[
                    T_D=\sum_{a\in A}[a]_0[D(a)]_1.
\]
All four readings \(i,(i,s),(i,j),(i,j,s)\) use **the same** assignment set.
At either geometric or finite local value the answer is exactly
\(\log|\{D(a):a\in A\}|\). One can select a single lift per output and obtain
the identity wire by integral projection. Conversely send each first basis vector
of the wire to the sum of all lifts of its index. The image is the entire
type class of the corresponding marginal, by permuting the string positions.
Thus after division by n its log size tends to the marginal entropy, by the
multinomial formula. These equalities have elementary matrix proofs too.

Compare the increment of s given i to its increment given both i and j, taking
the displayed type limits first. The difference is
\[
 M^{-1}\left(\sum_i w_i f(\epsilon y_i)-\sum_j u_j f(\epsilon z_j)\right),
 \qquad f(x)=-\sum_{\pm}\tfrac{1\pm x}2\log\tfrac{1\pm x}2 .
\]
The first conditional sign bias is \(\epsilon y_i\) and the second is
\(\epsilon z_j\). Continuity gives the formula for real data, keeping zero
edges absent. Since \(f''(0)=-1\), M times the second derivative at zero is
\[
 \sum_j u_j z_j^2-\sum_i w_i y_i^2
       =\sum_{ij} b_{ij}(y_i-z_j)^2=:E.                         \tag{1}
\]
The right side also follows by expanding squares. In contrast to a separate
loss for each time, the conditional difference keeps the masses of the actual
edges and works for unequal incoming and outgoing vertex weights. This is a
direct finite ATG computation with an elementary evaluation. No advantage of
the general adelic height inequality is claimed.

## 2. An exact comparison of two occurrences

Take two copies of one word of length l in actual intervals, tracking the same
component in their common numbering. They may overlap. Let \(\Delta h\) be
second minus first. At each row use the increasing function
\[
 \psi_e(x)=\log\sum_{a=0}^{e}\exp(ax/e).
\]
For \(x/e\ge H\) its derivative is in \([1-C/X,1]\), by the geometric
series for the deficit from 1. The secant identity is exact, even at equality
where we use the derivative,
\[
       \Delta h_t=D_tF_t\Delta h_{t+1},\qquad
       1\le (D_t)_{ii}\le 1+C'/X .                             \tag{2}
\]
Here D is diagonal with reciprocal secant slopes. In particular treating
the shift \(g\) as an independent error for each occurrence would lose information.

Transport the **first** terminal vector \(w_l=h_l/L_l\) by
\(w_t=D_tF_t w_{t+1}\), and set \(z_{ti}=\Delta h_{ti}/w_{ti}\).
Suppose \(l\le X^{1/4}\). Every \(w_{ti}\ge1/B\), since the unperturbed
transport of \(h_l\) dominates \(h_t\). The total \(W_t=\sum_i w_{ti}\)
is between 1 and \(\exp(C'l/X)\le2\) for large X. Uniformly in t,
\[
                w_{ti}/W_t=h_{ti}/L_t+O_B(l/X).                \tag{3}
\]
Indeed the unperturbed transport differs from \(h_t/L_l\) in 1-norm at most
\(\sum_{j=t}^{l-1}\|g_j\|_1/L_l=O_B(l/(XH))\), and the D factors
increase total mass by \(O(l/X)\). Normalization gives (3).

On each transition use (1) with
\(b_{ij}=D_{ii}F_{ij}w_{t+1,j}\) and \(z_j=z_{t+1,j}\).
Then \(y_i=z_{ti}\) by (2), each positive edge mass is at least \(B^{-2}\),
and \(u_j\le(1+C'/X)w_{t+1,j}\). With
\(V_t=\min_c\sum_i w_{ti}(z_{ti}-c)^2\), (1) applied after subtracting
the next minimizing constant gives
\[
                  V_t\le(1+C'/X)V_{t+1}-E_t.                   \tag{4}
\]

Call a segment connected if the **undirected layered graph** of all its edges,
including its two endpoints, is connected. Starting at its right end split the
ordered values at a gap of size at least the range divided by B. Until a row
averages both sides, every vertex stays on its original side of the gap, by
positive averaging. If there is no such row, the two colors partition the
graph without crossing edges. At the first crossing in backward order, the two
incident edges alone give \(E_t\ge\mathrm{range}^2/(2B^4)\), by (1).
Since \(V_{\rm right}\le2\,\mathrm{range}^2\), (4) contracts V by a
factor at most \(1-1/(8B^4)\) on this segment for all sufficiently large X.
A zero range stays zero. Outside the chosen disjoint segments the product of
all expansion factors is at most \(\exp(C'l/X)\).

Consequently if the suffix from t to l contains at least \(C_B H\) disjoint
connected segments with \(C_B\) large enough, then
\[
 \Delta h_{ti}=(w_{ti}/W_t)\Delta L_t+O_B(X^{-3B-5}).           \tag{5}
\]
Indeed \(V_l=O_B(H^2)\) and the minimizing mean is \(\Delta L_t/W_t\).
This holds without a lower bound on interval length in physical time between
the occurrences. For two different starts along **one** growing component,
ordered in time, \(\Delta L_t\ge(2X^B)^{-1}\) by integrality. Thus every
corresponding prime at such a position strictly increases. In particular a
prime at the beginning distinguishes all occurrences of a sufficiently
connected word within that component. Equality of exponents without equality of
the transfers would not justify (2).

## 3. Useful affine precision

If the two starts belong to one component on a window of length
\(N\le X^{1/8}\), and both positions 0 and t have the suffix in (5), let
\(p,p'\) be a chosen prime in the two copies at position 0 and \(q,q'\)
one at t. Then
\[
 q'-q=\frac{q\log q}{p\log p}(p'-p)
     +O_B\left(q\,\frac{N^2}{X^2}+q X^{-2B-3}\right).            \tag{6}
\]
To see this, \(|\Delta L_0|\ll_B N/X\) and (2), (5) give
\(\Delta L_t=\Delta L_0+O_B((l/X)|\Delta L_0|+l X^{-3B-5})\)
by summing signed masses (or positivity at every intervening date).
Equations (3)–(5), \(L_t=L_0+O_B(l/X)\) and exponentiation yield (6).
One may replace the X in the two denominators of \(N^2/X^2\) by the minimum
prime on the full window, rerunning the derivative and gain bounds. The number
of required connected segments and the absolute precision in (5) still use H.
This refinement matters when the minimum far exceeds X.
