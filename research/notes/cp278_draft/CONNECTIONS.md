# Cp278. Counting connected intervals with changing real weights

Solo paper argument, independent review pending. I use the protected [cp238 uniform theorem](../cp238_work/FINAL_VERIFICATION_AUDIT.md), the arithmetic spacing idea of [cp235](../cp235/SPACING.md) and the bounded mixing question in [cp246](../cp246/PRIME_REPULSION.md) with its [cp251 audit](../cp251/AUDIT_CP246_250.md). The estimate below uses a running count of minimum-weight dates. In particular a connected interval pays once even when its length and the gaps between such intervals are arbitrary.

## 1. Statements

Let \(a_0>1,\ a_{t+1}=\sigma(a_t)\) through \(a_N\), \(H=\log a_N\). Use the distinct prime labels at each date with full exponents \(e_{ti}\), and actual multiplicities \(m_{tij}=v_{p_{t+1,j}}(U_{e_{ti}}(p_{ti}))\), \(U_e(p)=1+\cdots+p^e\). The undirected layered graph has one vertex per dated label and every edge of positive multiplicity. An interval of steps includes both its endpoint layers. Disjoint intervals may share an endpoint layer but no step. Each interval being counted has at least one step.

Assume positive **real** weights with
\[
   \sum_j m_{tij}w_{t+1,j}=e_{ti}w_{ti},\quad
   \sum_i e_{ti}w_{ti}=1,\qquad w_{ti}\ge\lambda>0 .                 \tag{1}
\]
Fix a finite subset \(\mathcal M\subset [\lambda,1]\). Assume the **minimum** weight at each source date belongs to \(\mathcal M\). The other weights may vary freely subject to (1). There is no condition on the terminal minimum beyond (1).

**Theorem 1.** The number of disjoint connected intervals is \(O_{\lambda,\mathcal M}(1+H)\). More generally, partition all the layers into any fixed collection of nonempty parallel groups with no cross edges at any step. The number of disjoint intervals connected *within every group* is \(O_{\lambda,\mathcal M}(1+H)\). The minimum test always concerns the entire layer. In particular positive density of disjoint connected intervals suffices for exponential residence.

**Theorem 2.** Without any connectivity hypothesis,
\[
                  N\ll_{\lambda,\mathcal M}(1+H)^{\lfloor1/(16\lambda)\rfloor}. \tag{2}
\]
In particular \(\lambda>1/32\) gives linear residence, and \(\lambda>1/16\) gives a constant bound even without the finite minimum assumption. This uses the independently paper-checked finite obstruction in [cp232 §13](../cp232/WIDTH2_AND_DEG16.md) in addition to the inputs above. For integer weights of total \(s\le S\) before normalization, there is a second bound
\[
 N\ll_S (1+H)^{d(s)},\qquad
 d(s)=\begin{cases}0&s<16,\\1+\lfloor\log_2(s/16)\rfloor&s\ge16.\end{cases} \tag{3}
\]
The integer case uses only the sizes of the slots, with no hypothesis on recurring words. The powers in these bounds describe a loss at successive separations. The general linear time question is open.

## 2. Contraction and a discrete spacing estimate with real masses

Write \(\mu_i=e_i w_i,\ r_{ij}=m_{ij}w'_j,\ P_{ij}=r_{ij}/\mu_i\), using primes for the next layer and suppressing dates. Each positive edge has mass at least \(\lambda\), with row sums \(\mu_i\) and column sums \(\mu'_j\). The latter uses the full merged exponents. A closed parallel group has constant mass \(s\in[\lambda,1]\), and at each date the product of its full prime powers evolves by the inclusive divisor sum on its own.

Use the within-group norm \(\|Y\|_*=(\sum_i\mu_i(Y_i-\bar Y)^2)^{1/2}\), \(\bar Y=\sum_i\mu_i Y_i/s\). It is a seminorm on vectors and a norm modulo constants. Backward \(P\) does not increase it. On any connected group interval the product contracts by a factor \(\rho_\lambda<1\). Indeed, for nonconstant terminal data divide the ordered values at a largest consecutive gap, at least \(\lambda\) times the range. In backward propagation until the first averaging row meeting both colors all values stay on their respective sides, and labels have unambiguous colors. Such a row must occur by connectivity. The decrease of squared norm at this row is at least \(\lambda/2\) times the squared gap by the two edge masses. Initial squared norm at the terminal layer is at most the squared range. Thus one can take \(\rho_\lambda=(1-\lambda^3/2)^{1/2}\). A constant vector causes no problem.

Here is the spacing estimate in the needed generality. In one group or an entire graph of mass at most one, suppose
\[
                      Y_i=\sum_j P_{ij}Y'_j-b_i,\qquad b_i\ge0.
\]
At each of \(K\) marked dates let one vertex have \(b_i\ge c>0\) and \(Y_i\) within one of \(p-A\) for a prime \(p\), with a single real translate \(A\). Suppose that
\[
 \sum_t \left(\sum_i b_i+\sum_{ij:r_{ij}>0}|Y_i-Y'_j|\right)\le C K. \tag{4}
\]
Then \(K\) is bounded in terms of \(c,C,\lambda\).

To see this, the weighted mean increases by at least \(\lambda c\) on a mark, never decreases, and travels at most \(CK\). For each fixed \(B\) only \(o(K)\) marked dates can have range at most \(B\) as \(K\to\infty\). At such marks the mean is within \(B+1\) of a translated prime. Each prime accounts for boundedly many marks and an interval of length \(O(K)+O_B(1)\) has \(o(K)\) primes uniformly in the translate. For the latter statement first sieve by a fixed primorial, allowing its prime divisors separately. The density of surviving residue classes tends to zero by the Euler product, also seen by bounding the divergent partial harmonic series by the corresponding finite Euler products.

Induct on \(\lfloor s/\lambda\rfloor\). For a single vertex per layer the range argument suffices. In general split into consecutive chunks of \(J\) marks for a fixed integer \(J\), stopping each chunk after its last marked step. At least \(K/(2J)-1\) chunks cost at most \(2CJ\). If such a chunk disconnects, some component contains at least \(\lambda J\) of the chosen witnesses. Its mass is at most \(s-\lambda\), and its cost per selected mark is at most \(2C/\lambda\), so choose \(J\) large enough to contradict induction. A connected cheap chunk has range at its first mark at most \(2CJ\) by a simple undirected path and the edge sum. This contradicts the \(o(K)\) estimate, proving (4)'s consequence.

For later use put \(G(Y)=\sum_{i,j}\mu_i\mu_j |Y_i-Y_j|\) within a group. Then
\[
 \sum_{t,\ ij:r_{ij}>0}|Y_i-Y'_j|
       \ll_\lambda G(Y_{\rm end})+\sum_{t,i} b_i .                   \tag{5}
\]
Indeed replacing \(Y'\) with its row averages loses at least
\(\sum_i\sum_{j,k} r_{ij}r_{ik}|Y'_j-Y'_k|\) in \(G\), by Jensen across distinct rows and retaining the within-row pairs. Shifting the row averages by \(-b_i\) costs at most \(2\sum_i b_i\). The endpoint differences from a row average are bounded in sum by a constant depending on \(\lambda\) times its within-row expression, since every positive mass is at least \(\lambda\). Add the shifts once per edge and telescope. Also \(G(Y)\le2\|Y\|_*\) since \(s\le1\).

## 3. Two uses of a long suffix

We work simultaneously with any collection of parallel groups. Write \(H_j\) for the log of the final integer of group \(j\). Along any family with \(N\to\infty\), the number of groups is bounded and
\[
                       \log N=o(H_j)
\]
uniformly, by cp238 on each initial group integer, taking every degree fixed before the limit. In particular all \(H_j\to\infty\). We may use such a family to disprove any failure of the claimed big-O estimates.

Put \(x_i=\log p_i/w_i,\ g_i=\log(U_{e_i}(p_i)/p_i^{e_i})\), \(d_i=g_i/\mu_i\). The exact equation is \(x=Px'-d\) with \(0<d_i\le\min(\log2,2/p_i)/\lambda\). At every date \(0<x_i\le H_j/\lambda\) in group \(j\).

Take any ordered disjoint family as in Theorem 1. Reserve the last \(O_\lambda(1+H)\) of these intervals. If there are too few, the theorem already holds. We show that at the start \(W\) of this suffix and everywhere before it, there are constants \(A_j\gg_\lambda H_j\) such that
\[
         x_{ti}=A_j+O_\lambda\big((N+1)e^{-m A_j}\big),\qquad t\le W, \tag{6}
\]
where \(m=\min\mathcal M\) (the case of an empty set has no source dates). If an unused smaller level is included, the same weaker estimate holds.

First, at the last layer of each group propagate backwards the indicator of a vertex with \(x\ge H_j\), possible by the weighted mean. In one step the mass of the positive support never decreases, and increases by at least \(\lambda\) whenever a positive row also sees a zero neighbor. Otherwise the least positive coefficient does not decrease. At an increase it is multiplied by at least \(\lambda\). A connected interval must give an increase if the support is still proper on its later side, since a lack of mixing would give a two-color separation across the interval. Thus after at most \(\lceil1/\lambda\rceil+1\) reserved intervals support is full, and every positive coefficient at any step is at least \(c_\lambda=\lambda^{\lceil1/\lambda\rceil+1}\). For \(\lambda=1\) the same statement holds directly.

For any reached vertex, with propagated coefficient \(v_i\), the true \(x_i\) is at least \(H_jv_i\) minus \(2N e^{-\lambda c_\lambda H_j/2}/\lambda\). Indeed use backward induction with the number of elapsed steps in place of \(N\). Unreached vertices need only nonnegativity. First subtract the crude constant bound on \(d_i\) to give \(x_i\ge c_\lambda H_j/2\), using \(\log N=o(H_j)\). This proves the exponential bound on the subtraction at that vertex and closes the induction. Hence on the whole earlier prefix the group primes are exponentially large in \(H_j\).

Next reserve \(\lceil C_\lambda(1+H)\rceil\) more intervals for contraction, taking \(C_\lambda\) large enough that \(\rho_\lambda^{C_\lambda(1+H)} H_j/\lambda\ll e^{-3H_j/\lambda}\). All earlier group norms of \(x\) are exponentially small in \(H_j\), since the total error from all shifts is exponentially small. The group mean changes by an exponentially small amount there as well. Take \(A_j\) to be its value at the end of this earlier prefix. We have \(c_\lambda H_j/2\le A_j\le H_j/\lambda\). Now every source prime there is at least \(\frac12\exp(m A_j)\), so all earlier shifts are \(O_\lambda(e^{-m A_j})\). Reserving one more contraction suffix of the same count proves (6) with that same \(A_j\), including the drift of the means. None of these reservations requires a bound on the number of steps between the connected intervals.

## 4. The running count and the proof of Theorem 1

For \(t\le W\) in group \(j\), set \(P_j^*=\exp(m A_j)\),
\[
   Y_{ti}=m P_j^*(x_{ti}-A_j),\qquad b_{ti}=m P_j^* d_{ti}.
\]
The recursion of §2 holds because groups are closed. Mark a source date when its global minimum is \(m\). At a label of weight \(m\), (6) shows
\[
    p_i=P_j^*+Y_i+o(1),\qquad b_i=1/e_i+o(1)\ge\lambda/2.
\]
Indeed \(Y_i=O_\lambda(N+1)\) and \((N+1)^2/P_j^*\to0\). All \(b_i\) are bounded. On an unmarked date all source weights are at least \(m+\delta\) for the gap to the next allowed minimum. Thus the sum of **all** unmarked \(b_i\)'s is \(o(1)\) by \(\log N=o(H_j)\). With just one level there are no unmarked dates. There is no gap assumption on the heavier weights of a marked date.

Let \(K(t)\) be the number of marks before \(t\), and \(V_t=\sum_j\|Y_t^{(j)}\|_*\). For a constant \(K_0\) depending only on the fixed data,
\[
                     K(t)\ge K_0\quad\Longrightarrow\quad V_t>K(t). \tag{7}
\]
Otherwise (5) on the prefix through \(t\) gives total cost (4) across all groups \(O_\lambda(K(t)+1)\). Choose one minimum witness per mark. Some group has at least \(\lambda K(t)\) witnesses. Its own translate is fixed, so §2 bounds this count, proving (7) after increasing \(K_0\).

After the first \(K_0\) marks, any step interval \([u,v)\) in the remaining prefix satisfies
\[
        V_u\le r V_v+C_\lambda(K(v)-K(u))+\epsilon_{uv},
\]
with \(r=\rho_\lambda\) if it connects every group internally and \(r=1\) otherwise. The nonnegative errors from unmarked steps have sum \(o(1)\) on disjoint intervals. This follows by applying contraction to the unshifted product and adding each shift with norm at most its absolute sum. Partition into the chosen whole intervals and the gaps, and take logs. Since \(V_v>K(v)\), the total log error above \(\log r\) is at most
\[
  O_\lambda\left(1+\sum_{[u,v)}\frac{K(v)-K(u)}{K(v)}\right)
                 \ll_\lambda 1+\log(N+1).
\]
The sum is bounded by the harmonic sum, even when one interval contains very many marks. The initial \(V\) exceeds one and \(V_W=O_\lambda(N+1)\) by (6). Hence only \(O_\lambda(1+\log(N+1))\) chosen intervals occur after that threshold up to \(W\).

For the earlier part, or the entire prefix if the threshold is never reached, delete at most \(K_0\) marked steps. At most \(K_0\) disjoint chosen intervals meet those steps. On the at most \(K_0+1\) remaining pieces the minimum set has one fewer level. Induct on its cardinality, using the actual endpoint of each piece and the same group partition. A cut through an interval at the threshold costs at most one more interval. Together with the reserved suffix this proves Theorem 1. This argument does not require every window to mix, or every date with the smallest weight to be close to the final date in ordinary time.

## 5. Separations and the length bounds

First suppose the normalized weights have a lower bound \(\lambda>1/16\), with no restriction on their minima. We prove an absolute length bound depending on \(\lambda\) by induction on \(\lfloor1/\lambda\rfloor\). In an unbounded family the number of disjoint connected intervals cannot tend to infinity. If it did, the support step of §3 applied to a single group would give exponential roughness up to the last bounded number of connected intervals. Over the earlier part all gains together are \(o(1)\). For the first 600 dates the number of remaining disjoint connections still tends to infinity, so contraction gives \(x_i=H+o(H)\) there. In particular all primes exceed \(\exp(H/16)\), while the iterates are at most \(\exp H\). This contradicts the 600-date result of cp232 §13. No minimum level is used here.

If a maximal number of disjoint connected intervals stays bounded, take successive shortest connected prefixes, restarting at each endpoint. Before its last step each such piece is disconnected or has zero steps, and the final remainder is also disconnected or empty. In any nonempty disconnected piece each component spans all its dates and is an actual orbit. A component of mass \(s\le1/2\) has normalized weights \(w/s\ge2\lambda\), so induction bounds the length of the piece. If \(2\lambda>1\) no such component exists. The zero-step and one-vertex cases require no extra assumption. This proves the constant bound.

Now restore the finite minimum hypothesis of Theorem 1. Start with one group of total mass one. Recursively consider any interval partitioned into parallel groups, keeping the weights in their original units. If any group has mass \(s<16\lambda\), normalize it by \(s\) and apply the preceding constant bound, without requiring the group minimum to be a global minimum. Otherwise there are at most \(\lfloor1/(16\lambda)\rfloor\) groups. Take successive shortest prefixes connected inside every group. Their number is \(O_{\lambda,\mathcal M}(1+H)\) by Theorem 1. Delete the last step from each such prefix. On any remaining nonempty piece, including the final remainder, at least one group disconnects, so refine it into its components. The global minimum test persists on the piece, as all the other groups are retained. The recursion has at most \(\lfloor1/(16\lambda)\rfloor\) levels at which a linear factor is lost, since the group count increases strictly before the next level. This proves (2).

Finally with positive integer weights, every separated component has its own integer weights of smaller total. At each separation choose a single component of total at most half the previous total. Theorem 1 applies anew to that component with the finite set of all normalized integer weights of denominator at most \(S\). Below 16 slots use the constant bound. This costs at most \(d(s)\) linear factors as in (3).

## 6. Scope and a switching control

An example in the leading equations illustrates the minimum hypothesis. Use three labels with all exponents alternating between 6 and 12. The column stochastic matrices \(F_{ij}=m_{ij}/e'_j\) may have rows
\[
       (1,1,1)/6,\quad (2,3,1)/6,\quad (3,2,4)/6
\]
or
\[
       (1,1,1)/6,\quad (3,4,2)/6,\quad (2,1,3)/6 .
\]
All multiplicities are positive integers and columns are full. Write the vector of masses \(e_iw_i\) as \((1/6,x,5/6-x)\). The first backward map is \(x=(7/36)+x'/3\) and the second \(x=(13/36)+x'/3\). Both preserve \([7/24,13/24]\). An arbitrary future determines a unique such weight sequence there. The minimum weight is always \(1/(6e_i)\). A non-eventually-periodic choice gives irrational \(x\), since after subtracting \(7/24\) the series is \(1/6\) times a base-three digit series with digits 0 and 1 starting at the units place. Rational base-three expansions are eventually periodic by long division. Thus no fixed bound on integer totals works on all prefixes of this word, by taking a subsequence of the finitely many normalized initial tuples and using contraction. The example checks the weight assumptions alone. It makes no assertion about prime realizations.

The two-label [cp257 control](../cp257/UNATTAINED.md) can instead have a continuum of minima. Exponential residence with arbitrary such switching, or with no positive uniform weight floor, remains open. In a separated interval the log of a group's scaled spread can increase again after the group reconnects to others. The missing inference for linear time at general fixed \(S\) is a bound on the accumulated cost of these successive separations. This is also a limitation of applying the spacing estimate to maximal connected pieces one at a time.
