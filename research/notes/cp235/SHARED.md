# Shared labels across actual divisor-sum transitions

Solo Solver. Paper argument, independent review pending. The new work here concerns long strings of constrained transitions, irrespective of the interrupted degree-18 computation in the sibling experiments directory.

## 1. Claim and application

Use the inclusive sequence \(a_{t+1}=\sigma(a_t)\), \(a_0>1\). Factor each date as \(\prod_i p_{ti}^{e_{ti}}\) with distinct primes and full positive exponents. Use the actual matrices
\[
 m_{tij}=v_{p_{t+1,j}}(U_{e_{ti}+1}(p_{ti})),\quad U_{e+1}(p)=\sum_{l=0}^e p^l,\qquad
 \sum_i m_{tij}=e_{t+1,j}.
\]
Say the interval admits integer weights of total at most \(S\) if
\[
 w_{ti}\in\mathbb Z_{\ge1},\qquad
 e_{ti}w_{ti}=\sum_j m_{tij}w_{t+1,j},\qquad \sum_i e_{ti}w_{ti}\le S.       \tag{1}
\]
The total is constant. The same weights must serve on both sides of every internal date, with a single matching of the labels. They can change from date to date. These are ancillary weights. No assertion is made that the actual log primes give integer weights.

**Theorem.** Fix \(B>0,S\ge1\). For large \(X\), an interval with all \(p_{ti}>X\), \(a_t\le X^B\) and (1) has length at most a power of \(\log X\) depending only on S, uniformly in the seed and the transition sequence. Even for \(w\equiv1\) no periodicity, time-independent ordering, uniform rate of mixing or irreducibility is required. This special case covers each source having exactly \(e_{ti}\) output prime factors counted with multiplicity. Constant total \(\Omega\) alone is a different hypothesis.

In particular, suppose one seed has infinitely many \(T\) with \(a_T\le T^d\) for some fixed \(d>0\). Take \(X=\sqrt T\), \(B=2d\). At most \(2X d\log T\) dates before T have a prime \(\le X\) since each contributes \(\log(1+1/X)\ge1/(2X)\) to the telescoping log growth. There is a consecutive rough interval of length \(\gg_d \sqrt T/\log T\), and all but its last term are odd squares by parity. For every fixed S even subintervals longer than the theorem's bound in this interval have to escape (1). This is a necessary condition on polynomially slow prefixes. It would not by itself give the superexponential limit in the frozen question.

## 2. The direct tensor construction

Use [OpenAI's simultaneous comparison, definitions 1.1–1.2 and Theorem 1.3](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L127-L220). The geometric and local values below are forced by the scalar and direct sum rules alone. In particular the computation does not assume abc, a spectral height estimate for curves, or the existence theorem for general tensors. The analytic formulas on these particular diagonal tensors define everything needed. We record their elementary evaluation for independent replay. This is a direct use of the ATG construction, with no claim that all its machinery is essential.

An unsuccessful first choice is a product of independent wires of dimensions \(p_{t+1,j}^{m_{tij}}\), one per pair. Its geometric cost between two sites at distance one is exactly \(\log a_{t+1}\). Its local losses vanish because the entries in each diagonal are units. This is unchanged if one assigns the same total size to fictitious independent labels. In particular it cannot identify a merger.

Instead give prime i at date t a block of \(e_{ti} w_{ti}\) slots. Assign \(m_{tij} w_{t+1,j}\) of them to j at the next date. Column sums make this an exact correspondence of all slots. Identify them through the interval, choosing any such correspondence successively. Write s for their number and \(B_t\) for the matrix averaging within each current block of this common set of s slots. Put
\[
 x_{tu}=\log p_{ti}/w_{ti},\quad d_{tu}=\log(U_{e+1}(p)/p^e)/(ew_{ti})\quad(u\text{ in block }i).
\]
Then
\[
 x_t=B_t x_{t+1}-d_t,\qquad 0< d_{tu}\le 2/X.                       \tag{2}
\]
The slot labels at a date distinguish the histories, but a prime at the end is recorded at a single finite place, including when it has several suppliers.

For \(r<b\), set \(R=B_r\cdots B_{b-1}\). For terminal q let \(c_q\) be its slot indicator divided by its terminal weight. Take a positive integer N clearing all denominators in \(Rc_q\). At three noncollinear sites of half-perimeter W use the **same** slot label at every site in the integer tensor
\[
 Z_u=\prod_q q^{N(Rc_q)_u},\qquad T_R=\sum_{u=1}^s Z_u [u]\otimes[u]\otimes[u].
\]
Equivalently each local value simultaneously measures all histories arriving at q. With \(z_q=(Rc_q)\log q\), the geometric value and the local loss at scale \(\lambda>0\) are
\[
 H=W\log s,\quad H-P_{\lambda,q}=-W\log\left(s^{-1}\sum_u\exp(-\lambda N z_{q,u}/W)\right).
\]
This uses rational integer entries, so no selection of a local law affects the answer. Summing the first derivatives at zero yields \(N\overline{x_b}\), independent of R. The comparison with the archimedean Frobenius norm at first order gives only the geometric mean bound. But the negative **second** derivative of the total loss multiplied by \(W/N^2\) gives
\[
 \mathcal E(R)=\sum_q \operatorname{Var}(z_q),\quad
 \operatorname{Var}(v)=s^{-1}\sum_u(v_u-\bar v)^2.                  \tag{3}
\]
This follows by two differentiations of a finite sum, using right derivatives at zero. The cross terms are between paths to the **same actual prime**. One can work throughout with (3) directly. Since \(Rx_b=\sum_q z_q\), its variance is at most \(s\mathcal E(R)\). For the empty product \(\mathcal E(I)\le\overline{x_b^2}\) by disjoint terminal supports.

A segment is connected when the union of its averaging cliques connects the s slots. For s at least two, left multiplication by a connected segment reduces (3) by a factor at most \(1-1/(2s(s-1)^2)\). Indeed for each starting vector \(z_q\) sort the entries and split at a largest consecutive gap g, at least the range divided by \(s-1\). Until the first averaging across that cut (in multiplication order), both sides stay in their original intervals. That averaging loses at least \(g^2/(2s)\) in variance by the sum of squared deviations of the two separated entries alone. All other averages are nonexpansive, and initial variance is at most squared range. Constant vectors need no cut. For s=1 variance vanishes identically. Thus for \(h=\log X\), a product with \(C_{S,B}h\) disjoint connected segments, for a sufficiently large constant, satisfies
\[
 \operatorname{diam}(Rx_b)\le X^{-B-2},                             \tag{4}
\]
using \(\operatorname{diam}(v)\le2\sqrt{s\operatorname{Var}(v)}\) and \(0\le x_b\le Bh\). Arbitrary intervening averages are allowed.

The next argument supplies the arithmetic beyond a bare tensor contraction. It handles sparse, changing occurrences of the lightest weight.
