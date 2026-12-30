# Cp277. How dispersed rows can feed a large prime power

Solo paper mathematics. Independent review pending. This addresses the loss of incoming mass at a growing exponent in [cp265](../cp265/UNBOUNDED_WIDTH_ATOMIC_COLLAPSE.md) with the [cp268 qualifications](../cp268/AUDIT_264_265.md). The ingredients are simultaneous residues, the product count of [cp129 §1](../cp129/MINIMAL_CLOCK_COLLISION.md) and the scales of [cp210](../cp210/LOG_PROFILE.md). No abc assumption enters. The bounds are deterministic at a single date and allow arbitrary other suppliers, prime labels and exponents.

Let \(a>1,\ L=\log a\). At a full power \(p^e\parallel a\) put \(d=e+1,\ x_p=e\log p,\ U_e(p)=1+\dots+p^e\). For \(q\mid\sigma(a)\) let \(m_{pq}=v_q(U_e(p))\). Thus \(\sum_p m_{pq}=v_q(\sigma(a))\), and \(m_{pq}\log q\) is the log mass sent on this edge. For a selected list of \(K\) distinct odd targets define
\[
                   B_p=\sum_{j=1}^K m_{pq_j}\log q_j .
\]
The list may change with \(a\). The prime power at a target can have a share bounded away from zero even though \(\log q_j=o(L)\).

## 1. Joint cap for bounded exponents

Fix \(K,E\) and \(0<\epsilon<1\). For any set \(I\) of rows with \(e\le E\) and \(x_p\le X\),
\[
 \sum_{p\in I}(B_p-(1+\epsilon)\log p)_+\ll_{K,E,\epsilon} X .       \tag{1}
\]
A refinement, along \(L\to\infty\) with \(X=o(L)\), is
\[
 \sum_{p\in I}\Big(B_p-(\log p-\log L)_+\Big)_+=o(L).               \tag{2}
\]
In particular the same allowance is shared by **all** \(K\) columns. For example, on odd squares a collection of such diffuse inputs can contribute at most half its log mass plus \(o(L)\) to these columns. For \(p\le L^b\) with fixed \(b>1\) the half improves to \((1-1/b)/2\). For \(b\le1\) the contribution is \(o(L)\).

**Proof of (1).** Write \(y=\log p\) and group \(y\in[T,(1+\epsilon/4)T)\) by geometric intervals descending from \(X\). On rows with \(B_p>(1+\epsilon)y\), round each \(m_{pq_j}\log q_j\) down to a multiple of \(\epsilon T/(4K)\). There are boundedly many vectors of rounded values since \(B_p\le e y+\log 2\le(E+1)y\). For one vector, form a common modulus \(Q\) by taking as \(q_j\) exponent the ceiling of the rounded value divided by \(\log q_j\). This is bounded above by the actual exponent at every such input. We have \(\log Q\ge(1+3\epsilon/4)T>(1+\epsilon/4)T\). All these \(p\) satisfy \(p^d=1\bmod Q\). For fixed \(d\le E+1\) there are at most \(d^K\) roots by the cyclic unit groups at odd prime powers and CRT. Equivalently one may restrict to \(q_j>E+1\) and use simple-root lifting. As \(p<Q\), the number of rows for the vector is bounded. Summing \(O_{K,E,\epsilon}(T)\) over the geometric intervals proves (1).

For (2) first let \(y>A\log L\), for fixed \(A>1\). By (1) the excess here is at most \(O_{K,E,\epsilon}(X)+(\epsilon+1/A)L\). On \(y\le A\log L\), intervals of width \(\epsilon\log L\) suffice. Write the upper endpoint as \(T\) and round each target log contribution down to a multiple of \(\epsilon\log L/K\). There are \(O_{K,E,\epsilon,A}(1)\) patterns. For rows with excess \(>3\epsilon\log L\), the common modulus has \(\log Q\ge T-\log L+\epsilon\log L\). Each of the boundedly many allowed residue classes contains at most \(1+L^{1-\epsilon}\) integers below \(e^T\). Their contribution is \(o(L)\). All rows with \(p\le\sqrt L\) together cost \(O_E(\sqrt L\log L)\), while at most \(2L/\log L\) rows have larger \(p\). Hence the rest cost at most \(6\epsilon L\) in excess. Take the limit at fixed \(A,\epsilon\), then let \(A\) grow and \(\epsilon\) decrease.

This is a bound on the collective diffuse part. The \(O(X)\) term in (1) cannot be discarded for a fixed individual macroscopic input by this proof. Compare the conditional **individual** estimates in [cp247 §3](../cp247/FRONTIER_FLUX.md).

## 2. Large exponents and different orders sharing a target

Fix \(0<\delta<1\), one odd target \(q\) and a dyadic interval \(T\le x_p<2T\). Select the rows with
\[
               e\ge E_\delta,\qquad m_{pq}\log q\ge\delta x_p.       \tag{3}
\]
There is a fixed \(E_\delta\) so that, writing \(h_p=\operatorname{ord}_q(p)\), the orders satisfy
\[
 h_p\mid q-1,\quad h_p\mid d,\quad h_p\ge \delta e/2,\qquad
 \gcd(h_p,h_z)\le C_\delta\quad(p\ne z).                            \tag{4}
\]
Consequently each selected row admits an integer \(b_p\mid\gcd(q-1,d)\) with
\[
       b_p\ge\sqrt d,\quad (b_p,b_z)=1\ (p\ne z),\qquad
       \sum_{\rm selected}\log d\le2\log(q-1).                     \tag{5}
\]
In particular there are at most \(\omega(q-1)\) rows, and at most \(D\) with \(d\le D\), on this scale. If every selected length is at least \(D>1\), the number is at most \(2\log(q-1)/\log D\).

**Proof.** A supplier has \(p\ne q\). The order-one case contributes only \(v_q(d)\), and otherwise the elementary lifting formula is
\[
                 m_{pq}=v_q(p^{h_p}-1)+v_q(d).
\]
Indeed raising a unit congruent to one modulo an odd prime to the \(q\)-th power gains exactly one valuation by the binomial formula, and raising to a power prime to \(q\) gains none. Divide out \(p-1\) also in the order-one case. Choose the threshold so that \(\log d<(\delta/2)e\log2\). The intrinsic valuation \(\nu_p=v_q(p^{h_p}-1)\) therefore satisfies \(\nu_p\log q\ge\delta x_p/2\) and \(h_p>\delta e/2\).

For two such suppliers let \(k=\min(\nu_p,\nu_z)\), \(H=\operatorname{lcm}(h_p,h_z)\). Each \(p^i z^j\) with \(i,j\ge0,\ i\log p+j\log z<k\log q\) is a different integer below \(q^k\) and an \(H\)-th root of one modulo \(q^k\). Since \(H\mid q-1\) there are at most \(H\) such roots. Flooring points in the corresponding open triangle gives
\[
    \delta^2 T^2/4\le(k\log q)^2\le 2 H\log p\log z
                           \le 8 T^2 H/(e_p e_z),
\]
where \(e_p,e_z\) are the full exponents. Hence \(\gcd(h_p,h_z)\le128/\delta^2\), using \(h_p\le2e_p,\ h_z\le2e_z\). This argument uses the intrinsic copies only in the simultaneous modulus, while the selection used the full transfers. It needs no minimal-length or descent hypothesis from [cp129's clarification](../cp129/MINIMAL_CLOCK_CLARIFICATION.md).

Put \(C=\lceil128/\delta^2\rceil\), \(R=\operatorname{lcm}(1,\ldots,C)\), \(b_p=h_p/\gcd(h_p,R)\). Two such quotients sharing a prime \(r\) would put a common power \(r^{v_r(R)+1}>C\) in the orders. Increase \(E_\delta\) until \(\delta e/(2R)\ge\sqrt{e+1}\). This proves (5) by multiplication. The bound with \(d\le D\) follows since the \(b_p>1\) are distinct and \(b_p\le d\).

## 3. What a positive incoming share requires

For one target, among rows satisfying (3) without any common scale but with \(x_p\le X,\ D\le d\le D'\), the total incoming log mass is
\[
      \ll X\min\left\{\omega(q-1),\,D',\,
                          {\log(q-1)\over\log D}\right\} .           \tag{6}
\]
One may drop any of the bounds in the minimum. The absolute implied constant follows by summing the per-scale count times \(2T+\log2\) over a geometric sequence, using \(x_p\ge\log2\). For a fixed list of targets, if \(B_p\ge\delta x_p\), assign the row to one target receiving at least \(\delta x_p/K\) and apply (6) with the corresponding threshold. All the log mass of each selected row is bounded by the same dyadic argument.

In the realization sequences of [cp265](../cp265/UNBOUNDED_WIDTH_ATOMIC_COLLAPSE.md) choose any diffuse set of input rows, meaning its maximum \(X=o(L)\), and any fixed number of receiving primes, for example the first \(K\) atoms. No ergodicity assumption is necessary. The following consequences hold.

1. If every \(\omega(q_j-1)\) is bounded, contributions from inputs whose exponents tend uniformly to infinity are \(o(L)\). For every fixed \(\delta\) the selected contributions are \(O_{K,\delta}(X)\), and the unselected ones at most \(\delta L\). For arbitrary diffuse inputs under this target condition, (2) gives the same collective allowance over the entire set, by splitting at the fixed threshold for \(\delta/K\) before letting \(\delta\to0\). The allowance may be counted just on bounded exponents, in the iterated limit as their cutoff increases.
2. For one **polynomial size** target \(q\le L^A\) with fixed \(A\), diffuse suppliers with \(e\ge L^\epsilon\) contribute \(o(L)\) for each fixed \(\epsilon>0\), by (6). The same holds for all uniformly diverging exponents with \(x_p\le L^{1-\epsilon}\), using \(\log q\ll\log L\). Thus any nonvanishing high-exponent diffuse contribution at such a target must concentrate where \(e=L^{o(1)}\) and \(x_p=L^{1-o(1)}\), hence \(\log p=L^{1-o(1)}\). In particular it cannot come from primes \(p\le L^B\) for any fixed \(B\).
3. At **arbitrary** moving targets, use the source scales \(v=\log d/\log L,\ w=\log\log p/\log L\) and the target scale \(w'=\log\log q/\log L\), with limit notation as in cp210. Any positive limiting mass from uniformly diverging exponents to one specified target is supported on
\[
                  1-v-w\le\min(v,w'),\qquad w'\le v+w.             \tag{7}
\]
Indeed in any small fixed box put \(X=L^{v_{\rm up}+w_{\rm up}},\ D'=L^{v_{\rm up}}\) and \(\log q\le L^{w'_{\rm up}}\). If the first inequality fails with fixed slack even for these upper endpoints, (6) makes the selected mass \(o(L)\), then send \(\delta\to0\). If the second fails with fixed slack, no edge is possible by size. Countably many open boxes suffice. Thus \(v+w\ge1/2\) and \(2v+w\ge1\). In particular all inputs of mass at most \(L^{1/2-\epsilon}\) with uniformly diverging exponents supply \(o(L)\) in total to any fixed number of targets. This last conclusion also follows from (6) with \(D'\le1+X/\log2\). For bounded exponents on that same range use (2).

These estimates pass from a fixed list to the total receiving atomic part by first fixing its rank cutoff and then increasing it, provided the hypotheses apply at each occupied rank. The remaining atomic tail has arbitrarily small total mass in the limiting summable sequence. To identify the input dust one may first choose a growing rank cutoff sufficiently slowly that all fixed input masses and edge sums into the fixed target list are recovered above the cutoff, by diagonal convergence. The rows beyond it have \(X/L\to0\) by the ordering. None of these arguments identifies the tails at a preassigned moving cutoff.

**Remaining obstruction.** A target with many distinct prime factors in \(q-1\) can still admit many different large orders. Pairwise control in (4) does not bound their number by an absolute constant. For bounded exponents the joint congruence bound still allows a positive fraction when the bases are sufficiently large. The argument gives no control of all transfers between two macroscopic powers, or an exclusion of the all-diffuse regime. In particular it does not prove atomic mass conservation in the presence of general Type-II atoms, exponential growth or the root limit.
