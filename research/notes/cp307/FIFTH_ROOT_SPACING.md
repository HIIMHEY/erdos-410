# Cp307. Fifth-root spacing and a three-step reciprocal estimate

Codex, solo solver, unconditional paper work with exact checks, independent audit pending. This addresses the nearby quartic triple in [cp243 CAPACITY](../cp243/CAPACITY.md), audited in [cp245](../cp245/AUDIT_CP240_244.md). The hypothesis on the number of outgoing prime copies below is significant. No abc or conjectural count of powerful values is used.

Let \(a_{t+1}=\sigma(a_t),\ L_t=\log a_t\). Write \(p^e\parallel a_t\), \(U_{e+1}(p)=1+\cdots+p^e,\ n_p=\Omega(U_{e+1}(p))\), counting repetitions. A copy \(p\to q\) means one occurrence of \(q\) in this product. Define
\[
 S_t=\Omega(a_t),\qquad Z_t=\sum_{p^e\parallel a_t}e/\sqrt p,\qquad
 W_t=\sum_{p^e\parallel a_t}e/p,\qquad
 D_t=\sum_{p\to q}(p^{-1/4}-q^{-1/4})^2 .
\]

**Theorem.** There are absolute \(P_0,c,C>0\) with the following property. On an interval \(0,\ldots,N\) suppose all primes are at least \(P_0\), all full exponents are in \(\{2,4,6\}\), and every source on steps \(0,\ldots,N-1\) has \(n_p\ge e\). Then for \(0\le t\le N-4\)
\[
 Z_{t+3}-Z_t\ge c(W_t+W_{t+1}+W_{t+2})\ge c\, Z_t^2/S_N .             \tag{1}
\]
In particular the length remaining from any date \(v\le N\) is at most \(C(1+S_N/Z_v)\). If a positive fraction \(\rho\) of the \(S_v\) copies are at \(p\le Y\), and \(S_N\le K S_v\), this is \(O(1+K\sqrt Y/\rho)\). More generally on \(H\le L_t\le 2H\) the number of dates with **log mass share** at least \(\rho>0\) below \(2\le Y\le H^B\) is \(O_B(1+\sqrt Y/\rho)\). In particular there are only \(O_\rho(H)\) such dates at \(Y=H^2\). Neither an upper bound on the other primes nor a prescribed wiring is required.

## 1. Algebraic spacing of three quartic suppliers

Let \(q>100\) be prime and let three distinct odd primes \(p_i\) within \(q/100\) of \(q\) have \(q\mid U_5(p_i)\). Then
\[
                  \max_i|p_i-q|\ge q^{3/4}/8.                       \tag{2}
\]
Their residues are distinct and have order five. Fix a generator \(z\) of this subgroup and place the three shifts \(p_i-q\) in their positions among \(z,z^2,z^3,z^4\) modulo \(q\). Fill the missing entry by minus one minus the sum of the three shifts. With \(u_0=1\) the five integers have sum zero, agree with \(z^j\) modulo \(q\) and have magnitude at most \(1+3D\), \(D=\max_i|p_i-q|\).

Form \(v=(u_0,u_1,u_2,u_3)\), and apply the linear shift \(T(v)=(u_1,u_2,u_3,-\sum_{j=0}^3 u_j)\). The four rows \(v,Tv,T^2v,T^3v\) are linearly independent over the rationals. Indeed \(\Phi_5(T)=0\) by the five-term shift, and \(\Phi_5\) is irreducible by Eisenstein after translation. A polynomial of smaller degree annihilating the nonzero \(v\) would give a contradiction by Bézout. Modulo \(q\) the rows are \(z^i v\). Subtract multiples of the first row from the other three. The nonzero integer determinant is divisible by \(q^3\). Hadamard bounds its absolute value by \(16(1+3D)^4\le(8D)^4\), proving (2).

This calculation does not require any \(q^3\) valuation. It uses all three distinct suppliers. More generally the same argument for an odd prime index \(\ell\) and \(\ell-2\) distinct nonidentity roots with short lifts gives \(\max|u_j|\gg_\ell q^{(\ell-2)/(\ell-1)}\) on those lifts, by completing one missing root and using the \(\ell-1\) dimensional shift.

## 2. Why a six pays for spacing

Call a copy near when \(|p/q-1|<1/100\). For any other copy the square in \(D_t\) is at least \(10^{-6}\max(1/p,1/q)\). Indeed after dividing by the larger inverse square root, the gap factor is at least \((1-(100/101)^{1/4})^2>10^{-6}\). On a near copy the mean value theorem gives
\[
 (p^{-1/4}-q^{-1/4})^2\ge \frac{1}{25\sqrt q}\left(\frac{p-q}{q}\right)^2.
\]
If a target \(q\) of full exponent six has only near suppliers, none has exponent six, since order seven would give \(q=1\bmod7\) and seven on the next date. The same exclusion of self-supply by exponent type holds at two and four using 3 and 5. This is the reason for the spare following date.

By cp243 §2 at most one near quadratic supplier occurs and it has multiplicity one. Indeed two different roots would give even shifts summing to \(-1\bmod q\), impossible by size, and \(p^2<U_3(p)<(p+1)^2\). There are at most three distinct near quartic suppliers by the same sum-of-roots parity. At most one has multiplicity at least two. Otherwise \(1,p,r,p^2,pr,r^2\) for two such distinct primes are six different odd integers less than \(2q^2\), all fifth roots of unity modulo \(q^2\), pairwise incongruent by parity. There are only five roots by lifting. No near quartic supplies four copies since \(p^4<U_5(p)<(p+1)^4<2q^4\).

Consequently the only way to fill six entirely with near copies is one quadratic and three distinct quartics with multiplicities \(3,1,1\). This recovers the difficult case in cp243. By (2) at least one quartic then contributes at least \(1/(1600q)\) to \(D_t\). A far supplier also pays a fixed multiple of \(1/q\). Thus every six is paid at its own scale, regardless of the frequency of the triple divisibility.

## 3. From local costs to (1)

Let \(W_t^{(j)}\) denote the part at exponent \(j\). For \(0\le t\le N-2\) and an absolute \(K\), the following inequalities hold:
\[
 \begin{split}
 W_{t+1}^{(6)}&\le K D_t,\\
 W_{t+1}^{(4)}&\le K(D_t+W_t^{(6)}),\\
 W_{t+1}^{(2)}&\le K(D_t+W_t^{(6)}+W_t^{(4)}),\\
 W_t&\le K(D_t+W_{t+1}).
 \end{split}                                                         \tag{3}
\]
The first is §2. A four with no far supplier needs at least one six since it cannot take a four and can take at most one near quadratic. A two without a far supplier needs a four or six. Select one appropriate copy per such target. For each \(p\) the total number of its near copies is at most \(2e\), since each costs at least \(\log(p/1.01)\) and the packet has log at most \(e\log p+1/p\) for \(e=1\), or at most \(e\log p+2/p\) in general. Thus \(1/q\) is charged to \(O(1/p)\) with bounded total charges per input copy. For the last inequality take \(e\) output copies per row, possible by \(n_p\ge e\), and use either the far lower bound or \(1/p\ll1/q\). Full column counts finish the comparison. One may take \(K=10^8\).

Write \(\mathcal D=D_t+D_{t+1}+D_{t+2}\). Substitution in the first three inequalities gives \(W_{t+3}\le(3K+3K^2+K^3)\mathcal D\). The last inequality then gives \(W_t+W_{t+1}+W_{t+2}\le4K^6\mathcal D\). These comparisons hold for every \(t\le N-4\).

For real \(x,y\), the convexity remainder
\[
 e^{-y/2}-e^{-x/2}+\tfrac12 e^{-x/2}(y-x)
       \ge (e^{-y/4}-e^{-x/4})^2
\]
follows from \(e^u\ge1+u\). Sum at \(x=\log p,\ y=\log q\) over all copies. With \(g_p=\log(U_{e+1}(p)/p^e)\le2/p\), the result is
\[
 Z_{t+1}-Z_t\ge D_t+\sum_{p^e\parallel a_t}
   \frac{(n_p-e)(1+\tfrac12\log p)-g_p/2}{\sqrt p}
 \ge D_t-P_0^{-1/2}W_t.
\]
Sum three steps, and choose \(P_0\) so large that \(4K^6 P_0^{-1/2}\le1/2\). The first bound of (1) follows. Finally \(S_t\) is nondecreasing and \(Z_t^2\le S_t W_t\) by Cauchy. This proves (1).

## 4. Time and height consequences

Since \(Z_t\le S_N\), (1) implies
\[
 \frac1{Z_t}-\frac1{Z_{t+3}}\ge
 \frac{c}{S_N(1+c Z_t/S_N)}\ge \frac{c}{(1+c)S_N}.
\]
Telescoping every third date from \(v\), with at most three final steps, proves the remaining-length claim. For the band statement, \(S_N\ll H/\log H\) by separating primes below \(\sqrt H\) using the bounded exponents. At any date with the stated log share, \(Z_v\ge\rho H/(\sqrt Y\log Y)\). Apply the estimate from the **first** such date. This proves the claimed bound, with \(Y\le H^B\). It suffices throughout to take a fixed subinterval ending before the next change of band.

A second consequence is a bound on total log gain even when the prime span is unrestricted:
\[
 L_N-L_0\ll 1+Z_{N-1}+\sum_{j=\max(0,N-3)}^{N-1} W_j
      \ll 1+\frac{\sqrt{L_N}}{\log(2+L_N)}
\]
for \(N\ge1\). Indeed the gain is at most \(W_t\) since \(e\ge2\). Sum (1) in disjoint triples ending at \(N-1\), starting at one of the first three dates. Charge any leftover initial dates separately by \(W_t\ll\sqrt{L_N}/\log(2+L_N)\). To obtain the first displayed inequality with only terminal leftovers, instead start at 0 and stop at the last complete triple ending by \(N-1\). If this endpoint is \(N-2\) or \(N-3\), bound its \(Z\) by the one-step inequality of §3 iterated to \(N-1\). For any date \(Z_t\ll\sqrt{L_N}/\log(2+L_N)\) by separating primes below \(L_N\) and summing \(p^{-1/2}\) there by the elementary prime count, then using \(\sum e\log p\le L_N\) above. Also \(W_t\le Z_t\).

## 5. A separate bound for every bounded exponent range

For a different useful regime, let \(H\le L_t\le2H,\ e\le E\) fixed on all dates, and suppose now \(n_p=e\) on each source row. There is no restriction to \(\{2,4,6\}\). For \(2\le P\le H^B\) and fixed \(B>0\), write \(K_t\) for the number of input copies at \(p\le P\). Then
\[
 \sum_{t<N} K_t^3\ll_E P^2 H\log(2P).
                                                                         \tag{4}
\]
In particular the number of dates with log share at least \(\rho>0\) there is
\(\ll_{E,B} 1+\rho^{-3}(P/H)^2(\log H)^4\).
For \(P\le H^{3/2-\delta}\) with fixed \(\delta>0\) this is \(o(H)\) at fixed positive share.

For the local count, fix a nonzero signed difference \(s=p-q\) with \(|\log q-\log p|\le u<1/10\) and \(p\le P\). Then \(|s|\le2uP\), \(q>2|s|\), and \(q\mid U_{e+1}(s)\). When \(s=-1\) and \(e\) odd the polynomial vanishes. In that case one of the primes equals 2 and the other 3, incompatible with this log tolerance. In all other cases the nonzero integer has magnitude at most \((1+|s|)^e\), so at most \(e\) distinct primes \(q>2|s|\) divide it. Each fixes \(p\), and the multiplicity is at most \(e\) by the count hypothesis. Also \(p=q\) is impossible. Hence the total number of short copies per date is \(O_E(uP)\), with no constant term. As \(K_t\le E P\), choosing \(u=c_E K_t/P\) with sufficiently small \(c_E\) gives squared log displacement at least \(c'_E K_t^3/P^2\) on the selected edges whenever \(K_t>0\).

To sum, use the convex function \(f(x)=x^2\) on \(0\le x\le\log(2P)\), continued linearly with the same slope above. For \(x=\log p\le\log P\), \(y=\log q\ge0\) with \(|y-x|\ge u\), the remainder \(f(y)-f(x)-f'(x)(y-x)\) is at least \(u^2\) by monotonicity away from \(x\) and the quadratic range. On each row the tangent term sums to \(f'(x)g_p\ge0\), since \(n_p=e\). Thus the potential \(\sum e f(\log p)\) increases at least by the required amount and is at most \(4H\log(2P)\). This proves (4) using the capped remainder, even if some outputs exceed the cap. The share consequence uses \(K_t\ge\rho H/\log P\).

## 6. Scope and reproducibility

The two results have different count hypotheses. The first includes quadratic rows with two or more output copies and allows arbitrary surpluses in the three specified exponent types. The second requires equality of counts on every row and permits any fixed exponent bound. They do not show that such intervals cover a positive proportion of any slow prefix, nor do they bound the number of restarts after a deficient row or an exceptional prime. For \(B>2\), even the first bound \(O(\sqrt Y)\) is too large at \(Y=H^B\) to force linear residence. The original growth targets remain open.

The [integer checks](../../experiments/cp307/spacing.py) cover 2,252 choices of missing fifth root for primes below 20,000, all near-six capacity partitions and rational margins. These finite tests illustrate the argument. The determinant proof is uniform. [Output](../../experiments/cp307/OUTPUT.txt). Run in the problem directory with pinned CPython 3.12.13.

```powershell
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp307/spacing.py
```
