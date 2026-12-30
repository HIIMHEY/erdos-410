# Cp302. Repairs after the cp301 verdict

Codex, solo solver, following Gemini cp296–300 and [the preserved pre-repair audit](../cp301/AUDIT_CP296_300.md). Paper results and exact finite checks. Independent review pending. Only §2 assumes higher abc. No assertion of external proof acceptance or of the unrestricted growth targets.

Write \(a'=\sigma(a),\ L=\log a,\ L'=\log a',\ g=L'-L,\ U_d(x)=1+x+\cdots+x^{d-1}\). Each row \(p^e\parallel a\) sends \(v_q(U_{e+1}(p))\log q\) to column \(q\). The sum over all rows and columns is \(L'\). The target for each fixed starting integer \(n>1\) is \(L_T/T\to\infty\). Our intermediate target is positive lower limit.

## 1. Simultaneous labelled pruning at height 50/3

**Unconditional exclusion.** In the relative limit of [cp296, §2](../cp296/THRESHOLD_50_3_AND_ODD_SLOTS.md) at height \(50/3\), no 59 consecutive two-step blocks \(B\to A\to B\) can all use \(N_1,M_1\), allowing arbitrary permitted permutations on every date. Here \(A=(2,2,2,2)\), \(B=(4,4,6)\). Assume all primes in the blocks and one following date are greater than 29, automatic on the diverging rough windows. This also excludes the corresponding actual fixed-length windows along any sequence satisfying the asymptotic bounds. It does not exclude mixed blocks using other matrices.

On each block write \(z\to x\to y\) for its labels. Use the ordering of the outgoing \(M_1\) on \(A\) and of the incoming \(M_1\) on \(B\), as in cp296 (4). The first \(B\) may be ordered arbitrarily within its exponent-four pair. These conventions place no restrictions on successive \(N_1\) alignments. The limiting equality in cp296 Lemma 2.2 forces the length-seven row to consume the two largest \(A\) labels, positions 3 and 4. Indeed the sum of their doubled log coordinates is \(3(y_1+y_2)+4y_3\) in log coordinates, and the lower bounds on the two endpoint coordinates of exponent six force equality. There is a strict gap between positions 2 and 3 in size order. Thus on actual prime labels the equations are
\[
 (U_3(x_i))_{i=1}^4=(y_2y_3,y_1y_3,y_1y_2^2,y_1^2y_2y_3^4),
 \qquad
 (U_5(z_1),U_5(z_2),U_7(z_3))=(x_i^2x_j,x_{3-i}^2x_{7-j},x_3x_4)
\]
for one letter \((i,j)\in\{1,2\}\times\{3,4\}\). Fix that same letter across all moduli at this step. The next block starts with this exact ordered \(y\). Modulo 7 the last two \(x\)'s are 1 by order. Each input and its packet is a unit at every tested prime, including the last \(y\)'s packets by the spare date.

Construct the directed \(z\to y\) graphs by the equations, using only units. At a new modulus, discard letters absent from the old graph. In parallel rounds delete any arc without an incoming arc at its source or an outgoing arc at its target until stable. Take the product with the old graph, matching letters, and repeat the deletion. Each nontrivial round charges at most one block from each end of a surviving walk. Prior to a new stage restrict attention to the central walk guaranteed by the old stages. This justifies adding radii even though the filters are run successively.

| modulus | local arc counts in lexicographic letter order after trimming | after product and trimming | added rounds | total radius |
|---|---|---|---|---|
|7|0,0,1,1|0,0,1,1|1+0|1|
|11|0,0,4,1|0,0,4,1|4+0|5|
|19|0,0,1,3|0,0,1,1|6+1|12|
|29|0,0,136,148|0,0,0,0|11+6|29|

A walk of 59 blocks would leave at least one arc. The real solution from cp296 remains a valid real example. Its specific unit fixed point is unique modulo 1024 by cp301. Even the family with changing alignments cannot provide the claimed congruence barrier.

The [backward calculation](../../experiments/cp302/joint.py) uses [labels.py](../../experiments/cp302/labels.py) and the cp301 residue generator. The [independent forward calculation](../../experiments/cp302/check.py) ranges over \(x\) and recovers \(y_3^3=U_3(x_2)U_3(x_1)^2/U_3(x_3)\), enumerates every cube root and tests the other equations. The exploratory [period search](../../experiments/cp302/period.py) is unnecessary for the certificate.

## 2. Closing the conditional exceptional-curve argument

Assume the rational SharpHigherABC hypothesis used for [cp244 (1)](../cp244/EXPANSION.md). At an \(M_2=\mathrm{AB}[2]\) occurrence in a rough window of height at most \(50/3\), write \(x_i,y_j\) now for limiting base log coordinates in units of \(\log X\). The output has \(y_j\ge1\), \(4y_1+4y_2+6y_3\le50/3\), so \(y_1,y_2\le5/3\). We have
\[
 2x=(y_2+y_3,\ y_1+y_3,\ y_1+2y_2+2y_3,\ 2y_1+y_2+2y_3).
\]
Every pair \(\{3,j\}\), \(j=1,2,4\), touches exactly the same three columns. Its radical log in these units is \(S=y_1+y_2+y_3\). The three differences \(x_3+x_j-S\) are respectively
\[
 (y_2+y_3-y_1)/2,\qquad y_3/2,\qquad (y_1+y_2+2y_3)/2.
\]
All are at least \(1/6\). Taking \(\eta=1/100\) leaves a strictly positive margin in \((1-2\eta)(x_3+x_j)-S\), since \(S\le25/6\) and the difference is at least \(1/6\). Thus use the **first**, radical, inequality in cp244 (1) on each pair. The two odd-square dates and coprimality to three needed there hold with the spare rough dates. The fixed additive constant divided by \(\log X\) tends to zero. All three exceptional equations
\[
 P(p_3^3,p_j^3)=0\qquad(j=1,2,4)
\]
hold simultaneously for sufficiently large realizations, where \(p_i\) are the actual primes. The coefficient of some power of the second variable is a nonzero polynomial in the first. Outside its finitely many zeros each \(p_j\) has only finitely many choices over \(p_3\). The zero-degree case already gives exclusion. Otherwise the closure after removing these vertical fibers has dimension at most one, with finitely many fixed components over the rationals. This argument uses the finite-fiber idea of [cp250 Theorem 1](../cp250/WIDTH3_COMPLETE_EXCLUSION.md) with a different pair criterion.

Apply [cp242 §1](../cp242/TERMINAL.md), audited in cp245, to this full ordered terminal tuple. Take the maximum of the finitely many required preceding depths plus one. Points require no depth. At that depth there are only finitely many preceding words in the rough window because the height bounds all exponent sums, and all are odd squares coprime to three. Hence no such \(M_2\) can occur sufficiently deep in arbitrarily large realizations. This conclusion explicitly needs preceding history. It gives no exclusion of a single isolated edge without history.

Under the same hypothesis, including ordinary rational abc as its two-term specialization, the [cp298 three-edge filter](../cp298/GLN_EXPLORATION_AND_APPLICATIONS.md) as audited in cp301 leaves only \(M_2\) in the \(A\to B\) direction in the interior. Alternatively the finite filter can use cp296's six matrices and the audited abc elimination. Taking a sufficiently long fixed window to allow the depth above, the fixed pruning margins and spare dates excludes the endpoint \(50/3\) conditionally. By diagonal selection the same fixed window has some positive height slack. If no slack existed, choosing a realization at height \(50/3+1/j+o(1)\), floor \(1-o(1)\), \(X\ge j\) with both errors at most \(1/j\) would contradict the endpoint. This uses neither an unverified width-three theorem nor a claim about the external gln proof.

## 3. Two different scales in cp297

For [cp297 Theorem 3(3)](../cp297/COMPOSITE_SIEVE_DIFFUSE_EXTINCTION.md) keep exactly its definitions of \(Y_*,Q_*,k\). Its (11) holds with **\(\min(Q_*,D+1)\)** in place of the numerator \(Q_*\). Indeed the odd divisor being unioned is at most \(e+1\le D+1\). The sieve lower bound and the selected set of rows are unchanged.

Let \(A,B>0\) be fixed, \(D\Psi\le(\log H)^A,\ M\ge(\log H)^B,\ W=\log\log H,\ k=\lfloor4AW/\log W\rfloor\). Then \(\log Y_*\gg_B W\) uniformly for large \(H\), since \(M/\log^2 M\) increases eventually and \(\log H/(264k)\gg W\). The cap on \(k\) holds. If \(\log Y_*\le W^2\), then \(\log Q_*=O(\sqrt W)\) and the log denominator is at least \((2A-o(1))W\). If \(\log Y_*>W^2\), the log denominator is at least \((4A-o(1))W\), while \(\log(D+1)\le AW+O(1)\). Thus the good-date term is at most \((\log H)^{-A+o(1)}\) uniformly, and the bad-date term is \(O_B(W^{-2})\). This proves the full range of the first corollary of (11), even with the original divisor cutoff, including the witness in cp301.

For the separate global criterion, fix \(d_0\ge3\) odd, put \(h=\tau(d_0)-1\), fix \(E\ge2\), and write \(M_T=T/L_T\). The following precise implication allows a time-independent input multiplier \(F(L_t)\ge1\). On any putative subsequence \(M_T\to\infty\), for each fixed \(\beta\in(0,1)\), suppose
\[
 \frac{1}{T}\sum_{\beta T\le t<T}
 \min\left(1,\frac{F(L_t)}{(\log\min(M_T,L_t))^h}\right)\longrightarrow0. \tag{1}
\]
Then positive lower prefix-average mass on \(p\le L_t F(L_t),\ e\le E,\ d_0\mid e+1\) forces positive lower slope, provided (1) holds on every such subsequence (or a further subsequence of each). Indeed \(Y=\sqrt{M_T}\) leaves \(o(T)\) dates with a prime \(\le Y\) at the next date, by charging \(\log(1+1/Y)\) to the gain with one endpoint omitted. Else \(U_{d_0}(p)\) divides the rough packet and cp297 (3) at \(X=L_t F(L_t)\) bounds the mass by a fixed constant times the summand, using the trivial cap 1. Strict growth ensures uniform divergence of \(L_t\) on the tail. Discard the first \(\beta T\) dates and send \(\beta\) to zero.

In particular every bounded \(F\) works unconditionally. If \(F(x)=o((\log x)^h)\), any zero-slope subsequence compatible with positive lower average must have \(\log M_T=o(\log L_T)\), since a positive limiting lower ratio along a further subsequence would give (1). This also gives \(L_T\ge T^{1-o(1)}\) for the whole sequence under that mass hypothesis, by considering any fixed power deficit. The unrestricted positive-slope implication with unbounded \(F(L_t)\) alone remains open. When using cp297 with arbitrary slowdowns we retain its proved \(\Psi(\min(M_T,L_t))\) formulation. No comparison of these two multipliers is implicit.

## 4. The sparse-length endpoint in cp300

Let \(Q=L^\alpha,\ 1/2\le\alpha<1\) fixed, \(0<\delta<1\), and let \(\mathcal E\) be \(K\) distinct odd prime lengths \(\ell\le Q^{1-\delta}\) with \(KQ^2/L\le C\min\mathcal E\), for a fixed \(C\). The empty case is trivial. For the actual rows \(S_\ell=\{\sqrt L<p\le L:p^{\ell-1}\parallel a\}\) define
\[
 W=\sum_{\ell\in\mathcal E}\sum_{p\in S_\ell}
 \sum_{Q<q\le2Q,\ q\mid U_\ell(p)}\log q .
\]
Then \(W=o(L)\), uniformly in the lists and input. The count is once per row and prime. This includes the constant-factor range following [cp300 (10)](../cp300/MOMENT_TEICHMULLER_SMOOTHNESS_REPULSION.md), with any \(0<\theta\le1\) in its stronger premise. The proof needs an additional input above the square root.

Write \(s_\ell=|S_\ell|\). We have \(\sum \ell s_\ell\ll L/\log L\). An eligible \(q\) is \(1\bmod\ell\) by order, since \(q>\ell\). The subgroup indicator of cp300, including its zero value at \(p=q\), bounds the number of incidences for this length by
\[
 \Lambda_\ell s_\ell+\sqrt{\Lambda_\ell\,\Delta\,s_\ell},
 \quad \Lambda_\ell=\sum_{Q<q\le2Q,\ q=1\bmod\ell}\frac{\ell}{q-1}
 \ll_\delta \frac{1}{\log L}.
\]
The last step is Brun–Titchmarsh using \(q-1\ge q/2\). For the square root, the sum of squares of the coefficients \(\ell/(q-1)\) over the relevant nonprincipal characters is at most \(\Lambda_\ell\). Here \(\Delta\) is a large sieve constant for those characters, on the interval to \(\lfloor L\rfloor\). For \(\alpha=1/2\) take \(\Delta\ll L\) by the ordinary large sieve.

For \(\alpha>1/2\) take \(\Delta\ll_\alpha Q^2/\log L\) by [Iwaniec, The large sieve with prime moduli, Theorem 2, (1.4)–(1.6)](https://ems.press/content/serial-article-files/39116#page=2). Use modulus cap \(2Q\), \(N=\lfloor L\rfloor\), \(D=2Q/\sqrt N\), and \(P\) the product of primes up to \(L^{(\alpha-1/2)/2}\). The support is coprime to \(P\), \(N\le(2Q)^2/\log^8(2Q)\) eventually, \(\log D\asymp_\alpha\log L\), and the product in (1.6) is \(O_\alpha((\log L)^{-1/2})\) by comparison of the Euler product with the harmonic sum. To pass from additive to multiplicative sums, expand each nonprincipal character by its Gauss sum of absolute value \(\sqrt q\). Orthogonality over all characters on the unit frequencies bounds the nonprincipal sum of squares by \((q-1)/q\) times the additive sum of squares. All nonprincipal characters at a prime are primitive.

Cauchy–Schwarz over lengths now gives
\[
 \frac{W}{L}\ll_{\alpha,\delta}
 \frac{1}{\log L}+\left(\frac{\Delta}{L}
          \sum_{\ell\in\mathcal E}\frac1\ell\right)^{1/2}. \tag{2}
\]
For \(\alpha>1/2\) the second term is \(O_C(1/\sqrt{\log L})\) with fixed \(\alpha,\delta\). At equality \(\alpha=1/2\), let \(m=\min\mathcal E\). For \(m\to\infty\) split at \(m\sqrt{\log m}\). The prime count up to the split, divided by \(m\), and the remaining \(K/(m\sqrt{\log m})\) are both \(O_C(1/\sqrt{\log m})\). When \(m\) stays bounded, so does \(K\). For each length apply Brun–Titchmarsh to the at most \(\ell-1\) residue classes per \(q\), obtaining \(O(L/((q-1)\log L))\) per class. Multiplying by \(\log(2Q)\) and summing gives \(O_\delta(L/\log L)\) per length. The two alternatives on subsequences prove the uniform assertion. No claim about arbitrary repetitions or unrestricted lists follows from (2).

## 5. Scope and local replacements

For an actual complete bipartite block use
\[
 |P|\sum_{q\in Q}\log q\le\sum_{p\in P}\log U_{e_p+1}(p)\le L'.
\]
In particular on \(q\ge L^\gamma\), fixed \(\gamma>0\), this bounds the number of edges by \(L'/(\gamma\log L)\). This works for sparse graphs too by summing the incident logs. It covers cp301's \(79^2 5^{100}\) example. Use the cp301 qualifications on the external revisions and the direct height substitution in cp299. Neither an unconditional gln theorem nor an impossibility of another application enters these repairs.

For future moment estimates take the individual modified tests \(q^a\mid U_{d/q^{v_q(d)}}(p)\), combine maxima prime by prime using CRT, and charge \(v_2(U_d(p))=0\) for odd \(d\) and \(v_2(p+1)+v_2(d)-1\) for even \(d\) at odd \(p\). In cp300 Part 2 keep the \(L^{o(1)}\) factor recorded by cp301 before absorbing it in a weaker negative power.

## Reproduction

From the problem root, pinned CPython 3.12.13, all exit zero. [Exact output](../../experiments/cp302/OUTPUT.txt).

```powershell
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp302/labels.py
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp302/period.py
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp302/joint.py
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp302/check.py
```
