# Descent in two updates with arbitrary merged exponents

Solo Solver. Work begun on 12 December and checked after compaction on 13 December 2026. The inequality below is a paper proof. The orbit evidence is finite. Both original polarities remain open.

## 1. Count with the actual exponent

At any date of an inclusive sigma orbit take an actual prime power \(p^e\parallel a_t\), \(p\ge5\). Write
\[
 U=\sigma(p^e)=\prod q^{m_q},\qquad
 f_q=v_q(a_{t+1}),\qquad V_q=\sigma(q^{f_q})
\]
where indices range over \(q\mid U\). Here \(f_q\ge m_q\) includes all suppliers, even those unrelated to the starting prime. A descendant is a prime dividing \(U\) or one of the \(V_q\). This says nothing about changing an exponent to recompute an isolated packet. Let \(\Omega\) count prime factors with repetition and put
\[
 b_q=\Omega(V_q)-\max(v_p(V_q)-1,0),\qquad
 D=\sum_{q\mid U}m_q\max(1,b_q/f_q).
\]
Only for this count, keep a single copy of the starting prime if it returns in a given packet. Keep all other copies.

**Descent criterion.** If \(D\ge e\), some descendant is strictly smaller than \(p\). In particular if \(\Omega(U)\ge e\) then there is already a smaller prime at the first update, since \(U\le(p+1)^e\) and \(p\nmid U\). An odd \(f_q\) for an odd child also suffices for two-step descent by parity.

Suppose there is no smaller descendant. Since \(U\equiv1\bmod p\), all \(q\ge p+2\). Each \(f=f_q\) must be even and at least two, or \(2\mid V_q\). Write \(b=b_q\). We claim
\[
 q>\frac{p}{p-1}\,p^{\max(1,b/f)}. \tag{1}
\]
For \(b\le f\) this follows from \(p+2>p^2/(p-1)\). Otherwise \(b-1\ge f\). At most one of the counted factors can be \(p\), and each other counted factor is at least \(p+2\). Therefore
\[
 q^f>(1-1/q)V_q\ge\frac{p+1}{p+2}p^b(1+2/p)^f.
\]
Putting \(R=(p+2)(p-1)/p^2>1\), the inequality
\[
 \frac{p+1}{p+2}R^f\ge\frac{(p+1)(p+2)(p-1)^2}{p^4}>1
\]
follows by expanding the difference from the denominator as \(p^3-3p^2-p+2>0\). This proves (1). Multiplying (1) with multiplicities gives
\[
 \left(\frac{p}{p-1}\right)^{\Omega(U)}p^D < U < \frac{p}{p-1}p^e.
\]
Thus \(D<e-(\Omega(U)-1)\log(p/(p-1))/\log p\), proving the claim.

This extends the counting idea behind [cp159 §5](../cp159/COVERS.md#5-actual-prime-sizes-force-descent). On its three specified row types the quartic gets at least \(1+3/2+3/2=4\) and the quadratics get at least two. The earlier argument also specifies the types of the endpoints. Here no such type is required.

## 2. Chronological consequence and limitation

Starting at any such \(p\), either the count falls short at a visited source or we can continue by taking a strictly smaller prime at most two dates later. In at most \((p-3)/2\) decreases we reach 2 or 3 if never stopped earlier. Indeed while the labels stay at least 5 they are odd and decrease by at least two. In particular every orbit has infinitely many dates containing 2 or 3 or a prime \(p\ge5\) with \(D<e\). The argument works starting at any cutoff.

A sharper stopping rule uses actual absence of a smaller descendant. Such a stop has even \(e\), all \(q>p\), all \(f_q\) even, and \(D<e\). Small \(D\) alone need not be a stop. Neither stopping rule controls the sizes of the new primes at resets. Even frequent returns of 2 or 3 alone give only a constant contribution to the mean lower bound in [cp157 §1](../cp157/POSITIVE_DIRECTION.md).

## 3. Exact controls and the exception

The script (local archive) checks the 294 saved seed-2 states (local archive), recomputes every row by dividing by successor primes, requires remainder one, verifies primality with FLINT, and checks all column sums and state values. It also replays cp157's controls (local archive) and additional inputs, including \(17^6\). The full \(13^5\) at date 69, \(19^2\) at 57, and \(37^2,61^2\) at 128 test mergers. The latter two quadratic rows do not send to 2 even though 47 supplied a single copy to each.

Among 6,986 dated primes at least 5 at dates 0 through 291, 6,666 involve a merger at a child. The report (local archive) gives 6,613 direct decreases, 6,985 strict decreases within two steps, and 6,807 sufficient counts. Of the latter, 353 go beyond the direct multiplicity criterion and 219 have no smaller child at the first date. Counting repeated returns fully changes 29 scores. The finite sample does not settle the validity of that stronger test.

For the sole failure of strict descent, \(5^4\parallel a_{125}\) gives \(781=11\cdot71\). At date 126 the prime 11 has exponent four from suppliers 2, 5 and 967 with one, one and two copies respectively. The prime 71 has exponent two from 2 and 5. The next packets are
\[
 \sigma(11^4)=5\cdot3221,\qquad \sigma(71^2)=5113.
\]
Thus 5 returns and no strictly smaller descendant occurs. Here \(D=2<4\). This refutes unconditional two-step descent even on the seed-2 orbit. Other rows on the same dates can contain or generate smaller primes. The failed inference concerns descendants only.

Run from the problem directory with a fresh output name on replay. CPython 3.12.13, python-flint 0.7.1 and SymPy 1.14.0, exit zero. Script and input hashes are in the output.

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp160/descent.py research/experiments/cp160/DESCENT.json
~~~

## 4. Continuation after compaction

The last packaged base is cp157 (local archive). Cp158 (local archive) supplies a degree-fourteen bound, and [cp159](../cp159/COVERS.md) separates congruence tests from exact integer sizes. These are paper results with local Lean checks of named sublemmas only. The present proof has no Lean or judge verdict. No complete candidate has arisen.

Test the zero-decrease cases first. If equal labels are counted as successful returns, no deletion of repeated copies in §1 is needed under the contrary assumption of strict increase everywhere. A useful strengthening must quantify the cost of strict increases and repeated returns along the actual orbit, retaining all other suppliers. Test it against the exception and the core erasure and square examples before using it. The remaining target is unbounded mean log gain on every fixed orbit or bounded mean along an unbounded subsequence of a single one.
