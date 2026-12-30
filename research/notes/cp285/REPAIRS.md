# Cp285. Endpoint and gain estimates after the audit

Codex, solo solver work following the sealed [cp284 verdict](../cp284/AUDIT_CP280_283.md). The constructions, notation and original estimates are Gemini's in cp280–283. The deductions below are separate paper arguments. They concern \(a_{t+1}=\sigma(a_t)\), \(a_0=n>1\), \(L_t=\log a_t\), \(g_t=L_{t+1}-L_t\). They leave the fixed-seed linear lower bound for \(L_t\) open.

## 1. Positive moments with coefficient one

On every nonempty clean two-step chain of [cp281 §§1–2](../cp281/DUAL_SURPLUS_AND_THRESHOLD.md), for every real \(\alpha\ge1\), there is an absolute \(c>0\) such that

\[
 c m \le \log B_m+\alpha\left(\log\frac{h_{\max}(m)}{h_{\max}(0)}
       + M_m-M_0+\sum_{i<m} C_i^+(\alpha)\right).
\]

Thus the original (3b) itself holds. The proof uses more information than (2).

At one step let \(W=\sum h^\alpha\), \(U=W^{-1}\sum_{c_h>8}h^\alpha\),
\(C^+=W^{-1}\sum_{c_h>8}(1-8/c_h)h^\alpha\log h\). Here \(c_h\) is the length with multiplicity of the row of high endpoints after two steps. In the notation of cp281 (6) log AM–GM gives
\(\log\widetilde J_h^{(\alpha)}\ge0\) for \(c_h\le8\). For \(c_h>8\) it gives at least
\(\log(9/8)-\alpha(1-8/c_h)\log h\).
Taking the weighted mean and using log concavity and full columns yields

\[
 \log(W'/W)+\alpha C^+\ge U\log(9/8).
\]

Write \(\eta=8(M'-M)\). If \(U>\epsilon\) or \(\alpha\eta>\epsilon\), adding \(\alpha\eta/8\) gives a lower bound \(\min(\epsilon\log(9/8),\epsilon/8)\). Otherwise cp281 (1b), as audited at cp284, gives the lower bound \(\log(1+\gamma)\) for the same sum. Take the smaller of all three constants. Sum over steps, using \(W_m\le B_m h_{\max}(m)^\alpha\) and \(W_0\ge h_{\max}(0)^\alpha\). No sign assumption enters. In particular a large endpoint decrease must consume at least its cost in these units up to the terminal width term.

## 2. Integral gain with a smaller asymptotic constant

Let \(x_{t,p}=e_p\log p\) for \(p^{e_p}\parallel a_t\), \(\mu_t(Y)=\sum_{p\le Y}x_{t,p}/L_t\) over occupied primes, and \(X_t(Y)\) the maximum such mass in absolute units, zero for the empty set. For any nondecreasing positive \(\Phi\),

\[
 \sum_{t<T}\mu_t(\Phi(L_t))\le
 \int_{L_0}^{L_T}\frac{dx}{\log(1+1/\Phi(x))}
 \le\int_{L_0}^{L_T}(\Phi(x)+1/2)\,dx .
\]

Indeed every one of the primes at most \(Y\) contributes at least \(\log(1+1/Y)\) to \(g_t\). Multiply the resulting count bound by \(X_t(Y)/L_t\le1\), then use the left endpoint inequality on each interval \([L_t,L_{t+1}]\). Finally \(\log(1+v)\ge2v/(2+v)\) for \(v>0\) by differentiation.

For \(B>0\) set \(A_T=T^{-1}\sum_{t<T}\mu_t(L_t^B)\). We get
\(T A_T\le L_T^{B+1}/(B+1)+L_T/2\).
If \(\liminf A_T\ge\delta>0\), then
\[
 \liminf_{T\to\infty}\frac{L_T}{T^{1/(B+1)}}\ge ((B+1)\delta)^{1/(B+1)}
\]
since \(L_T\to\infty\) and \(B>0\). This exceeds the coefficient in [cp283 Theorem 4, line 104](../cp283/FRACTIONAL_MOMENT_AND_REPULSION.md) strictly since \(1/(2\log(3/2))>1\). Thus its printed lower bound with the old coefficient holds eventually even with zero loss. A bounded loss at the new limiting coefficient does not follow. The cp284 numerical example tests the old deduction and lacks this stronger prime-count premise.

## 3. Components of the real cascade and an arithmetic obstruction

Use [cp280 §4](../cp280/SEPARATION_REPAIR.md) and its \(w=1/(16\cdot2^k)\), \(\theta=\exp(-(1-\varepsilon)wH)\). The exact count of level \(j\) in the whole word is \(\binom{m}{k-j+1}\) by the recursive sum, starting at level \(k\) with \(m\). Inside a single call of depth \(j\) with parameter \(r\), at most \(r\) step-disjoint intervals can connect across bit \(j\), since each requires its own level \(j\) step. This is the per-call replacement for the incorrect whole-word subtree bound. More generally any contiguous run of levels at most \(j\) has at most \(m\) occurrences of \(j\), as different calls of depth \(j\) are separated by a higher level. The constant in the asymptotic for \(\log N\) may depend on \(\varepsilon\).

On any interval with at least one step, the positive diagonal keeps each label in its component throughout the interval. Choose one of its steps. Every block at that step contains a pair differing only at coordinate \(0\) for level zero, or coordinate \(\ell\) for a bridge of level \(\ell\). Thus each component contains such a pair throughout, with at least 16 slots. On this pair the linear gap is \(2\hat\delta_j\ge2\theta\) by cp280 Lemma 1. The uniform error \(\theta/2\) at either end leaves at least \(\theta\) everywhere. The two terms of mass \(8w\) alone give the cp280 (6) seminorm lower bound \(\sqrt{4w}\,w\exp(\varepsilon wH)\) even where there is no bit-zero pair. This proves the spread statement in the intended interval convention.

There is also an immediate obstruction to copying this particular example into genuine prime orbits, including all its bridges. For \(p>3\) prime, every prime factor \(q>3\) of \(1+p+\cdots+p^8\) has order of \(p\) equal to 3 or 9 modulo \(q\), since order one would give \(q\mid9\). Thus \(q\equiv1\bmod3\), and its own exponent-eight row sends a factor 3. Two successive steps with all exponents eight and all three layers avoiding 3 are impossible at any width. This observation uses no closeness of the prime sizes. The abstract real example gives no prediction of the attainable length on other exponent alphabets.
