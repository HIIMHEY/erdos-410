# Cp293. A bound for small output primes and a repair of cp291

Codex, solo solver. Paper deductions with finite controls. Independent review pending. This continues Gemini's [cp283 §§1–2](../cp283/FRACTIONAL_MOMENT_AND_REPULSION.md) and [cp291 Theorem 3](../cp291/SELBERG_SIEVE_AND_MESOSCOPIC_FUSION.md) after the [cp292 §6 audit](../cp292/AUDIT_CP289_291.md). The new argument bounds the mass up to a specified output cutoff directly. It gives the missing global parameter ranges, improves the endpoint and also justifies the larger dyadic cutoff from the introduction of cp291.

Write \(a_t=\sigma^t(n)\) for \(n>1\), \(L_t=\log a_t,\ g_t=L_{t+1}-L_t\) and
\[
 \mu_t(Y)=L_t^{-1}\sum_{p^e\parallel a_t,\ p\le Y}e\log p.
\]
Use \(b(u)=\log u/\log\log u,\ j(u)=b(u)/\log\log u\) for \(u\ge16\). Omit finitely many small arguments in means. Put
\[
 c_*=\frac5{519}=\frac1{103.8}>\frac1{104},\qquad \rho(R)=R\exp(-c_* b(R)).
\]

## 1. Uniform cutoff lemma

For a prime \(p\), integer \(d\ge2\), and \(U_d(p)=(p^d-1)/(p-1)\), put
\[
 B(p,d,R)=\frac{\sum_{q\le R} v_q(U_d(p))\log q}{\log U_d(p)}
\]
where sums over \(q\) are over primes. For \(R\ge16\), uniformly in \(p,d\),
\[
 B(p,d,R)\ll\frac{\log(2d)}d+
 (\log R)\left(\frac{\rho(R)}d\right)^{1/2}
 \exp(C\sqrt{\log d}) . \tag{1}
\]
In particular, for large \(R\) and \((\log R)^{2/3}\le u\le\log R\),
\[
 d\ge \rho(R)e^u \quad\Longrightarrow\quad B(p,d,R)\ll e^{-u/3}. \tag{2}
\]

**Proof.** Use [Stewart, Lemma 8 and (41), arXiv:1008.1274v1, pp. 10–12](https://arxiv.org/pdf/1008.1274v1#page=10). For \(\alpha=p,\beta=1\), the sum and product are nonzero coprime integers, the ratio is not a root of unity, the field is rational with discriminant 1 and \(\omega(p)=1\). Thus the threshold on the unramified prime \(q\ne p\) is absolute. For \(h\ge2\) and \(q\) above this threshold,
\[
 v_q(p^h-1)< q e^{-2c_* b(q)}(\log p)\log h .
\]
This retains Stewart's 51.9 with its factor \(\log h\). We only use \(h=\operatorname{ord}_q(p)\le q-1\).

For odd \(q\), lifting the exponent leaves at most \(v_q(d)\) beyond the intrinsic valuation at order \(h\mid d,\ h\ge2\). Order one contributes only \(v_q(d)\) after dividing by \(p-1\). For \(q=2\) the extra cost above \(v_2(d)\) is at most \(\log(p+1)\) in log mass, by the even-length lifting formula when \(p\) is odd. The bounded exceptional primes have bounded orders, so the product bound at each such order costs \(O(\log p)\). Altogether these terms cost \(O(\log(2d)\log p)\).

Fix a remaining order \(h\mid d,\ h\ge2\). The sum of its intrinsic contributions up to \(R\) is at most \(h\log p\), by divisibility into \(p^h-1\). There are at most \(R/h\) candidate primes since \(q\equiv1\bmod h\). The function \(q e^{-2c_* b(q)}\) is increasing for \(q\ge16\) by differentiation. The second bound for this sum is therefore
\[
 \frac{\rho(R)^2}h\,(\log R)^2\log p .
\]
Using the geometric mean with weights \(3/4,1/4\), dividing by \(\log U_d(p)\ge(d/2)\log p\), and putting \(k=d/h\), gives at most
\(2k^{-1/2}(\rho(R)/d)^{1/2}(\log R)^{1/2}\).
Finally \(\sum_{k\mid d}k^{-1/2}\le\prod_{\ell\mid d,\ \ell\ {\rm prime}}(1-\ell^{-1/2})^{-1}\le\exp(C\sqrt{\log d})\), since there are at most \(\log d/\log 2\) distinct primes and the \(i\)-th is at least \(i+1\). This proves (1) with room. For (2), both functions of \(d\) on the right of (1) are eventually decreasing. Substitute \(d=\rho(R)e^u\), whose logarithm lies between \((1-o(1))\log R\) and \(2\log R\). The losses in the second term have logarithm \(O(\sqrt{\log R})=o(u)\), uniformly. This proves (2).

For any date with \(L=L_t,\ L'=L_{t+1},\ g=g_t\), let \(D=\rho(R)e^u\) as in (2). The primes \(p\le Y\) with \(e+1<D\) have total normalized mass bounded by both \(2YD/L\) and \(c_g YD(\log Y)g/L\), for \(Y\ge2\), where \(c_g=1/(2\log(3/2))\). Use the elementary Chebyshev bound or [cp291 (5)](../cp291/SELBERG_SIEVE_AND_MESOSCOPIC_FUSION.md), respectively. All rows with \(e+1\ge D\) together send at most \(O(e^{-u/3})L'\) to \(q\le R\), by (2) and multiplicativity. Counting the other rows with their full gains gives
\[
 \mu_t(Y)+\mu_{t+1}(R)
 \le 1+\frac{YD}L\min(2,c_g(\log Y)g)+O(e^{-u/3})+\frac{g}{L'}. \tag{3}
\]
There is no restriction on widths, shared targets or consecutive exponents.

## 2. Global repair and endpoints

Fix \(1/2\le\beta\le1,\ \gamma,z\in\mathbb R\). Define
\[
 Y(x)=x^\beta \exp(\gamma b(x)+zj(x)),\quad
 r_0=2\gamma-c_*\beta,\qquad s_0=2z-c_*(\gamma-\beta\log\beta).
\]
For any fixed \(r>r_0\) and any \(s\), or \(r=r_0\) and \(s>s_0\), put \(F(x)=x^{2\beta}e^{r b(x)+s j(x)}\). For every fixed seed,
\[
 \frac1T\sum_{t<T}\mu_t(Y(L_t))
 \le \frac12+o(1)+o\!\left(\frac{F(L_T)}{T}\right). \tag{4}
\]
The second error means a nonnegative quantity bounded by \(\epsilon_T F(L_T)/T\) for some \(\epsilon_T\to0\). In particular it can be replaced by **any fixed positive coefficient** times \(F(L_T)/T\) eventually. A lower mean strictly above \(1/2\) implies \(F(L_T)/T\to\infty\). Along any subsequence with \(F(L_T)=O(T)\) the upper mean is at most \(1/2\).

**Proof.** Take \(Y=Y(L_t)\), \(R=Y(L_{t+1})\) and \(u=(\log R)^{2/3}\). Strict growth and the harmonic sum give \(L_t\to\infty\) and \(0<g_t\le\log(1+L_t)\). Thus \(\log R=\log Y+o(1)\), and expanding the ratio in \(b(R)\) gives
\[
 b(R)=\beta b(L_t)+(\gamma-\beta\log\beta)j(L_t)+o(j(L_t)).
\]
Indeed, writing \(v=\log\log L_t\), the numerator is \((\log L_t)(\beta+\gamma/v+z/v^2)+o(1)\) and the denominator is \(v+\log\beta+O(1/v)\). Both \(u\) and \(\log\log Y\) are \(o(j(L_t))\). Consequently
\[
 \frac{YD\log Y}{L_t}
  =L_t^{2\beta-1}\exp(r_0 b(L_t)+(s_0+o(1))j(L_t))
  =o(F(L_t)/L_t).
\]
Since \(xF'(x)/F(x)=2\beta+o(1)>0\) eventually and \(L_{t+1}/L_t\to1\), one has \(F(L_{t+1})-F(L_t)\sim2\beta g_t F(L_t)/L_t\) by the mean value theorem, including when \(g_t\to0\). Thus the gain term in (3) is \(o(F(L_{t+1})-F(L_t))\). For any fixed tolerance, sum after it holds uniformly in the tail, absorb the fixed prefix using \(F(L_T)\to\infty\), then send the tolerance to zero. The other errors in (3) tend to zero termwise. Summing the two adjacent masses loses at most 1 at the ends, proving (4).

**Matching the statements.** For cp291 (9) use \(z=s=0,\ r=-\sigma\) and for (10) use \(z=s=0,\ r=\tau,\ \beta=1/2\). The strict inequality \(c_*>1/104\) covers even \(\sigma=\beta/104-2\gamma\) and \(\tau=2\gamma-1/208\), including zero. This also covers both [audit witnesses](../../experiments/cp292_audit/ANALYTIC_CONTROLS.json). For (9) with \(\sigma>0\), \(x=L_T\) eventually exceeds \(y=T^{1/(2\beta)}\) if the lower mean exceeds \(1/2\). Then \(x/(y e^{\sigma b(y)/(2\beta)})\to\infty\) by monotonicity of \(b\). Along a subsequence below a bounded multiple of that comparison function, split into \(x<y\) and \(x\ge y\) to get \(F(x)=O(T)\). For (10) with \(\tau\ge0\), if \(x\le T\) use \(b(x)\le b(T)\) to get the stated lower rate from \(F(x)/T\to\infty\). If \(x>T\) the stated lower bound is automatic.

A separate direct parameter repair using only cp291 (8) suffices for its two original open ranges. Let \(a=1/104,\ \Delta=r-(2\gamma-a\beta)>0,\ d_0=\min(a/2,\Delta/(2\beta))\). Set \(c=a-d_0,\ c'=a-d_0/2,\ \eta=d_0/4\) and \(D=L_t^\beta e^{(\gamma-\beta c)b(L_t)}\). Then \(0<c<c'<a\), \(c'+\eta<a\), the excess of \(\log(D e^{c'b(D)})\) over \(\log Y(L_{t+1})\) is \((\beta d_0/2+o(1))b(L_t)\) for \(z=0\), and \(2\gamma-\beta c\le r-\Delta/2\). This gives the same telescoping proof with \(s=0\).

**Pointwise boundary.** At \(\beta=1/2,\ \gamma=c_*/4\) take any
\[
 z<\tfrac{c_*}{2}\left(\tfrac{c_*}{4}+\tfrac{\log 2}{2}\right).
\]
Here \(r_0=0,\ s_0<0\), so \(2YD/L_t=o(1)\). Applying the first alternative in (3) gives \(\mu_t(Y(L_t))+\mu_{t+1}(Y(L_{t+1}))\le1+o(1)\) on every orbit, including \(z=0\). This improves the cp283 symmetric threshold. No slow growth assumption enters.

## 3. Dyadic cutoff with arbitrary admissible slowdown parameter

Let \(H\to\infty\), \(H\le L_t<2H\) for \(l\le t<r\), \(N=r-l=MH,\ M\to\infty,\ M\le H,\ 0<\kappa\le1\). Write \(W_t=\sqrt{M L_t}\). For any fixed \(0<c<c_*\), one has, with some \(\delta>0\) depending only on \(c\),
\[
 \frac1N\sum_{l\le t<r}
 \mu_t\left(\frac{\sqrt{\kappa}W_t}{\sqrt{\log(2+W_t^2)}} e^{(c/2)b(W_t)}\right)
 \le\frac12+O(\kappa)+O_c(e^{-\delta b(W_l)}). \tag{5}
\]
In particular the larger cutoff in the introduction of cp291 is justified, even if \(\log\kappa\) is comparable in size to \(-\log M\).

**Proof.** By monotonicity in the cutoff it is enough to replace \(\kappa\) with \(K=\max(\kappa,e^{-b(W_l)})\) throughout the left side. Call these enlarged cutoffs \(Y_t\), also at \(r\). On the whole band \(\log Y_t=\log W_t+O_c(b(W_t))\), hence \(b(Y_{t+1})=(1+o(1))b(W_t)\) uniformly, since \(L_r<2H+\log(1+2H)\) and adjacent \(W\)'s have ratio \(1+O((\log H)/H)\). Also \(\log(Y_{t+1}/Y_t)=o(1)\). With \(R=Y_{t+1}\) take \(u=(c_*-c)b(R)/2\) in (2). This lies in the permitted interval for large \(H\). Then
\[
 \frac{Y_tD\log Y_t}{L_t}
 =KM\frac{\log Y_t}{\log(2+W_t^2)}
 \exp\left(\left(-\frac{c_*-c}2+o(1)\right)b(W_t)\right)\le KM.
\]
Sum (3) using \(\sum g_t<2H\) and \(1/N+(\log H)/H\ll e^{-\delta b(W_l)}\) for sufficiently small fixed \(\delta\). This gives (5) as \(K\le\kappa+e^{-b(W_l)}\). The auxiliary enlargement is needed in this proof because \(b(\sqrt{\kappa}W_t/\sqrt{\log(2+W_t^2)})\) need not be asymptotic to \(b(W_t)\).

## 4. Evidence and scope

[Exact controls](../../experiments/cp293/check.py) check the two old failing choices, positive margins arbitrarily close to the printed thresholds on a finite rational grid, and the order and lifting partition on fully factored small packets against direct integer valuations. See [output](../../experiments/cp293/check.json). Run in the problem directory with the pinned Windows CPython 3.12.13 and SymPy 1.14.0.

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp293/check.py
~~~

The finite calculations do not certify the large-prime input or the asymptotics. For the exact target \(L_T/T\to\infty\) and the intermediate milestone \(\liminf L_T/T>0\), a major obstacle persists. Equation (3) tracks two consecutive dates but permits much of the mass above both cutoffs. It also allows a large group of comparable primes with slowly increasing exponents to pass mass among themselves. Controlling such transfers uses more information than the size of a single output prime.
