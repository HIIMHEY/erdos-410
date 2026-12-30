# Cp306. Averaging the two target moduli at the square root

Codex, solo solver. Unconditional paper argument with finite exact controls. Independent review pending. This extends [cp305](../cp305/TARGET_SIEVE.md) using an additive energy estimate for multiplicative subgroups. Only the distribution of **all available residue classes** is estimated. The actual source prime set can be arbitrary.

## 1. Result

Set \(L=\log a,\ b=\sigma(a),\ S=\{q:q\mid b\},\ G=\sum_{q\in S}1/q,\ A=\log L\), and \(p^{d-1}\parallel a,\ U_d(p)=1+\cdots+p^{d-1}\). We study \(v_q(U_d(p))\log q\) with \(p\le C L\) for an arbitrary fixed \(C\ge1\). Write \(h=\operatorname{ord}_q(p)\) on each incidence, well defined since \(p\ne q\).

**Theorem.** Along every sequence with \(L\to\infty,\ G\to0\), the total transfer on the union of the following sets is \(o(L)\), with all valuations included.
\[
 \begin{array}{ll}
 \text{(i)}& q\le R_0=\sqrt{L\log L}/\log\log L,\\
 \text{(ii)}& h\ge A^{512},\quad h\le q^{2/3},\qquad
                q\le\sqrt L\,h^{1/20}.
 \end{array}                                                         \tag{1}
\]
One may more generally take \(\sqrt L\le R_0=o(\sqrt{L\log L/\log\log L})\). Part (ii) gives a fixed power improvement when the order exceeds a fixed power of \(L\), within its stated order range. In particular all lengths are covered in (i). This is a direct bound on actual transfers, prior to any assumption on the proportion of input mass below \(C L\).

Since \(G\ll\log(\sigma(b)/b)\), the normalized transfer on this union tends to zero in mean along every slow band with \(M=N/H\to\infty,\ H\to\infty\), and on every prefix subsequence with \(M=T/L_T\to\infty\). Indeed the average next gain except at the last date is \(O(1/M)\), the last date costs \(O(1/N)\) or \(O(1/T)\), and the summands are bounded. For every fixed tolerance the sequential assertion gives a sufficiently large height and a sufficiently small positive \(G\) cutoff by contradiction. One can take \(R_0\) at \(L_{t+1}\) in the displayed formula, since \(L_{t+1}\sim L_t\) and constant multiples are allowed. Thus the mean sum of the corresponding input and output shares has upper limit at most 1 by the cp305 mass inequality. In particular, if sublinear inputs account for asymptotically full mean mass, the output mass up to \(R_0\) has vanishing mean.

## 2. Reduction to distinct pairs

Fix \(0<\eta<1/100\), and first send \(L\to\infty,\ G\to0\). The part with \(q\le L^{1/2-\eta}\) is negligible by cp305 (1), with \(X=CL\) and a smaller fixed margin. Every remaining prime has \(L^{0.49}<q\le L^{0.53}\), since (ii) implies \(q^{1-1/30}\le\sqrt L\). The small bases \(p\le L^{1/5}\) can be ignored. Those with \(d<L^{7/10}\) cost \(O(L^{9/10}A)\), and for larger lengths use [cp293 (2)](../cp293/OUTPUT_CUTOFF.md) at \(R=L^{0.53}, u=0.1\log L\).

Repeated copies within rows for \(q\le R_0\) cost \(o(L)\) by [cp303 (1)](../cp303/POWER_TAILS.md). The extra part from \(q\mid d\) throughout the remaining strip costs at most \(\log d\) per such row and requires \(d>L^{0.49}\), hence is negligible, including the order-one case. For (ii) with \(q>R_0\) and intrinsic valuation \(\nu=v_q(p^h-1)\ge2\), take \(R_0\) at least \(\sqrt{CL}\) by increasing it if necessary. Then \(q^\nu>CL\). The column bound (3) of cp303 at \(D=q^{2/3}\) costs \(O(q^{5/6}A)\), since \(J_q\le q^{2/3}\tau(q-1)\ll q^{5/6}\). Summing up to \(L^{0.53}\) costs \(O(A L^{583/600})\). If \(h>q^{2/3}\) in (i), the once-counted primes at this order number at most \(\sqrt h\), since \(q=1\bmod h,\ q<h^{3/2}\). The ratio of their log cost at all such orders to the row mass is \(O(\tau(d)/\sqrt d)=o(1)\) uniformly as \(d\ge h>L^{0.32}\).

It remains to count single copies at \(1<h\mid d,\ h\le q^{2/3}\) in the strip. Since \(G\to0\) we may assume \(b\) odd, hence \(d\) odd on the remaining inputs. For each odd \(h>1\), let \(\mathcal Q_h\) contain exactly the primes in \(S\) with
\[
 q>L^{1/2-\eta},\quad h\mid q-1,\quad h\le q^{2/3},
 \quad\text{and the cutoff of (i) or (ii) at this }h.
\]
Let \(\mathcal P_h\) be the primes \(L^{1/5}<p\le CL\) with all prime divisors of \(U_h(p)\) in \(S\). Let \(n_h(p)\) count \(q\in\mathcal Q_h\) at which \(p\) has exact order \(h\). For actual \(p\) and \(h\mid d\), membership in \(\mathcal P_h\) is automatic. The squared remaining normalized cost is at most a constant times
\[
 \mathcal J=\frac{A}{L}\sum_{1<h\le L,\ h\ {\rm odd}}\frac1{\varphi(h)}
                          \sum_{p\in\mathcal P_h} n_h(p)^2.             \tag{2}
\]
This uses Cauchy with \(\sum_{p,h\mid d,\ h>1}\varphi(h)\le5L/A\) on the actual rows before the enlargement. The diagonal terms \(n_h(p)\) in (2) are \(o(1)\) by cp305 (4)–(6) at single-prime moduli \(q\le L^{0.53}\). More explicitly, the progression length is \(\gg L^{0.47}\), so a fixed sieve level \(L^\gamma\) with small absolute \(\gamma\) works. At each \(q\) sum over \(\varphi(h)\) classes. The resulting upper bound for the diagonal is
\(O_C(\sum_{q\in S,\ L^{0.49}<q\le L^{0.53}} W(q-1)/q)=O_C(G^{1/2})\)
by cp305 (5). This counts the diagonal **once**, before subdividing pairs. It avoids any loss on rows with a single target at one order.

## 3. Average discrepancy for a pair of exact-order tests

Let \(h>1\), and let \(q<r\le Q\le L\) be selected primes with \(q,r\equiv1\bmod h,\ h\le q^{2/3}\). Write \(D_q\) for the elements of exact order \(h\) modulo \(q\), similarly \(D_r\). For a positive integer \(v\) coprime to \(qr\), prescribe one class \(a\bmod v\) and count integers \(1\le n\le CL\) in it and in \(D_q,D_r\) modulo \(q,r\) respectively. The main term is
\[
 \frac{CL}{v}\frac{\varphi(h)^2}{qr}.
\]
For a fixed \(v\), the sum of absolute errors over any collection of such pairs coprime to \(v\), even with the class chosen separately for each pair, is
\[
 \ll_C Q^2(1+\log L)h^{-1/8}.                                        \tag{3}
\]
The range need only be considered when \(Q>h\).

Here are details of the energy argument. Put \(e_q(x)=\exp(2\pi i x/q)\), \(B_q(u)=\sum_{x\in D_q}e_q(ux)\). The full order-\(h\) subgroup \(H\subset\mathbb F_q^*\) has additive energy \(E(H)\ll h^{5/2}\), by [Shkredov–Vyugin, Statement 5.3, (50)](https://arxiv.org/pdf/1102.1172#page=15) with both sets equal to \(H\). Its hypotheses \(h\ll h^{3/2}\), \(h^{3/2}\ll q\) hold. The small bounded orders can also use the trivial estimate with an enlarged constant. By counting additive quadruples and orthogonality,
\[
 \sum_{u\bmod q}|B_q(u)|^4=qE(D_q)\le qE(H)\ll qh^{5/2}.
\]

Parametrize the prescribed progression by \(n=a+vm\). On the variable \(m\) the CRT set has Fourier magnitude
\[
 |B_q(t\overline{vr})|\,|B_r(t\overline{vq})|
\]
at frequency \(t\bmod qr\), with each inverse in its own field. This follows by multiplying the two local expansions and translating. The interval in \(m\) has length \(CL/v+O(1)\) in integer count, so its normalized Fourier coefficient for \(1\le |t|\le qr/2\) is \(O(1/|t|)\) by the geometric series. The zero-frequency rounding costs \(O(1)\) per pair, contributing \(O(Q^2/h^2)\).

For fixed \(q,t\) with \(q\nmid t\), as \(r\) varies up to \(Q\) each frequency modulo \(q\) occurs at most \(1+Q/q\) times. There are at most \(Q/h\) choices of \(r\). Hölder gives
\[
 \sum_r |B_q(t\overline{vr})|
 \ll (Q/h)^{3/4}\big((1+Q/q)q h^{5/2}\big)^{1/4}
 \ll Qh^{-1/8}.
\]
The other factor is at most \(h\), and at most \(Q/h\) primes \(q\) occur. Summing \(1/|t|\) up to \(Q^2\) gives (3) for these frequencies. If \(q\mid t\), the sum of \(1/|t|\) over such nonzero frequencies is \(O((1+\log L)/q)\). Even bounding both factors by \(h\) gives \(O(Q^2(1+\log L)/h)\) since \(q>h\). This includes all singular cases. The progression step \(v\) is fixed in the average and need not be small for (3) itself.

## 4. Sieve on the two tests

Use \(T_0=512\log A\) and \(T=2^jT_0,\ j\ge0\). Assign each **unordered distinct** pair \(q<r\) for order \(h\) to the unique interval
\[
 T\le\max(T_0,\log h,\log(\sqrt L/q))<2T.
\]
There is no need to split the rows themselves. In particular \(h<e^{2T}\), and we need only \(T\le A\). Set
\[
 z=e^{T/1000},\qquad z_0=e^{\gamma T},\qquad
 Z_k=e^{\gamma T/k},\quad
 w_T(h)=\prod_{\ell\mid h}A_\ell(Z_k;S),\quad k=\omega(h),
\]
with small absolute \(0<\gamma<1/1000\). Use the forbidden sets of cp305 §4 through \(z_0\), with \(Z_k\) the limit on additional classes of prime order. All sieving primes are less than both target primes and the source lower bound. The sieve coefficients depend on \(h,T,S\), independently of \(q,r\). By the same log expectation estimate, choosing \(\gamma\) sufficiently small gives
\[
 \sum_{s\le z_0} b_s\log s/s\le T/10000,\quad
 \sum_{s\le z_0} b_s/s\le T/1000,\quad
 \left(\sum_{v\le z} b_v\right)^2\le e^{T/200}.
\]
Here \(s\) ranges over primes, \(b_s\) counts forbidden classes and \(v\) ranges over squarefree products of the sieving primes, with \(b_v\) multiplicative. The last estimate uses \(z^2\exp(2\sum b_s/s)\le e^{T/250}\).

Applying the Selberg square to all integers passing both order tests gives, per pair, a main upper bound
\[
 \ll_C \frac{L}{qr}\frac{\varphi(h)^2}{T}\,w_T(h).                     \tag{4}
\]
Indeed the congruence counts for hitting the forbidden classes at a squarefree product \(v\) have main term \((CL\varphi(h)^2/(qr)) b_v/v\). The Selberg denominator retains at least \(9/10\) of its Euler product, by the log expectation bound and \(\log z=T/1000\). Its reciprocal is \(O(w_T(h)/T)\) as in cp305. Each error in expanding the square uses a modulus \(v=[v_1,v_2]\), at most \(b_{v_1}b_{v_2}\) forbidden classes and coefficients of absolute value at most one. We treat these errors next. The elementary exceptional class described below will use no sieve.

* If \(\log h\ge T\), then \(r\le Q=\sqrt L\,h^{1/20}\) since \(h\ge A^{512}\). The total discrepancy at this order and scale, after summing all sieve terms by (3), is
\[
 \ll_C e^{T/200}Q^2(1+A)h^{-1/8}\ll_C LA h^{-1/50}.
\]
After weighting in (2) these errors total \(o(1)\). Each \(h\) has at most one such scale and
\[
 A^2\sum_{h\ge A^{512}} h^{-1/50}/\varphi(h)=o(1).
\]
For example use \(h/\varphi(h)\le\tau(h)\ll h^{1/200}\).
* If \(\log h<T\) and \(\log(\sqrt L/q)\ge T\), then \(qr\le Le^{-9T/10}\). Indeed \(r\le\sqrt L\max(A^{1/2},e^{T/20})\). Direct CRT rounding costs at most \(\varphi(h)^2\) per forbidden class. After sieving, the error per pair is at most \(e^{T/200}\varphi(h)^2\), absorbed by the right side of (4), since \(w_T(h)\ge e^{-T/1000}\).
* The leftover case has \(T=T_0,\ \log h<T_0,\ q>\sqrt L e^{-T_0}\). As \(h<A^{512}\), both primes are \(\le R_0\). Dispense with the sieve. For each pair count at most \((CL/(qr)+1)\varphi(h)^2\) integers. In this interval Brun–Titchmarsh gives
\[
 \sum_{q\equiv1\bmod h}1/q\ll \frac{T_0}{\varphi(h) A},
 \quad
 \#\{q\le R_0:q=1\bmod h\}\ll\frac{R_0}{\varphi(h)A}.
\]
The reciprocal estimate follows by splitting into \(O(T_0)\) dyadic intervals using \(\log(q/h)\gg A\). Thus the entire contribution to (2) from this case is
\[
 \ll_C \left(\frac{T_0^2}{A}+\frac{R_0^2}{LA}\right)
                   \sum_{h\le e^{T_0}}\frac1{\varphi(h)}=o(1).
\]
Here \(\sum_{h\le y}1/\varphi(h)\ll1+\log y\) follows by expanding \(h/\varphi(h)=\sum_{d\mid h}\mu^2(d)/\varphi(d)\) and summing the convergent Euler product for \(\sum_d\mu^2(d)/(d\varphi(d))\). The required limit follows from the upper range of \(R_0\) in §1.

## 5. Summing the main terms

For each \(T\) we have
\[
 \sum_{1<h<e^{2T}} w_T(h)/\varphi(h)\ll 1.                            \tag{5}
\]
To prove this, fix \(k\) and use cp305 (2) and the prime reciprocal bound beyond \(Z_k\) to get
\[
 \sum_{\ell\le e^{2T}} A_\ell(Z_k;S)/\ell\ll_\gamma 1+\log(2k).
\]
Sum prime powers with \(\sum_{a\ge1}1/\varphi(\ell^a)\le4/\ell\). The resulting series over \(k\) is bounded by \(\sum_{k\ge1}(C_\gamma(1+\log(2k)))^k/k!\), which converges. At any fixed \(\eta>0\) we also have, for \(T\ge\eta A\),
\[
 \sum_{q\le L}\frac{\log q}{q A}\left(\sum_{h\mid q-1,\ h>1} w_T(h)\right)^2
 \ll_\eta 1.                                                         \tag{6}
\]
Indeed \(Z_k\ge L^{\gamma\eta/k}\), so the weights only decrease compared with cp305 (4) at \(\gamma\eta\).

For all pairs at a scale \(T\), both primes lie in
\[
 \sqrt L e^{-2T}<q,r\le \sqrt L e^{T/10}
\]
as well as in the strip \(L^{0.49}<q,r\le L^{0.53}\) with \(q,r\ge h^{3/2}\). Let \(B_h\) be the sum of \(1/q\) over the members of \(\mathcal Q_h\) in this interval. By Brun–Titchmarsh,
\(\varphi(h)B_h\ll T/A\), since at most \(O(T)\) dyadic intervals occur and the logarithmic denominator is \(\gg A\) whenever an eligible prime occurs. Therefore (4) contributes to (2) at most
\[
 \ll_C\frac{A}{T}\sum_h w_T(h)\varphi(h)B_h^2
 \ll_C\frac{T}{A}\sum_{h<e^{2T}}w_T(h)/\varphi(h)\ll_C T/A.             \tag{7}
\]
Sum this for \(T<\eta A\), getting \(O_C(\eta)\) uniformly in \(\eta\). For \(T\ge\eta A\), use \(\varphi(h)B_h\ll T/A\) only once in (7). The resulting bound is
\[
 \ll_C\sum_{q\in S,\ L^{0.49}<q\le L^{0.53}}\frac1q
                      \sum_{1<h\mid q-1}w_T(h)
 \ll_{C,\eta}G^{1/2}
\]
by (6). There are \(O(1+\log(1/\eta))\) such scales. This vanishes for each fixed \(\eta\). Thus the upper limit of the squared remaining mass fraction is \(O_C(\eta)\). Now send \(\eta\) to zero. This proves (1). In particular the argument does not require any rate of decay of \(G\) relative to \(\log L\).

## 6. What remains

The Fourier estimate only pays up to \(q\le\sqrt L h^{1/20}\) in the large-order part. It handles exact orders \(h\le q^{2/3}\). For larger orders, the simple incidences are sparse, but a few very high valuations above the range of cp303 can still carry appreciable mass. For subpower orders, even this power of \(h\) may buy very little on the \(L\) scale. The case of primes approaching \(L\) from below and superlinear suppliers remain open. This is not an exponential proof.

The [exact script](../../experiments/cp306/pair_energy.py) checks fourth moments by group-ring orthogonality, the CRT frequency maps and progression reconstruction, the singular frequencies, and the exponents in the error balance. It uses rational and integer arithmetic, without approximating complex sums. [Output](../../experiments/cp306/OUTPUT.txt), pinned CPython 3.12.13 from the problem root.

```powershell
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp306/pair_energy.py
```
