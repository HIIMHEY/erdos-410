# Cp305. A second moment using the actual output primes

Codex, solo solver. Unconditional paper proof, independent audit pending. This extends [cp304](../cp304/SIFTED_ANNULUS.md) to **all lengths**. It uses [cp303 (3)](../cp303/POWER_TAILS.md) for very high valuations. The input from the distribution of primes is the same as in cp304. No abc, GRH, width assumption or restriction on the exponents.

## 1. Transfer theorem

Let \(a>1,\ b=\sigma(a),\ L=\log a,\ L'=\log b,\ S=\{q:q\mid b\}\), and
\[
 G=\sum_{q\in S}\frac1q,\qquad
 F(X,R)=\sum_{\substack{p^{d-1}\parallel a\\p\le X}}
              \sum_{q\le R} v_q(U_d(p))\log q,\qquad U_d(x)=\sum_{0\le i<d}x^i .
\]
Throughout, \(p,q,r,\ell\) denote primes. The key extra input is the gain at the **next** date, since \(G\le(2\log(3/2))^{-1}\log(\sigma(b)/b)\).

**Theorem.** Fix \(0<\epsilon<1/8\) and \(0<\xi<1\). Uniformly for \(L\) sufficiently large, \(X\ge L,\ R\le X^{1/2-\epsilon}\),
\[
 \boxed{\displaystyle
 \frac{F(X,R)}{L}
 \ll_{\epsilon,\xi}
 L^{-\epsilon/10}+\left(\frac{X}{L}G^{\,1-\xi}\right)^{1/2}.}             \tag{1}
\]
In particular the mean transfer from \(p\le L_t\) to \(q\le L_{t+1}^{1/2-\epsilon}\) tends to zero along **every** zero-slope prefix subsequence. The output primes may have arbitrary merged exponents. Section 6 gives a larger simultaneous pair of cutoffs.

The proof uses two features of the exact orbit identity. Every prime **absent** from \(S\) forbids all applicable order classes on the input. Every prime **present** in \(S\) is charged to \(G\). Summing the second moment separately at each full length would pay for the same order many times. Instead we use \(\sum_{h\mid d}\varphi(h)=d\).

## 2. The sieve factor when some primes are omitted

Assume \(G\le1\). Define
\[
 A_\ell(Z;S)=\exp\left(-(\ell-1)
   \sum_{\substack{\ell^3<r\le Z,\ r\equiv1\bmod\ell\\ r\notin S}}\frac1r\right).
\]
For every \(Z>1\),
\[
 \sum_{\ell\le Z}\frac{A_\ell(Z;S)}{\ell}\ll 1.                         \tag{2}
\]
The constant is independent of the finite set \(S\). The term at 2 is harmless. The proof handles sets concentrated in progressions, so an estimate replacing \(S\) by a random set is unnecessary.

Partition the odd primes into \(B_j^{1/2}<\ell\le B_j\), \(B_j=Z^{2^{-j}}\), \(j\ge0\). Each block has bounded reciprocal sum by Chebyshev and partial summation. Drop \(j<5\) at bounded cost. On a nonempty remaining block use only \(B_j^8<r\le Z\) in the exponential. First include **all** \(r\) in this interval and denote the resulting factor by \(C_{\ell j}\). Then
\[
 \sum_{\ell\ {\rm in\ block}\ j}\frac{C_{\ell j}}{\ell}\ll 2^{-j}.        \tag{3}
\]
To see this, start at \(s=8\log B_j\ge8\log3\), double \(s\) successively up to \(\log Z\), and replace the exponentials over \(e^s<r\le e^{2s}\) by \(1/2\), starting at the largest scale. The main product is \(8\cdot2^{-j}\). For clarity, the estimate used at each replacement is
\[
 \sum_{\ell\le e^{s/3},\ \ell\ge3}\frac1\ell
 \left|\exp\left(-(\ell-1)\sum_{e^s<r\le e^{2s},\,r=1\bmod\ell}\frac1r\right)-\frac12\right|
 \ll s^{-3}.
\]
This is cp304 (3), whose Stieltjes proof applies to every real \(s\ge1\). It follows from [Bombieri–Vinogradov, Montgomery–Vaughan (20.23)](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=222), since the moduli are at most the cube root of each integration variable. Each error acquires the factor \(2s/\log Z\) from the already replaced larger intervals. The resulting sum is \(O(1/((8\log B_j)^2\log Z))=O(2^{-j})\). This proves (3).

Let \(\mathcal B_j\) be the primes in block \(j\) where
\[
  (\ell-1)\sum_{r\in S,\ B_j^8<r\le Z,\ r=1\bmod\ell}\frac1r
             > (j/2)\log2 .
\]
Outside \(\mathcal B_j\) the desired factor is at most \(2^{j/2}C_{\ell j}\), giving a convergent sum by (3). Put \(m_j=\sum_{\ell\in\mathcal B_j}1/\ell,\ M=\sum_{j\ge5}m_j\) and
\[
 C(r)=\sum_{j\ge5,\ B_j^8<r\le Z}\frac1j
                     \#\{\ell\in\mathcal B_j:\ell\mid r-1\}.
\]
Summing the defining inequality divided by \(j\ell\), then using Cauchy–Schwarz, gives
\[
 M\ll\sum_{r\in S}C(r)/r,\qquad M^2\ll G\sum_{r\le Z}C(r)^2/r.
\]
The last sum is \(O(M)\). Indeed for \(i\le j\), for each pair \(\ell\in\mathcal B_i,\ell'\in\mathcal B_j\) the modulus \(m=[\ell,\ell']\le B_i^2\) on \(r>B_i^8\). By Brun–Titchmarsh and partial summation,
\[
 \sum_{B_i^8<r\le Z,\ r=1\bmod m}1/r
 \ll \frac{1+\log(\log Z/(8\log B_i))}{\varphi(m)}
 \ll i/\varphi(m).
\]
For distinct primes the total after weighting is \(O(\sum_j (m_j/j)\sum_{i\le j}m_i)=O(M)\) since \(m_i\ll1\). The equal-prime diagonal is \(O(\sum_j m_j/j)\). Hence \(M\ll G\) if \(M>0\), and (2) follows. All nonempty blocks form a finite list for each \(Z\).

## 3. Shifted prime divisor moments

Fix \(\gamma\in(0,1)\). For each integer \(h>1\) set \(k=\omega(h)\), \(Z_k=L^{\gamma/k}\), and
\[
 w(h)=\prod_{\ell\mid h}A_\ell(Z_k;S),\qquad
 W(n)=\sum_{h\mid n,\ h>1}w(h).
\]
For all fixed integers \(s\ge2\) we claim
\[
 \sum_{q\le L}\frac{\log q}{q\log L}\, W(q-1)^s\ll_{s,\gamma}1.           \tag{4}
\]
The dependence of the level on \(k\) is essential in the following proof. Hold \(k\) fixed and write \(a_\ell=A_\ell(Z_k;S)\) for **all** primes including those above \(Z_k\). By (2) and the elementary prime reciprocal bound between \(Z_k\) and \(L\),
\[
 \sum_{\ell\le L}a_\ell/\ell\ll_\gamma 1+\log(2k).
\]
This holds also if \(Z_k<2\), since then \(k\gg_\gamma\log L\).

Introduce \(f_k(n)=\prod_{\ell^v\parallel n}(1+2v a_\ell)\). For the part \(W_k\) of \(W\) with \(\omega(h)=k\) we have \(2^k W_k(n)\le f_k(n)\) by expansion. We prove on \(\sqrt T<q\le T,\ 2\le T\le L\) that
\[
 \sum_{\sqrt T<q\le T}\frac{f_k(q-1)^s}{q}\ll_{s,\gamma}(2k)^{C_{s,\gamma}}.
\]
In \(n=q-1\le T\) there are at most eight prime factors above \(T^{1/8}\), counted with multiplicity. Group the others successively in products \(n_i\le T^{1/4}\), closing a group just before the next factor would exceed this cap. Every closed group except possibly the last exceeds \(T^{1/8}\), so there are at most nine groups. Empty slots have product 1. Submultiplicativity follows from \(1+2(u+v)a\le(1+2ua)(1+2va)\). Consequently
\[
 f_k(n)^s\le 3^{8s}\max_i f_k(n_i)^{9s}
   \le3^{8s}\sum_{d\mid n,\ d\le T^{1/4}} H_k(d),
\]
where \(H_k\) is multiplicative with \(H_k(1)=1\) and
\(H_k(\ell^v)=(1+2v a_\ell)^{9s}-(1+2(v-1)a_\ell)^{9s}\ge0\).
This difference is \(O_s(v^{9s-1}a_\ell)\). By Brun–Titchmarsh,
\(\sum_{\sqrt T<q\le T,\,d\mid q-1}1/q\ll1/\varphi(d)\) for \(d\le T^{1/4}\), also for \(d=1\). Summation is bounded by a constant times
\[
 \prod_{\ell\le T}\left(1+\sum_{v\ge1}
         \frac{H_k(\ell^v)}{\varphi(\ell^v)}\right)
 \le \exp\left(C_s\sum_{\ell\le L}a_\ell/\ell\right).
\]
This proves the claimed polynomial bound. Weight these intervals at \(T=L,L^{1/2},L^{1/4},\ldots\) by \(\log T/\log L\), whose sum is bounded. The triangle inequality in the resulting weighted \(L^s\) space gives (4) since \(\sum_{k\ge1}2^{-k}(2k)^{C_{s,\gamma}/s}<\infty\). Hölder now yields, for \(1/s\le\xi\),
\[
 \sum_{q\in S,\ q\le L}\frac{\log q}{q\log L}W(q-1)
      \ll_{\gamma,\xi}G^{1-\xi}.                                      \tag{5}
\]
Here \(G\le1\), so the direction of the exponent weakening in (5) is valid.

## 4. The second moment at one exact order

In proving (1) enlarge \(R\) to \(X^{1/2-\epsilon}\). If there is no \(q\in S\) up to \(R\), the conclusion is immediate. Otherwise \(G\ge1/R\). We may assume \(G<1/2\) and \(XG^{1-\xi}/L<1\), since \(F\le L'\le2L\). In particular \(b\) is odd,
\[
 X<L R^{1-\xi}\le LR,\quad X<L^2,\qquad
 L^{1/2-\epsilon}\le R\le L^{(1-2\epsilon)/(1+2\epsilon)}\le L^{1-2\epsilon}.
\]
All odd prime inputs have odd lengths. Put \(\lambda=\epsilon/2\). For an odd integer \(1<h\le R\) let \(\mathcal P_h\) consist of primes \(L^\lambda<p\le X\) for which every prime divisor of \(U_h(p)\) lies in \(S\). If \(h\mid d\) in an actual row with these bounds then \(p\in\mathcal P_h\).

For any \(m\le R^2\) with at most two distinct prime divisors, all belonging to \(S\), and any reduced class modulo \(m\),
\[
 \#\{p\in\mathcal P_h:p\equiv u\bmod m\}
       \ll_\epsilon \frac{X}{m\log L}\, w(h).                        \tag{6}
\]
Choose \(\gamma\) in §3 sufficiently small in terms of \(\epsilon\), with \(\gamma<\lambda\). We give the changes to cp304 §3 explicitly. The progression length parameter \(N=X/m\ge X^{2\epsilon}\ge L^{2\epsilon}\). Use Selberg support \(z=L^{\epsilon/4}\) and sieve primes through \(z_0=L^\gamma\) omitting divisors of \(m\). Forbid zero at all these primes. At \(r\notin S,\ r\le Z_k,\ k=\omega(h)\), also forbid all residues of order \(\ell\) for every prime \(\ell\mid h\) with \(\ell^3<r\). Indeed such a residue forces \(r\mid U_h(p)\). No divisor of \(m\) occurs among these extra tests, since \(m\) is supported on \(S\). The number \(b_r\) of forbidden classes is between 1 and \(r-1\). As in cp304,
\(\sum b_r(\log r)/r\ll\log z_0+k\log Z_k=2\gamma\log L\).
Choose \(\gamma\) so this is \(\le(\epsilon/32)\log L\) and \(\sum b_r/r\le(\epsilon/16)\log L\). The truncated Selberg denominator retains at least \(7/8\) of the Euler product by the log expectation argument. The reciprocal product is \(\ll_\epsilon w(h)/\log L\), losing at most a bounded factor at the two omitted zero classes. The CRT remainder is at most \(L^{5\epsilon/8}\), absorbed since \(w(h)\ge L^{-\epsilon/16}\). The sifted primes exceed \(z_0\). This proves (6), including when \(Z_k\) is too small for any extra class.

Fix \(\delta=1/5\). Put
\[
 \mathcal Q_h=\{q\in S:q\le R,\ h\mid q-1,\ q>h^{1+\delta}\}.
\]
For \(p\in\mathcal P_h\) define
\[
 T_h(p)=\sum_{q\in\mathcal Q_h}
    \sum_{\substack{j\ge1,\ q^j\le R\\ \operatorname{ord}_q(p)=h,\ p^h=1\bmod q^j}}\log q,
 \qquad
 A_h=\frac{\varphi(h)}{\log L}\sum_{q\in\mathcal Q_h}
                         \sum_{j\ge1,\ q^j\le R}\frac{\log q}{q^j}.
\]
At \(p=q\) the test is false. We have \(A_h\ll1\) uniformly. Indeed for \(x\ge h^{1+\delta}\) Brun–Titchmarsh gives \(\varphi(h)\pi(x;h,1)\ll_\delta x/\log x\), hence the log-weighted reciprocal sum up to \(R\) is \(O_\delta(\log R/\varphi(h))\) on this range. The sum over powers costs at most twice the first term.

Each test has \(\varphi(h)\) unit roots modulo \(q^j\), by exact order and simple lifting since \(q\nmid h\). Distinct primes combine by CRT with modulus at most \(R^2\). For the same prime the maximum power \(j\) costs at most \(2j\) ordered pairs and \(j\log q\le\log R\). Expanding and using (6) gives
\[
 \sum_{p\in\mathcal P_h}T_h(p)^2
    \ll_\epsilon X(\log L)w(h)(A_h+A_h^2)
    \ll_\epsilon X(\log L)w(h)A_h.
\]
In the sum over actual rows \(L^\lambda<p\le X\) and orders \(1<h\le R,\ h\mid d\), the total Cauchy weight \(\sum_{p,h}\varphi(h)\le L/(\lambda\log L)\). Consequently
\[
 \left(\sum_{p,h}T_h(p)\right)^2
 \ll_\epsilon LX\sum_h w(h)A_h/\varphi(h)
 \ll_\epsilon LX\sum_{q\in S,\ q\le R}\frac{\log q}{q\log L} W(q-1)
 \ll_{\epsilon,\xi} LX G^{1-\xi}.                                     \tag{7}
\]
There is just one test length per exact order, even when many full lengths are possible. The extension to all eligible primes was made *after* Cauchy–Schwarz using the actual row budgets.

## 5. Remaining terms and boundary cases

* **Small bases.** For \(d\ge L^{1-\epsilon}\) use [cp293 (2)](../cp293/OUTPUT_CUTOFF.md) at \(R\) with \(u=(\epsilon/2)\log L\). The inequalities on \(R\) in §4 give \((\log R)^{2/3}\le u\le\log R\) eventually and \(\rho(R)e^u\le L^{1-\epsilon}\). The normalized cost is \(O(L^{-\epsilon/6})\). Smaller lengths on \(p\le L^\lambda\), including \(p=2\), cost \(O(L^{-\epsilon/2}\log L)\) after normalization by counting all bases. It is harmless that (7) on larger bases also covers large \(d\).
* **Lifting terms.** Since \(b\) is odd, every \(q\in S\) is odd. For \(q\ne p\), LTE leaves at most \(v_q(d)\) extra copies beyond the intrinsic \(\nu=v_q(p^h-1)\) at \(1<h=\operatorname{ord}_q(p)\mid d\). At order one there is only the extra term. The total extra cost is at most \(\log d\) on each relevant row and requires \(d\ge q\ge1/G\). Dividing by \((d-1)\log p\) at \(p>L^\lambda,\ d\ll L\) gives \(O_\epsilon(G)\).
* **Very high valuations.** For fixed \(q\), [cp303 (3)](../cp303/POWER_TAILS.md) at \(D=q\) bounds the full intrinsic cost over \(p\le X\) with \(q^\nu>X\) by \(O(q\log X)\), since the total number of possible roots is at most \(q-1\). Thus their normalized cost is \(O(R^2 G\log X/L)\), which is \(O_\epsilon((X/L)G^{1-\xi})\) by \(R^2=X^{1-2\epsilon}\). This is absorbed by the square root in (1) in the nontrivial range.
* **Primes near their order.** For the remaining intrinsic valuations with \(q\le h^{1+\delta}\), at most \(h^\delta\) candidate primes occur for each \(h\mid d\), since \(q=1\bmod h\). Charge at most \(\log X\) apiece. Any hit requires \(d\ge h\ge G^{-1/(1+\delta)}\). Using \(\tau(d)\ll d^{1/10}\), the cost divided by the row mass is \(O_\epsilon(d^{-7/10})=O_\epsilon(G^{7/12})\). This is also absorbed.
* **Truncation.** When \(q^\nu\le X,\ q\le R\), the part counted through \(j\le\lfloor\log R/\log q\rfloor\) is at least a fixed fraction of \(\nu\log q\). Either it counts everything or it counts at least \((\log R)/2\), while the full contribution is at most \(\log X\). Thus (7) covers the remaining mass with a bounded factor. No distribution assumption on squarefull values occurs.

Together these give (1).

## 6. Slow bands and complete prefixes

For a fixed orbit \(a_{t+1}=\sigma(a_t)\), write \(L_t=\log a_t,\ g_t=L_{t+1}-L_t,\ \mu_t(x)=L_t^{-1}\sum_{p^e\parallel a_t,\ p\le x}e\log p\). Fix \(0<\delta<1,\ 0<\epsilon<1/8\). On a nonempty band \(H\le L_t<2H\) of length \(N=MH,\ H\) sufficiently large and \(M\ge1\), take the simultaneous cutoffs
\[
 X_t=L_t M^{1-\delta},\qquad R_t=(L_{t+1}M^{1-\delta})^{1/2-\epsilon}.
\]
Then
\[
 \frac1N\sum_{\rm band}\frac{F_t(X_t,R_t)}{L_t}
 \ll_{\epsilon,\delta} H^{-\epsilon/20}+M^{-\delta/4}.                 \tag{8}
\]
Indeed \(R_t\le X_t^{1/2-\epsilon/2}\) for large \(H\), since \(L_{t+1}\le2L_t\). Use (1) at \(\epsilon/2,\ \xi=\delta/2\). The sum of \(g_{t+1}\) excluding the last date is \(O(H)\) by telescoping through the first iterate outside the band, whose log is at most \(2H+\log(1+2H)\). Charge the last transfer trivially at cost \(2/N\). Concavity of the power \((1-\xi)/2\) bounds the average second term by \(O(M^{(1-\delta)/2} M^{-(1-\xi)/2})\), as claimed.

On a zero-slope prefix subsequence \(T\to\infty,\ M=T/L_T\to\infty\), the same cutoffs apply with this single \(M\) throughout each prefix. The mean normalized transfer tends to zero. The first few dates can be omitted at cost \(o(1)\), \(L_t\to\infty\) makes the first error vanish in mean, and \(\sum_{t<T-1}g_{t+1}\le L_T\) gives the second bound with the same \(M^{-\delta/4}\). No relation between \(M\) and the intermediate \(L_t\) is needed. Both proofs allow lowering either cutoff, including replacing the input by just \(L_t\).

Since \(F_t\) counts only the selected suppliers, multiplicativity gives
\[
 \mu_t(X_t)+\mu_{t+1}(R_t)\le
 1+g_t/L_{t+1}+F_t(X_t,R_t)/L_{t+1}.
\]
Thus the upper limit of the prefix mean of the two shares is at most 1 on every zero-slope subsequence. In particular for every fixed \(0<\epsilon<1/2\),
\[
 \liminf_{T\to\infty}\frac1T\sum_{t<T}
 \big(\mu_t(L_t)+\mu_{t+1}(L_{t+1}^{1/2-\epsilon})\big)>1
 \quad\Longrightarrow\quad \liminf_{T\to\infty}L_T/T>0.                 \tag{9}
\]
Use monotonicity for larger \(\epsilon\). Under asymptotically full mean sublinear input share, the small-output mean vanishes. For partial input share the direct transfer cost still vanishes, but other inputs may feed those outputs. Neither the full-share hypothesis nor (9)'s premise has been established for every orbit.

## 7. Checks and open issue

The [exact control](../../experiments/cp305/target.py) checks the order and truncation identities including ramification and deep powers, the missing-prime Cauchy estimate and lcm expansion on every subset of 12 specified primes, and the shifted-divisor truncation on the three indicated ranges with rational weights. [Output](../../experiments/cp305/OUTPUT.txt), pinned CPython 3.12.13, from the problem root.

```powershell
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp305/target.py
```

The cited distribution results enter only on the integer prime ranges in §§2–4, never on a presumed statistical model of the orbit. All constants may depend on fixed margins. In particular (1) gives no uniform limit as \(\epsilon\downarrow0\). Even fully sublinear slow prefixes could keep mass between the half-power cutoff and \(L_t\). The order test \(q\equiv1\bmod h\) and the exact merged exponents still constrain those transfers. The next question is what happens with two large target primes whose product exceeds the available input range. The exponential milestone and full Erdős #410 remain open.

## 8. Consequence for the outstanding cp297 prefix criterion

The missing-prime sieve also resolves the growth implication left open in [cp302 §3](../cp302/REPAIRS.md). Fix odd \(d_0\ge3\), \(h=\tau(d_0)-1\). On every zero-slope prefix subsequence the mean mass on
\[
 p\le L_t F(L_t),\quad e_p\le D(L_t),\quad d_0\mid e_p+1
\]
tends to zero whenever \(D,F\ge1\) and \(D(x)F(x)=o((\log x)^h)\). Here \(F(x)\) with one argument denotes an input multiplier. In particular, positive lower mean mass in the fixed-exponent case of cp297 Theorem 3(1) forces positive lower slope with the originally printed \(L_t\)-dependent cutoff.

Indeed discard dates with \(G>1\) at cost \(O(L_T+1)=o(T)\) by the following gain, charging the final date separately. At remaining dates use the sieve of §4 at modulus 1 for \(p\le X=L F(L)\), with zero classes and **all** nontrivial orders dividing \(d_0\) at primes \(d_0<r\le L^\gamma,\ r\notin S\). These orders are disjoint and their total weight at \(r\) is
\(\sum_{1<j\mid d_0,\ j\mid r-1}\varphi(j)\le d_0\).
Since \(U_{d_0}(p)\mid U_{e_p+1}(p)\), every eligible prime above the sieve range survives. Choose \(\gamma>0\) small depending on \(d_0\), with Selberg support \(L^{1/8}\). As in §4 the expected log cost is \(O_{d_0}(\gamma\log L)\), and the squared remainder is at most \(L^{1/4}(\log L)^{O_{d_0}(1)}\) by \(\sum_{r\le L^\gamma}1/r\ll1+\log\log L\). Omitting the primes of \(S\) from the additional orders loses at most \(d_0G\le d_0\) in the exponent. By the fixed-modulus progression estimate in [cp297 Theorem 1](../cp297/COMPOSITE_SIEVE_DIFFUSE_EXTINCTION.md), each order contributes \(\log\log L+O_{d_0,\gamma}(1)\) before omissions. This also follows by integrating the fixed-modulus error in §2. Thus the prime count, including the \(O(L^\gamma)\) small primes, is \(O_{d_0}(X/(\log L)^{1+h})\). Multiplying by \(D(L)\log X/L\) proves the claim since \(\log X\sim\log L\). The multiplier here can grow faster than every fixed power of the logarithm of the slowdown. The only condition is the stated product bound in terms of the current height.
