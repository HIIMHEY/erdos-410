# Cp304. A sifted second moment through all subpower lengths of the slowdown

Codex, solo solver. Unconditional paper result pending independent review. Gemini proposed applying the sieve inside the second moment in [the cp300 handoff](../../handover/CODEX_AFTER_CP300.md). This proof uses the diagonalization in [cp291](../cp291/SELBERG_SIEVE_AND_MESOSCOPIC_FUSION.md) and [cp297](../cp297/COMPOSITE_SIEVE_DIFFUSE_EXTINCTION.md), the order tests in [cp300](../cp300/MOMENT_TEICHMULLER_SMOOTHNESS_REPULSION.md), and Bombieri–Vinogradov to sum the sieve factors over prime divisors of the lengths. All lengths in the range are covered, even those with many repeated prime factors. No conjecture on exceptional zeros, distribution of polynomial values or the orbit is used.

## 1. Statement

For \(a>1\) write \(L=\log a,\ L'=\log\sigma(a),\ g=L'-L\le\log(1+L)\), \(p^{d-1}\parallel a,\ U_d(x)=\sum_{j<d}x^j\). Define
\[
 F_D(X,R)=\sum_{\substack{p^{d-1}\parallel a,\ d\le D\\p\le X}}
            \sum_{q\le R}v_q(U_d(p))\log q .
\]
Let \(0<\epsilon<1/4\) be fixed. For \(L\) sufficiently large, \(3\le Y\le L,\ P^-(\sigma(a))>Y,\ 3\le D\le Y,\ 1\le\Psi\le 2\log Y\),
\[
 \boxed{\displaystyle
 \frac{F_D(L\Psi,(L')^{1/2-\epsilon})}{L}
   \ll_\epsilon \sqrt{\frac{\Psi\log D}{\log Y}}+L^{-1/16}.}           \tag{1}
\]
The implied constant need not be effective. Values of the expression exceeding a positive constant are covered trivially by \(F_D\le L'\). The important regime has \(\Psi\log D=o(\log Y)\). We may therefore assume \(D\le Y^\eta\) with any sufficiently small fixed \(\eta=\eta(\epsilon)>0\), at most \(1/1000\). All lengths are odd since \(\sigma(a)\) is odd, except possibly the length at \(p=2\), handled as a small input.

## 2. Average cost of a prime length

For odd primes \(\ell\) and \(Z>1\) put
\[
 A_\ell(Z)=\exp\left(-(\ell-1)
       \sum_{\ell^3<r\le Z,\ r\equiv1\bmod\ell}\frac1r\right).
\]
All letters \(p,q,r,\ell\) in prime sums denote primes. We claim, uniformly for \(D\ge3\),
\[
 \sum_{3\le\ell\le D}\frac{A_\ell(Z)}{\ell}
       \ll\frac{\log D}{\log Z}.                                      \tag{2}
\]
Here is the detail that avoids losing a factor \(\log\log D\) or assuming pointwise progressions estimates.

On a block \(e^s<r\le e^t\) with \(s=2^j,\ j\ge0,\ s<t\le2s\), use the full interval for \(\ell\le e^{s/3}\). Let \(B_\ell(s,t)\) denote the same exponential restricted to this block. We have
\[
 \sum_{3\le\ell\le e^{s/3}}\ell^{-1}|B_\ell(s,t)-s/t|\ll (1+s)^{-3}. \tag{3}
\]
Indeed write \(E_\ell(x)=\vartheta(x;\ell,1)-x/(\ell-1)\) with log prime weights. We use [Montgomery–Vaughan, Multiplicative Number Theory II, (20.23)](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf#page=222) at \(Q=\sqrt x/(\log x)^{8}\). It bounds \(\sum_{\ell\le x^{1/3}}|E_\ell(x)|\ll x/(\log x)^5\) for all sufficiently large \(x\), enlarging constants for small arguments. The main integral is \(\int_{e^s}^{e^t}dx/(x\log x)=\log(t/s)\). The exponential \(e^{-u}\) is 1-Lipschitz for \(u\ge0\). After division by \(\ell\), the factor \(\ell-1\) in front of the error costs at most one. Stieltjes summation gives the two endpoint errors with weight \(1/(x\log x)\) and the integral of the absolute errors with weight \((1+\log x)/(x\log x)^2\). Summing over \(\ell\) gives \(O(s^{-6}+s^{-5})\) for large \(s\), proving (3).

Let \(b_\ell\) be the smallest power of two at least \(3\log\ell\). Drop primes up to \(e^{b_\ell}\) for an upper bound. If \(\log Z>b_\ell\), replace the block exponentials by \(s/t\) **from the largest block down**, truncating the top block at \(\log Z\). Later blocks in increasing scale have already been replaced and multiply to \(t/\log Z\). Smaller blocks still have product at most one. Consequently
\[
 A_\ell(Z)\le\frac{b_\ell}{\log Z}
   +\sum_{b_\ell\le s<\log Z,\ s=2^j}\frac{t}{\log Z}
         |B_\ell(s,t)-s/t|,\qquad t=\min(2s,\log Z).
\]
For \(\log Z\le b_\ell\) the first term suffices. Divide by \(\ell\) and sum, using \(\sum_{\ell\le D}\log\ell/\ell\ll\log D\) by Chebyshev, and \(\sum_{j\ge0}2^j(1+2^j)^{-3}<\infty\) in (3). This proves (2).

## 3. Sifting in a fixed residue class

Set \(X=L\Psi,\ R=(L')^{1/2-\epsilon}\), so \(R^2\le L^{1-\epsilon}\) for large \(L\). Fix odd \(3\le d\le D\), let \(k=\omega(d)\), and set
\[
 z=L^{\epsilon/4},\qquad z_0=L^\gamma,\qquad Z=Y^{\gamma/k},
 \qquad w(d)=\prod_{\ell\mid d}A_\ell(Z)
\]
with a sufficiently small constant \(0<\gamma<\epsilon/4\) depending only on \(\epsilon\). For any modulus \(m\le R^2\) composed of at most two distinct primes \(>Y\), and any reduced class \(u\bmod m\),
\[
 \#\{\sqrt L<p\le X:p\equiv u\bmod m,\ P^-(U_d(p))>Y\}
       \ll_\epsilon \frac{X}{m\log L}w(d).                           \tag{4}
\]
This includes \(m=1\). Put \(N=X/m\ge L^\epsilon\). Sieve the progression up to \(X\) at all primes \(r\le z_0,\ r\nmid m\). Forbid zero and, at \(r\le Z\), every residue of order \(\ell\mid d\) with \(\ell^3<r\). These classes are disjoint. Each forbidden nonzero class forces \(r\mid U_d(p)\), and 1 is allowed. Write \(b_r\) for the number of forbidden classes. Then \(1\le b_r<r\) and
\[
 \sum_{r}b_r\frac{\log r}{r}\le C(\log z_0+k\log Z)\le 2C\gamma\log L.
\]
The zero class uses Chebyshev. For each \(\ell\), Brun–Titchmarsh for \(x\ge\ell^3\) gives \((\ell-1)\pi(x;\ell,1)\ll x/\log x\). Summing \((\ell-1)(\log r)/r\) on these dyadic intervals costs \(O(\log Z)\), also if the range is empty. Take \(\gamma\) small enough that the displayed sum is \(\le(\epsilon/32)\log L\) and \(\sum b_r/r\le(\epsilon/16)\log L\).

For squarefree products \(v\) of sieving primes, the number hitting all corresponding forbidden sets is \(N b_v/v+O(b_v)\) with \(b_v=\prod_{r\mid v}b_r\), by CRT. The Selberg diagonalization of cp297 (13) gives an upper bound
\[
 N/G+\left(\sum_{v\le z} b_v\right)^2,\quad
 G=\sum_{v\le z}\prod_{r\mid v}\frac{b_r}{r-b_r}.
\]
There is no deletion cost for small primes because \(p>\sqrt L>z_0\). The complete sum \(G_\infty=\prod_r(1-b_r/r)^{-1}\) normalizes a random squarefree product including each \(r\) independently with probability \(b_r/r\). Its expected logarithm is at most \((\log z)/8\), so \(G\ge(7/8)G_\infty\) by Markov. Further
\[
 G_\infty^{-1}\le \prod_r(1-1/r)
       \exp\left(-\sum_r(b_r-1)/r\right)\ll\frac{w(d)}{\log L}.
\]
The omitted divisors of \(m\) cost a bounded factor on the first product and none on the second since \(Z\le Y\). The harmonic sum up to \(z_0\) bounds the reciprocal full zero-class product from below. Finally \(\sum_{v\le z} b_v\le z\exp(\sum b_r/r)\le L^{5\epsilon/16}\). Its square is absorbed by \(Nw(d)/\log L\) since \(w(d)\ge L^{-\epsilon/16}\). This proves (4) without a restriction on the number of prime factors other than the dependence of \(Z\) on \(k\).

## 4. Summing over lengths

The divisor cost of the second moment is summable against (4). Specifically,
\[
 \sum_{3\le d\le D,\ d\ {\rm odd}}\frac{\tau(d)^2}{d}w(d)
       \ll_\epsilon \frac{\log D}{\log Y}.                           \tag{5}
\]
Fix \(k=\omega(d)\) before expanding, so that \(Z\) is fixed. For \(\ell\ge3\), \(\sum_{a\ge1}(a+1)^2/\ell^a\le12/\ell\) by the geometric series. Extend the exponents freely and remove the product cutoff while keeping each prime at most \(D\). The resulting upper bound at this \(k\) is
\[
 \frac1{k!}\left(12\sum_{3\le\ell\le D}\frac{A_\ell(Z)}{\ell}\right)^k
 \le \frac1{k!}\left(C_\epsilon k\,\frac{\log D}{\log Y}\right)^k .
\]
The factorial pays for ordering distinct primes and \(k!\ge(k/e)^k\). Taking \(\eta\) in §1 sufficiently small makes the resulting series geometric with ratio at most \(1/2\), giving (5). This step uses **every distinct prime factor** of \(d\) in (4). A single saving on each length would leave a much larger divisor sum.

## 5. Proof of (1)

The rows with \(p\le\sqrt L\) cost \(O(D\sqrt L\log L)=o(L^{15/16})\). All remaining contributors have odd \(d\le D\) and only \(q>Y\), hence \(q\nmid d\). For each length let
\[
 S_d(p)=\sum_{\substack{Y<q,\ q^j\le R,\ j\ge1\\q^j\mid U_d(p)}}\log q,\qquad
 M_d=\sum_{Y<q,\ q^j\le R,\ j\ge1}
     \frac{(\gcd(d,q-1)-1)\log q}{q^j}.
\]
The elementary order count and unique lifting give \(r_d(q)=\gcd(d,q-1)-1\) classes for each test. Since \(q>Y\ge d^3\), Brun–Titchmarsh applied beyond \(h^3\) for each \(1<h\mid d\) as in §3 and the geometric sum over powers give \(M_d\ll\tau(d)\log L\). Expand the square. For two different primes use (4) on each joint class at modulus \(q_1^{j_1}q_2^{j_2}\). For equal primes use the larger power \(q^j\), with at most \(2j\) ordered pairs of powers and \(j\log q\le\log R\). Thus
\[
 \sum_{\sqrt L<p\le X,\ P^-(U_d(p))>Y} S_d(p)^2
 \ll_\epsilon \frac{Xw(d)}{\log L}\left(M_d^2+2M_d\log R\right)
 \ll_\epsilon X(\log L)\tau(d)^2w(d).
\]
On the actual prime rows \(\sum d\ll L/\log L\). Applying Cauchy–Schwarz with weights \(d\) and extending the second sum to all eligible primes at each length gives
\[
 \left(\sum_{\rm actual}S_d(p)\right)^2
 \ll_\epsilon LX\sum_{d\ {\rm odd},\ 3\le d\le D}\frac{\tau(d)^2w(d)}{d}
 \ll_\epsilon LX\,\frac{\log D}{\log Y}.
\]
The first sum here is restricted to \(p>\sqrt L,\ p\le X,\ d\le D\).

To charge every higher power, let \(b_q=\lfloor\log R/\log q\rfloor+1\) for \(Y<q\le R\). Then \(R<q^{b_q}\le R^2<X\). At fixed \(d\), at most \(2X\sum r_d(q)/q^{b_q}\) integers \(p\le X\) pass any such test. The sum is \(O(\tau(d)/\sqrt R)\), splitting at \(\sqrt R\) and using \(\sum_{q\le T}r_d(q)\le T\tau(d)\) and dyadic summation of \(q^{-2}\). Charge the entire \(d\log X\) on each such row. Even using \(\tau(d)\le d\), the normalized cost is \(O(\Psi D^3\log X/\sqrt R)=O(L^{-1/16})\) because \(D\le L^{1/1000},\ \sqrt R\ge L^{1/8}\). No truncation of actual valuations survives. This proves (1).

## 6. Slow bands and full prefixes

For a dyadic band \(H\le L_t<2H\) of length \(N=MH\), put \(U=\min(H,M)\to\infty\) and \(Y=\sqrt U\). The dates for which \(a_{t+1}\) has a prime \(\le Y\) number \(O(YH+1)\) by charging \(g_{t+1}\ge\log(1+1/Y)\) except at the last date. The mean normalized transfer from \(p\le L_t\Psi,\ e_p+1\le D\) into \(q\le L_{t+1}^{1/2-\epsilon}\) is therefore
\[
 \ll_\epsilon
 \sqrt{\frac{\Psi\log D}{\log U}}+H^{-1/16}+M^{-1/2},\quad
 3\le D\le\sqrt U,\quad1\le\Psi\le\log U.                            \tag{6}
\]
Here and below the normalization is by \(L_t\). In particular arbitrary lengths up to \(D=U^{o(1)}\) work for \(\Psi=1\). Also for any fixed \(0<\delta<1\), \(\Psi=(\log U)^{1-\delta}\) works up to \(D=\exp(o((\log U)^\delta))\), with the same output cutoff.

On any zero-slope prefix subsequence \(T\to\infty,\ M_T=T/L_T\to\infty\) let \(u_t=\min(M_T,L_t)\). For any functions \(D(u)\ge3,\ \Psi(u)\ge1\) with \(\Psi(u)\log D(u)=o(\log u)\), this transfer with \(D(u_t),\Psi(u_t)\) has mean \(o(1)\) on the whole prefix. Indeed choose \(Y_t=\sqrt{u_t}\) and dominate the exceptional dates by those with next minimum prime \(\le\sqrt{M_T}\), giving \(O(T/\sqrt{M_T}+1)\) of them. The estimate is uniform on any fixed fractional tail since \(a_t\ge t+2\). Bound the omitted fraction trivially and send it to zero. Small arguments may be assigned arbitrary finite cutoffs.

Write \(\mu_{t,[D]}(X)\) for the input log share restricted by both \(p\le X\) and \(e_p+1\le D\). Multiplicativity then gives the necessary zero-slope condition
\[
 \limsup\frac1T\sum_{t<T}
 \left(\mu_{t,[D(u_t)]}(L_t\Psi(u_t))
       +\mu_{t+1}(L_{t+1}^{1/2-\epsilon})\right)\le1.
\]
The gain discrepancy \(g_t/L_{t+1}\) tends to zero. The direct transfer bound is useful even if only a partial share is on the selected inputs. For a conclusion about all outputs one must still account for every other supplier.

Combining (6) with [cp303](../cp303/POWER_TAILS.md), any positive mean transfer from \(p\le L_t\) into this cutoff, after discarding arbitrarily small mean cost, would have to use
\[
 L_t/(\log L_t)^6<p\le L_t,\qquad
 U^\eta<d\le L_t^{1/4+\epsilon'}
\]
for sufficiently small fixed \(\eta>0\) depending on the allowed cost and every fixed \(\epsilon'>0\). For a prefix replace \(U\) by \(u_t\). For (6) the loss is \(O_\epsilon(\sqrt\eta)\), so one cannot fix an arbitrary positive exponent in the lower bound. The actual row valuations in the remaining range can be taken to be one, by cp303 (1) together with cp300 below its one-third cutoff. The lower bound on \(d\) involves the slowdown, which may diverge arbitrarily slowly. This leaves a gap before unrestricted half-power repulsion, and both growth objectives remain open.

## Exact controls

The [script](../../experiments/cp304/sieve.py) checks forbidden orders, rational Selberg diagonalizations, direct and CRT second moments including the diagonal, the prime-factor expansion and finite product telescope. The finite parameters illustrate the algebra and do not assert numerical asymptotic constants. [Output](../../experiments/cp304/OUTPUT.txt), pinned CPython 3.12.13, from the problem root.

```powershell
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp304/sieve.py
```
