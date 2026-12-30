# Cp303. High valuations and a universal near-square-root cutoff

Codex, solo solver. Unconditional paper deductions, independent review pending. We use [cp293 (2)](../cp293/OUTPUT_CUTOFF.md), the individual order tests from [cp300](../cp300/MOMENT_TEICHMULLER_SMOOTHNESS_REPULSION.md) with [cp301 §4](../cp301/AUDIT_CP296_300.md), and a product argument adapted from [cp209 §2](../cp209/SUPPLY.md) and [cp129 §1](../cp129/MINIMAL_CLOCK_COLLISION.md). We charge the actual high valuations summed over a column. The length of the entire supplier row can be much larger.

For \(a>1\), set \(L=\log a,\ L'=\log\sigma(a),\ g=L'-L\le\log(1+L)\). Write \(p^{d-1}\parallel a\), \(d\ge2\), \(U_d(p)=1+\cdots+p^{d-1}\), \(v_{pq}=v_q(U_d(p))\), and
\[
 F(X,R)=\sum_{p\mid a,\ p\le X}\sum_{q\le R}v_{pq}\log q,\qquad
 F_2(X;Z,R)=\sum_{p\mid a,\ p\le X}\sum_{Z<q\le R,\ v_{pq}\ge2}v_{pq}\log q.
\]
Here \(p,q\) denote primes. In \(F_2\) the multiplicity test is internal to a single row. Put
\[
 b=b(L)=\log L/\log\log L,\quad c_*=5/519,\quad c=c_*/100,\quad V=e^{cb},
 \quad R_+=\sqrt L V,\quad W=\sqrt L/V,\quad X_+=LV.
\]
The assertions below are uniform as \(L\to\infty\).

**Theorem.** We have
\[
 F_2(X_+;V^4,R_+)=O(L V^{-1/2}),                                      \tag{1}
\]
and
\[
 F(L/(\log L)^6,\sqrt L/(\log L)^3)
 \ll L\,\frac{1+\log\log L}{\sqrt{\log L}}.                            \tag{2}
\]
In particular (2) bounds the sum of the input and output mass shares at those cutoffs by \(1+o(1)\), with no slow-band premise. The output cutoff may also be evaluated at \(L'\), since \(L'/L=1+o(1)\) and fixed factors in (2) are harmless.

## 1. A column estimate

For odd \(q\ne p\) put \(h=\operatorname{ord}_q(p)\). A nonzero intrinsic contribution has \(h>1,\ h\mid d\), and is \(\nu=v_q(p^h-1)\). The rest is bounded by \(v_q(d)\) by LTE, also when \(h=1\). At \(q=p\) the valuation vanishes. At 2 the cost in log units is at most \(\log(p+1)+v_2(d)\log 2\). Across all primes the nonintrinsic part costs at most \(\log(p+1)+\log d\) per row.

Fix \(X\ge2,\ D\ge2\). Include all prime inputs \(p\le X\) with \(1<h\le D\) and \(q^\nu>X\), regardless of which row would use them. Put \(J_q=\sum_{1<h\le D,\ h\mid q-1}\varphi(h)\). Then
\[
 \sum_{p\ {\rm included}}\nu\log q\ll
        (J_q+q^{5/6}+D)\log X,\qquad
 \sum_{q\le R} J_q\le RD .                                             \tag{3}
\]
Indeed, for integer \(j\ge1\) set \(r_j=\lfloor j\log X/\log q\rfloor+1\). Every supplier with \(q^\nu>X^j\) lies in the group of \(q-1\) roots of \(z^{q-1}=1\bmod q^{r_j}\). Reduction to the units modulo \(q\) is bijective by simple lifting. For \(j=1\) there are at most \(J_q\) suppliers as \(q^{r_1}>X\). For \(j=3\) the unordered products of three such primes with repetitions are distinct integers at most \(X^3<q^{r_3}\), all in that group. Thus there are \(O(q^{1/3})\) suppliers above this threshold. At most one supplier has \(\nu\log q>3\sqrt q\log X\). Otherwise for two such primes \(u,v\) all \(u^i v^j,\ i+j\le\lfloor3\sqrt q\rfloor\), give distinct elements of the same group at the smaller of their two valuations, more than \(q-1\). The largest individual cost is at most \(D\log X\) by packet size. Adding the three ranges proves the first estimate. For the second, each \(h\) has at most \(R/h\) candidate primes \(1\bmod h\).

In both theorems discard rows of \(d\ge D=R_+\exp(-c_* b(R_+)/2)\) at cost \(O(L V^{-7})\) by cp293 (2) at \(R_+\), since \(b(R_+)\ge0.45 b\) eventually. The parameter \(u=c_* b(R_+)/2\) is in the prescribed interval. In particular \(D\le\sqrt L/V^{20}\). With \(X=X_+\), the entire intrinsic cost on \(q^\nu>X_+\), \(q\le R_+\), is
\[
 O\big((R_+D+R_+^{11/6})\log X_+\big)=O(LV^{-18})                    \tag{4}
\]
by (3). This estimate includes inputs that are small relative to \(X_+\). Even using \(D=R\) in (3) would cost only \(O(R^2\log X)\) over \(q\le R\).

## 2. Integer second moments

For fixed \(d\) and an arbitrary set of odd primes \(q\le R\), let \(N_d(p)\) count the intrinsic tests \(q^j\mid U_{d/q^{v_q(d)}}(p)\) for a fixed \(j=1\) or 2. Take \(U_1=1\). Each test occupies
\(r_d(q)=\gcd(d,q-1)-1\) classes modulo \(q^j\), by the individual lift in cp300. Put \(A=\sum r_d(q)/q^j,\ B=\sum r_d(q)\). The diagonal and distinct-prime CRT count over **all integers** \(1\le p\le X\) gives
\[
 \sum N_d(p)^2\le X(A+A^2)+B+B^2.                                   \tag{5}
\]
This estimate keeps the one-per-class error even above level \(X\). We have \(B\le R\tau(d)\) by summing over \(h\mid d,\ h>1\) as in (3). For \(j=2\) with \(q>Z\), dyadic summation gives \(A\ll\tau(d)/Z\). For \(j=1\), \(A\ll\tau(d)(1+\log\log(3R))\). Indeed for each \(h\) the candidate \(h+1\) costs at most one after weighting by \(\varphi(h)\), and on \((2^i h,2^{i+1} h]\), \(i\ge1\), Brun–Titchmarsh costs \(O(1/(i+1))\). This argument permits even \(h\).

Rows of \(p\le L^{2/5}, d<D\) cost \(O(L^{9/10}\log L)\) in total. On the remainder \(\sum_{p\mid a}d\ll L/\log L\), since \(\log p>(2/5)\log L\). For \(p\le X\le X_+\), by Cauchy–Schwarz the cost of at most \(\log X_+\) per counted incidence is bounded after division by \(L\) by
\[
 \ll\left(\frac{\log L}{L}\sum_{2\le d<D}\frac1d
               \sum_{n\le X}N_d(n)^2\right)^{1/2}.                   \tag{6}
\]
Here each actual prime has just one length. The elementary estimate \(\sum_{d\le D}\tau(d)^2/d\le(1+\log D)^4\) follows by \((a+1)^2\le{a+3\choose3}\) on prime powers and expanding four harmonic sums.

## 3. Assembly

For (1), extra copies coming from \(q\mid d\) cost at most \(\log d\) per row. If \(\nu\le1\) and the actual valuation is at least two, its whole cost is at most twice the extra cost. Such extras on \(q>V^4\) occur only when \(d>V^4\). The total is \(O(L/V^4)\) by the row budget above. The other rows with \(\nu\ge2\) have already had their deep intrinsic valuations charged by (4). On \(V^4<q\le W\), apply (5)–(6) with \(j=2,\ X=X_+\). The normalized cost is
\[
 \ll\left((\log L)^5(X_+/V^4+W^2)/L\right)^{1/2}
 \ll V^{-1/2}.
\]
For \(W<q\le R_+\) count directly at modulus \(q^2\). All permissible orders are at most \(D\), so each such \(q\) has at most \(J_q\) classes and at most \(1+X_+/W^2=1+V^3\) representatives per class. At cost \(\log X_+\) each, (3) gives \(O((1+V^3)R_+D\log X_+)=O(L V^{-15})\). This proves (1).

For (2), use \(X=L/(\log L)^6,\ R=\sqrt L/(\log L)^3\). All nonintrinsic costs, including at 2, total \(O(X\log L)\) on \(p\le X,d<D\). After (4), (5)–(6) with \(j=1\) bound the normalized remaining cost by
\[
 \ll\left(\frac{(\log L)^5}{L}\left[X(1+\log\log(3R))^2+R^2\right]\right)^{1/2},
\]
as required. For \(\mu_a(X)=L^{-1}\sum_{p\mid a,p\le X}(d-1)\log p\), the relation to the two shares follows by
\(\mu_a(X)+\mu_{\sigma(a)}(R)\le1+F(X,R)/L'+g/L'\).

## 4. First restriction on the remaining orders

For any fixed \(\epsilon>0\), rows of \(d>L^{1/4+\epsilon}\) and \(p\le X_+\) send \(o(L)\) to **all** \(q\le R_+\). Indeed (1) deals with multiple copies above \(V^4\), and cp293 (2) at \(V^4\) applies directly below it. Ignore small bases as in §2 and charge \(\log d\) for the extra part. For each nontrivial order \(h\mid d\) the once-counted cost is at most
\[
 \min(h\log p,(R_+/h)\log R_+)\le\sqrt{R_+\log p\log R_+}.
\]
Divide by \((d-1)\log p\) and sum over at most \(\tau(d)=d^{o(1)}\) divisors. This tends uniformly to zero, since \(d\ll L\). The elementary divisor bound follows for any fixed \(\eta>0\) by \(a+1\le2^a\le r^{a\eta}\) at primes \(r\ge2^{1/\eta}\), absorbing the finitely many other local suprema into a constant.

On sublinear slow bands with \(U\to\infty\), the portion below \(V^4\) also vanishes on average for **all** \(p\le L\), by the transfer estimate in the proof of cp300 Theorems 1–2 (bound the actual selected rows before adding any outside contribution). Thus in the half-power range positive mean transfer from \(p\le L\) requires simple row incidences, with source primes within a sixth power of a logarithm of \(L\) for the output cutoff of (2), and lengths below the quarter-power threshold just proved. No conclusion of small *merged* valuations is asserted.

The [exact controls](../../experiments/cp303/powers.py) check (3)'s integer product counts in 920 cells and (5) by direct modular powers over 200 test sets. See [output](../../experiments/cp303/OUTPUT.txt). Run from the problem root with pinned CPython 3.12.13.

```powershell
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp303/powers.py
```
