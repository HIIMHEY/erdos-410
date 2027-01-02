# Discarding bounded collections of intermediate prime supports in each column

Solver-medium, version 1. Unconditional paper deduction from the sealed cp184 and cp183 results. No abc input or new code. This is a restriction on the first transfer needed for either growth test. The terms left in the test have no established mean estimate.

## 1. Statement

Fix \(0<\delta<1/2,\ 0<\beta<1,\ 1<A<1/\beta\) as in [cp184 ORBIT §1](../../cp184/ORBIT.md#1-the-test). Fix also \(0<\alpha<1/2\) and an arbitrarily large integer \(K\ge1\). Write \(N=\sigma(m)\), \(G(m)=\log(N/m)\), \(E=1+v_p(m)\), \(f_q=v_q(N)\), and use the full inclusive packets and all of the tests in cp184. In particular \(f_q\) sums **all** contributions even when only a subset of edges is kept. A fresh entry is
\[
 c_{pq}=\log(\sigma(p^{E-1})/p^{E-1})
                \frac{v_q(\sigma(p^{E-1}))\log q}{\log\sigma(p^{E-1})}.
\]
Write \(X\le p<2X\) with \(X\) a power of two, \(L=\log X,\ w=\log L,\ z_X=L^\beta\). Use the following two classes.

* Let \(U(m)\) count the sum of first-alternative entries of cp184, including its two lower cutoffs. These have \(q>X^{1-\delta}\).
* Start the second class with the **second** alternative of cp184. Call these medium entries. In particular \(\sqrt{XL}<q\le X^{1-\delta}\), \(d=\operatorname{ord}_q(p)>1\) divides \(E\) and \(q-1\), and \(v_q(\sigma(p^{E-1}))=1\) for these entries at sufficiently large \(X\). Use the following further reductions in order, ignoring any fixed bounded initial range of \(X\) at bounded cost.

1. Discard entries with \(q f_q<p E/L^4\).
2. In each pair \((X,q)\), group the remaining entries by the **set**
\[
       S_X(d)=\{\ell\text{ prime}:\ell\mid d,\quad z_X<\ell\le X^\alpha\}.
\]
Discard the empty set and the \(K\) heaviest distinct nonempty sets by total \(c_{pq}\) in this pair, taking all if fewer and breaking ties arbitrarily.
3. If the remaining weight in that pair is at most \(K/(q L)\), discard it in full.

Let \(V(m)\) be the remaining second-class weight, \(J(m)=U(m)+V(m)\). With \(h=\lceil 1/\delta\rceil+1\), one has uniformly in \(m\ge2\)
\[
 \boxed{\qquad J(m)\le G(m)
    \ll_{\delta,\beta,A,\alpha,K}1+\sum_{i=0}^{h}J(\sigma^{[i]}(m)).\qquad}       \tag{1}
\]
Thus a remaining medium pair requires **more than \(K\) genuinely represented nonempty sets** in the same dyad and the same receiving column, after the full exponent test in step 1. These sets are subsets of the prime divisors of \(q-1\) between \((\log q)^\beta\) and \(q^{2\alpha}\). In particular one can insist on arbitrarily many distinct prime divisors in that interval by taking \(K\) large at the outset. Neither \(K\) nor \(\alpha^{-1}\) may tend to infinity with the orbit endpoint in (1) without new control of the constants.

## 2. Full-column exponent increase

All sufficiently large medium entries have \(E<X^{1/2-\delta/4}\) by [cp184 ORBIT §3](../../cp184/ORBIT.md#3-removing-the-remaining-small-recipients-and-repeated-factors). The dyadic pair count of possible \(X,E\) below is therefore legitimate. For a single entry
\[
                   c_{pq}\le 4/(XE)\le4/(Xd).                        \tag{2}
\]
Indeed the gain is at most \(2/p\), the packet has logarithm at least \((E-1)\log p\), and a single copy with \(\log q\le\log p\) is being used.

In an exponent interval \(D\le E<2D\) at fixed \(X\), for each \(q\) there are at most \(f_q\) contributing suppliers, even before imposing step 1. If any entries there fail step 1, then \(f_q<4XD/(q L^4)\). Their total weight is \(O(1/(qL^4))\). Sum over primes \(q\le X\) and the \(O(L)\) dyadic intervals for \(E\), for a cost \(O((1+w)/L^3)\) at this \(X\), summable over source dyads. For each surviving entry put
\[
                 \lambda_m(p)=\log E/\log p.
\]
Then
\[
 \lambda_N(q)\ \ge\ \frac{\log E+\log p-\log q-4\log L}{\log q}
              \ \ge\ \lambda_m(p)+\delta/2                           \tag{3}
\]
for sufficiently large \(X\). Indeed \(\log p-\log q\ge\delta\log p\) and \(4\log L\le(\delta/2)\log p\). This is an inequality relating two actual complete states, and includes outside suppliers in \(\lambda_N(q)=\log(1+f_q)/\log q\).

## 3. Counting orders without losing the smooth multiplicity

For fixed \(X,q,d\), the total weight of its medium entries is
\[
                   \ll_\delta\frac{\varphi(d)}{q L d}\le \frac{C_\delta}{q L}.   \tag{4}
\]
There are \(\varphi(d)\) residues of exact order \(d\) modulo \(q\). Apply [Montgomery–Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3) to the primes in the dyad in each reduced class, with interval length \(X\) and \(\log(X/q)\ge\delta L\), then use (2).

The bound in (4) cannot simply be summed over all divisors of \(q-1\) at unit cost. For step 2 we distinguish its \(K+1\) or fewer chosen sets at this \((X,q)\). Factor \(d\) into its part \(a\) at primes through \(z_X\), its part over the middle set, and its part \(b\) over primes above \(X^\alpha\), with full powers. For the middle part define
\[
           u=\prod_{\ell\in S_X(d),\ v_\ell(d)\ge2}\ell^{v_\ell(d)} .
\]
The data \((S_X(d),a,u,b)\) determine \(d\), since the other members of \(S_X(d)\) occur once. As \(b\mid q-1<X\), all such \(b\) together have at most \(2^{1/\alpha}\) choices at fixed \(X,q\). Indeed the part of \(q-1\) above \(X^\alpha\) has at most \(1/\alpha\) prime factors with multiplicity. It follows that for every fixed \(a,u\) there are \(O_{\alpha,K}(1)\) selected orders at this pair. In particular all step-2 entries with \(a=u=1\) and **all** step-3 entries together cost \(O_{\delta,\alpha,K}(1/(qL))\) at this pair.

For \(au>1\) we instead sum first over \(q\). By [cp184 RETURN §3](../../cp184/RETURN.md#3-the-moving-cutoff-at-one-order), \(q>B_d\). Because \(q\le X^{1-\delta}<X/L^2\), we have \(q>d^2/(\log(3d))^6\). The order \(d>z_X\) grows uniformly, so \(q>d^{3/2}\ge(au)^{3/2}\) eventually. Also \(q\equiv1\bmod au\). Thus
\[
 \sum_{\substack{\sqrt X<q\le X,\ q>(au)^{3/2}\\q\equiv1\bmod au}}\frac1q
           \ll\frac1{\varphi(au)}.                                   \tag{5}
\]
For this use Brun–Titchmarsh with \(\log(t/(au))\ge(\log t)/3\) above the actual lower endpoint, then partial summation on the indicated interval. The integral of \(1/(t\log t)\) from \(\sqrt X\) to \(X\) is \(\log 2\). Alternatively the bound for primes up to \(t\) follows by applying the interval form from 1 through \(1+t\).

Use the dyad bands \(W\le w<2W\), \(W\) doubling, and sets \(D_W(N)\) of [cp183 INVERSE §§1–3](../../cp183/INVERSE.md#1-statement). Write \(s_W=\sum_{\ell\in D_W(N)}1/(\ell-1)\). The bound there is \(\sum_W W\min(1,s_W)\ll H_A(N)\), where \(H_A(N)\) sums \(1/q\) on \(f_q\ge\exp((\log q)^A)\). At bounded total cost in gain, exclude the exceptional source rows of that theorem. In every remaining row all prime factors of \(a\) belong to \(D_W(N)\), since \(d\mid E\). Where \(s_W\ge1\), pay the entire band gain \(O(W)\). Otherwise the following estimates hold:
\[
 \begin{aligned}
 \sum_{a>1:\ {\rm supp}(a)\subseteq D_W(N)}\frac1{\varphi(a)}
   &=\prod_{\ell\in D_W(N)}(1+\ell/(\ell-1)^2)-1\ll s_W,\\
 \sum_{u>1:\ \ell\mid u\Rightarrow \ell>z_X,\ v_\ell(u)\ge2}
             \frac1{\varphi(u)}
   &=\prod_{\ell>z_X}(1+1/(\ell-1)^2)-1\ll 1/z_X .
 \end{aligned}
\]
The second line requires the displayed inequality on valuations for every prime dividing \(u\). These are convergent geometric sums over powers of each prime. Since \((a,u)=1\), equations (4) and (5) now price the selected orders with \(au>1\) by \(O_{\delta,\alpha,K}((s_W+1/z_X)/L)\) per dyad. Summation uses \(\sum_{X\text{ in band}}1/L\ll W\) and \(\sum_X L^{-1-\beta}<\infty\). The excluded high-\(s_W\) bands, the exceptional rows and this last charge together cost
\[
                         O(1+H_A(N)).                               \tag{6}
\]
The chosen sets can depend arbitrarily on \(X,q\) and the whole state. Only their number was used before (5).

## 4. Iteration with a bounded number of updates

For any \(\lambda\ge0\) let \(G_\lambda(m)\) be the **total fresh gain** of rows with \(\lambda_m(p)\ge\lambda\). The part of the cp184 gain discarded by its initial filters is \(O(1+H_A(N))\) by the proof of [cp184 ORBIT §§2–4](../../cp184/ORBIT.md#4-closing-the-two-date-comparison). That same proof gives \(H_A(N)\le2U(N)+O(1)\), because at those high rows its two lower cutoffs already force the first alternative for all sufficiently large labels, and the failed cutoffs on those rows cost \(O(1)\). These error bounds are valid also for subsets of rows by nonnegativity.

For the remaining costs of steps 2 and 3, the \(O(1/(qL))\) bound from §3 sums to \(O(1/q)\) for each \(q\), since \(\log q\le L\le2\log q\) for relevant dyads. Every such receiving column from a row counted in \(G_\lambda(m)\) that passes step 1 has \(\lambda_N(q)\ge\lambda+\delta/2\) by (3). A single occupied \(q\) in \(N\) contributes at least \(1/(2q)\) of log gain there. Thus those remaining costs are \(O(G_{\lambda+\delta/2}(N))\). Combining steps and the cp184 estimates yields
\[
              G_\lambda(m)\ll 1+J(m)+U(N)+G_{\lambda+\delta/2}(N).    \tag{7}
\]
For \(\lambda\ge1/2\) the last term can be omitted since no medium row of that relative exponent remains at sufficiently large \(X\), by §2. Iterate from \(\lambda=0\) in (7) for at most \(\lceil1/\delta\rceil\) increments. This proves (1). The iteration pays a constant factor per stage for a **fixed** number of stages, and does not presume a contraction or a pathwise increased exponent after arbitrary later updates.

For one fixed \(n\ge2\), use \(a_t=\sigma^{[t]}(n)\), \(L_t=\log a_t\). Summing (1) through \(t=T-1\) gives
\[
  \sum_{t<T}J(a_t)\le L_T-L_0
      \ll T+\sum_{t<T}J(a_t)+o(L_T).
\]
The endpoint uses \(0<G(a_t)\le\log(1+L_t)\) and fixed \(h\), so \(L_{T+h}/L_T\to1\). Thus \(L_T/T\to\infty\) iff the mean of \(J(a_t)\) does, and the two means have bounded subsequences at exactly the same unbounded sets of dates, after absorbing the small error. This preserves both original quantifiers.

## 5. Limits and version record

The criterion still permits medium columns with many different represented sets, since \(q-1\) can have many divisors. The bounded choices per column are essential in (4). Also (3) is only for descents after the column test. The [cp160 update 125](../../cp160/TWO_STEPS.md) has one copy from 5 at 11 but four in the merged state. Inserting the number of copies supplied by a single row in place of \(f_q\) would invalidate the count in §2. The [cp154 delayed return](../../cp154/HEAVY_RETURN_FILTER.md#3-a-high-order-excursion-can-return-with-substantial-mass) limits any inference of permanent departure. Neither the long-run size of \(U\) nor that of \(V\) is bounded here.

Base checkpoint cp184 has SHA-256 d0b467d2c3c982e3c3a45cbab25b497a4dc960b21ccd9f6ea131aa6a8b5036dc. The exact paper dependencies are S14-cp184-orbit (8b7224dde95591e7cb23335f33a18a00f18a95e958007421b8e88c908d01e102), S14-cp184-return (ed15c8d7e674d7a2b8ddcc13ee53499eea9894c4c9e6b5d269d5658aa7bc40b4) and S14-cp183-inverse (7ac9e9c2b81d10dc747ba038a7ae0fffff478eedfb96dae3cf2b7b7a29fd3fdf). The argument above is a new paper deduction only, with no Lean replay or judge submission for this result.
