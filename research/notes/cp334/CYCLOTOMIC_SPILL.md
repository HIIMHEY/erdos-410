# CP334 · A large short packet cannot concentrate almost entirely on a few small primes

Solo unconditional paper proof, pending independent review. The input prime may be exponentially large in the log height of an orbit. We bound the part of its packet outside a selected group of smaller receiving primes. The [two-step companion](TWO_STEP_SPILL.md) measures spill and replenishment using the actual preceding and following states.

## 1. A bound independent of the absolute size of the source

Fix an odd integer \(d\ge3\). For an integer \(p\ge2\) and a finite set \(S\) of primes write
\[
 W=\log\Phi_d(p)-\sum_{q\in S} v_q(\Phi_d(p))\log q,\qquad
 S_*=\{q\in S:q\nmid d,\ q\mid\Phi_d(p)\},\qquad s=|S_*| .
\]
There is a constant \(C_d\ge2\), depending only on \(d\), such that with
\[
            T=C_d\log p,\qquad M=C_d^{\,s+1}\prod_{q\in S_*}(1+\log q)
\]
we have \(1+W\le T\) and
\[
 \boxed{\displaystyle
    \log p\le M(1+W)\big(1+\log(T/(1+W))\big).
    \qquad
    1+W\gg_d\frac{\log p}{M(1+\log M)} .}                           \tag{1}
\]
In particular, if a full odd length \(e+1\) is \(d\), the same bound holds for the full packet \(U_d(p)\), using its log spill outside \(S\). For an odd length divisible by \(d\) the estimate still applies to the \(\Phi_d\) factor and hence lower bounds full-packet spill.

For a single prime \(q\), (1) gives the convenient inequality
\[
  1+\log\!\left(\Phi_d(p)/q^{v_q(\Phi_d(p))}\right)
        \gg_d \frac{\log p}{(1+\log q)(1+\log(1+\log q))}.          \tag{2}
\]
If \(q\) is absent or divides \(d\), the omitted part in (2) already has essentially the whole log size of \(\Phi_d(p)\).

## 2. Factorization and the complex logarithmic form

Let \(K=\mathbb Q(\zeta_d)\), \(n=[K:\mathbb Q]=\varphi(d)\), and let \(h\ge1\) kill its ideal class group. These are fixed. For \(q\in S_*\), the order of \(p\bmod q\) is \(d\). This follows from the separability of \(X^d-1\) modulo \(q\) and the factorization into its cyclotomic polynomials. In particular \(q\) splits completely in \(K\). Exactly one prime ideal \(\mathfrak q\) above \(q\) divides \(p-\zeta_d\): the one sending \(\zeta_d\) to \(p\bmod q\). The norm identity \(N_{K/\mathbb Q}(p-\zeta_d)=\Phi_d(p)\) therefore gives the full valuation \(f_q=v_q(\Phi_d(p))\) at that ideal. Choose a generator \(\pi_q\) of \(\mathfrak q^h\). Set
\[
                \alpha=(p-\zeta_d)^h \prod_{q\in S_*}\pi_q^{-f_q}.
\]
This is an algebraic integer by the valuations of its principal ideal at all finite primes. Its absolute norm is
\[
             |N\alpha|=\left(\Phi_d(p)\prod_{q\in S_*}q^{-f_q}\right)^h.
\]
For any prime \(\ell\mid d\) the factor \(\Phi_d(p)\) has valuation at most one at \(\ell\). Here \(\ell\) is odd. If \(\ell\nmid p\), write \(d=\ell^a m\) with \(\ell\nmid m\). In the Möbius formula for \(\Phi_d(p)\) the possibly nonzero terms pair as \(p^{\ell^a v}-1\) and \(p^{\ell^{a-1}v}-1\), for \(v\mid m\). The valuation difference is one if the order of \(p\bmod\ell\) divides \(v\) and zero otherwise, by lifting the exponent. Summing with \(\mu(m/v)\) gives one exactly when the order equals \(m\), and zero otherwise. If \(\ell\mid p\) no term contributes. Thus removing \(S_*\) in place of \(S\) increases the residual log norm before powering by at most \(\log d\).

For any nonzero algebraic integer \(\gamma\in K\), all conjugates of \(\gamma/\bar\gamma\) have absolute value one, since every embedding of this cyclotomic field commutes with conjugation. Its denominator ideal divides \((\bar\gamma)\). By the definition of absolute logarithmic Weil height,
\[
 h_{\mathrm W}(\gamma/\bar\gamma)\le n^{-1}\log|N\gamma|.
\]
In particular \(h_{\mathrm W}(\pi_q/\bar\pi_q)\le (h/n)\log q\) and \(h_{\mathrm W}(\alpha/\bar\alpha)\le (h/n)(W+\log d)\). This avoids any bound on the sizes of individual conjugates of an ideal generator.

The conjugate ratio gives the exact equality
\[
       \left(\frac{p-\zeta_d}{p-\bar\zeta_d}\right)^h
              =\prod_{q\in S_*}(\pi_q/\bar\pi_q)^{f_q}\;\alpha/\bar\alpha.
\]
The ordinary angle \(\arg(p-\zeta_d)\) is nonzero and \(O(1/p)\) since \(p\ge2\) and \(\zeta_d\) is nonreal. Thus the complex form \(\Lambda=2i h\arg(p-\zeta_d)\) is nonzero with \(|\Lambda|\ll_d1/p\). Taking principal logarithms of the unit-modulus factors expresses it as
\[
 \Lambda=\sum_{q\in S_*} f_q\log(\pi_q/\bar\pi_q)
                  +\log\gamma_0 + b_0\log(-1),                     \tag{3}
\]
with \(\gamma_0=\alpha/\bar\alpha\) and an even integer \(b_0\) correcting the argument. If \(\gamma_0=1\), use \(\gamma_0=-1\) and adjust \(b_0\) by minus one. In either case the distinguished last coefficient at \(\log\gamma_0\) is one. Each angle is bounded by \(\pi\), so \(|b_0|\ll_d 1+\sum_q f_q\ll_d\log p\); also \(f_q(1+\log q)\ll_d\log p\) individually. The factors need not be multiplicatively independent.

Apply the complex logarithmic-form estimate (1.4) of [Bugeaud, Theorem 1.1](https://arxiv.org/pdf/2209.00275#page=2), which gives the normalized coefficient version of Matveev. The field degree is at most \(n\) throughout. Put \(\log\gamma_0\) last, with \(X=\max(1,h_{\rm W}(\gamma_0))\ge1\). The product of the other height factors is \(O_d(1)^s\prod_{q\in S_*}(1+\log q)\), and the normalized coefficient parameter is \(\ll_d\max(3,(\log p)/X)\). The theorem's constant is exponential in the number of arguments at fixed degree. Omit zero coefficients if present. We obtain
\[
 -\log|\Lambda|\le
       C_d^{s+1}\prod_{q\in S_*}(1+\log q)\;
                             X(1+\log(T/X)).
\]
Here and below constants depending only on \(d\) can be enlarged. We have \(X\le C_d'(1+W)\). The function \(u_T(x)=x(1+\log(T/x))\) is increasing on \([0,T]\). Increasing \(T\) by a constant depending only on \(d\), we may bound \(u_T(X)\) by \(C_d' u_T(1+W)\). The upper bound on \(\Lambda\) absorbs the fixed additive constant for large \(p\), and enlarging \(C_d\) covers the remaining bounded \(p\)'s. This proves the first inequality of (1), including \(s=0\) where it also follows directly from the large omitted factor. To invert it, put \(z=(1+W)/T\) so \(z(1+\log(1/z))\ge 1/(C_d M)\). At \(z=1/[4 C_d M(1+\log(C_d M))]\) the left side is strictly smaller. Monotonicity proves the second inequality.

The ideal and angle representations are already used in [CP258](../cp258/CYCLOTOMIC_GROWTH.md) for fixed-multiplier recovery certificates and in [CP259](../cp259/OMITTED_FACTORS.md) after cancellation on retained ideals. Here the high valuations need not cancel, and may themselves grow as powers of the log height. They are the coefficients of the logarithmic form. The third height is the actual omitted norm.

## 3. Consequences for the large-source term

On a band \(H\le L_t<2H\), set \(A=\log H\), and select receiving primes \(q\le H^x\) for fixed \(x>0\). For a source with a fixed even full exponent \(e\ge2\) and \(\log p\ge\delta H\) for fixed \(\delta>0\), (1) applies with \(d=e+1\). If the selected set has at most a fixed \(s_0\ge1\) primes, the log size outside it is
\[
                   \gg_{x,e,\delta,s_0} \frac{H}{A^{s_0}(1+\log A)} .             \tag{4}
\]
In particular at a single polynomial-size recipient the relative spill is at least a constant times \(1/(\log H\log\log H)\). For macroscopically large prime bases the exponent \(e\le2/\delta\) automatically, so the constants can be chosen across the finitely many even exponents in that range.

More generally if \(s_0\ll A^r\) for fixed \(0<r<1\), then \(\log M=O_{d,x}(1+s_0\log A)=o(A)\). When \(\log p\ge H^\theta\) with fixed \(0<\theta\le1\) and \(e\) fixed, the spill exceeds \(H^{\theta-\epsilon}\) for all fixed \(0<\epsilon<\theta\) eventually. The very large columns of [CP332 §2](../cp332/PRODUCT_THRESHOLD.md#2-suppression-of-moderate-exponents-into-the-heaviest-columns) have this selection count, since each is above \(H/A^r\). These bounds price nearly complete returns. A source may still deliver a fixed positive fraction of its size to the selected columns, as in the varying-start examples. In an actual orbit a spill into other primes can be merged with other packets, so a one-row loss does not directly lower-bound Euler gain.

There is also a count in the other direction. At fixed \(d,x,\delta>0\) and \(0<\epsilon<1\), suppose \(\log p\ge\delta H\), \(S\subset[2,H^x]\), and \(W\le H^{1-\epsilon}\). Then (1) requires
\[
                               s\ \ge\ (\epsilon-o(1))\, A/\log A .
\]
Indeed \(M(1+\log M)\gg H^\epsilon\), while \(\log M\le(s+1)\log(C_d(1+xA))\). The logarithm of \(1+\log M\) is \(O(\log A)\) if \(s\le A^2\), and larger \(s\) already satisfies the conclusion. Thus very small leakage forces a growing number of different small recipients.

## 4. A uniform bound for a growing cyclotomic index

Fix \(x>0,\ 0<\theta\le1,\ r\ge0,\ \kappa>0\) with \(r+\kappa<1\). Suppose \(H^\theta\le\log p\le2H\), \(3\le d\le(\log H)^\kappa\) is odd, and \(S\) consists of \(O((\log H)^r)\) primes at most \(H^x\). For each fixed \(0<\epsilon<\theta\) and all sufficiently large \(H\),
\[
                              W>H^{\theta-\epsilon}.               \tag{10}
\]
The bound needs only one such \(d\) dividing the length of a packet to apply to part of it. The other factors of the full packet can add further spill.

Here we need the dependence on the field, so use the explicit (unnormalized) complex form of Matveev for products minus one. The class number \(h_K\) satisfies \(\log h_K=O(n\log(2n))\) uniformly for \(n=\varphi(d)\). To see this, take any nonzero integral ideal \(J\) of index \(m\). Consider integer combinations of the first \(n\) powers of \(\zeta_d\) with coefficients in \([0,\lceil m^{1/n}\rceil]\). Two agree modulo \(J\), and their difference is nonzero by linear independence. All conjugates of that difference are at most \(2n m^{1/n}\) in modulus. Its principal ideal divided by \(J\) is integral in the inverse class and has norm at most \((2n)^n\). At most \(Z^2\zeta_K(2)\le Z^2\zeta(2)^n\) integral ideals have norm at most \(Z\), by bounding their count by their inverse-norm square sum. The Euler-product inequality holds because each rational prime has at most \(n\) primes above it, of norm at least the prime itself. Use \(Z=(2n)^n\) to bound the number of classes.

Take \(h=h_K\) in §2 and set \(\Gamma=((p-\zeta_d)/(p-\bar\zeta_d))^h-1\). The original argument is nonzero and the angle after powering has magnitude \(O(h/p)=o(1)\) under the hypotheses of (10). Thus \(0<|\Gamma|\ll h/p\). Its product representation uses only \(\pi_q/\bar\pi_q\) and \(\alpha/\bar\alpha\), with no choice of branch needed on the exponentiated expression. Set \(m=s+1,\ n=\varphi(d)\). The complex inequality in [Bugeaud–Mignotte–Siksek, Theorem 9.4, p. 989](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21) has coefficient factor
\[
  3\cdot30^{m+4}(m+1)^{5.5}n^2(1+\log n)(1+\log(mB_1)),
\]
where \(B_1=\max(1,\max_q f_q)\ll d\log p\). It multiplies the product of the modified heights. Those for the retained primes are at most \(C h(1+\log q)\), and the cofactor height is at most \(C h(1+W+\log d)\), as follows from \(n h_{\mathrm W}\) and the bounded principal arguments. The logarithm of the total factor multiplying \(1+W+\log d\) is \(O((s+1)(d\log(2d)+\log A))=o(A)\). Also \(\log h=o(\log p)\). Comparing the upper and lower bounds for \(|\Gamma|\) therefore gives \(H^\theta\le H^{o(1)}(1+W+\log d)\), uniformly. This proves (10). The normalized fixed-index estimate is sharper at fixed \(d\) and \(s\). The uniform argument extends its scope to clocks with a growing small divisor.
