# CP328 · Averaging over the second prime in an order test

Solo paper proof. See the [derivation checks](CHECKS.md) for the normalization, progression errors and scope. Independent review pending.

This supplies the pair bound for the [transfer estimate](ALL_ORDERS.md). It controls pairs of primes in the **same** dyadic interval. We split into these intervals before squaring. All constants below are absolute unless a fixed parameter is indicated.

Let \(Q\to\infty\), \(2\le h\le(\log Q)^K\) with \(K\) fixed. For primes \(q\in(Q/2,Q]\) congruent to one modulo \(h\), let \(D_q\) consist of the nonzero residues of exact order \(h\). Write \(b=\varphi(h)=|D_q|\), \(e_q(x)=\exp(2\pi i x/q)\), \(B_q(u)=\sum_{x\in D_q}e_q(ux)\). Inverses inside \(e_q\) are modulo \(q\). For all \(t\not\equiv0\bmod q\),
\[
   \boxed{\displaystyle
   \sum_{\substack{Q/2<r\le Q,\ r\ {\rm prime},\ r\ne q\\ r\equiv1\bmod h}}
                     |B_q(t\bar r)|^2\ll_K Q/\log Q .}                 \tag{1}
\]
The set \(D_q\) could be any set of \(b\) residues. The crucial fact is that the summand is nonnegative **before** expanding. We can majorize the prime indicator by a sieve square on \(r\). The nonconstant terms then have small sums on every progression used by that sieve.

## 1. Incomplete reciprocal sums

We recall an elementary form of Kloosterman's fourth-moment bound. For \(a,c\bmod q\) put \(K(a,c)=\sum_{x\ne0} e_q(ax+c\bar x)\). Expanding and using orthogonality gives
\[
   \sum_{a,c\bmod q}|K(a,c)|^4=q^2
   \#\{x+y=z+w,\ \bar x+\bar y=\bar z+\bar w\},
\]
where the four variables are nonzero field elements. For \(x+y\ne0\) the second equality forces \(xy=zw\), so there are at most two ordered pairs \(z,w\) per \(x,y\). For \(x+y=0\) there are \((q-1)^2\) quadruples. Thus the fourth moment is at most \(3q^2(q-1)^2\). For \(ac\ne0\) each sum equals \(K(1,ac)\) by substitution, so each value indexed by a nonzero product occurs at least \(q-1\) times. This gives \(K(a,c)\ll q^{3/4}\) when \(c\ne0\), also allowing \(a=0\) by direct summation.

On any progression of length at most \(q\) and step prime to \(q\), the sum of \(e_q(c\bar r)\) omitting \(q\mid r\), for nonzero \(c\bmod q\), is therefore \(O(q^{3/4}\log(2q))\). Complete the progression by Fourier inversion on the field, assigning value zero at zero. The sum of the absolute Fourier coefficients of a progression, divided by \(q\), is \(O(\log(2q))\) by multiplication by its step and the geometric sum bound. This argument needs no distribution result for inverses of primes.

## 2. An upper sieve on the second modulus

Take \(z=Q^{1/40}\), and let \(\mathcal D\) be the squarefree integers at most \(z\) coprime to \(h\). Define
\[
 G_z=\sum_{k\in\mathcal D}\frac1{\varphi(k)},\qquad
 \lambda_d=\frac{\mu(d)d}{G_z}\sum_{\substack{k\in\mathcal D\\d\mid k}}\frac1{\varphi(k)}
      \quad(d\in\mathcal D).
\]
Here \(\lambda_1=1,\ |\lambda_d|\le d\), and
\[
     G_z\ge\frac{\varphi(h)}h\log z,\qquad
     \sum_{d,e\in\mathcal D}\frac{\lambda_d\lambda_e}{[d,e]}=\frac1{G_z}.        \tag{2}
\]
For the first bound, sum \(1/n\) for integers through \(z\), grouping by the radical of their part coprime to \(h\). For fixed radical \(k\), unrestricted positive powers at its primes and arbitrary powers at the primes of \(h\) cost \(h/(\varphi(h)\varphi(k))\) in this upper bound. For the second, insert \((d,e)=\sum_{j\mid d,e}\varphi(j)\) in \(1/[d,e]=(d,e)/(de)\). The inner sum \(\sum_{j\mid d,\ d\in\mathcal D}\lambda_d/d=\mu(j)/(\varphi(j)G_z)\) for \(j\in\mathcal D\) follows by exchanging the two divisor sums. Squaring and summing gives (2).

At any prime \(r>z\), \((\sum_{d\in\mathcal D,\ d\mid r}\lambda_d)^2=1\). Use this nonnegative majorant in (1) and sum over all integers \(r\in(Q/2,Q]\) with \(r\equiv1\bmod h,\ q\nmid r\). After expansion at \(d,e\) there is one progression of step \(h[d,e]\), coprime to \(q\) for large \(Q\). The interval has length \(Q/2<q\), so the progression has at most \(q\) terms, and at most one multiple of \(q\) is removed. Expanding \(|B_q|^2\) on that progression gives
\[
      b\,\frac{Q}{2h[d,e]}+O\left(b+b^2 Q^{3/4}\log Q\right).
\]
Indeed the \(b\) equal pairs are constant and every other frequency \(t(x-y)\) is nonzero. By (2) the main sum is at most \(Q/(2\log z)\). The absolute error is
\(O(z^4(b+b^2 Q^{3/4}\log Q))=o_K(Q/\log Q)\).
This proves (1). The main sum gives a factor \(1/\log Q\) for the prime condition even though \(B_q(t\bar r)\) varies with \(r\).

## 3. A positive kernel on the pair of moduli

Let \(P\ge1\) be the source cutoff with \(Q^2/P\to\infty\) and \(Q^2/P=o(Q)\). Set \(T=\lfloor Q^2/(100P)\rfloor\). For any subset \(\mathcal Q_h\) of the primes used above write \(N_h=|\mathcal Q_h|\). For distinct \(q,r\in\mathcal Q_h\), let \(N(q,r;h)\) count \(1\le x\le P\) of exact order \(h\) at both primes. Then
\[
 \boxed{\displaystyle
 \sum_{\substack{q,r\in\mathcal Q_h\\q\ne r}}N(q,r;h)
       \ll_K \frac{P \varphi(h)^2}{Q^2}N_h^2+
                    \frac{Q}{\log Q}N_h.}                           \tag{3}
\]

Indeed \(P<qr\) for large parameters. On the residue circle use the kernel
\[
 W(x)=\frac1{T^2}\left|\sum_{j=0}^{T-1}e^{2\pi i j x/(qr)}\right|^2
 =\sum_{|t|<T}\frac{T-|t|}{T^2} e^{2\pi i t x/(qr)} .
\]
For \(1\le x\le P\) every phase in the inner sum has angle in \([0,2\pi/25]\), so \(W(x)\ge1/4\). Each integer here represents a distinct residue. Sum \(4W\) over **all** the joint root classes modulo \(qr\). Its constant coefficient is exactly \(4/T\). The Chinese remainder theorem factors the nonzero-frequency sums into \(B_q(t\bar r) B_r(t\bar q)\). All these frequencies are nonsingular since \(T<Q/2\). On summing over ordered pairs, use \(2|uv|\le |u|^2+|v|^2\) and symmetry, then (1) for each \(q\). The coefficients of \(W\) sum to one, proving (3). This kernel and its normalization are independent of the erroneous center in [CP318 Lemma 2](../cp318/NARROW_STRIP_BAD_PRIMES.md), diagnosed in [CP322](../cp322/AUDIT_CP310_321.md).

The restriction on \(h\) ensures the errors in §2 are negligible. In this application \((\log Q)^K\) can be any fixed power. A pair estimate treating each nonzero frequency by its worst possible value forgets the distribution of the inverse of the second prime. Keeping that distribution is what allows the use of a second moment without a high additive-energy hypothesis in this range.
