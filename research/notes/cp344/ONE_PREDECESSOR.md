# CP344 · A single large predecessor of a concentrated odd value

Solo paper result, pending independent review. [Three updates](THREE_UPDATES.md) · [Exact checks](CHECKS.md). Let \(H\le\log a\le 2H,\ b=\sigma(a)\) odd, and \(r\le H^x\) prime. Assume
\[
 W_{\{r\}}(b)=\log(b/r^{v_r(b)})\le H^\rho,\quad
 1/4\le\rho<2/5,\quad
 v=\frac{2(1-\rho)}3,\quad u=1-v,\quad
 x\ge v,\quad \eta=\rho+\frac32(x-v)<v.                            \tag{1}
\]
Here \(x,\rho\) are fixed. Thus \(\rho\le\eta<v\le1/2\) and \(u+\eta<1\). The smaller powers \(x<v\) or \(\rho<1/4\) are already excluded, with a fixed margin, by [CP343 (8)](../cp343/STATIC_SUPPLIERS.md#2-consequences-of-a-small-residual). We use natural logarithms.

## 1. Statement

There is a unique largest row \(q^f\parallel a\) by log mass. It satisfies
\[
 \boxed{\quad \log(a/q^f)\le H^{\eta+o(1)},\qquad
 H^{1/2-o(1)}\le\log q\le H^{u+o(1)},\qquad
 f+1=\operatorname{ord}_r(q)=\ell\text{ prime},\quad
                         \ell\ge H^{v-o(1)}.\quad}                  \tag{2}
\]
Moreover, for fixed \(H,r\), the pair \((q,f)\) is the same for **all** inputs satisfying (1), for sufficiently large \(H\). The input can be even. The implied rates depend only on the fixed exponents.

For example \(\rho=3/10,\ x=1/2\) give \(v=7/15,\ u=8/15,\ \eta=7/20\). Concentration at the terminal prime forces a single preceding prime power with a residual logarithm at most \(H^{7/20+o(1)}\).

## 2. Two elementary order facts

Let \(p^e\) have even positive exponent, \(m=e\log p\), \(d=e+1\), and suppose an odd prime \(r\) takes log mass \(m-o(m)\) or more from the row as \(m\to\infty\). Then \(h=\operatorname{ord}_r(p)=d\). In fact the order divides \(d\), the lifting part costs at most \(\log d=o(m)\), and for \(h>1\) the intrinsic part is less than \(h\log p\). The order-one case gives only the lift. A proper divisor of odd \(d\) is at most \(d/3\), giving \(h\log p\le m/2\). For \(h=d\) the order remains \(d\) modulo \(r^j\) through the entire transferred exponent, since \(r^j\mid p^d-1\) and the order modulo \(r\) is already \(d\).

If \(h=d\) and \(d\) is composite, take its smallest prime factor \(l\). Then \(U_{d/l}(p)=(p^{d/l}-1)/(p-1)\) divides \(U_d(p)\) and is prime to \(r\). The log spill is at least
\[
             (d/l-1)\log p\ge(\sqrt d-1)\log p\gg\sqrt{m\log p}.   \tag{3}
\]
Thus spill \(o(\sqrt m)\) forces \(d\) prime. This step needs no conjecture on perfect powers of repunits.

We also use the following product count. Suppose distinct primes \(p_1,p_2\) lie modulo \(r^j\) in a common subgroup of order at most \(D\). Write \(P_i=\log p_i,\ J=j\log r\). Then
\[
                              J^2\le4D P_1P_2 .                   \tag{4}
\]
Indeed take all products \(p_1^{b_1}p_2^{b_2}\) with \(0\le b_i<J/(2P_i)\). They are distinct integers below \(r^j\), and there are at least \(J^2/(4P_1P_2)\). This is an unequal-side version of the [CP336 product count](../cp336/DEEP_SUPPLIERS.md). In particular the common subgroup may be all roots of \(X^D=1\bmod r^j\), of size at most \(D\) since \(r\) is odd.

## 3. Separating the other suppliers

Since \(b\) is odd, all odd rows of \(a\) have even exponent. By [CP343 (6)](../cp343/STATIC_SUPPLIERS.md#2-consequences-of-a-small-residual) with any fixed \(\rho<\tau<1\), all but \(O(H^\tau)\) log mass lies on a bounded number of rows. The binary row, if present, has mass at most \(H^{\rho+o(1)}\) by [CP342 (6)](../cp342/ODD_VALUES.md#2-the-single-row-inequality). Thus a largest row \(q^f\) has \(m=fQ\gg H\), where \(Q=\log q\). Its log spill is at most \(H^\rho=o(\sqrt m)\), so §2 gives the prime order \(\ell=f+1\mid r-1\). CP342 (8) yields \(Q\le H^{u+o(1)}\), hence \(\ell\ge H^{v-o(1)}\). Also \(m\le H^{o(1)}Q(Q+H^\rho)\) by CP342 (6), so \(Q\ge H^{1/2-o(1)}\).

Two such largest rows at the same \(r\), even from different inputs, would both be roots of \(X^{r-1}=1\) up to the lesser transferred depth, with \(J\gg H\). If their bases differed, (4) would give \(H^2\ll H^{x+2u+o(1)}\), impossible since \(x<2v\) by (1). Equal bases have the same order, hence the same exponent. This proves the uniqueness assertion as well as excluding ties.

Now fix a small \(\epsilon>0\) with \(\eta+\epsilon<1\). Consider any other row \(p^e\) with \(m'=eP\ge H^{\eta+\epsilon},\ P=\log p\). Its spill to the complement of \(r\) is at most \(H^\rho\), so \(d=e+1=\operatorname{ord}_r(p)\mid r-1\). We distinguish divisibility by \(\ell\).

* If \(\ell\mid d\), both bases lie among the \(d\)-th roots of unity modulo the smaller transferred prime power, with \(J\gg m'\) by maximality of \(m\). Equation (4) implies \(m'^2\ll d P Q\ll m' Q\), hence \(m'\ll Q\). However \(e\ge H^{v-o(1)}\) and \(e\le H^{o(1)}(P+H^\rho)\) by CP342 (6). Since \(v>\rho\), we have \(P\ge H^{v-o(1)}\), implying \(m'\ge H^{2v-o(1)}\). This contradicts \(2v>u\).
* Otherwise \(\ell\) is prime, so \(d\mid(r-1)/\ell\) and \(d\le H^{x-v+o(1)}\). From CP342 (5) we get \(P\le H^{\rho+o(1)}\sqrt d\), hence \(m'\le H^{\rho+3(x-v)/2+o(1)}=H^{\eta+o(1)}\), again impossible.

Apply CP343 (6) at \(\tau=\eta+\epsilon\) to bound the total of all remaining rows. As \(\epsilon\) was arbitrary, this proves (2). Uniqueness does not require a common orbit or a fixed cofactor. The position of \(r\) in the band and its incoming exponent are allowed to change.
