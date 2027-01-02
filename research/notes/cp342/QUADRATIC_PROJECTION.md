# CP342 · A quadratic field bound for every odd packet length

Solo paper argument, pending independent review. [Exact controls and sources](CHECKS.md) accompany the [two-update application](TWO_UPDATES.md). The height parameter \(H\) is on the scale of the logarithm of the iterate. All logarithms are natural.

## 1. A bound with only one factor of the class number times the regulator

Let \(p\ge2\) be an integer, \(\ell\) an odd prime, and
\[
 \Phi_\ell(p)=1+p+\cdots+p^{\ell-1},\qquad
 S=\{q_1,\ldots,q_s\},\qquad
 W=\log\left(\Phi_\ell(p)\big/\prod_{q\in S}q^{v_q(\Phi_\ell(p))}\right).
\]
Here \(S\) is any set of rational primes. Suppose \((\ell-1)\log p\le2H,\ H\ge3\). Then with an absolute \(C\),
\[
 \boxed{\quad
 \log p\le
 \exp(C(s+1)\log(s+2))\,(\log(3H))^2
  \sqrt\ell\,(1+W)\prod_{q\in S}(1+\log q).
 \quad}                                                        \tag{1}
\]
In particular, this is polynomial in \(\ell\) even when the number of selected primes grows. We only need (1) on prime divisors of the full length. [CP334 §4](../cp334/CYCLOTOMIC_SPILL.md#4-a-uniform-bound-for-a-growing-cyclotomic-index) treats general indices but has an exponential dependence on the index.

The quadratic projection is classical. See [Yamada, Lemma 2.2 and §3](https://arxiv.org/pdf/1802.09195#page=3) for an application to two prescribed primes. We use one lattice of principal relations for all selected primes, the complete remaining ideal and the real unit direction when present. This avoids a separate class number factor for each generator.

### The conjugate ratio

Let \(\zeta=\exp(2\pi i/\ell)\), \(\chi\) the quadratic character modulo \(\ell\), \(D=\chi(-1)\ell\), \(K=\mathbb Q(\sqrt D)\) and
\[
 \beta=\prod_{\chi(a)=1}(p-\zeta^a),\qquad
 \beta'=\prod_{\chi(a)=-1}(p-\zeta^a).
\]
These are conjugate algebraic integers in \(K\) and \(\beta\beta'=\Phi_\ell(p)\). Indeed the square subgroup fixes each product and its other coset interchanges them. The Gauss sum \(\tau=\sum_{a=1}^{\ell-1}\chi(a)\zeta^a\) transforms by \(\chi\), has \(\bar\tau=\chi(-1)\tau\), and \(|\tau|^2=\ell\) by orthogonality (sum first over \(b\ne0\) after writing \(a=tb\) in the double sum). Thus \(\tau^2=D\) and this is the quadratic subfield, of discriminant \(D\). A logarithm of \(\beta/\beta'\) is
\[
 z=\sum_{a=1}^{\ell-1}\chi(a)\log(1-\zeta^a/p)
       =-\tau\sum_{j\ge1}\frac{\chi(j)}{jp^j}.
\]
Use the convergent power series, with \(\chi(j)=0\) for multiples of \(\ell\). The absolute tail after \(1/p\) is at most \(1/(2p(p-1))\), so
\[
                    0<\sqrt\ell/(2p)\le |z|\le 2\sqrt\ell/p.       \tag{2}
\]
The prime \(\ell=3\) is included.

No prime ideal of \(K\) over \(q\ne\ell\) divides both factors. Otherwise in the cyclotomic field above it two different \(\ell\)-th roots of unity coincide modulo a prime over \(q\), whereas their difference has absolute norm \(\ell\). Thus for each selected \(q\ne\ell\) dividing the norm, \(q\) splits and just one ideal over it occurs in \((\beta)\). At \(\ell\) there is only one prime ideal, also of norm \(\ell\). List each of these occurring selected ideals once, and add the integral ideal left after removing their full powers if it is nontrivial. We obtain
\[
 (\beta)=\prod_{i=1}^m\mathfrak a_i^{f_i},\quad
 w_i=\log N\mathfrak a_i\ge\log 2,\quad
 \prod_{i=1}^m w_i\le(1+W)\prod_{q\in S}(1+\log q).
\]
The extra ideal has weight \(W\) and exponent one when present. We have \(1\le m\le s+1\).

### A lattice including the remaining ideal

For each integer vector \(u\) for which \(\prod_i\mathfrak a_i^{u_i}=(\gamma)\) is principal, take the coordinates \(u_iw_i\). In the real case append \(t=\log|\gamma/\gamma'|\) for **all** choices of generator. In the imaginary case there is no last coordinate and put \(t=0\). This gives a lattice \(\mathcal L\) of dimension \(n=m+\mathbf1_{D>0}\). Indeed the unscaled principal vectors are the kernel of a homomorphism into the ideal class group, of index at most \(h_K\). In the real case the kernel of projection to the first \(m\) coordinates is the vertical lattice of spacing \(2R_K\) for the ordinary regulator. Lifting a basis of the projection and adjoining that vertical generator gives the determinant. With \(R_K=1\) in the imaginary case,
\[
 \det\mathcal L\le2h_K R_K\prod w_i
             \ll\sqrt\ell\log(2\ell)\prod w_i.                    \tag{3}
\]
Here the quadratic class number formula gives \(h_K R_K\ll\sqrt\ell L(1,\chi)\), with a bounded roots-of-unity factor. The harmonic bound through \(\ell\) and periodicity with mean zero for the tail give \(L(1,\chi)\ll\log(2\ell)\). Every nonzero vector has sup norm at least an absolute \(c>0\). This follows from the finite weights or, for a pure unit vector, from \(R_K\ge\log((1+\sqrt5)/2)\). For the latter use the integral trace of a unit greater than one and its conjugate of absolute value the reciprocal.

By [Minkowski's second theorem, Henk Theorem 1.3](https://arxiv.org/pdf/math/0204158#page=2) with the unit cube \([-1,1]^n\), choose independent vectors \(v_j\) of sup norms \(\lambda_j\) with \(\prod_j\lambda_j\le\det\mathcal L\). Let \(\gamma_j\) be associated generators and \(\alpha_j=\gamma_j/\gamma_j'\). The absolute logarithmic height satisfies
\[
             2h(\alpha_j)\le |t_j|+\sum_i |u_{ij}|w_i
                             \le n\lambda_j .
\]
Indeed the finite denominator ideal divides the product of the conjugate ideal powers for positive \(u_{ij}\) and the original ideal powers for negative \(u_{ij}\). The two archimedean logarithms are opposite. Principal logarithms therefore have absolute values bounded by \(n\lambda_j+\pi\).

Let \(v\) be the vector belonging to \(\beta\). Its sup norm is \(O(H)\) by the norm identity and (2). The index \(J=|\det(v_1,\ldots,v_n)|/\det\mathcal L\) is an integer in \([1,n!]\), by determinant expansion. By Cramer,
\[
             Jv=\sum_j b_j v_j,\qquad b_j\in\mathbb Z,\qquad
             |b_j|\le n!\|v\|_\infty/\lambda_j\ll n! H.
\]
Integrality follows by expressing the columns and \(v\) in any lattice basis. The bound follows by replacing column \(j\) and dividing its determinant by \(\det\mathcal L\). Thus \(\beta^J/\prod\gamma_j^{b_j}\) is a unit, with zero archimedean imbalance in the real case. It is a root of unity in both cases. Taking conjugate ratios and killing torsion gives
\[
                       \exp(12Jz)=\prod_j\alpha_j^{12b_j}.
\]
The integer 12 covers all quadratic roots of unity. In particular this computation does not require that the independent small vectors generate the full lattice.

### Applying the logarithmic form

If \(p\le100 n!\sqrt\ell\), (1) already holds after increasing \(C\). Otherwise \(0<|12Jz|\le 24/100\), so
\[
             0<|\exp(12Jz)-1|\le48n!\sqrt\ell/p .
\]
Apply the complex version of [Matveev as stated by Bugeaud, Mignotte and Siksek, Theorem 9.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21) to the product minus one in degree two. Take modified heights \(C_1 n\lambda_j\) for an absolute \(C_1\), and maximum coefficient \(O(n!H)\). The factor in front of the height product is at most \(C_2^{n}(1+\log(n!nH))\). Zero coefficients may be omitted with all chosen heights at least one. Thus
\[
 \log p\le\log(48n!\sqrt\ell)
       +(C_3 n)^n(1+\log(n!nH))\det\mathcal L .
\]
Now \(n\le s+2,\ \ell\le 1+2H/\log2\). Substituting (3) proves (1).
