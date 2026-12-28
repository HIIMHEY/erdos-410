# Counting quadratic dispatches at nearby prime scales

Solo Solver continuation, 9 December 2026. The Gaussian and Eisenstein matrix count can be made uniform for a growing imbalance of its two columns. This gives a reciprocal-summable set of **source** primes having a quadratic first factor within a subpower ratio of their own scale. The earlier cp047 estimate controlled receiving labels in a different range. The new source bound removes any collision history launched from these labels, regardless of the later mergers. The remaining unrestricted collision mean is open.

## 1. Keep the original source in the quadratic coordinates

Let \(t\in\{-1,0,1\}\), \(F_t(p)=p^2+tp+1\), and \(p,q\) be primes with \(q\mid F_t(p)\). Work in \(\mathbb Z[\omega]\) with \(\omega^2=t\omega-1\), the same Gaussian or Eisenstein integer ring as in cp047 (local archive). Omit the fixed primes dividing \(2(t^2-4)\). The prime ideal of norm \(q\) dividing \(p+\omega\) is principal. Choose its generator of norm \(q\) in the form \(a+tb-b\omega\) and write

\[
 p+\omega=(a+tb-b\omega)(c+d\omega).
\]

Then the matrix \(g=\begin{pmatrix}a&c\\ b&d\end{pmatrix}\) lies in \(\mathrm{SL}_2(\mathbb Z)\), and

\[
 Q_t(g)=a^2+tab+b^2=q,\qquad P_t(g)=ac+tbc+bd=p.
\]

There is no reduction of \(p\) modulo \(q\) here. For \(p\in[R,2R)\), \(q\in[S,2S)\), the two columns have Euclidean lengths \(O(\sqrt S)\) and \(O(R/\sqrt S)\), respectively, by the two norms \(q\) and \(F_t(p)/q\). Let

\[
 D=\operatorname{diag}\big((R/S)^{1/2},(S/R)^{1/2}\big).
\]

Then \(gD\) belongs to one fixed Frobenius ball of radius \(T=C\sqrt R\). The polynomials tested for primality still act on \(g\), with integer coordinates, rather than on \(gD\). Every counted prime pair has at least one such matrix, and any matrix determines at most one pair.

## 2. A translate of the ball with a uniform sieve remainder

Use \(G=\mathrm{SL}_2(\mathbb R)\), \(\Gamma=\mathrm{SL}_2(\mathbb Z)\), and its principal congruence subgroup \(\Gamma(m)\). Haar measure gives \(G/\Gamma\) volume one. Write \(\mathcal B_s=\{g:\|g\|_F\le s\}\). In the standard representation Nevo and Sarnak's Theorem 3.3 gives, on the orthogonal complement of constants in \(L^2(G/\Gamma(m))\),

\[
        \|\pi(\beta_{\mathcal B_s})\|_{2\to2}\ll s^{-\delta}
        \tag{1}
\]

for some fixed \(\delta>0\), uniformly in \(m\). Here \(\beta\) denotes Haar probability and \(\pi\) the left regular action. Choosing a smaller \(\delta\) absorbs the allowed exponent slack in that theorem. The same operator bound holds for \(\mathcal B_sD^{-1}\), because its average is the operator for \(\mathcal B_s\) composed with the unitary \(\pi(D^{-1})\). One must still justify the sharp lattice count in the translated region. The original Theorem 3.2 is stated for a fixed norm. [Nevo and Sarnak, Theorems 3.2 and 3.3](https://arxiv.org/pdf/0902.0692#page=10)

For small \(\varepsilon>0\) take a nonnegative bump \(\chi_\varepsilon\) of Haar integral one supported where \(h\) and \(h^{-1}\) are within \(O(\varepsilon)\) of identity in operator norm. It has squared \(L^2\) norm \(O(\varepsilon^{-3})\). Its translates by distinct elements of \(\Gamma\) have disjoint support for sufficiently small uniform \(\varepsilon\), since \(\Gamma\) is discrete. For a coset \(\Gamma(m)y\), \(y\in\Gamma\), the smoothed count in a measurable set \(S_0\subseteq G\) is

\[
 J(S_0)=\sum_{\gamma\in\Gamma(m)}\iint
    \chi_\varepsilon(h)\chi_\varepsilon(k)
    \mathbf 1_{S_0}(h\gamma y k^{-1})\,dh\,dk.
\]

With the unnormalized quotient measure of volume \(I=[\Gamma:\Gamma(m)]\), set \(\phi_e(x)=\sum_\gamma\chi_\varepsilon(x\gamma)\) and \(\phi_y(x)=\sum_\gamma\chi_\varepsilon(x\gamma y)\). Both have integral one and \(L^2\) norm \(O(\varepsilon^{-3/2})\). For the latter, if \(x\gamma_1 y\) and \(x\gamma_2 y\) are both in the bump, their ratio gives a sufficiently small element of \(y^{-1}\Gamma(m)y\subseteq\Gamma\); hence at most one term is nonzero. Unfolding \(\phi_e\) and changing variables gives

\[
 J(S_0)=\operatorname{vol}(S_0)\langle\pi(\beta_{S_0})\phi_y,\phi_e\rangle.
\]

For \(S_0=\mathcal B_sD^{-1}\), the constant part contributes \(\operatorname{vol}(\mathcal B_s)/I\) and (1) bounds the error by \(O(\operatorname{vol}(\mathcal B_s)s^{-\delta}\varepsilon^{-3})\).

Put \(\kappa=\|D\|_{\rm op}\|D^{-1}\|_{\rm op}\). The equality \(h g k^{-1}D=h(gD)(D^{-1}k^{-1}D)\) and the same calculation with inverse multipliers compare these Frobenius norms by factors \(1+O(\kappa\varepsilon)\) when \(\kappa\varepsilon\) is small. Thus the sharp count at radius \(T\) is sandwiched between \(J(\mathcal B_{T_-}D^{-1})\) and \(J(\mathcal B_{T_+}D^{-1})\), where \(T_\pm=T(1\pm O(\kappa\varepsilon))\) with constants chosen to give the indicated inequalities. The SL₂ Cartan integral for the Frobenius ball has volume a constant times \(T^2-2\) for \(T\ge\sqrt 2\), since \(\|\operatorname{diag}(e^s,e^{-s})\|_F^2=2\cosh(2s)\) and the density is proportional to \(\sinh(2s)\). Therefore the change of either volume from the original is \(O(\kappa\varepsilon T^2)\).

For \(T=C\sqrt R\) and \(\kappa=R^{o(1)}\), take \(\varepsilon=R^{-\delta/16}\), reducing \(\delta\) first if desired. The spectral error relative to volume is \(O(R^{-\delta/2+3\delta/16})\) and the shell error is \(O(R^{-\delta/16+o(1)})\). This yields

\[
 \#\{g\in\Gamma(m)y:gD\in\mathcal B_T\}
       =\frac{\operatorname{vol}(\mathcal B_T)}{[\Gamma:\Gamma(m)]}
         +O(R^{1-\xi})                                     \tag{2}
\]

for some fixed \(\xi>0\), uniformly in \(m,y\) and in the subpower translate range under consideration. This compares smooth counts using perturbations near the fixed integral cosets. It does not require a uniform injectivity radius at points obtained by translating the quotient by \(D\).

## 3. Sieve both prime coordinates

Modulo a prime \(\ell>3\), fix a nonzero first column. There are \(\ell\) compatible second columns. A fraction \(b_\ell=(1+\chi_{t^2-4}(\ell))/(\ell+1)\) of first columns have \(Q_t=0\), by counting the projective zeros of the norm form. For every other first column, adding a scalar multiple of it to the second column changes \(P_t\) by the scalar times \(Q_t\), so exactly one second column has \(P_t=0\). Thus the density of \(P_t Q_t=0\) is \(g(\ell)=b_\ell+(1-b_\ell)/\ell=(2+\chi_{t^2-4}(\ell))/\ell+O(\ell^{-2})\). The fixed discriminants are \(-3\) and \(-4\). By the CRT and elementary matrices, the reduction of \(\Gamma\) onto these local groups is surjective for squarefree moduli. Summing (2) over the indicated residue classes at any squarefree modulus \(m\) gives the sieve remainder \(O(m^3 R^{1-\xi})\).

Use the upper bound sieve as in cp147, with \(z=R^{\xi/8}\) after taking \(\xi<1\). The local density admits a fixed dimension upper bound, and its product is \(O((\log z)^{-2})\) by Mertens in fixed reduced classes. The remainder summed up to \(z\) is \(O(R^{1-\xi}z^4)\). This bounds the number of matrices representing prime pairs by \(O(R/(\log R)^2)\) when both original primes exceed \(z\). [Ford's upper bound sieve, Theorem 2.4](https://ford126.web.illinois.edu/sieve2023.pdf#page=18) · [Williams's Mertens estimate](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf#page=4)

Consequently, for fixed \(0<\sigma<1\) there is a universal set of source primes with summable reciprocal weights that contains every \(p\in[R,2R)\) for which some prime divisor \(q\) of one of the three \(F_t(p)\) satisfies

\[
                   R e^{-(\log R)^\sigma}\le q\le R e^{(\log R)^\sigma}.
\]

There are \(O(1+(\log R)^\sigma)\) dyads of \(q\) in this range. For each, \(\kappa=\max(R/S,S/R)=R^{o(1)}\), so the same constants apply. Each count concerns the actual pair independent of whether its source exponent contains the quadratic component at a given date. Taking the union gives \(O(R/(\log R)^{2-\sigma})\) source labels per dyad and hence summable reciprocal weights. The scope is **source** labels. Counting the same pairs divided by the smaller receiver scale does not give the corresponding stronger receiver claim.

## 4. Consequence for the fixed-seed residual

With \(\sigma=1/2\), delete the full dated gains at all these source labels. For a collision leg launched from a repeated prime power outside this set, select only the actual intrinsic first copies with order 3, 4 or 6. Their log weight per chosen first receiver is bounded by \(\log F_t(p)\ll\log p\) for the appropriate component. The selected first factors with \(q<R\exp(-\sqrt{\log R})\) are therefore within the cp145 shared-rank budget. One can use a common cohort of the dated sources with selected positive copies at that receiver. The rest of the normalized paths use every full exponent. At the same rank cap \(M_R\), the remaining intrinsic quadratic-first legs either have greater than \(M_R\) eligible first-hit rank or jump to \(q>R\exp(\sqrt{\log R})\) on the first dispatch. In particular every such leg of age at most \(M_R+1\) in the new residual makes the latter jump. Clock-only copies and intrinsic components of higher degree are not covered by this inference. Shared-entry budget (local archive)

The arithmetic bound acts at the origin date even if there are only a few actual suppliers at the final receiver or if the ancestry branches never meet. It leaves far scale changes, genuinely high orders and general disjoint immediate collisions. There is no bound here on the full growth mean of any fixed seed.
