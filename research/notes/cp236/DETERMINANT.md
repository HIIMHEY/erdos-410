# A bounded multiplicity theorem for connected transfer words

**Unconditional paper argument.** This is a second application of the linked
comparison. It needs neither prime tuple estimates nor a return bound.
As in [LINKED](LINKED.md) write \(H=\log X\), take every prime \(>X\)
and every integer at most \(X^B\), B fixed and at least 2. Consider a
window of at most \(X^{1/8}\) actual transitions. The total log sizes L
over it vary by \(O_B(X^{-7/8})\). Words carry the full ordered transfers.

Take an integer \(d>16B\), \(m=(d+1)^2\), \(s=m(m-1)/2\),
\(\epsilon=1/(10m^2)\). Call a date separated if it has two primes p,q
for which all the numbers
\[
             \lambda_{uv}=(u\log p+v\log q)/L,\qquad
                         0\le u,v\le d                         \tag{10}
\]
have pairwise distances at least \(X^{-\epsilon}\).
Constants below may depend on B and d.

**Multiplicity lemma.** A word with at least \(C_{B,d}H\) disjoint connected
segments and a separated start at one occurrence has at most \(m-1\)
occurrences in the window. Overlaps are allowed. The connected segments
need not be short, nor must the products have all entries positive.

## 1. One analytic curve for all occurrences

Use the separated occurrence as reference, of length l. For complex
\(|z|\le 1/4\), vary its terminal vector by
\[
                   h_l(z)=h_l+z h_l/L_l .
\]
At every earlier date solve backwards, on the branch near the given vector,
\[
      h_t(z)+\rho_t(h_t(z))=F_t h_{t+1}(z),\qquad
      \rho_e(x)=\log(1+\textstyle\sum_{j=1}^e\exp(-jx/e)),       \tag{11}
\]
where \(\rho_t\) acts coordinatewise with the actual full exponents.
Equation (11) is exact. On the closed 1-neighborhood of each real
reference coordinate, \(\rho_e,\rho'_e=O_B(1/X)\) by the power
series for log at 1. If the next perturbation has 1-norm at most
1/2, subtract the reference equation and iterate
\[
          u\longmapsto F_t(h_{t+1}(z)-h_{t+1})
                    -(\rho_t(h_t+u)-\rho_t(h_t)).
\]
It maps the unit 1-ball to itself and is a contraction there. Its
iterates from zero converge uniformly, hence give holomorphic solutions
on the open disk, real for real z. The perturbation increases in norm
by at most a factor \(1+O_B(1/X)\) per step, since F is column
stochastic. Over l steps the total factor is \(1+o(1)\), proving
the 1/2 requirement by induction.

Summing the nonlinear error backwards, uniformly on this disk, gives
\[
 h_0(z)-h_0=z F[0,l)h_l/L_l+O_B(l/X)
           =z h_0/L_0+O_B(l/X).                                \tag{12}
\]
The second equality uses the original total gain \(O_B(l/X)\)
and the same bound for the norm of the transported gains. Put
\(A(z)=\sum_i(h_{0i}(z)-h_{0i})\). Thus \(A(z)=z+O_B(l/X)\)
with derivative \(1+O_B(l/X)\) on \(|z|\le1/8\) by the Cauchy
estimate. Each other occurrence, with initial log size \(L'\), has a
unique real \(z\in[-1/8,1/8]\) satisfying \(A(z)=L'-L_0\).
These parameters have size \(O_B(X^{-7/8})\) and are separated by
at least \(X^{-B}/4\), by strict integer growth and the derivative bound.

For **any prescribed fixed** K we may arrange that at these parameters
the initial log prime coordinates on the curve differ from the true ones
by \(O_{B,K}(X^{-K})\), provided \(C_{B,d}\) is chosen sufficiently
large in terms of K. Compare (11) at the chosen real parameter with
the second actual occurrence. Their initial **totals are equal**.
The secant identity and variance proof of [LINKED (2)–(5)](LINKED.md)
apply verbatim with a possibly larger fixed B and lower threshold \(X/2\):
all perturbed log masses differ from reference by at most \(1/2\),
the gains stay positive, and the terminal norm is \(O_B(H)\).
No primality or integrality was used for (5) itself. The decay is
exponential in the number of connected segments, so increase the
constant to give exponent K instead of \(3B+5\). The mean in (5)
is zero here. We take \(K=10(B+1)m^2\) in what follows.

## 2. An integer determinant which is nonzero and too small

Suppose there are m occurrences including the reference. Form an integral
matrix with one row per occurrence and columns the monomials
\((p')^u(q')^v\) at the corresponding two indices. Divide each column
by \(p^u q^v\), writing F for the resulting matrix. Its entries are
values at the m parameters of the analytic functions
\[
 f_{uv}(z)=\exp\left(\frac{u}{e_p}(h_{0,p}(z)-h_{0,p})
                 +\frac{v}{e_q}(h_{0,q}(z)-h_{0,q})\right)
         =\exp(\lambda_{uv}z)+O_{B,d}(l/X),
\]
up to an additional error \(O_{B,d}(X^{-K})\) at each real sample.
In this display p and q in subscripts denote the fixed reference indices.
The analytic estimate holds on the full disk by (12), hence also for
each derivative through order m on \(|z|\le1/8\) by Cauchy's estimate.

Order the parameters and replace row \(i+1\) of the analytic evaluation
matrix by the divided differences on the first \(i+1\) nodes,
\(0\le i<m\). This triangular operation divides the determinant by the
Vandermonde product V of all parameter differences. Indeed the coefficient
on the last evaluation is the reciprocal of the product of its distances
to the previous nodes. The new entries equal
\(\lambda_{uv}^i/i!+O_{B,d}(X^{-7/8})\) by the mean value theorem
for divided differences (subtract the degree-i interpolation polynomial
and apply Rolle i times). Their determinant is
\[
       \frac{\prod_{\alpha<\beta}(\lambda_\beta-\lambda_\alpha)}
                 {\prod_{i=0}^{m-1} i!} +O_{B,d}(X^{-7/8}),       \tag{13}
\]
with columns indexed in a fixed order. The main term in absolute value
is \(\gg_{B,d} X^{-\epsilon s}\) by separation, with
\(\epsilon s<1/20\). The analytic determinant before the operation thus
has absolute value between a constant times \(X^{-(B+\epsilon)s}\)
and a constant times \(X^{-7s/8}\), using both parameter bounds.
The entry errors perturb that original normalized determinant by only
\(O_{B,d}(X^{-K})\), by bounded entries and fixed dimension.

In particular \(\det F\ne0\). Restoring the monomial factors multiplies
the determinant by at most \(X^{2Bdm}\). Since \(7s/8>2Bdm\), the
nonzero integer determinant has absolute value less than one for
large X. This proves the multiplicity lemma. The interpolation device
is classical, compare [Bombieri and Pila, §2](https://people.maths.ox.ac.uk/pila/Ovals.pdf).
Here we require both upper and lower bounds and a common approximate
curve for many occurrences of a **varying** word.

## 3. Dates failing separation have bounded integer weights

If a date fails separation, fix one base \(p_1\). For each other \(p_i\)
there are \(1\le c_i,b_i\le d\) with
\[
          |b_i\log p_i-c_i\log p_1|<L X^{-\epsilon}.
\]
In fact two monomials from (10) are too close. Both index differences
must be nonzero with opposite signs since each log prime divided by L is
at least \(1/B\). Put \(r_1=1,\ r_i=c_i/b_i\), and normalize
\(v_i=r_i/(\sum_j e_j r_j)\). A one-prime date uses \(r_1=1\)
alone. Uniformly
\[
                   \log p_i/L=v_i+O_{B,d}(X^{-\epsilon}).
\]
This follows by dividing by \(L\), then using \(\sum e_i\log p_i/L=1\).
There are just finitely many positive rational vectors v in these
bounded dimensions with the stated construction. On consecutive such
dates, dividing the full row equations by L gives
\[
                  e_i v_i-\sum_j m_{ij}v'_j=O_{B,d}(X^{-\epsilon}).
\]
All entries and exponents are bounded, and \(L'-L=O_B(1/X)\).
The left sides lie in a fixed rational lattice, so for large X they
are exactly zero. Clearing one common denominator gives positive integral
weights of fixed total S throughout any run of these dates.

By [cp235 SHARED](../cp235/SHARED.md) and
[SPACING](../cp235/SPACING.md), every such run has at most \(H^A\)
dates for some fixed A depending on B,d (enlarge A for endpoints).
We only use their rough, bounded-height version. Thus every interval of
more than \(H^A\) consecutive dates contains a separated date. The weights
were deduced from a failure of separation at full precision, not from a
common value of the total number of prime factors.
