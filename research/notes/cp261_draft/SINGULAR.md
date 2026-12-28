# Unpublished stopping point after cp260

The operator asked to stop here. **Research sketch only. No theorem extending cp260 to arbitrary singular words has been proved.** The last published local head is cp260 (local archive), SHA-256 31f83d88e615130cc9fcdcaac7f9e167854e87a96dab09cade0782dd2838f265. Cp259–260 are solo paper arguments pending an independent mathematical audit. Passing the checkpoint utility verifies provenance and internal references. It supplies no mathematical verdict. Use new files for corrections. No Lean work was done.

## 1. Where the actual proof stops

The original inclusive sigma function and the exponential and full targets are as in [cp239 R1–R3](../cp239_draft/RESIDENCE.md). The positive-share, finite-shape stationary theorem in [cp260 TORUS](../cp260/TORUS.md) allows rectangular and singular transfers. It concerns initial equations only. The normalized branch argument in [WEIGHTED_GERMS](../cp260/WEIGHTED_GERMS.md) needs a common integer denominator \(S\) of the prime log fractions \(u_{ti}\), and all ordinary transfers square invertible. [MINIMUM](../cp260/MINIMUM.md) gives a necessary return of the same minimum prime if a coordinate axis is missing. It does not exclude that return.

Three traps matter for the continuation.

* The last two equal-frequency labels need not be at the same date. In formula (6) keep the later occurrence's gain in BOTH expressions. The prime difference is \(1/e_{vj}-(1+P[t,v]_{ij})/e_{ti}\), with \(P\) column stochastic. It has absolute value below one. Equality of primes at two different dates is allowed. A repeated prime propagates its full packet when the exponent agrees. Propagation of every descendant requires the same fact for later repeated primes as well.
* At the least nonfree weight \(m_*>m\), a lower free label has zero projection in the normal equation at its own date. Its gain in (6) at an intermediate date can still be larger than the error needed for an integer prime gap. The zero covector also needs separate control when no free axis occurs at the marked date. The planned induction to full dimension is incomplete.
* The homogeneous coefficient recursion used at the first occurrence in MINIMUM §1 needs invertibility. Under rank loss a forcing vector may die on propagation to the past. At best expect a condition modulo the kernel of sufficiently long past products. Never infer an independent ambient axis in this situation without a separate argument.

## 2. First diagnostic for singular maps

Use \(A_t=E_t^{-1}M_t\) and \(H_t=\ker e_t^T\) as in cp260. Let \(\rho\) be the minimum rank over nonempty finite ordinary products. If some individual step already has rank \(\rho\), it recurs in the stationary law. At such a step the exact inverse depends only on the scalar scale and \(A_t x_{t+1}\), by WEIGHTED_GERMS (1). These give \(\rho\) parameters in all. At two such cuts the intervening map on these parameters should have invertible leading derivative, since the full product cannot have rank below \(\rho\). Check the analytic embeddings of these images and the corresponding sample germs. This would permit a return argument for some rectangular systems. It does not address products losing additional directions after each step.

For the base of [cp256 THREE_CYCLES](../cp256/THREE_CYCLES.md) that shortcut fails. Let \(L\) be the 8 by 12 matrix from E to O and \(R\) the 12 by 8 matrix from O to E. The normalizations at each phase are scalar. The exact ranks of \(L,R,LR,RLR,(LR)^2\) are \(7,7,6,6,5\). The characteristic polynomial of \(LR\) is
\[
 \lambda^8-14\lambda^7+58\lambda^6-81\lambda^5+2\lambda^4+48\lambda^3,
\]
so the eventual rank on E is five. This is an incidence calculation only. The unlifted base itself has duplicate rows and is not an actual orbit. The numbers do not determine the ranks of arbitrary covers.

Input [routes.py](../../experiments/cp256/routes.py), SHA-256 9e7330784f9d50a5e7ae95843a0bfc059cefe2c38be3ef1b598d7f641b8f1d88. The following exact command ran in the problem directory under Python 3.12.13 and SymPy 1.14.0 with exit 0. A [readable script](../../experiments/cp261_draft/base_rank.py) was transcribed from this command at wrap-up. The captured output is for the command.

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -c "import sympy as s,ast,pathlib; a=ast.literal_eval(pathlib.Path('research/experiments/cp256/routes.py').read_text().split('out=')[1].split('w=')[0].strip()); m=s.Matrix(20,20,lambda i,j:int(j in a[i])); l=m[:8,8:]; r=m[8:,:8]; print([l.rank(),r.rank(),(l*r).rank(),(r*l*r).rank(),((l*r)**2).rank()]);print((l*r).charpoly().as_expr());print((l*r).T.nullspace())"
~~~

~~~text
[7, 7, 6, 6, 5]
lambda**8 - 14*lambda**7 + 58*lambda**6 - 81*lambda**5 + 2*lambda**4 + 48*lambda**3
[Matrix([
[ 1/2],
[-1/2],
[  -1],
[-1/2],
[   0],
[ 1/2],
[   1],
[   0]]), Matrix([
[ 1/2],
[-1/2],
[   0],
[-1/2],
[  -1],
[ 1/2],
[   0],
[   1]])]
~~~

## 3. The main unfinished idea

This is the more promising alternative to requiring a single minimal-rank step. It is a proposal to test, with all analytic and arithmetic details still open. Start with integer weights of fixed total as in WEIGHTED_GERMS. Use the exact inverse (1) including every Euler term. On the normalized log spaces set
\[
  W_t=\bigcap_{v>t} A[t,v] H_v,\qquad
  K_t=\bigcup_{s<t}\ker(A[s,t]|_{H_t}).
\]
On paths where the minimal product rank recurs in both directions, finite-dimensional linear algebra gives a direct sum. Choose a sufficiently long past and future with both ranks minimal. The concatenation has the same rank, proving transversality. The \(W_t\) maps are then isomorphisms, while the \(K_t\) maps vanish on sufficiently long products at each fixed date. The time needed can vary without bound.

1. Write \(x_t=y_t+k_t\) in these two rational spaces. Try solving \(k_t\) as a formal series in \(z_t\) with coefficients finite sums of exponentials of rational linear forms in \(y_t\). To any fixed order, apply a future product that kills the linear \(K\) term. All other uses of \(k\) in (1) cost a positive power of \(z\), so use the lower coefficients recursively. Solve on \(W\) by inverting its linear transfer to the same finite order. Prove the resulting relations to every fixed order for actual samples. Do not assume the infinite series converges. One needs compatibility under a one-step shift and invariance of the induced formal change of variables on \(W\).
2. For rational coordinates on \(W_t\), use the countable ring \(\mathcal A_t\) of algebraic analytic germs over \(\overline{\mathbb Q}\) in the variables \(\exp y_i-1\), then the ring \(\mathcal A_t[[z]]\). Try the ideal \(I_t\) of formal series whose truncations through degree \(n-1\) evaluate to \(O(z_t^n)\) for all positive integers \(n\). Record every needed ratio test for finite truncations when sampling. A possible primality proof uses limits of log absolute values divided by \(\log z_t\). A series failing the order bound at one level has finite order visible at a higher truncation. Check exact threshold conventions including slowly diverging factors. The shift should identify these ideals through the formal changes on \(W\). Verify measurability. Membership of a finite truncation in the projected ideal asks for existence of an infinite sequence of compatible coefficients. It is not automatically a finite test. A projection of a Borel set of a Polish space is universally measurable. See [Bonn notes, pp. 15–16](https://www.math.uni-bonn.de/ag/logik/teaching/2013SS/advanced%20topics/Lecture%20notes%20on%20descriptive%20set%20theory.pdf#page=15).
3. If the ideals are stationary, their reductions modulo each fixed power of \(z\) have countably many possibilities by Noetherianity. Seek recurrence of the **finite truncation needed**, never recurrence of a countable sequence of choices all at once. At \(z=0\) the stable map on a long return is a rational invertible contraction on log coordinates. Test whether every irreducible component of the special locus is a rational plane using the Kummer argument of TORUS §4, applied to the Zariski closure of the germ in exponential coordinates. One cannot assume this special locus agrees with the earlier initial locus.
4. Attempt a formal version of [CONTRACTION](../cp260/CONTRACTION.md). Choose a generic rational projection finite on the special locus. Prove finiteness of the quotient over the projected coefficient ring with formal \(z\) by finite generation modulo \(z\) and completion. Along a generic maximal plane, Puiseux expansions over the fraction field of the projected algebraic germs should have coefficients algebraic in the tangent exponentials. Use centered power sums as in CONTRACTION §4 to show coefficients are single-valued exponential polynomials. One possible approach compares the countable finite algebraic data of the coefficient multiset along returns. Establish that the generic branches and their multiplicities actually correspond under this change of projection. A trace over the field of rational exponential functions with rational powers allowed may remove finite branching. If a formal graph with these coefficients is obtained, primality and equal dimension may identify the whole ideal. A bound on generic points alone is insufficient at the actual samples. The smoothing example \(xy=z^m\) has two special branches and errors as large as \(z^{m/2}\) near their crossing.
5. Only after those checks, return to actual primes. Derive an analogue of (3) of WEIGHTED_GERMS allowing noninvertible normal maps. An isolated minimum mark can at best force its impulse into the leading tangent space **modulo** \(K_t\) by propagation to the past. The last two equal-frequency marks may still obey MINIMUM (4) by propagation from the future. These are proposed inferences, not established results.

Relevant starting references are [Rond, Theorem 6.7 on Weierstrass division](https://www.journalofsing.org/volume17/rond.pdf#page=71) and [formal Puiseux over algebraically closed coefficient fields, p. 8](https://math.uchicago.edu/~chonoles/expository-notes/ramificationgroups.pdf#page=8). Check the exact ring, field and hypotheses before use. None of these references proves the proposed invariant graph.

## 4. A concrete arithmetic test and decision point

In the alternating model of cp256, \(P_i\) of weight four supply an anchor \(b\) of weight three and a partner of weight five. If two \(P_i\)'s at one anchor were forced within \(O(R)\) of each other at common scale \(R\), that is impossible for \(b\asymp R^3\). Both are roots of \(F(X)=X^2+X+1\) modulo \(b\). Equal residues force equality by size of the gap. Distinct roots give \((P_i-P_j)^2\equiv-3\bmod b\), also impossible. This is the useful size precision to aim for from the normal error estimate. The unproved step is to distinguish the different anchors, since the ambient transfer kernel can hide directions. Do not assert all covers are excluded. Fixed-width uniform mixing is already covered by the earlier repulsion work. For any broader claim check [cp251](../cp251/AUDIT_CP246_250.md) first.

Give the formal idea a concrete falsification test before a long development. It is valuable only if it leads to restrictions on actual prime labels through singular transfers. If it stalls, the lower-weight cost in MINIMUM §4 and the unbounded-width problem in cp256 and cp258 are independent alternatives. Avoid a long series of small numerical improvements.
