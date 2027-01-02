# Cp254. An exponential residence bound for periodic strips with a detectable spatial gradient

Solo paper proof, unconditional. This develops the spatial-wave suggestion in [the preserved handoff, Lead 2](../cp251/CODEX_HANDOFF_AS_RECEIVED.md). The estimate below is uniform in the number of cells, with no roughness requirement. It uses actual prime discreteness, a local test on the signed rows and one spatial dimension. No rate uniform in the size of a cell is claimed.

## 1. The class of strips

Fix a finite alternating two-phase template, with positive integer weights \(w\), positive even exponents \(e\), and integer displacements on edges. In a ring of \(M\) cells an edge with displacement \(k\) from type \(i\) to type \(j\) sends a copy from cell \(b\) to cell \(b+k\bmod M\). Repetitions count. Require full column sums equal to the target exponents and \(\sum_{\rm out} w_j=e_iw_i\) in every row. An actual occurrence uses the full factorisations of the inclusive divisor sums of all prime powers in each date. Labels at one date are distinct primes.

Call the two phases \(E,O\), use \(E\) as the observed phase, and suppose all weights on both phases are at least 3. The phase names refer to the index in the word. All dates here are squares. Define the averaging operators \(B_{EO},B_{OE}\) by the edge probabilities \(w_j/(e_iw_i)\) and put \(P=B_{EO}B_{OE}\), acting on \(E\) functions. On the infinite strip write
\[
          (Px)_i(b)=\sum_{j,k}p_{ij}(k)x_j(b+k),\quad
          P(\theta)_{ij}=\sum_k p_{ij}(k)e^{ik\theta}.
\]
Use these hypotheses:

1. \(P(0)\) is primitive. At \(0<|\theta|\le\pi\), the spectral radius of \(P(\theta)\) is strictly below one.
2. Each cell in \(E\) has an anchor type of weight 3, labelled \(b_*\), and at least three incoming \(O\) rows with distinct primes \(P_i\), exponent 2, weight 4 and full packets \(F(P_i)=b_*c_i\), \(F(X)=X^2+X+1\). The \(c_i\) have weight 5. Fix such a list and fixed offsets relative to the cell. Include a fixed finite list of complete quadratic \(Q\) rows of weight 8 not using \(b_*\). A column in this patch means a type and an offset together. We use rings large enough that distinct columns of the patch stay distinct. Equivalently, check the patch itself on each of the finitely many smaller rings if they are to be included.
3. The finite arithmetic test below holds at that patch. The template is fixed through time, while all associated Eisenstein signs may change at every date and cell.

Write \(\mu\) for the stationary mean displacement, taking the invariant probability of \(P(0)\). Define \(h\) by
\[
 h_i+\mu=\sum_{j,k}p_{ij}(k)(k+h_j),\qquad h_0=0 ,
\]
with the anchor as type 0. This has a unique solution by primitivity. The coefficient \(H_i\) of an incoming \(P_i\) is the weighted average under \(B_{OE}\) of \(k+h_j\) at its two recipients, where \(k\) is the recipient offset from the anchor cell. For example \(H_i=5h_{c_i}/8\) if both recipients are local.

**Finite arithmetic test.** Form the signed Eisenstein rows as in [cp253 §1](../cp253/LOCAL_INDEPENDENCE.md). For every possible signing of the finitely many rows, require an integral combination with some nonzero coefficient on the \(P\)'s,
\[
                \sum_i a_i V_{P_i}+\sum_j d_j V_{Q_j}=k e_{b_*},
\]
for which at least one of
\[
                 k,\qquad \sum_i a_i,\qquad\sum_i a_i H_i              \tag{1}
\]
is nonzero. One may use any finite family of patches and choose a witness appropriate to the signing, with the same anchor. For a fixed template all coefficients and offsets are bounded. The test is sufficient. Its failure does not imply arithmetic realisability.

**Theorem.** For any fixed template satisfying these hypotheses, an actual interval of \(n\) complete cycles, starting and ending in \(E\), has
\[
                            n\ll 1+\log a_{2n}.
\]
The implied constant depends on the template and the patch, independently of \(M\), the seed and the primes. In particular the bound works across heights. Removing at most two boundary steps handles other endpoint phases. We first prove the analytic estimate that makes the first-order test useful at finite amplitude.

## 2. A summable estimate on the infinite strip and every ring

For \(f(b)=x_0(b)\), put \(D(b)=f(b+1)-f(b)\) and define
\[
 G(x)=\max\{\|D\|_\infty,\max_i\|x_i-f\|_\infty\},\qquad
 J(x)=\max\{\|\Delta D\|_\infty,\max_i\|x_i-f-h_iD\|_\infty\}
\]
where \(\Delta\) is the forward difference. The rows defining \(J\) annihilate all affine functions \(x_i(b)=A+(b+h_i)D\) on the infinite strip. There are constants depending only on \(P\) such that for integers \(l\ge0\)
\[
 J(P^l x)\le C(1+l)^{-3/2}\|x\|_1,\qquad
 J(P^l x)\le \epsilon_l G(x),\quad \epsilon_l\longrightarrow0.        \tag{2}
\]
Here \(\|x\|_1\) sums over all ring cells and types without division by \(M\). For the first bound on a ring an explanation concerning periodisation is needed below.

For a proof, near zero the simple eigenvalue 1 continues as an analytic eigenvalue \(\lambda(\theta)\) with right vector \(\mathbf 1+i\theta h+O(\theta^2)\) normalised at the anchor. This follows from the implicit function theorem on the bordered eigenvector equations and differentiation at zero, giving \(\lambda'(0)=i\mu\). Averaging the row variances with the stationary probability gives
\[
 (1-|\lambda|^2)\|v(\theta)\|_\pi^2
    =\sum_i\pi_i\,\operatorname{Var}_{p_{ij}(k)}(e^{ik\theta}v_j(\theta)).
\]
The variance uses squared absolute deviations. The quadratic coefficient on the right is the mean conditional variance of \(k+h_j\), which is positive. Otherwise every edge has \(k+h_j=h_i+\mu\), and \(e^{i\theta h_i}\) would be a unit-modulus eigenmode at every frequency. Consequently \(|\lambda|\le \exp(-c\theta^2)\) near zero. The other modes there and all modes outside this neighbourhood are uniformly exponentially small in \(l\). For example use a circle of radius below 1 enclosing the remaining spectrum with bounded resolvent on the compact parameter sets, subtracting the simple eigenprojection near zero.

Each row of \(J\) applied to the leading eigenvector is \(O(\theta^2)\). Its convolution coefficients after \(l\) steps are thus bounded on the infinite strip by
\[
 C\int_{-\pi}^{\pi}\big(\theta^2e^{-cl\theta^2}+\rho^l\big)\,d\theta
      \ll (1+l)^{-3/2},\qquad 0<\rho<1 .
\]
On a ring take the discrete Fourier average instead. The zero frequency has no leading term. For \(l\ge1\), with \(u=\sqrt l/M\), the first term is bounded by a constant times \(l^{-3/2}u^3\sum_{j\ge1}j^2e^{-c' u^2 j^2}\), uniformly \(O(l^{-3/2})\) by integral comparison for \(u\le1\) and exponential decay for \(u\ge1\). This proves the first bound without a loss for small rings.

For the second bound extend the input periodically to the infinite strip. Each signed convolution row of \(JP^l\) (meaning one of the linear differences defining \(J\)) has sum zero and is a fixed linear combination of step-\(l\) probability kernels from finitely many nearby starts. Their fourth moments about \(l\mu\) are \(O((1+l)^2)\). Indeed cell position plus the current \(h\) minus \(l\mu\) is a martingale with bounded increments. Expanding the square gives second moment \(O(1+l)\), and expanding the fourth power conditionally kills the cubic-times-increment term, giving a fourth moment increment \(O(1+l)\). Subtract the anchor value at \(\lfloor l\mu\rfloor\) from the input to the row at cell zero. At distance \(r\) from \(l\mu\) the remaining input is bounded by \((2+r)G(x)\). Inside \(r\le l^{7/10}\) the infinite-strip coefficient bound costs \(O(l^{14/10-3/2})G(x)\). Outside it, the fourth moment costs \(O(l^{2-21/10})G(x)\). Both tend to zero. This proves (2).

## 3. The local nonlinear estimate

At each \(E\) date write \(x_i(b)=(\log p_i(b))/w_i\) and use the preceding \(O\) rows. Constants below may depend on the finite template. There are constants \(X_0,\delta,C>0\) such that at any cell with \(X=f(b)\ge X_0\) and \(|D(b)|+J(x)\le\delta\),
\[
                         |D(b)|\le C J(x).                            \tag{3}
\]
At every fixed offset \(k\) used in the patch the normalized log at type \(i\) is \(X+(k+h_i)D(b)+O(J(x))\) by telescoping differences. For a packet source \(p\) the normalized log is its outgoing average minus \(\log(U_e(p)/p^e)/(e w)\). This subtraction is \(O(1)\) and then \(O(e^{-wX})\). In particular
\[
  \log P_i=4X+4H_iD(b)+O(J(x)+e^{-4X}),\qquad \log Q_j=8X+O(1).
\]
Two of the \(P_i\) agree modulo \(b_*=\exp(3X)\) since there are at most two roots. Their positive separation is at least \(b_*\). Exponentiating the log estimate and absorbing the \(e^{-4X}\) term gives
\[
                         e^{-X}\le C(|D(b)|+J(x)).                    \tag{4}
\]
If the witness has \(k\ne0\), the angle at \(b_*\) contradicts (1) of cp253, since its multiple is within \(O(e^{-4X})\) of an integral multiple of \(\pi/3\). Otherwise the angle sum is exactly zero since all summands are small. Divide by \((\sqrt3/2)e^{-4X}\) to obtain
\[
 \sum a_i-4D(b)\sum a_iH_i=O(D(b)^2+J(x)+e^{-4X}).
\]
Nonzero \(\sum a_i\) is impossible for small enough \(\delta\) and large \(X_0\). In the remaining case the last sum in (1) is nonzero. Use (4) to absorb both nonlinear errors, proving (3). All choices are uniform because only finitely many signs occur.

Suppose all anchors exceed the fixed threshold in (3). For sufficiently small \(J(x)\), (3) implies
\[
                              G(x)\le C' J(x).                        \tag{5}
\]
In fact the cyclic differences \(D(b)\) sum to zero. They change between neighbours by at most \(J(x)\). If some absolute difference exceeds \(\delta/2\), some absolute difference must be between \(\delta/4\) and \(\delta/2\), provided \(J(x)<\delta/8\). This contradicts (3) for sufficiently small \(J(x)\). Thus (3) applies everywhere, and the other components of \(G\) are controlled by the definition of \(J\). The amplitude of the entire spatial profile was never assumed small.

We also need bounds that do not charge exceptional dates. At *any* \(E\) date with preceding patch and \(G(x)\) sufficiently small, all anchors have \(X\ge X_0\). Otherwise the anchor and a partner at bounded distance have bounded primes, and \(\log b_*/3=\log c_i/5\) is impossible by unique factorisation. Finiteness gives a uniform gap. Since \(J\ll G\), (4) yields
\[
                       e^{-\min_{i,b} x_i(b)}\ll G(x)                \tag{6}
\]
for small \(G\), hence for all \(G\) on enlarging the constant. In particular \(G>0\).

## 4. Time summation

Write \(x_t\) for the normalized logs at cycle boundaries \(0\le t\le n\), so their corresponding integers are \(a_{2t}\). The equations give
\[
 x_t=Px_{t+1}-u_t,\qquad u_t=d_{E,t}+B_{EO}d_{O,t}\ge0,\qquad
 \sum_{t<n}\|u_t\|_1\le L_{2n}-L_0 .
\]
Indeed \(d=g_i/(e_i w_i)\) in each row, and the masses \(e_i w_i\ge1\) push forward by the column sums. Also \(\|x_n\|_1\le L_{2n}\). Unrolling and summing the first part of (2) gives
\[
                         \sum_{t=1}^n J(x_t)\ll L_{2n}.              \tag{7}
\]
At most \(O(1+L_{2n})\) dates have a small anchor, by the fixed positive Euler gain at that prime and one possible terminal date. Thus (5) and (7) show that for each fixed \(\tau>0\), at most \(O_\tau(1+L_{2n})\) cycle indices have \(G_t=G(x_t)\ge\tau\).

To count the rest, we show contraction of \(G\) over a fixed number \(l\) of backward cycles when the later endpoint has small \(G\). At each step a backward mean decreases the minimum by at most a fixed constant due to the drift. Consequently over \(l\) cycles all drifts have sup norm \(O_l(\exp(-3\min x_{t+l}))=O_l(G_{t+l}^3)\) by (6). Here the minimum is over the entire later \(E\) date. For \(t\ge1\),
\[
       G_t\le C_l G_{t+l},\qquad
       J(x_t)\le \epsilon_l G_{t+l}+C_l G_{t+l}^3.                    \tag{8}
\]
The first inequality follows since \(P^l\) uses bounded offsets, and the drift bound there may be replaced by the minimum of the cubic and a constant. The second follows from (2). Choose \(l\) so that \(C'\epsilon_l<1/4\), then \(\tau\) sufficiently small depending on \(l\). If \(G_{t+l}<\tau\), the first inequality ensures \(G_t\) is small, so all anchors at \(t\) are large and (5) applies. The second then gives \(G_t\le G_{t+l}/2\).

Take logarithms of the ratio \(G_t/G_{t+l}\) along each residue class modulo \(l\) in \(1,\ldots,n\). Each exceptional later endpoint costs at most \(\log\max(1,C_l)\), and all others contribute at most \(-\log 2\). The endpoint logs are bounded in absolute value by \(O(1+L_{2n})\), by (6) and \(G_t\ll L_{2n}\). This proves the theorem. The cubic estimate prevents an exceptional date from restarting the contraction with arbitrarily small gradients.

## 5. A ring using three displaced return rows

Use the \(O\to E\) incidence of cp253 Section 3. Take the \(E\) labels in order \(b_*,c_0,\ldots,c_4,d_0,d_1\), each with exponent 4. Index \(O\) by the four \(P\)'s in partner order \(0,1,3,4\) and then the eight \(Q\)'s, each with exponent 2. The \(E\to O\) rows in this numbering are the following, all local, as in the [cp248 experiment](../../experiments/cp248/verify_cp248.py).
\[
 (0,1,2),(3,4,7),(0,4,8),(1,5,8),(2,5,9),(3,6,9),(6,10,11),(7,10,11).
\]
For the return rows \(Q_0,Q_2,Q_4\) send respectively the \(c_1,d_0,d_1\) copy one cell to the right. All other returns are local. Use only the five unshifted \(Q\)'s in the arithmetic test, so it applies for every \(M\ge1\).

The zero-displacement paths of two cycles connect every ordered pair of \(E\) types. In particular the ordinary chain is primitive. At a modulus-one eigenvalue of \(P(\theta)\), equality in the triangle inequality forces all entries of an eigenvector to have equal modulus by irreducibility, with phases related along every edge. The zero-displacement paths then force a constant vector and eigenvalue 1. An edge of shift one forces \(\theta=0\bmod2\pi\). The exact solution of the harmonic equations gives
\[
 \mu=17/160,\qquad
 (H_i)_i=(1453/14265,\ 45373/228240,\ 8261/456480,\ 22693/228240).
\]

Here is the sign-independent verification of (1). Append the four unit rows \(e_{c_i}\) to the five retained signed \(Q\) rows on the seven \(c,d\) columns. Binary rank of the \(Q\) part is four. Choose a rational basis of the \(Q\) rows and extend it by partner units until the first dependence. This must occur since there are at most three dimensions left. The resulting minimal dependent list contains at least one unit and has an integral relation by maximal minors on independent columns. Its coefficients have magnitude at most \((\sqrt3)^5<16\) by Hadamard, as the units have norm one. Replace each unit row by the corresponding signed \(P\) row with appropriate sign, leaving a multiple of \(e_{b_*}\) on the right. This produces the requisite witness, with \(|a_i|\le15\).

Indeed if the last two tests vanished, eliminating \(a_3\) gives
\[
                       74a_0+3024a_1-2475a_2=0 .
\]
Modulo 9 one has \(9\mid a_0\). Put \(a_0=9u\) with \(|u|\le1\). Then \(61a_1\equiv-74u\bmod275\), so \(a_1\equiv116u\bmod275\) since \(61\cdot9\equiv-1\bmod275\). The coefficient bounds give \(u=a_1=0\), hence all \(a_i=0\), a contradiction. Thus the theorem applies. The proof does not require actual prime realisations of the template to exist.

**Control against a universal gradient assertion.** Instead, on the same three return rows shift their two \(c\) outputs by \(+1,-1\) respectively, leaving every other displacement zero. Equal weights make the mean displacement of each return row zero. Thus \(\mu=h=0\) and every \(H_i=0\). The zero-shift primitivity and shift-one edge persist. In particular a signing constant at the anchor makes every exact kernel relation have \(\sum a_i=0\) as well. Its first-order test on the exact kernel is identically zero. This disproves universal nonvanishing of that linear response on arbitrary shift schemes, without making any claim of arithmetic feasibility. It does not rule out using the \(k\ne0\) test or other patches.

## 6. Arbitrary fixed beads and generic displacements

The test also gives a family without a prescribed small graph motif. Fix any finite bead of \(K\ge2\) copies with the five roles of [cp246 Section 1](../cp246/MODEL_M5_BARRIER.md), preserving the row types, exponents, weights, distinct output labels per row and full column counts there. All returns \(O\to E\) are local. Suppose each \(P\) has a different \(c\) partner, the ordinary two-step chain is primitive, and the graph on \(5K\) vertices \(c\) joining the two partners in each \(Q\) row is connected. The \(E\to O\) incidence inside the template may be arbitrary under these conditions. Vary the integer displacements of the \(E\to O\) edges.

Apart from a finite union of proper rational hyperplanes in the displacement vector, the arithmetic test holds. Indeed restricting signed \(Q\) rows to \(c\) columns gives rank at least \(5K-1\), by the binary incidence of a spanning tree. With all \(4K\) rows \(P\), this is more than the \(8K\) columns in \(E\), so for every signing we have an exact integral kernel witness with some \(a_i\ne0\). Here the patch uses all \(P\)'s in the bead, grouped around their own anchors. In the proof take \(X\) at one reference anchor, and use the three suppliers at that anchor for (4). The expansions for the other \(P\)'s are identical using their own \(H_i\) relative to the reference. Equivalently, Section 1 permits enlarging the patch by these extra weight-4 rows, requiring only three at the reference anchor. No right-side residual is used.

For any chosen witness with \(\sum a_i=0\), its remaining test is a linear form in the displacements. Adding a constant shift on every outgoing edge of any one \(E\) type varies the mean shift of that row independently. Over the reals this allows every \(h\) modulo additive constants, by the harmonic equations. The map \(h\mapsto (H_i)_i\) before fixing the additive constant has independent rows by the distinct \(c\) partners. Thus the linear form is nonzero. There are only finitely many signings, and the forms are rational. Integer choices outside their union exist even with two shifts from one \(E\) row constrained to differ by one, since the common shifts still vary freely. This last constraint ensures the spectral hypothesis. Equality for a modulus-one eigenvalue would make the phases constant on the outputs of each \(O\) row. These equalities identify all \(c\)'s by connectivity and attach every \(d\) and anchor. Two shifts differing by one now force zero frequency.

This conclusion applies to each fixed bead, including templates with arbitrarily many vertices if the stated conditions hold. It does not establish a uniform estimate as \(K\) grows. The specific sparse bridge choices in [cp248](../cp248/NECKLACE_AND_SWITCH.md) need separate tests. The equal-shift control above shows why sampling a few nonzero responses does not settle every winding.

## Reproduction and scope

Run `.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp254/ring.py` from the problem directory. The [script](../../experiments/cp254/ring.py) and [receipt](../../experiments/cp254/RESULT.json) check both incidences, the two exact harmonic solutions, the binary rank and 29,790 nonzero triples. The Fourier bounds and arithmetic implications are paper arguments. They use Roth only via cp253 and do not invoke a higher abc input. The proof is independent of an assumed real wave trajectory or uniform signs. It gives an exponential residence estimate on this class. Unrestricted exponential growth and the original problem are open. Independent review pending.
