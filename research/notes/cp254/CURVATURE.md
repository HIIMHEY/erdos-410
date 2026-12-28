# Cp254. The flat first-order control is excluded at second order

This is an unconditional extension of [STRIP](STRIP.md) Sections 1–5. In the control at the end of Section 5 all retained \(P,Q\) rows are local, and the full cycle kernel has zero displacement mean in each row. We prove \(n\ll 1+\log a_{2n}\), uniformly in ring length, despite the vanishing first-order response. We retain the patch with the five unshifted \(Q\)'s. The proof works generally with the same analytic hypotheses, zero row means, a local patch and the second-order version of the test below.

## 1. Two differences

Use the Fourier variable \(z=e^{i\theta}\). Since \(h=\mu=0\), the leading right eigenvector normalised at the anchor is
\[
 v=\mathbf1+(z-1)^2 j+O(|z-1|^3),\qquad
 j_i+\nu=\sum_{k,r}p_{ir}(k)\left(j_r+\binom{k}{2}\right),\qquad j_0=0 .
\]
This follows by equating the coefficients of \((z-1)^2\), with \(\nu\) that coefficient in the eigenvalue. Write \(f=x_0\) and use
\[
 G_2=\max\{\|\Delta^2 f\|_\infty,\max_i\|x_i-f\|_\infty\},\qquad
 J_3=\max\{\|\Delta^3 f\|_\infty,\max_i\|x_i-f-j_i\Delta^2 f\|_\infty\}.
\]
The quantity \(G_2\) is exactly \(J\) of STRIP, so \(\sum_{t=1}^n G_2(x_t)\ll L_{2n}\). We need
\[
                 J_3(P^l x)\le o_{l\to\infty}(1)G_2(x)              \tag{1}
\]
uniformly on every ring. Extend periodically to the infinite strip. Each linear row of \(J_3P^l\) has individual convolution coefficients \(O((1+l)^{-2})\) by the Fourier proof of STRIP Section 2, now with cancellation of order three. It kills all common affine functions of the cell index because every row has zero mean displacement. Subtract the common affine function \(f(0)+b\Delta f(0)\) before evaluating at cell zero. At cell \(b\) the residual is at most \(C(1+|b|)^2 G_2(x)\), by telescoping twice in either direction. Inside \(|b|\le l^{13/20}\) the total cost is \(O(l^{-1/20})G_2(x)\). On the complement, each of the finitely many probability kernels in the signed row has tenth moment \(O((1+l)^5)\), giving \(O(l^{-1/5})G_2(x)\) there. The moment bound follows by induction on even orders \(2m\) up to ten. The term linear in the increment has conditional mean zero, the lower terms cost at most \(C_m(1+\mathbb E|b|^{2m-2})\) per step since jumps are bounded, and initial offsets are bounded. This proves (1).

## 2. Nonlinear comparison

Require all rows in the patch used for the angle test to have their targets at the anchor cell. Use \(H_i^{(2)}=\frac58 j_{c_i}\) in place of \(H_i\) in STRIP (1). If \(G_2\) is small, the anchor at each cell has large normalized log \(X\), since otherwise two different primes of weights 3 and 5 would have arbitrarily close normalized logs in a fixed compact interval. At that cell
\[
 \log P_i=4X+4H_i^{(2)}\Delta^2 f+O(J_3+e^{-4X}),\qquad
 \log Q_j=8X+O(1).
\]
No estimate of the first difference of \(f\) enters, by locality. The spacing argument gives \(e^{-X}\ll G_2\) uniformly. Thus \(e^{-\min x}\ll G_2\) even for large \(G_2\) after increasing the constant. The angle equation, with the same fixed-multiple Roth exclusion, gives at every cell
\[
                   |\Delta^2 f|\ll J_3+G_2^2+G_2^4.
\]
Using the definition of \(J_3\) and taking suprema yields \(G_2\ll J_3\) for sufficiently small \(G_2\).

For fixed \(l\), \(G_2(P^l x)\ll_l G_2(x)\) by subtracting the same affine function locally at bounded offsets. The nonlinear drift on the \(l\)-cycle interval is \(O_l(\min(1,G_2(x_{t+l})^3))\) in sup norm as in STRIP Section 4. Consequently the two estimates of STRIP (8) apply with \(G_2,J_3\) using (1). The logarithmic sum there proves the claimed residence bound. In this case the exceptional endpoints are counted directly by the sum of \(G_2\).

## 3. Exact second-order test on the control

The displacements in each of \(Q_0,Q_2,Q_4\) are \(+1,-1,0\). The second forcing \(\binom k2\) counts only the \(-1\) edge. Solving gives \(\nu=3/32\) and
\[
 (H_i^{(2)})_i=(4237/45648,\ 2023/11412,\ 1019/91296,\ 1751/22824).
\]
Choose **only four** independent signed \(Q\) rows, available from the binary rank four. Together with the four partner unit rows there is a dependence. The minor argument of STRIP Section 5 now bounds the \(P\) coefficients by \(3^2=9\). If both sums in the test vanish, elimination of \(a_3\) gives
\[
                      98a_0+612a_1-399a_2=0.
\]
There is no nonzero solution with each absolute coefficient at most nine, as verified exhaustively in the [extended script](../../experiments/cp254/ring.py) and [receipt](../../experiments/cp254/RESULT_SECOND.json) using 6,858 triples. The same invocation as STRIP now prints both checks. Thus the second-order theorem applies to the control. All signs are allowed independently. The short relations must hold on actual prime packets, so vanishing of the first-order response in a formal linear model was insufficient to certify a slow orbit.

Independent review pending. This does not supply a test for arbitrary time-dependent wiring or for growing beads.
