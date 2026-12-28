# Cp258. A reciprocal sum over all the recovered coordinates

Solo paper proof, independent review pending. This uses [CYCLOTOMIC_GROWTH](CYCLOTOMIC_GROWTH.md), with its number field estimate and its notation for an odd cyclotomic index \(d\). The result below uses simultaneous inequalities on circles. It allows arbitrarily many sources in the formula for one coordinate. A separate elementary inequality in Section 4 applies when the angles have a common free direction.

## 1. A matrix on circles

Write \(\mathbb T=\mathbb R/\mathbb Z\), \(|x|_{\mathbb T}=\operatorname{dist}(x,\mathbb Z)\) and \(\|x\|_{\mathbb T}^2=\sum_i|x_i|_{\mathbb T}^2\). A matrix acting on circles has integer entries.

At an actual step and fixed \(d\) choose any subset of the eligible sources, using all conjugate pairs at each selected \(p\). Take the rows \(V_{p,a}\) of the first note as an integer matrix \(S\) by keeping one coefficient per conjugate pair of prime ideals, suppressing zero columns. Prime ideals fixed by conjugation have coefficient zero. Include all used prime ideals, including those above divisors of \(d\) if relevant. Let \(J\) be any set of recipients \(q\equiv1\bmod d\) we wish to control. Include their columns, even if zero. Let \(P_J\) project onto all the pairs over \(J\).

Consider the following condition for constants \(K_0>0\) and positive integer \(k\).
\[
         \|kP_J x\|_{\mathbb T}\le K_0\|S x\|_{\mathbb T}
                       \quad\text{for every }x\in\mathbb T^{\#\rm columns}.       \tag{7}
\]
For example, an integral \(T\) with \(TS=kP_J\) and real operator norm at most \(K_0\) suffices, by applying \(T\) to nearest representatives of \(Sx\). The inequality can also be used directly. A small real singular value bound alone cannot test (7), since the kernel on circles may contain torsion. At fixed size, existence of some \(K_0\) for a given \(k\) is equivalent to \(\ker_{\mathbb T} S\subseteq\ker_{\mathbb T} kP_J\). Indeed in Smith normal form each row killing the kernel has to vanish on the free columns and its other entries must be divisible by the corresponding elementary divisors. It is then an integral row combination of \(S\). This argument supplies no bound uniform in size.

**Theorem 3.** For every \(\epsilon>0\), under (7),
\[
         \sum_{q\in J} q^{-(4+2\epsilon)/\varphi(d)}
                   \ \le\ C_{d,k,\epsilon} K_0^2 \sum_{p\ {\rm selected}} p^{-2}.
                                                                             \tag{8}
\]
The exponent on the right does not depend on the number of columns. No bounds on coefficient representations of the separate rows of \(kP_J\) are imposed.

## 2. Proof

In \(K=\mathbb Q(\zeta_d)\) fix a positive integer \(h\) killing the ideal class group, and let \(w\) be the number of roots of unity in \(K\). Only finiteness is needed. For instance, any integral ideal of norm \(m\) contains a nonzero element of absolute norm at most \(C_d m\) by the same box argument as in the first note. Dividing the principal ideal by the given ideal gives an integral ideal of bounded norm in the inverse class, proving the finiteness assertion. For each chosen prime ideal \(\mathfrak r\) choose \(\pi_{\mathfrak r}\) generating \(\mathfrak r^h\). Form the vector
\[
                x_{\mathfrak r}=\frac{1}{2\pi}
                   \arg\big((\pi_{\mathfrak r}/\bar\pi_{\mathfrak r})^w\big)
                            \quad\text{in }\mathbb T.
\]
It is independent of the generator. The ratio of any unit to its conjugate is a unit with all conjugates on the unit circle, hence a root of unity by the finite-list argument of the first note applied to its powers. The same observation, comparing the divisors in a row, gives
\[
                  (Sx)_{p,a}=(2\pi)^{-1}\arg(R_{p,a}^{hw}).
\]
Thus \(\|Sx\|_{\mathbb T}^2\ll_d\sum_p p^{-2}\).

For \(q\in J\), take \(W=(\pi_{\mathfrak q}/\bar\pi_{\mathfrak q})^{wk}\) at a prime above \(q\). All its conjugates have modulus one and its finite divisor is exactly \(hwk([\mathfrak q]-[\bar{\mathfrak q}])\). By the proof of Theorem 1 in the first note,
\[
                 q^{-(2+\epsilon)/\varphi(d)}
                             \ll_{d,k,\epsilon}\max_\sigma|\sigma W-1|.
\]
Indeed that proof uses the row expression only to upper bound the maximum by \(4\delta\). All the conjugates correspond exactly to entries of \(kx\) over \(q\), up to negation of the argument, by independence of the generators after powering. Hence the maximum is bounded by \(2\pi\) times the norm of that part of \(kx\). Square, sum over \(q\) and apply (7). This proves (8). Using only the elementary lower bound for an algebraic integer difference with the full power \(hwk\) could lose the exponent in (8).

## 3. An orbit consequence of (8)

Fix \(D,k_0,K_0\). Suppose at every step the recipients are partitioned among odd indices \(3\le d\le D\), each part satisfying (7) with \(1\le k\le k_0\), using eligible sources at that step, and only \(p\not\equiv1\bmod3\) as sources for \(d=3\). For each index use a single matrix, or a bounded number of matrices with a corresponding change of constants. We need only (8) with a uniform constant at \(\epsilon=1/10\). The same conclusion thus holds when that inequality is available by other means.

Write \(A_t=\sum_{p\not\equiv1\bmod3}p^{-2}\), \(B_t=\sum_{p\equiv1\bmod3}p^{-21/10}\) over the **distinct** prime divisors at the date, and \(T_t=A_t+B_t\). The part assigned to \(d=3\) contributes at most \(C A_t\) to \(B_{t+1}\) and nothing to \(A_{t+1}\). On the other parts \(n\ge4\). Thus
\[
 \sum_{\text{other }q} q^{-21/20}
           \le C\sum_{p\mid a_t}p^{-2}\le C'(A_t+B_t^{5/6}),
\]
by Hölder with \(\sum_p p^{-3/2}\) bounded. Raising to \(40/21\) bounds \(\sum_{\text{other }q}q^{-2}\). As \(T_t\) is bounded by an absolute constant, with \(\nu=100/63>1\) this gives
\[
       A_{t+1}\le C T_t^\nu,\qquad
       T_{t+1}\le C(A_t+T_t^\nu),\qquad
       T_{t+2}\le C' T_t^\nu.                                        \tag{9}
\]
All constants are independent of the widths. Also \(g_t\ge T_t/2\) and \(-\log T_t\le(21/10)L_t\). At a sufficiently small fixed threshold for \(T_t\), the last inequality of (9) multiplies \(-\log T_t\) by at least \((1+\nu)/2\) every two steps. The steps before first reaching the threshold cost a fixed amount of gain each. The number of remaining steps is \(O(1+\log(1+L_N))\) using either the last or penultimate date. This proves \(N\ll 1+L_N\) under the stated hypothesis. On an infinite tail once the small threshold is reached, monotonicity of \(L_t\) extends geometric growth of \(L_t\) on that parity to the full root limit.

There is a single-step test as well. If **all** \(\Phi_d(p)\) in a nonempty selected list have at least \(n+1\) prime copies, all belonging to \(J\), and each recipient in those packets has total multiplicity at most \(E\), then (7) fails for sufficiently large minimum output prime at fixed \(d,k,E,K_0\). Choose \(n+1\) output copies per row. Since \(\Phi_d(p)\ll_d p^n\), the arithmetic-geometric mean inequality gives
\[
           p^{-2}\ll_d\frac{1}{n+1}\sum_{\text{chosen copies }q}
                                      q^{-2(n+1)/n}.
\]
Sum over the rows and compare with (8) at \(\epsilon=1/10\). The exponent \(2(n+1)/n\) is strictly larger than \((4+2\epsilon)/n\). This proves the test. Repeated copies are counted as such. The hypothesis on the selected rows is not automatic.

## 4. An elementary obstruction with a free angle

Take a nonempty set of complete quadratic packets \(p^2+p+1\) prime to 3. Use their signed Eisenstein matrix \(S\) as in [cp253](../cp253/LOCAL_INDEPENDENCE.md). Each row has at least three prime copies. On **each** row choose two copies at distinct primes \(c,c'\), leaving at least one other copy. Define a matrix \(D_1\) with one row per selected packet, having the two entries \(1,\pm1\) at these two primes, with either choice independently. Put \(Y\) equal to the least prime among **all** output copies. Then any inequality
\[
                      \|2D_1 x\|_{\mathbb T}\le K_1\|Sx\|_{\mathbb T}
                              \quad\text{for all }x                         \tag{10}
\]
requires \(K_1\gg\sqrt Y\), with an absolute implied constant. The same result holds for the first power of \(D_1\), by doubling the bound. No rank, sign uniformity, mixing, order of the inputs or comparability of scales is assumed.

Indeed write \(\theta_q=\arg \pi_q\) for a generator in the Eisenstein integers above \(q\), and take \(x_q=3\theta_q/\pi\bmod1\). Then \(|(Sx)_p|_{\mathbb T}\le C/p\) by the ordinary argument of \(p-\omega\). If \(z=\pi_c\pi_{c'}\) or \(\pi_c\bar\pi_{c'}\) with the chosen sign, its norm is \(cc'\). It cannot be on a ray of angle \(j\pi/6\), for then \(z/\bar z\) is a unit and the two ideals would coincide, contrary to distinct split primes. For the closest such ray, multiply \(z\) by an Eisenstein unit or by a unit times \(\sqrt{-3}\) to rotate that ray to the real axis. This is possible since the angles generated by \(\pi/3\) and \(\pi/2\) are the multiples of \(\pi/6\). The resulting imaginary part has absolute value at least \(\sqrt3/2\) and the modulus is at most \(\sqrt{3cc'}\). Thus
\[
           |(2D_1x)_p|_{\mathbb T}\gg (cc')^{-1/2}
                    \gg\sqrt Y/p\ \ge c_0\sqrt Y\, |(Sx)_p|_{\mathbb T}
\]
for a universal \(c_0>0\), using \(cc'Y\le p^2+p+1\le 3p^2\). Sum squares and use the nonzero row errors. This gives (10)'s lower bound using only elementary integer arithmetic.

For the \(Q\) rows of [cp256](../cp256/THREE_CYCLES.md) take the two \(c\)'s in each triple. Even when all signs are positive and \(x_c=t,\ x_d=-2t\) is a free direction, the differences of the two \(c\)'s kill that direction. A uniform (10) on any nonempty such subsystem, on a positive fraction of dates, forces exponential growth by charging a bounded output prime at each such date. A real inequality on tangent vectors alone does not imply (10). More generally the actual angle vector satisfies the displayed lower bound **row by row**, so one can also use an estimate forcing at least one reverse inequality with bounded factor at a row where the phase error is nonzero.

This addresses only selected complete rows. Splitting the labels of a common prime, discarding a factor inside a row, or assuming (7) or (10) from a count of rows and columns would invalidate the argument. No uniform estimates for arbitrary covers or for unrestricted orbits are claimed.
