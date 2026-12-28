# Cp262. Analytic countermodels to singular formal graphs and an unconditional merging-row obstruction

Solo paper work, independent review pending. This resolves the falsification test requested in [cp261_draft/SINGULAR.md](../cp261_draft/SINGULAR.md) §3–4 and replaces the blocked formal-ideal step with a direct finite-truncation obstruction for arbitrary singular or rectangular transfer matrices.

Two main results are proved.

1. **Countermodels to `cp261_draft/SINGULAR.md` §3 Steps 2–4.** For constant singular maps of the exact block-diagonal form arising from `WEIGHTED_GERMS` (1) (invertible contraction on \(W\), nilpotent kernel \(K\), exponential-polynomial forcing in \(z\)), the formal center-manifold series \(K(z,y)\) can have **zero radius of convergence** at every \(y\ne 0\) (Model A), and a genuine invariant codimension-1 graph \(y_2 = G(z, y_1)\) on real samples \((z, y_1)\to(0^+, 0^+)\) can have a **lacunary non-\(C^2\) coefficient** \(G_2(y_1) = \sum_{r\ge 0} 3^{-r} e^{-4\cdot 2^r y_1}\) whose leading singularity \(\Theta(y_1^{\log_2 3})\) forces the proposed formal-germ ideal \(I_t \subset \mathcal A_t[[z]]\) (and even inside \(\mathcal O_0[[z]]\)) to collapse to \((0)\) (Model B). We also record explicit nilpotent-kernel integer matrices \(M_1, M_2\) illustrating the 1-step geometric pinch.
2. **Unconditional Singular Formal-Truncation and Merging-Row Difference Law.** Under the repaired hypotheses of [cp260/WEIGHTED_GERMS.md](../cp260/WEIGHTED_GERMS.md) (integer weights \(l_{ti} = S u_{ti}\) and bounded discrepancy \(r=1\), i.e. \(x_t\to 0\), as audited in [cp261/AUDIT_CP259_260.md](../cp261/AUDIT_CP259_260.md)), with **arbitrary singular or rectangular transfers \(M_t\)**, Step 1 of `SINGULAR.md` §3 holds unconditionally to every finite order \(N\) via projection from a future minimal-rank cut, bypassing convergence and formal ideals completely. As consequences: no minimum-weight label has zero covector on \(W_t\) (forcing \(\rho\ge 2\)); any two equal-weight labels with merging future rows \(A[t,b]_{i,*}=A[v,b]_{j,*}\) obey \(|p_{ti}-p_{vj}|=O(a_b^{(w-m)/S})\); at minimum weight \(w=m\) this forces an exact integer prime gap \(p_{ti}-p_{vj}=C\in\mathbb Z\) given by an explicit rational transfer sum; and two distinct primes of weight \(w\) sharing a quadratic receiver of weight \(m_0\) cannot have merging rows whenever \(2w < 2m + m_0\) (in particular excluding row mergers between shared-anchor partners of weight \(4\) at weight-\(3\) anchors in \(\mathcal M_5^{\rm alt}\)).

All symbolic and numerical checks are verified by [verify_cp262.py](../../experiments/cp262/verify_cp262.py) and recorded in [RESULT.json](../../experiments/cp262/RESULT.json).

---

## 1. Geometric pinch and nilpotent-kernel integer matrices

Before testing formal series, note two explicit integer transfer matrices illustrating how singular maps behave on the normalized hyperplane \(H = \{x : e^T x = 0\}\):

* \(M_1 = \begin{pmatrix}3&3&0\\1&1&4\\2&2&2\end{pmatrix}\) with \(e=(6,6,6)\), \(l=(1,1,1)\), \(S=18\). Then \(A_1 = E^{-1}M_1 = \frac{1}{6}M_1\) satisfies \(A_1\mathbf 1 = \mathbf 1\), \(e^T A_1 = e^T\), \(\operatorname{rank}(A_1) = 2\), and \(\operatorname{rank}(A_1^2) = 1\) (\(A_1^2 = \frac{1}{3}\mathbf 1\mathbf 1^T\)). On the 2-step algebraic equation \(U_6(p_1)U_6(p_2) = U_6(p_3)^2\) inside \(H\), writing \(x_1 = s - x_3/2\), \(x_2 = -s - x_3/2\) gives at leading order
  \[
    x_3 = \frac{z}{9}(\cosh s - 1) + O(z^2).
  \]
  Thus the image of the exact backward map pinches into a \(O(z)\)-thin wedge around \(x_3 = 0\) rather than covering an open neighborhood of the origin in the special fiber, explaining why naive biholomorphic germ identification fails under rank drop.
* \(M_2 = \begin{pmatrix}2&1&3\\4&2&6\\0&9&9\end{pmatrix}\) with \(e=(6,12,18)\), \(l=(1,1,1)\), \(S=36\). Here \(A_2 = E^{-1}M_2\) satisfies \(\operatorname{rank}(A_2) = 2\), \(\operatorname{rank}(A_2^2) = 1\), \(A_2^2 = \frac{1}{36}\mathbf 1 e^T\), and the exact \(z^1\)-coefficient of the nilpotent truncation is
  \[
    -(I + A_2)\sum_{i=1}^3 b_i = \left(-\frac{7}{72},\; -\frac{1}{72},\; \frac{1}{24}\right)^T \in H \setminus \{0\}.
  \]

Because \(A_1^2, A_2^2\) have rank \(1\) (so \(W=\{0\}\)), neither matrix alone can arise from an actual prime orbit (by `cp257 §4`, \(\rho \ge 2\)); coupling either block with an invertible \(W\)-block produces singular transfers of arbitrary rank \(\rho \ge 2\).

---

## 2. Analytic refutation of `cp261_draft/SINGULAR.md` §3 Steps 2–4

The proposal in [cp261_draft/SINGULAR.md](../cp261_draft/SINGULAR.md) §3 seeks to extend [cp260/CONTRACTION.md](../cp260/CONTRACTION.md) to singular transfers by:
1. solving \(k_t\) as a formal series in \(z_t\) with exponential-polynomial coefficients in \(y_t \in W_t\),
2. capturing actual samples by the ideal \(I_t \subset \mathcal A_t[[z]]\) of formal power series whose truncations through degree \(N-1\) evaluate to \(O(z_t^N)\), where \(\mathcal A_t\) is the ring of algebraic analytic germs over \(\overline{\mathbb Q}\) in \(e^{y_i}-1\), and
3. proving that \(I_t\) cuts out a formal invariant graph with single-valued exponential-polynomial coefficients.

The following two explicit constant-map countermodels satisfy every structural hypothesis of `SINGULAR.md` §3 (invertible rational contraction on \(W\), nilpotent \(0\) on \(K\), exact exponential-polynomial \(O(z)\) forcing as in `WEIGHTED_GERMS` (1), and sequences of real samples converging to the origin) yet falsify convergence, algebraicity, and Steps 2–4.

### 2.1. Model A (3D divergent and transcendental center-manifold countermodel)

Consider the constant singular backward map \((z_{t+1}, y_{t+1}, k_{t+1}) \mapsto (z_t, y_t, k_t)\) on \(\mathbb C^3\) with \(W = \mathbb R y\) and \(K = \mathbb R k\):
\[
  z_t = z_{t+1},\qquad y_t = \tfrac{1}{2} y_{t+1},\qquad
  k_t = z_{t+1}\big(e^{-y_{t+1}} + e^{y_{t+1}}\big) + z_{t+1} k_{t+1}.
\]
Its linear part at \(z=0\) is \(\operatorname{diag}(1/2, 0)\). Solving recursively in powers of \(z\) gives the unique formal invariant center-manifold series \(k = K(z, y) = \sum_{j=1}^\infty c_j(y) z^j\) satisfying \(K(z, y) = z(e^{-2y} + e^{2y}) + z K(z, 2y)\), namely
\[
  K(z, y) = \sum_{j=1}^\infty z^j\big(e^{-2^j y} + e^{2^j y}\big).
\]
For every \(y \ne 0\), \(|c_j(y)|^{1/j} \ge e^{2^j |y|/j} \to \infty\), so the formal series has **radius of convergence \(0\)** at every \(y \ne 0\).

For the one-sided variant \(k_t = z_{t+1} e^{-y_{t+1}} + z_{t+1} k_{t+1}\), the unique formal series
\[
  K_+(z, y) = \sum_{j=1}^\infty z^j e^{-2^j y}
\]
converges absolutely on \(\{|z| < 1,\ \operatorname{Re}(y) > 0\}\) and carries genuine real invariant samples \((z^{(m)}, y^{(m)}, K_+(z^{(m)}, y^{(m)})) \to (0,0,0)\) with \(z^{(m)} > 0,\ y^{(m)} > 0\). However, for any fixed \(z \in (0, 1)\), choosing an integer \(m \ge 1\) with \(2^m z \ge 1\) yields
\[
  (-1)^m \partial_y^m K_+(z, y) = \sum_{j=1}^\infty (2^m z)^j e^{-2^j y}
  \ge e^{-1}\#\{j\ge 1 : 2^j y \le 1\} \longrightarrow +\infty \qquad (y \downarrow 0).
\]
Hence \(K_+(z, \cdot)\) is not \(C^m\) at \(y = 0^+\), has no analytic continuation across \(y=0\) (in fact \(\operatorname{Re}(y)=0\) is a natural boundary), and cannot be cut out by any analytic germ or formal Puiseux series in \(\mathcal A_t[[z]]\).

### 2.2. Model B (4D lacunary Weierstrass countermodel forcing \(I_t = (0)\))

Consider the constant singular backward map on \(\mathbb C^4\) with \(W = \mathbb R^2 = \{(y_1, y_2)\}\) (invertible diagonal contraction \(\operatorname{diag}(1/2, 1/3)\)) and \(K = \mathbb R k\) (nilpotent \(0\)):
\[
  z_t = z_{t+1},\qquad y_{1,t} = \tfrac{1}{2} y_{1,t+1},\qquad
  y_{2,t} = \tfrac{1}{3} y_{2,t+1} + z_{t+1} k_{t+1},\qquad
  k_t = z_{t+1} e^{-y_{1,t+1}} + z_{t+1} k_{t+1}.
\]
On the real positive sector \(\{0 < z < 1,\ y_1 > 0\}\), this map preserves the smooth 2-dimensional invariant graph
\[
  k = K_+(z, y_1) = \sum_{j=1}^\infty z^j e^{-2^j y_1},\qquad
  y_2 = G(z, y_1) = \sum_{n=2}^\infty G_n(y_1) z^n,
\]
where each \(G_n\) solves \(G_n(y_1) = \frac{1}{3} G_n(2y_1) + e^{-2^n y_1}\), giving the uniformly convergent series
\[
  G_n(y_1) = \sum_{r=0}^\infty 3^{-r} e^{-2^{n+r} y_1} \qquad (n \ge 2,\ y_1 > 0).
\]
Notice that the special fiber at \(z = 0\) is the rational hyperplane \(y_2 = 0\) in \(W = \mathbb R^2\), and that Step 1 of `SINGULAR.md` §3 holds to every order \(N\) for \(k\).

**Proposition 1 (Failure of `SINGULAR.md` §3 Steps 2 and 4).**
1. The \(z^2\)-coefficient \(G_2(y_1) = \sum_{r=0}^\infty 3^{-r} e^{-4\cdot 2^r y_1}\) satisfies \(G_2(0^+)=\frac{3}{2}\), \(G_2'(0^+)=-12\), and for all \(y_1 \in (0, 1/4)\),
   \[
     c_1 y_1^{\log_2 3 - 2} \le G_2''(y_1) \le C_1 y_1^{\log_2 3 - 2}, \qquad
     c_2 y_1^{\log_2 3} \le \Delta(y_1) := G_2(y_1) - \left(\frac{3}{2} - 12 y_1\right) \le C_2 y_1^{\log_2 3},
   \]
   for absolute constants \(0 < c_1 \le C_1\) and \(0 < c_2 \le C_2\). In particular \(G_2\) is not \(C^2\) at \(y_1 = 0^+\) and does not belong to \(\mathcal O_0\) (the ring of convergent analytic germs at \(0\)), let alone \(\mathcal A_t\) or the ring of exponential polynomials.
2. Let \(\mathcal O_{0,2}\) denote the ring of convergent analytic germs in \((y_1, y_2)\) at \((0, 0)\) (which contains \(\mathcal A_t\)). On **any** sequence of real invariant samples \((z^{(m)}, y_1^{(m)}, G(z^{(m)}, y_1^{(m)}))\) with \(y_1^{(m)} \downarrow 0\) and \(z^{(m)} > 0\) decaying faster than every fixed power of \(y_1^{(m)}\) (e.g. \(z^{(m)} = e^{-1/y_1^{(m)}}\), consistent with `cp257 §4`'s requirement \(y_1/z \to \infty\)), the ideal
   \[
     I := \left\{F = \sum_{n=0}^\infty f_n(y_1, y_2) z^n \in \mathcal O_{0,2}[[z]] :\;
       \forall N \ge 1,\ \sum_{n=0}^{N-1} f_n(y_1^{(m)}, G(z^{(m)}, y_1^{(m)})) (z^{(m)})^n = O\big((z^{(m)})^N\big)\right\}
   \]
   is identically **zero**: \(I = (0)\).

*Proof.*
For (1), differentiate termwise on \(y_1 > 0\):
\[
  G_2''(y_1) = 16\sum_{r=0}^\infty \left(\frac{4}{3}\right)^r e^{-4\cdot 2^r y_1}.
\]
Given \(y_1 \in (0, 1/4)\), set \(r_0 = \lfloor \log_2(1/(4 y_1))\rfloor \ge 0\), so \(4\cdot 2^{r_0} y_1 \in (1/2, 1]\) and \((4/3)^{r_0} = 2^{r_0(2-\log_2 3)} \asymp y_1^{\log_2 3 - 2}\). Keeping the single term \(r = r_0\) gives the lower bound \(G_2''(y_1) \ge c_1 y_1^{\log_2 3 - 2}\). Splitting the sum at \(r_0\) gives
\[
  \sum_{r=0}^{r_0} \left(\frac{4}{3}\right)^r \le 4\left(\frac{4}{3}\right)^{r_0},\qquad
  \sum_{s=1}^\infty \left(\frac{4}{3}\right)^{r_0+s} e^{-2^{s-1}} \ll \left(\frac{4}{3}\right)^{r_0},
\]
yielding the upper bound \(G_2''(y_1) \le C_1 y_1^{\log_2 3 - 2}\). Since \(G_2(0^+) = \sum_{r\ge 0} 3^{-r} = 3/2\) and \(G_2'(0^+) = -4\sum_{r\ge 0} (2/3)^r = -12\), integrating twice from \(0\) to \(y_1\) gives \(c_2 y_1^{\log_2 3} \le \Delta(y_1) \le C_2 y_1^{\log_2 3}\).

For (2), suppose for contradiction that \(F = \sum_{n=0}^\infty f_n(y_1, y_2) z^n \in I \setminus \{0\}\). Expand each analytic germ \(f_n(y_1, y_2) = \sum_{r=0}^\infty a_{n,r}(y_1) y_2^r\) with \(a_{n,r} \in \mathcal O_0\), and set
\[
  N_* := \min\{n + 2r : a_{n,r} \not\equiv 0\} < \infty.
\]
Since \(|G_n(y_1)| \le 3/2\) uniformly for all \(n \ge 2\) and \(y_1 > 0\), we have \(G(z, y_1) = G_2(y_1) z^2 + O(z^3)\) uniformly on \(y_1 > 0\), and for every \(0 \le n \le N_*\) the analytic tail \(\sum_{r > (N_*-n)/2} a_{n,r}(y_1) G(z, y_1)^r z^n = O(z^{N_*+1})\) uniformly for small \(y_1, z\). Applying the membership test of \(I\) at \(N = N_* + 1\) and dividing by \((z^{(m)})^{N_*}\) therefore yields
\[
  P\big(y_1^{(m)}, G_2(y_1^{(m)})\big) := \sum_{r=0}^{\lfloor N_*/2\rfloor} a_{N_*-2r,\, r}(y_1^{(m)}) G_2(y_1^{(m)})^r
  = O\big(z^{(m)}\big) = o\big((y_1^{(m)})^M\big) \qquad \forall M \ge 1.
\]
Substitute \(G_2(y_1) = \frac{3}{2} - 12 y_1 + \Delta(y_1)\) to rewrite \(P(y_1, G_2(y_1)) = \sum_{r=0}^R q_r(y_1)\Delta(y_1)^r\) with \(q_r \in \mathcal O_0\), not all identically zero (as the substitution is an invertible affine change over \(\mathcal O_0\), and at least one \(a_{N_*-2r, r}\not\equiv 0\)). For each \(r\) with \(q_r \not\equiv 0\), write \(q_r(y_1) = c_r y_1^{d_r}(1 + O(y_1))\) with \(c_r \ne 0\) and \(d_r \in \mathbb Z_{\ge 0}\). Because \(\log_2 3 \notin \mathbb Q\), the real exponents \(d_r + r\log_2 3\) are pairwise distinct! Let \(r^*\) be the unique minimizer of \(d_r + r\log_2 3\). By (1), as \(m \to \infty\),
\[
  \big|P\big(y_1^{(m)}, G_2(y_1^{(m)})\big)\big| \asymp |c_{r^*}| \big(y_1^{(m)}\big)^{d_{r^*} + r^*\log_2 3},
\]
contradicting \(o((y_1^{(m)})^M)\) for \(M > d_{r^*} + r^*\log_2 3\). Hence \(I = (0)\). \(\square\)

Thus the formal-ideal and formal-Puiseux strategy of `SINGULAR.md` §3 Steps 2–4 cannot work in the generality proposed: even a constant singular map with rational-hyperplane special fiber can generate lacunary non-analytic coefficients whose transcendence kills \(I_t \subset \mathcal A_t[[z]]\) completely.

---

## 3. Unconditional singular formal-truncation and merging-row obstruction

Despite the failure of Steps 2–4, **Step 1** of `SINGULAR.md` §3 survives unconditionally—without convergence and without any ideal in \(\mathcal A_t[[z]]\)—and yields concrete arithmetic obstructions directly from the exact finite-window identities.

### 3.1. Hypotheses and canonical block-diagonal splitting

Work in the stationary sampling of [cp257 §2](../cp257/STATIONARY_ERRORS.md) on a connected finite-shape positive-share component, under the repaired hypotheses of [cp260/WEIGHTED_GERMS.md](../cp260/WEIGHTED_GERMS.md) (cf. [cp261/AUDIT_CP259_260.md](../cp261/AUDIT_CP259_260.md)):
* there is a fixed positive integer \(S\) such that \(l_{ti} = S u_{ti} \in \mathbb Z_{\ge 1}\) at every date \(t\), and
* bounded discrepancy \(r = 1\) holds, so \(x_{ti} := \log(z_t^{l_{ti}} p_{ti}) \to 0\) on actual realizations (where \(z_t = a_t^{-1/S}\); automatic under globally conserved bounded-\(S\) integer weights on \(L_N = o(N)\) intervals by `cp257 §5`).

We make **no** assumption that the transfer matrices \(M_t\) or \(A_t = E_t^{-1} M_t\) are square or invertible. Put \(m := \min_{t,i} l_{ti} \ge 1\), \(H_t := \ker e_t^T \subset \mathbb R^{w_t}\), and \(\rho := \min_{s < v} \operatorname{rank} A[s, v]\).

Define the rational subspaces
\[
  W_t := \bigcap_{v > t} A[t, v] H_v \subseteq H_t,\qquad
  K_t := \bigcup_{s < t} \ker\big(A[s, t]\big|_{H_t}\big) \subseteq H_t.
\]

**Lemma 2 (Block-diagonal splitting).** Almost surely at every date \(t\):
1. \(H_t = W_t \oplus K_t\) with \(\dim W_t = \rho - 1\) and \(\dim K_t = w_t - \rho\).
2. \(A_t(W_{t+1}) = W_t\) and \(A_t(K_{t+1}) \subseteq K_t\). Thus \(A_t|_{H_{t+1}} = B_t \oplus C_t\) is block-diagonal, where \(B_t := A_t|_{W_{t+1}} : W_{t+1} \xrightarrow{\sim} W_t\) is a rational isomorphism and \(C_t := A_t|_{K_{t+1}} : K_{t+1} \to K_t\).
3. For every \(s < t\) with \(\operatorname{rank} A[s, t] = \rho\), we have \(A[s, t] H_t = W_s\) and \(C[s, t] := A[s, t]|_{K_t} = 0\).

*Proof.* Since \(A[s, v] l_v = l_s\) and \(e_s^T A[s, v] = e_v^T\), every product \(A[s, v]\) preserves \(H\) and acts as the identity on \(\mathbb R l\), so its minimal rank on \(H\) is \(\rho - 1\). By stationarity (as in [cp260/TORUS.md](../cp260/TORUS.md) §3), minimal-rank words begin arbitrarily far to the right and end arbitrarily far to the left almost surely; hence there exist \(s_0 < t < v_0\) with \(\operatorname{rank} A[s_0, t] = \operatorname{rank} A[t, v_0] = \operatorname{rank} A[s_0, v_0] = \rho\). Then \(W_t = A[t, v_0] H_{v_0}\) has dimension \(\rho - 1\), \(K_t = \ker(A[s_0, t]|_{H_t})\) has dimension \(w_t - \rho\), and \(\operatorname{rank} A[s_0, v_0] = \operatorname{rank} A[t, v_0]\) gives \(W_t \cap K_t = \{0\}\), proving (1). The inclusions \(A_t(W_{t+1}) = W_t\) and \(A_t(K_{t+1}) \subseteq K_t\) follow directly from the definitions, yielding (2). Finally, if \(\operatorname{rank} A[s, t] = \rho\), then \(\dim A[s, t] H_t = \rho - 1 = \dim W_s\) with \(W_s \subseteq A[s, t] H_t\), so \(A[s, t] H_t = W_s\); and \(\dim \ker(A[s, t]|_{H_t}) = w_t - \rho = \dim K_t\) with \(\ker(A[s, t]|_{H_t}) \subseteq K_t\), so \(C[s, t] = 0\). \(\square\)

### 3.2. Exact finite-order center-manifold truncation (arbitrary singular transfers)

Write \(x_t = y_t + k_t\) with \(y_t = \pi_{W_t}(x_t) \in W_t\) and \(k_t = \pi_{K_t}(x_t) \in K_t\). The one-step log identity \(x_r = A_r x_{r+1} - \sum_i b_{r,i} g_{r,i}\) (where \(b_{r,i} = \mathbf e_i/e_{r,i} - l_r/S \in H_r\) and \(g_{r,i} = \log(1 + \sum_{c=1}^{e_{r,i}} z_r^{c l_{r,i}} e^{-c x_{r,i}})\)) requires **no invertibility** of \(A_r\). Telescoping from \(t\) to \(v > t\) gives the exact identity
\[
  x_t = A[t, v] x_v - \sum_{r=t}^{v-1} A[t, r] \sum_{i=1}^{w_r} b_{r,i} g_{r,i},\qquad
  z_t = z_v \exp\!\left(\frac{1}{S}\sum_{r=t}^{v-1}\sum_{i=1}^{w_r} g_{r,i}\right). \tag{1}
\]

**Theorem 3 (Unconditional finite-order truncation and zero-covector exclusion).** Almost surely:
1. For every date \(t\) and every integer \(N \ge m\), there is a unique explicit polynomial in \(z_t\) of degree \(< N\),
   \[
     K_t^{<N}(z_t, y_t) = \sum_{j=m}^{N-1} K_t^{(j)}(y_t) z_t^j \in K_t,
   \]
   whose coefficients \(K_t^{(j)}(y_t)\) are finite linear combinations of exponentials \(e^{\langle \mu, y_t\rangle}\) (\(\mu \in W_t^*\) rational), such that on all actual realizations
   \[
     k_t = K_t^{<N}(z_t, y_t) + O(z_t^N).
   \]
   In particular \(k_t = O(z_t^m)\) unconditionally at every date, with leading coefficient
   \[
     K_t^{(m)}(y_t) = -\sum_{r=t}^{v-1}\sum_{i:\, l_{r,i}=m} C[t, r]\pi_{K_r}(b_{r,i}) \exp\!\big(-\lambda_{r,i} B[t, r]^{-1} y_t\big)
   \]
   for any future minimal-rank cut \(v > t\) (where \(\lambda_{r,i} := \mathbf e_i^T|_{W_r} \in W_r^*\)).
2. No minimum-weight label \((t, i)\) (\(l_{t,i} = m\)) can have \(\lambda_{t,i} = 0\). In particular \(W_t \ne \{0\}\) and \(\rho \ge 2\).

*Proof.*
Fix \(t\) and choose any future cut \(v > t\) with \(\operatorname{rank} A[t, v] = \rho\). By Lemma 2(3), \(A[t, v] x_v \in W_t = \ker \pi_{K_t}\), and by Lemma 2(2), \(\pi_{K_t} \circ A[t, r] = C[t, r] \circ \pi_{K_r}\). Applying \(\pi_{K_t}\) to (1) yields the exact identity
\[
  k_t = -\sum_{r=t}^{v-1} C[t, r]\, \pi_{K_r}\!\left(\sum_{i=1}^{w_r} b_{r,i} g_{r,i}\right). \tag{2}
\]
Note that for any larger cut \(v' > v\), every term \(r \ge v\) satisfies \(C[t, r] = C[t, v] C[v, r] = 0\), so (2) is algebraically independent of the choice of \(v\) beyond the first minimal-rank cut. (This clarifies the phrasing in `SINGULAR.md` §3.1: projecting from a *future* minimal-rank cut \(v > t\) onto \(K_t\) annihilates \(A[t, v] H_v = W_t\) and \(C[t, v]\) simultaneously.)

Because \(x_r \to 0\) and \(z_r / z_t \to 1\) on the fixed finite window \([t, v]\), every \(g_{r,i} = O(z_r^{l_{r,i}}) = O(z_t^m)\). Thus (2) immediately gives \(k_t = O(z_t^m)\), proving the base case \(N = m\). For the inductive step from \(N\) to \(N+1\), apply \(\pi_{W_t}\) to (1) for each \(r \in [t, v-1]\) and invert \(B[t, r] : W_r \xrightarrow{\sim} W_t\):
\[
  y_r = B[t, r]^{-1} y_t + \sum_{s=t}^{r-1} B[s, r]^{-1} \pi_{W_s}\!\left(\sum_{i=1}^{w_s} b_{s,i} g_{s,i}\right),\qquad
  z_r = z_t \exp\!\left(-\frac{1}{S}\sum_{s=t}^{r-1}\sum_{i=1}^{w_s} g_{s,i}\right).
\]
Since every \(g_{s,i}\) carries a factor \(z_s^m \asymp z_t^m\) with \(m \ge 1\), recursively substituting \(k_s = K_s^{<N}(z_s, y_s) + O(z_t^N)\) expresses \(y_r\), \(z_r/z_t\), and \(x_r = y_r + k_r\) as explicit exponential polynomials in \((z_t, y_t)\) modulo \(O(z_t^N)\) for every \(r \in [t, v-1]\). Because each \(g_{r,i}\) has leading factor \(z_r^{l_{r,i}} \asymp z_t^{l_{r,i}}\) with \(l_{r,i} \ge m \ge 1\), expanding \(g_{r,i}\) in (2) determines \(k_t\) modulo \(O(z_t^{N+1})\) as a finite exponential polynomial \(K_t^{<N+1}(z_t, y_t)\). Evaluating (2) at order \(z_t^m\) (using \(z_r/z_t = 1 + O(z_t^m)\), \(y_r = B[t, r]^{-1} y_t + O(z_t^m)\), \(k_r = O(z_t^m)\)) gives the displayed formula for \(K_t^{(m)}(y_t)\).

For (2), if \(l_{t,i} = m\) and \(\lambda_{t,i} = 0\), then \(x_{t,i} = \mathbf e_i^T(y_t + k_t) = \mathbf e_i^T k_t = O(z_t^m)\), hence \(p_{t,i} = z_t^{-m} e^{x_{t,i}} = a_t^{m/S} + O(1)\). By countability, stationarity, and the prime-spacing sieve of [cp257 §4](../cp257/STATIONARY_ERRORS.md) (exactly as in [cp260/MINIMUM.md](../cp260/MINIMUM.md) §1), this event has probability zero. \(\square\)

### 3.3. Exact merging-row difference law and shared-anchor obstruction

Under the hypotheses of §3.1, two labels \((t, i)\) and \((v, j)\) (\(t \le v\)) of equal integer weight \(w := l_{t,i} = l_{v,j}\) have **merging future rows**—meaning \(A[t, b]_{i,*} = A[v, b]_{j,*}\) for some \(b \ge v\)—if and only if their transported covectors on \(W^*\) coincide (\(\lambda_{t,i} B[t, v] = \lambda_{v,j}\)). Indeed, forward restriction to \(W_b\) uses invertibility of \(B[v, b]\); conversely, at any cut \(b \ge v\) with \(\operatorname{rank} A[v, b] = \rho\), the row difference \(d := A[t, b]_{i,*} - A[v, b]_{j,*}\) kills \(l_b\) (by equal weights) and kills \(H_b\) (since \(A[v, b] H_b = W_v\)), so \(d = 0\).

**Theorem 4 (Merging-Row Difference Law and Arithmetic Obstructions).** Under the hypotheses of §3.1, let \((t, i)\) and \((v, j)\) (\(t \le v\), with \(i \ne j\) if \(t = v\)) be two labels of equal integer weight \(w = l_{t,i} = l_{v,j}\) whose rows merge at \(b \ge v\): \(A[t, b]_{i,*} = A[v, b]_{j,*}\). Then on all actual realizations:
1. *(Exact cancellation of terminal variables)*
   \[
     \log\!\left(\frac{p_{t,i}}{p_{v,j}}\right)
     = \sum_{r=v}^{b-1}\sum_{k=1}^{w_r} A[v, r]_{j,k}\frac{g_{r,k}}{e_{r,k}}
       - \sum_{r=t}^{b-1}\sum_{k=1}^{w_r} A[t, r]_{i,k}\frac{g_{r,k}}{e_{r,k}}
     = O(z_b^m),
   \]
   and consequently
   \[
     |p_{t,i} - p_{v,j}| = O\big(a_b^{(w-m)/S}\big). \tag{3}
   \]
2. *(Minimum-weight integrality test)* If \(w = m\), then \(p_{t,i} - p_{v,j}\) stabilizes to the exact rational integer
   \[
     C := \sum_{r=v}^{b-1}\sum_{k:\, l_{r,k}=m} \frac{A[v, r]_{j,k}}{e_{r,k}}
          - \sum_{r=t}^{b-1}\sum_{k:\, l_{r,k}=m} \frac{A[t, r]_{i,k}}{e_{r,k}} \in \mathbb Z, \tag{4}
   \]
   with \(p_{t,i} = p_{v,j} + C\) identically on late realizations (and \(C \ne 0\) when \(t = v\)). In particular, two distinct minimum-weight primes at the **same** date \(t\) can never have identical one-step rows \(A_{t, i, *} = A_{t, j, *}\) (since \(b = t + 1\) gives \(C = 1/e_{t,j} - 1/e_{t,i} \in (-1, 1)\), forcing \(C = 0\)).
3. *(Shared quadratic receiver obstruction, generalizing `SINGULAR.md` §4)* Suppose \(t = v\), \(P_1 = p_{t, i_1}\) and \(P_2 = p_{t, i_2}\) are distinct primes of equal weight \(w\) with merging future rows \(A[t, b]_{i_1,*} = A[t, b]_{i_2,*}\), and they share a quadratic receiver \(q\) of weight \(m_0\) (i.e. \(q \mid \gcd(\Phi_3(P_1), \Phi_3(P_2))\) at date \(t+1\)). Then necessarily
   \[
     2 w \ge 2 m + m_0.
   \]
   In particular, in the alternating model \(\mathcal M_5^{\rm alt}\) of [cp256/THREE_CYCLES.md](../cp256/THREE_CYCLES.md) (where \(m = 3\), anchors have weight \(m_0 = 3\), and anchor partners have weight \(w = 4\), so \(2w = 8 < 9 = 2m + m_0\)), **no two partners of a shared weight-\(3\) anchor can ever have merging rows** (equivalently equal covectors on \(W^*\)).

*Proof.*
Iterating the exact one-step equation \(\log p_r = A_r \log p_{r+1} - E_r^{-1} g_r\) from \(t\) and \(v\) to \(b\) gives
\[
  \log p_{t,i} = A[t, b]_{i,*}\log p_b - \sum_{r=t}^{b-1}\sum_k A[t, r]_{i,k}\frac{g_{r,k}}{e_{r,k}},\qquad
  \log p_{v,j} = A[v, b]_{j,*}\log p_b - \sum_{r=v}^{b-1}\sum_k A[v, r]_{j,k}\frac{g_{r,k}}{e_{r,k}}.
\]
Subtracting the two identities eliminates \(A[t, b]_{i,*}\log p_b = A[v, b]_{j,*}\log p_b\) **identically** (including the entire \(K_b\)-component, with no need for an analytic normal graph \(N_b\)). Since \(x_r \to 0\) and \(z_r/z_b \to 1\) on \([t, b]\), each \(g_{r,k} = O(z_b^{l_{r,k}}) = O(z_b^m)\), while \(p_{t,i}, p_{v,j} \sim z_b^{-w} = a_b^{w/S}\). Thus \(|p_{t,i} - p_{v,j}| = p_{v,j}|\exp(\log(p_{t,i}/p_{v,j})) - 1| = O(z_b^{m-w})\), proving (1).

When \(w = m\), (3) gives \(p_{t,i} - p_{v,j} = O(1)\), so the integer difference stabilizes to a constant \(C \in \mathbb Z\) on late realizations (by the discrete equality tests of `cp257 §2`). Multiplying the identity in (1) by \(z_b^{-m}\) and letting the realization diverge: on the left side, \(z_b^m p_{v,j} \to 1\) gives \(z_b^{-m}\log(1 + C/p_{v,j}) \to C\); on the right side, \(z_b^{-m} g_{r,k} \to 1\) if \(l_{r,k} = m\) and \(\to 0\) if \(l_{r,k} > m\). This gives (4). When \(b = t+1\) and \(t = v\), only \(r = t\) enters (4) with \(A[t,t] = I\), yielding \(C = 1/e_{t,j} - 1/e_{t,i} \in (-1, 1)\) (since \(e_{t,i}, e_{t,j} \ge 2\)), hence \(C = 0\) and \(p_{t,i} = p_{t,j}\), contradicting \(i \ne j\).

For (3), since \(q \mid (P_1^2 + P_1 + 1) - (P_2^2 + P_2 + 1) = (P_1 - P_2)(P_1 + P_2 + 1)\) and \(P_1 \ne P_2\): if \(q \mid (P_1 - P_2)\), then \(|P_1 - P_2| \ge q\); otherwise \(P_2 \equiv -P_1 - 1 \pmod q\), so \((P_1 - P_2)^2 \equiv (2P_1 + 1)^2 = 4(P_1^2 + P_1 + 1) - 3 \equiv -3 \pmod q\), hence \(q \mid (P_1 - P_2)^2 + 3\) and \(|P_1 - P_2| \ge \sqrt{q - 3}\). In both cases \(|P_1 - P_2| \gg q^{1/2} \asymp a_b^{m_0/(2S)}\). Comparing with (3) forces \((w - m)/S \ge m_0/(2S)\), i.e. \(2w \ge 2m + m_0\). \(\square\)

---

## 4. Scope and open gap

* Theorem 3 and Theorem 4 require \(r = 1\) and bounded integer weights \(l_{ti} = S u_{ti}\), while dropping square-invertibility completely. They do **not** establish a full analogue of `cp260/MINIMUM.md` for arbitrary singular maps, because (as already noted in `cp261_draft/SINGULAR.md` §1) a nonfree minimum-weight impulse may lie in \(K_t\) and die under backward propagation, and two partners of different anchors need not have merging rows.
* To obtain unconditional obstructions **without** \(r = 1\), **without** integer weights, and at **arbitrary codimension**, see the companion note [CYCLOTOMIC_TORUS_COLLAPSE.md](CYCLOTOMIC_TORUS_COLLAPSE.md).
