# Cp263. Vandermonde torus-torsion obstructions and complete weight-count exclusions at arbitrary codimension

Solo paper work, independent review pending. This combines [cp262/CYCLOTOMIC_TORUS_COLLAPSE.md](../cp262/CYCLOTOMIC_TORUS_COLLAPSE.md), [RANK_TWO_AND_RESULTANT_RIGIDITY.md](RANK_TWO_AND_RESULTANT_RIGIDITY.md), and repaired [cp260/WEIGHTED_GERMS.md](../cp260/WEIGHTED_GERMS.md) / [cp260/MINIMUM.md](../cp260/MINIMUM.md) to prove **complete unconditional exclusion theorems** for two major classes of finite-shape positive-share stationary components at **arbitrary width** and **arbitrary algebraic codimension**:

1. **Square-invertible 1-weight and 2-weight components (Theorem 3 & Corollary 4):** On a connected finite-shape positive-share stationary component with square-invertible transfers, integer weights \(l_{ti} = S u_{ti}\), and \(r = 1\), **no** nonzero cyclotomic left-kernel vector \(b \in \ker_{\mathbb Q}(S_{t,d}^T)\) (\(d \ge 3\) squarefree odd) can be supported on labels of weight \(\le m_*\) (where \(m_*\) is the smallest nonfree weight); every kernel vector meeting \(m_*\) must also contain a strictly larger weight \(w_{\rm next} \in (m_*,\, k_{\min} m_*]\) (for some \(k_{\min} \ge 2\), forcing a multiplicative character tie \(X_{t,k}|_{T_t} = X_{C}^{k_{\min}}|_{T_t}\) whenever \(w_{\rm next} = k_{\min} m_*\)). Consequently, for any two-prime palette of \(e + 1\) (in particular **all \(\{2, 4\}\) components**)—or whenever repeated primes preserve exponents and prime-power \(\Phi_\ell\)-recipients are disjoint—**every 1-weight and every 2-weight square-invertible \(r = 1\) component is unconditionally impossible at arbitrary width \(w\) and arbitrary codimension \(w - h\)** (at least three distinct prime weights \(m < m_* < l_{\max}\) must occur).
2. **Singular \(\rho = 2\) equal-weight components (Theorem 5):** On a connected finite-shape positive-share stationary component with integer weights \(l_{ti} = S u_{ti}\), \(r = 1\), **arbitrary singular or rectangular transfers \(M_t\)** of minimal rank \(\rho = 2\), and disjoint prime-power \(\Phi_\ell\)-recipients (including all \(\{2, 4\}\) and two-prime-power palettes), **no** nonzero \(b \in \ker_{\mathbb Q}(S_{t,d}^T)\) can be supported exclusively on minimum-weight labels \(l_{ti} = m\). Consequently, **every equal-weight (\(l_{ti} \equiv m\)) \(\rho = 2\) singular component is unconditionally impossible at arbitrary varying width \(w_t\) and arbitrary codimension \(w_t - h\)**.

All Vandermonde algebraic expansions and resultant checks are verified symbolically in [verify_cp263.py](../../experiments/cp263/verify_cp263.py) ([RESULT.json](../../experiments/cp263/RESULT.json)).

---

## 1. The Vandermonde torus-torsion theorem

Work on a connected finite-shape positive-share stationary component as in [cp260/TORUS.md](../cp260/TORUS.md) with integer weights \(l_{ti} = S u_{ti} \in \mathbb Z_{\ge 1}\) and \(r = 1\) (so two monomials tie iff they have equal weight). Fix a date \(t\), an irreducible component (connected subtorus) \(T \subseteq Z_t\), and a squarefree odd integer \(d \ge 3\).

**Theorem 1 (Vandermonde Torus-Torsion Obstruction).** Let \(b \in \ker_{\mathbb Z}(S_{t,d}^T)\) be a nonzero integral left-kernel vector, let \(w_0 := \min\{l_{t,i} : i \in \operatorname{supp}(b)\}\) be the least weight in its support, and let \(C_1, \dots, C_q\) be the distinct \(\sim_T\)-equivalence classes of \(S_{\min}(b) = \{i \in \operatorname{supp}(b) : l_{t,i} = w_0\}\). Suppose that for every class \(C_r\) (\(1 \le r \le q\)) and every pair \(i, j \in C_r\), the prime difference \(p_{t,i} - p_{t,j}\) stabilizes to a constant integer on late realizations. Then:
1. For each \(r \in \{1, \dots, q\}\), picking a base label \(i_r \in C_r\) and writing \(p_{t,i} = p_{t,i_r} + \gamma_i\) (\(\gamma_i \in \mathbb Z\) pairwise distinct, \(\gamma_{i_r} = 0\)), there exists an integer \(k_r\) with
   \[
     2 \le k_r \le |C_r|
   \]
   such that substituting \(X_i = X_{i_r} + \gamma_i\) into the class angle sum yields
   \[
     \sum_{i \in C_r} f_i\!\left(\frac{1}{X_{i_r} + \gamma_i}\right) = c_r^* X_{i_r}^{-k_r} + O(X_{i_r}^{-k_r - 1}),
     \qquad
     c_r^* := (-1)^{k_r}\sum_{a \in \mathcal U_d^+}\left(\sum_{i \in C_r} b_{i,a}\gamma_i^{k_r - 1}\right)\sin\!\left(\frac{2\pi a}{d}\right) \ne 0. \tag{1}
   \]
2. Put \(k_{\min} := \min_{1 \le r \le q} k_r \ge 2\). The higher-weight support \(\operatorname{supp}(b) \setminus S_{\min}(b)\) is **necessarily nonempty**. More precisely, writing \(w_{\rm next} := \min\{l_{t,k} : k \in \operatorname{supp}(b) \setminus S_{\min}(b)\}\), we have
   \[
     w_{\rm next} \;\le\; k_{\min} w_0.
   \]
   If \(w_{\rm next} = k_{\min} w_0\), then at least one \(k \in \operatorname{supp}(b)\) of weight \(k_{\min} w_0\) satisfies the multiplicative character tie
   \[
     X_{t,k}\big|_T \;=\; X_{t,i_r}^{k_{\min}}\big|_T \tag{2}
   \]
   for some \(r\) with \(k_r = k_{\min}\). In particular, **no** nonzero \(b \in \ker_{\mathbb Q}(S_{t,d}^T)\) can be supported exclusively on weight-\(w_0\) labels satisfying the constant-gap property on each \(\sim_T\)-class.

*Proof.*
By `cp262/CYCLOTOMIC_TORUS_COLLAPSE` Theorem 1 (3), every class \(C_r\) satisfies \(|C_r| \ge 2\) and \(\sum_{i \in C_r} b_{i,a} = 0\) for all \(a \in \mathcal U_d^+\). Fix \(r \in \{1,\dots,q\}\) and differentiate \(\sum_{i \in C_r} f_i(1/(X + \gamma_i))\) with respect to \(X\):
\[
  \frac{d}{dX}\sum_{i \in C_r} f_i\!\left(\frac{1}{X + \gamma_i}\right)
  = \frac{1}{2 i_{\mathbb C}} \sum_{i \in C_r} \sum_{a \in \mathcal U_d^+} b_{i,a}\left(\frac{1}{X + \gamma_i - \zeta_d^a} - \frac{1}{X + \gamma_i - \zeta_d^{-a}}\right)
  = \sum_{m=0}^\infty \kappa_m X^{-m - 1},
\]
where binomial expansion gives
\[
  \kappa_m = \frac{1}{2 i_{\mathbb C}}\sum_{i \in C_r}\sum_{a \in \mathcal U_d^+} b_{i,a}\Big((\zeta_d^a - \gamma_i)^m - (\zeta_d^{-a} - \gamma_i)^m\Big)
  = \sum_{s=0}^m \binom{m}{s}(-1)^{m-s} \sum_{a \in \mathcal U_d^+} \sin\!\left(\frac{2\pi s a}{d}\right) \left(\sum_{i \in C_r} b_{i,a}\gamma_i^{m-s}\right).
\]
Pick any \(a_0 \in \mathcal U_d^+\) for which the vector \((b_{i,a_0})_{i \in C_r}\) is nonzero. Since the integers \(\{\gamma_i : i \in C_r\}\) are pairwise distinct, the \(|C_r| \times |C_r|\) Vandermonde matrix \((\gamma_i^t)_{0 \le t < |C_r|,\, i \in C_r}\) is nonsingular, so \(\sum_{i \in C_r} b_{i,a_0} \gamma_i^t\) cannot vanish for all \(0 \le t \le |C_r| - 1\). Since \(t = 0\) gives \(0\), there is a smallest integer \(t_0 \in \{1, \dots, |C_r| - 1\}\) for which the moment vector \((\sum_{i \in C_r} b_{i,a}\gamma_i^{t_0})_{a \in \mathcal U_d^+}\) is nonzero.

In the formula for \(\kappa_m\), the \(s = 0\) term vanishes (\(\sin 0 = 0\)). For \(m \le t_0\), every term with \(s \ge 1\) has \(m - s < t_0\), so \(\kappa_m = 0\). At \(m = t_0 + 1\), every term with \(s \ge 2\) has \(m - s < t_0\) and vanishes, leaving only \(s = 1\):
\[
  \kappa_{t_0 + 1} = (t_0 + 1)(-1)^{t_0}\sum_{a \in \mathcal U_d^+}\left(\sum_{i \in C_r} b_{i,a}\gamma_i^{t_0}\right)\sin\!\left(\frac{2\pi a}{d}\right).
\]
By `cp262/CYCLOTOMIC_TORUS_COLLAPSE` Lemma 1 (squarefree odd \(d\)), \(\kappa_{t_0 + 1} \ne 0\). Integrating termwise from \(\infty\) gives (1) with \(k_r := t_0 + 1 \in \{2, \dots, |C_r|\}\) and \(c_r^* = -\kappa_{t_0 + 1}/(t_0 + 1) \ne 0\).

For (2), substitute the exact single-date identities \(X_i = X_{i_r} + \gamma_i\) (\(i \in C_r\)) into the exact polynomial \(P_b(X) = 0\) of `cp262/CYCLOTOMIC_TORUS_COLLAPSE` §2 to obtain an exact polynomial \(\widetilde P_b\) on the single-date locus in the variables \(\{X_{i_r}\}_{r=1}^q \cup \{X_k : k \in \operatorname{supp}(b) \setminus S_{\min}(b)\}\). Dividing by \(M(X)\) (evaluated at \(X_i = X_{i_r}\)) writes \(\widetilde P_b / M = \operatorname{Im}\big(\prod_{r=1}^q B_r(X_{i_r}) \prod_{k \notin S_{\min}(b)} A_k(X_k)\big)\), where:
* \(B_r(X_{i_r}) = R_r(X_{i_r}) + i_{\mathbb C} I_r(X_{i_r})\) has \(R_r = 1 + O(X_{i_r}^{-1})\) and \(I_r / R_r = \tan(\operatorname{Im}\log B_r) = c_r^* X_{i_r}^{-k_r} + O(X_{i_r}^{-k_r - 1})\) by (1), so \(I_r = c_r^* X_{i_r}^{-k_r} + O(X_{i_r}^{-k_r - 1})\);
* each \(A_k(X_k) = R_k(X_k) + i_{\mathbb C} I_k(X_k)\) (\(k \notin S_{\min}(b)\)) has \(R_k = 1 + O(X_k^{-1})\) and \(I_k = c_k(b) X_k^{-1} + O(X_k^{-2})\) with \(c_k(b) \ne 0\).

Expanding \(\operatorname{Im}\prod_\alpha (R_\alpha + i_{\mathbb C} I_\alpha) = \sum_\alpha I_\alpha \prod_{\beta \ne \alpha} R_\beta - \sum_{\alpha < \beta < \gamma} I_\alpha I_\beta I_\gamma \prod R_\delta + \cdots\), every cross-factor \(R_\beta - 1 = O(X_\beta^{-1}) = o(1)\) and every higher odd-degree product of \(I\)'s is strictly \(o(\max_\alpha |I_\alpha|)\). Let \(W_{\rm eff} := \min(k_{\min} w_0,\, w_{\rm next})\) (with \(w_{\rm next} = +\infty\) if \(\operatorname{supp}(b) = S_{\min}(b)\)). Because \(r = 1\) and weights are integers, the exact initial form of \(\widetilde P_b\) on the subtorus \(T \subseteq Z_t\) is
\[
  \sum_{\substack{1 \le r \le q \\ k_r w_0 = W_{\rm eff}}} c_r^*\, X_{t,i_r}^{-k_{\min}}\Big|_T
  \;+\; \sum_{\substack{k \notin S_{\min}(b) \\ l_{t,k} = W_{\rm eff}}} c_k(b)\, X_{t,k}^{-1}\Big|_T \;=\; 0. \tag{3}
\]
Now inspect the characters \(X_{t,i_r}^{-k_{\min}}|_T\) for \(k_r = k_{\min}\). Because \(T\) is a **connected subtorus**, its character group \(X^*(T) \cong \mathbb Z^{\dim T}\) is **torsion-free**. Therefore, for \(r_1 \ne r_2\),
\[
  X_{t,i_{r_1}}^{-k_{\min}}\big|_T = X_{t,i_{r_2}}^{-k_{\min}}\big|_T
  \iff \big(X_{t,i_{r_1}}|_T \cdot X_{t,i_{r_2}}^{-1}|_T\big)^{k_{\min}} = 1
  \iff X_{t,i_{r_1}}\big|_T = X_{t,i_{r_2}}\big|_T,
\]
contradicting that \(C_{r_1}\) and \(C_{r_2}\) are distinct \(\sim_T\)-classes! Thus the characters \(\{X_{t,i_r}^{-k_{\min}}|_T : k_r = k_{\min}\}\) are **pairwise distinct** on \(T\), and every coefficient \(c_r^*\) is nonzero. By linear independence of distinct characters on \(T\), the first sum in (3) cannot vanish on its own! Hence the second sum must be nonempty when \(W_{\rm eff} = k_{\min} w_0\)—in particular \(\operatorname{supp}(b) \setminus S_{\min}(b) \ne \varnothing\) and \(w_{\rm next} \le k_{\min} w_0\)—and if \(w_{\rm next} = k_{\min} w_0\), each \(X_{t,i_r}^{-k_{\min}}|_T\) (\(k_r = k_{\min}\)) must coincide with at least one \(X_{t,k}^{-1}|_T\) (\(l_{t,k} = k_{\min} w_0\)), giving (2). \(\square\)

---

## 2. Complete exclusion of 1-weight and 2-weight square-invertible components

Work under the repaired hypotheses of [cp260/WEIGHTED_GERMS.md](../cp260/WEIGHTED_GERMS.md) (cf. [cp261/AUDIT_CP259_260.md](../cp261/AUDIT_CP259_260.md)): connected finite-shape positive-share stationary component, **square-invertible** ordinary transfers \(M_t\), integer weights \(l_{ti} = S u_{ti}\), and bounded discrepancy \(r = 1\) (\(x_t \to 0\)). On the normalized smooth graph \(x_t = y_t + N_t(z_t, y_t)\) over \(D_t \subseteq H_t\), let \(T_t \subseteq Z_t\) be the connected subtorus with \(D(T_t) = \mathbb R l_t \oplus D_t\), and if \(h < w\) put
\[
  m_* := \min\{l_{t,i} : b_{t,i} \notin D_t\} \ge m := \min_{t,i} l_{t,i}.
\]

**Proposition 2 (Higher-weight structure at \(m_*\), advancing `cp260/MINIMUM.md` §4).** Suppose \(h < w\). Almost surely at every date \(t\):
1. *(Free-weight support annihilation)* Every free label \(i\) (\(b_{t,i} \in D_t\), i.e. \(\mathbf e_i \in D(T_t)\), including all labels of weight \(< m_*\) and all free labels of weight \(m_*\)) has singleton \(\sim_{T_t}\)-class \(\{i\}\). Consequently, for every squarefree odd \(d \ge 3\), every \(b \in \ker_{\mathbb Q}(S_{t,d}^T)\) vanishes on all labels of weight \(< m_*\) and on all free labels of weight \(m_*\).
2. *(Same-date constant-gap and disjoint-packet law at \(m_*\))* Any two distinct same-date labels \((t, i), (t, j)\) of weight \(l_{t,i} = l_{t,j} = m_*\) with \(X_{t,i}|_{T_t} = X_{t,j}|_{T_t}\) (whether their common covector \(\lambda = \lambda_{t,i} = \lambda_{t,j}\) on \(D_t\) is zero or nonzero) satisfy \(p_{t,i} - p_{t,j} = C_{ij} \in \mathbb Z \setminus \{0\}\) identically on \(G_t\), have completely disjoint output packets at date \(t + 1\), and obey
   \[
     (\mathbf e_i - \mathbf e_j)^T P_t(y_t) \;\equiv\; C_{ij} \exp(-\lambda(y_t)) \qquad \forall y_t \in D_t. \tag{4}
   \]
3. *(First, last, and penultimate-date exclusion for \(\lambda \ne 0\))* In every nonzero transported covector class \(\lambda \ne 0\) of active weight-\(m_*\) marks, no same-date \(\sim_{T_t}\)-pair can occur at the first occupied date \(t_{\rm first}\), the last occupied date \(t_{\rm last}\), or the penultimate date \(t_{\rm last} - 1\).

*Proof.*
For (1), if \(\mathbf e_i \in D(T_t)\) and \(j \ne i\), then \((\mathbf e_i - \mathbf e_j)\cdot \mathbf e_i = 1 \ne 0\), so \(\mathbf e_i - \mathbf e_j \notin D(T_t)^\perp\) and \(i \not\sim_{T_t} j\). Thus if \(b \in \ker_{\mathbb Q}(S_{t,d}^T) \setminus \{0\}\) had a free label \(i\) in its minimal-weight support \(S_{\min}(b)\), `cp262/CYCLOTOMIC_TORUS_COLLAPSE` Theorem 1 (3) on the singleton class \(\{i\}\) would force \(b_i = 0\), contradiction.

For (2), because \(N_t(z_t, y_t) = P_t(y_t) z_t^{m_*} + O(z_t^{m_* + 1})\) (`cp260/WEIGHTED_GERMS` §4) and \(\lambda_{t,i} = \lambda_{t,j}\), we have \(x_{t,i} - x_{t,j} = N_{t,i} - N_{t,j} = O(z_t^{m_*})\). Multiplying by \(p_{t,j} \sim z_t^{-m_*}\) gives \(p_{t,i} - p_{t,j} = O(1)\), which stabilizes to \(C_{ij} \in \mathbb Z \setminus \{0\}\) identically on \(G_t\). Disjointness of output packets follows from [RANK_TWO_AND_RESULTANT_RIGIDITY.md](RANK_TWO_AND_RESULTANT_RIGIDITY.md) Lemma 1. Expanding \(p_{t,i} - p_{t,j} = z_t^{-m_*} e^{\lambda(y_t)}(e^{N_{t,i}} - e^{N_{t,j}}) = e^{\lambda(y_t)}(\mathbf e_i - \mathbf e_j)^T P_t(y_t) + O(z_t) \equiv C_{ij}\) at \(z_t = 0\) yields (4).

For (3), recall from `cp260/MINIMUM` §1 (and §4, which notes that §1 applies to nonzero covectors at \(m_* > m\)) that the coefficient \(c_t(\lambda) \in H_t/D_t\) of \(\exp(-\lambda(y_t))\) in \(P_t(y_t)\) satisfies \(c_t = \bar A_t c_{t+1} - \sum_{k \text{ active in class}} \bar b_{t,k}\) with \(c_t = 0\) for all \(t \le t_{\rm first}\) and all \(t > t_{\rm last}\). By (4), any same-date pair \((t, i), (t, j)\) satisfies \((\mathbf e_i - \mathbf e_j)^T c_t(\lambda) = C_{ij} \in \mathbb Z \setminus \{0\}\). At \(t = t_{\rm first}\), \(c_{t_{\rm first}} = 0\) gives \(C_{ij} = 0\), impossible. At \(t = t_{\rm last}\), \(c_{t_{\rm last}} = -\sum_k \bar b_{t_{\rm last}, k}\) gives \(C_{ij} = 1/e_{t,j} - 1/e_{t,i} \in (-1, 1)\), impossible; thus \(t_{\rm last}\) has a unique mark \((t_{\rm last}, k_*)\). At \(t = t_{\rm last} - 1\), \(c_{t+1} = -\bar b_{t+1, k_*}\) gives
\[
  C_{ij} = \frac{1 + P_{t,j,k_*}}{e_{t,j}} - \frac{1 + P_{t,i,k_*}}{e_{t,i}} \in (-1, 1),
\]
because each fraction lies in \((0, 1]\) for \(e_{t,i}, e_{t,j} \ge 2\) and \(P_{t,*,k_*} \in [0, 1]\), contradicting \(C_{ij} \in \mathbb Z \setminus \{0\}\). \(\square\)

**Theorem 3 (No Weight-\(\le m_*\) Cyclotomic Kernels).** Under the hypotheses of Proposition 2, for every date \(t\) and every squarefree odd \(d \ge 3\):
1. **No** nonzero vector \(b \in \ker_{\mathbb Q}(S_{t,d}^T)\) can be supported exclusively on labels of weight \(\le m_*\).
2. Every nonzero \(b \in \ker_{\mathbb Q}(S_{t,d}^T)\) whose support meets weight \(m_*\) must also contain a label of weight \(w_{\rm next} \in (m_*,\, k_{\min} m_*]\), where \(k_{\min} \ge 2\); if no weight lies strictly between \(m_*\) and \(2 m_*\), then \(\operatorname{supp}(b)\) contains a label of weight \(\ge 2 m_*\) (and if \(w_{\rm next} = 2 m_*\) with \(k_{\min} = 2\), satisfies a tie \(X_{t,k}|_{T_t} = X_{t,i_r}^2|_{T_t}\)).

*Proof.* By Proposition 2(1), every \(b \in \ker_{\mathbb Z}(S_{t,d}^T) \setminus \{0\}\) whose support meets weight \(\le m_*\) has \(w_0 := \min\{l_{t,i} : i \in \operatorname{supp}(b)\} = m_*\). By Proposition 2(2), every \(\sim_{T_t}\)-class \(C_r \subseteq S_{\min}(b)\) satisfies the constant-gap hypothesis of Theorem 1. Theorem 1(2) immediately forbids \(\operatorname{supp}(b) \subseteq \{i : l_{t,i} \le m_*\}\) and gives the stated higher-weight bound and character tie. \(\square\)

**Corollary 4 (Complete Exclusion of 1-Weight and 2-Weight Square-Invertible Components at Arbitrary Width and Arbitrary Codimension).** Let a connected finite-shape positive-share stationary component satisfy the repaired hypotheses of `cp260/WEIGHTED_GERMS.md` (square-invertible \(M_t\), integer weights \(l_{ti} = S u_{ti}\), \(r = 1\)), and assume:
* every \(e_{ti} + 1\) is an odd prime power and the \(\Phi_\ell\)-recipient sets \(Q_{t+1,\ell}\) are pairwise disjoint across distinct odd primes \(\ell\), AND
* repeated appearances of the same prime in the equality type have equal full exponents (both conditions are **automatic** whenever only two fixed odd prime values of \(e + 1\) occur—in particular for **all \(\{2, 4\}\) components**—by `cp260/MINIMUM` §3 and `cp262/CYCLOTOMIC_TORUS_COLLAPSE` Corollary 2).

Then almost surely **at least three distinct prime weights \(l_{ti}\) must occur in the component** (and in fact some prime weight strictly exceeds \(m_* > m\)). In particular, **every 1-weight and every 2-weight square-invertible \(r = 1\) component with exponents in \(\{2, 4\}\) (or any two-prime palette for \(e + 1\)) is unconditionally impossible**, at **arbitrary width \(w\)** and **arbitrary codimension \(w - h\)**.

*Proof.*
First, \(h < w\): if \(h = w\), then \(T_t = (\mathbb C^\times)^w\) has \(m_\ell(T_t) = r_{t,\ell}\) at every date \(t\) and every odd prime \(\ell\), directly contradicting `cp262/CYCLOTOMIC_TORUS_COLLAPSE` Corollary 2.

Second, because repeated primes keep equal exponents, [cp260/MINIMUM.md](../cp260/MINIMUM.md) §3 proves that **every** minimum-weight label (\(l_{t,i} = m\)) is free (\(b_{t,i} \in D_t\)). Since \(h < w\), some nonfree label must exist, so \(m_*\) is well-defined and satisfies \(m_* > m\). In particular, at least two distinct weights (\(m\) and \(m_*\)) already occur, ruling out all 1-weight components immediately.

Suppose for contradiction that at most two distinct prime weights occur anywhere in the component. Then the only weights occurring anywhere are \(m\) and \(m_*\). Thus at every date \(t\) and every odd prime \(\ell\), every label in \(P_{t,\ell}\) has weight \(\le m_*\). By Theorem 3(1), \(\ker_{\mathbb Q}(S_{t,\ell}^T) = \{0\}\) at every date \(t\) and every odd prime \(\ell\). By `cp262/CYCLOTOMIC_TORUS_COLLAPSE` Corollary 2 (via `cp258/CYCLOTOMIC_GROWTH` §4, since \(r_{t,\ell} \le s_{t,\ell}\) forces \(w_t = w_{t+1}\) and every \(S_{t,\ell}\) square invertible, giving \(z_{t+1} \ge \sqrt{2} z_t\)), this is impossible. Hence at least one weight strictly larger than \(m_*\) must occur, giving at least three distinct prime weights \(m < m_* < l_{\max}\). \(\square\)

---

## 3. Complete exclusion of equal-weight singular \(\rho = 2\) components

**Theorem 5 (Complete Exclusion of Equal-Weight Singular \(\rho = 2\) Components at Arbitrary Width and Arbitrary Codimension).** Work under the hypotheses of [RANK_TWO_AND_RESULTANT_RIGIDITY.md](RANK_TWO_AND_RESULTANT_RIGIDITY.md) §3: connected finite-shape positive-share stationary component with integer weights \(l_{ti} = S u_{ti}\), \(r = 1\), **arbitrary singular or rectangular transfers \(M_t\)**, and minimal transfer rank \(\rho = 2\). Then:
1. For every date \(t\) and every squarefree odd \(d \ge 3\), **no** nonzero vector \(b \in \ker_{\mathbb Q}(S_{t,d}^T)\) can be supported exclusively on minimum-weight labels (\(l_{t,i} = m\)); any \(b \in \ker_{\mathbb Q}(S_{t,d}^T)\) whose support meets weight \(m\) must also contain a label of weight \(> m\) (in fact \(\le k_{\min} m\)).
2. If every \(e_{t,i} + 1\) is an odd prime power and the \(\Phi_\ell\)-recipient sets are pairwise disjoint across distinct odd primes \(\ell\) (automatic for all \(\{2, 4\}\) and all two-prime-power palettes), then **no equal-weight component (\(l_{t,i} \equiv m\)) can exist**—at arbitrary varying finite width \(w_t\), arbitrary singular transfers \(M_t\), and arbitrary codimension \(w_t - h\).

*Proof.*
By [RANK_TWO_AND_RESULTANT_RIGIDITY.md](RANK_TWO_AND_RESULTANT_RIGIDITY.md) Theorem 5(2), at every date \(t\), \(Z_t = T_t^*\) is the single irreducible 2-dimensional connected subtorus with \(D(Z_t) = \mathbb R l_t \oplus W_t\), and any two minimum-weight labels \((t, i), (t, j)\) with \(i \sim_{Z_t} j\) have merging future rows \(A[t, b]_{i,*} = A[t, b]_{j,*}\). By [cp262/SINGULAR_LIMITS_AND_MERGING.md](../cp262/SINGULAR_LIMITS_AND_MERGING.md) Theorem 4(2), every such pair satisfies a constant integer prime gap \(p_{t,i} - p_{t,j} = C_{ij} \in \mathbb Z \setminus \{0\}\). Therefore Theorem 1 applies directly to every \(b \in \ker_{\mathbb Z}(S_{t,d}^T) \setminus \{0\}\) whose support meets weight \(m\), proving (1).

For (2), if all labels have equal weight \(l_{t,i} \equiv m\), then (1) forces \(\ker_{\mathbb Q}(S_{t,\ell}^T) = \{0\}\) at every date \(t\) and every odd prime \(\ell\), contradicting `cp262/CYCLOTOMIC_TORUS_COLLAPSE` Corollary 2. \(\square\)

---

## 4. Open frontier

* Corollary 4 eliminates all 1-weight and 2-weight square-invertible \(r = 1\) components with two-prime palettes (e.g. \(\{2, 4\}\)) at arbitrary width and codimension, and Theorem 5 eliminates all equal-weight singular \(\rho = 2\) components with disjoint prime-power palettes.
* To close **all** finite-shape positive-share \(\{2, 4\}\) components, the remaining finite-shape gaps are: (i) multi-weight components with \(\ge 3\) distinct weights (where a kernel vector meeting \(m_*\) can carry a higher-weight tail in \((m_*,\, k_{\min} m_*]\), or skip weight \(m_*\) entirely), (ii) singular transfers with \(\rho \ge 3\) and non-equal weights, and (iii) components with \(r > 1\) or irrational leading fractions.
* Independently, proving unconditional exponential growth for Erdős #410 still requires a width-free obstruction for unbounded-width / diffuse orbits where no finite shape persists.
