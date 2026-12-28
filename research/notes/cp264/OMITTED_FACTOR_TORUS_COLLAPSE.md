# Cp264. Removing the positive-share assumption: subtorus cosets and cyclotomic collapse across arbitrary negligible primes

Solo paper work, independent review pending. Every previous stationary torus, return, and cyclotomic-collapse theorem ([cp258/RETURN.md](../cp258/RETURN.md), [cp258/TWO_EQUATIONS.md](../cp258/TWO_EQUATIONS.md), [cp260/TORUS.md](../cp260/TORUS.md), [cp262/CYCLOTOMIC_TORUS_COLLAPSE.md](../cp262/CYCLOTOMIC_TORUS_COLLAPSE.md), and [cp263](../cp263/VANDERMONDE_WEIGHT_EXCLUSION.md)) required **every** prime in the connected component to have strictly positive normalized log share \(s_{t,i} > 0\). Even a single vanishing-share ("negligible") prime \(q\) with \(\log q = o(L_t)\) broke backward mixing, ratio-one ties, and closedness of the positive-share sub-system.

This note **removes the strict positive-share assumption completely** on arbitrary finite-shape stationary limits of slow intervals (\(\Omega_t < \infty\) a.s., allowing arbitrary negligible primes \(\mathcal N_t\) and arbitrary leaks from positive-share primes \(\mathcal P_t\) into \(\mathcal N_{t+1}\)), using four new ingredients:

1. **Universal Backward Mixing Across Negligible Leaks (Theorem 1).** Combining Mass Transport on \(\mathbb Z\) (for early leaks) with Dominated Convergence on the stationary thin-leak functional \(\Phi_\delta(v)\) (for late leaks from thin positive-share vertices), we prove that for every connected component \(\mathcal P^*\) of the positive-share subgraph \(\mathcal P\), along a diagonalized recurrent sequence of dates \(v_n \to +\infty\) with identical full terminal state, **every** row difference \((b_1 - b_2) A^{\rm full}[t, v_n]\) supported on \(\mathcal P_t^*\) with \((b_1 - b_2) u_t^* = 0\) tends to \(0\) on **all** \(w_{v_n}\) columns—both positive-share and negligible alike.
2. **Omitted-Factor Subtorus Coset Theorem (Theorem 2).** Extending [cp260/TORUS.md](../cp260/TORUS.md) (and its multi-date block version) to arbitrary finite shapes with negligible primes: every irreducible component \(T\) of the stabilized positive-share projection \(Z_t^{\mathcal P^*}\) (and of any block \(Z_{[t, t+k]}^{\mathcal P^*}\)) is a **coset \(\mathbf c_t \cdot T_0\) of a connected subtorus \(T_0\)** passing through the positive limit point \(\mathbf c_t \in (\mathbb R_{>0})^{|\mathcal P_t^*|}\), with \(V_t^{\mathcal P^*} \subseteq D(T_0)\).
3. **Galois Sine-Matrix Invertibility and Omitted-Factor Cyclotomic Collapse (Lemma 3 & Theorem 4).** Because the \(n_d \times n_d\) real Galois sine matrix \(M_d = (\sin(2\pi u a/d))_{u, a \in \mathcal U_d^+}\) is invertible over \(\mathbb R\) iff \(d\) is squarefree odd, combining [cp259/OMITTED_FACTORS.md](../cp259/OMITTED_FACTORS.md) with all Galois conjugates of \(W = 1\) recovers the full `cp262` collapse inequality on \(T = \mathbf c_t \cdot T_0\) **with all negligible recipients deleted from \(S_{t,d}^{\mathcal P^*}\) and without requiring limiting ratios to equal \(1\)**:
   \[
     r_d^{\mathcal P^*} - m_d(T) \;\ge\; \frac{\dim_{\mathbb Q} \ker\big((S_{t,d}^{\mathcal P^*})^T\big)}{\varphi(d)/2} \;\ge\; \big(r_d^{\mathcal P^*} - s_d^{\mathcal P^*}\big)_+.
   \]
   Moreover, for any 2-element minimal-scale support \(S_{\min}(b) = \{i_1, i_2\}\), Galois invertibility forces the limiting ratio \(\lambda = \lim p_{t,i_2}/p_{t,i_1} \in \mathbb Q_{>0}\) to be **rational** and gives \(|p_{t,i_2} - \lambda p_{t,i_1}| = O(1) + O(p_{t,i_1}^2 / p_{\rm next})\).
4. **Effective Small-Multiplier (\(k \le 2\)) Tie Theorem Across Negligible Primes and Exact \(k \ge 3\) Diophantine Boundary (Corollary 5 & §5).** Using `cp259/OMITTED_FACTORS.md`'s elementary norm bound (with **no** Roth invocation), any isolating certificate with multiplier \(k \le 2\) (or \(k < \varphi(\ell)/\sqrt{2}\) for \(\ell \ge 5\)) yields \(z_{t+1}^* \ge \sqrt{2} z_t^*\) even with arbitrary negligible factors \(D_{\rm omit} = \exp(o(L_t))\), extending `cp262` Corollary 2 unconditionally to all finite shapes with small-multiplier blocks. At \(k \ge 3\), we record the exact effective Diophantine boundary (implied by \(abc\) in \(\mathbb Q(\zeta_\ell)\), open unconditionally under Roth or Baker).

All exact algebraic and numerical checks are verified in [verify_cp264.py](../../experiments/cp264/verify_cp264.py) ([RESULT.json](../../experiments/cp264/RESULT.json)).

---

## 1. Block-triangular decomposition of arbitrary finite-shape stationary laws

Use the stationary sampling of [cp257 §2](../cp257/STATIONARY_ERRORS.md) for actual inclusive divisor-sum intervals with \((L_N - L_0)/N \to 0\), restricted **only** to the shift-invariant event of finite shapes (\(\Omega_t = \sum_{i=1}^{w_t} e_{t,i} < \infty\) at every date \(t \in \mathbb Z\)). Every component prime \(p_{t,i}\) diverges to \(+\infty\) simultaneously, all exponents \(e_{t,i} \ge 2\) are even, and the full finite-shape tuple at every fixed finite window \([t, v]\) is a closed \(\sigma\)-system.

Put \(s_{t,i} := \lim (e_{t,i}\log p_{t,i})/L_t \in [0, 1]\), where \(L_t = \log a_t\), and partition \(\{1,\dots,w_t\} = \mathcal P_t \sqcup \mathcal N_t\) into **positive-share** and **negligible** labels:
\[
  \mathcal P_t := \{i : s_{t,i} > 0\},\qquad \mathcal N_t := \{i : s_{t,i} = 0\}.
\]
Since \(w_t < \infty\) and \(\sum_{i=1}^{w_t} s_{t,i} = 1\), \(\mathcal P_t\) is always nonempty.

No negligible source \(i \in \mathcal N_t\) can supply a positive-share recipient \(j \in \mathcal P_{t+1}\): if \(m_{t,i,j} > 0\), then \(p_{t+1,j}^{m_{t,i,j}} \le U_{e_{t,i}}(p_{t,i}) \le 2 p_{t,i}^{e_{t,i}}\) gives \(s_{t+1,j} \le (e_{t+1,j}/m_{t,i,j}) s_{t,i} = 0\) (cf. [cp259/OMITTED_FACTORS.md](../cp259/OMITTED_FACTORS.md)). Hence the full column-stochastic transfer matrix \(F_t^{\rm full}\) (\(F_{t,i,j}^{\rm full} = m_{t,i,j}/e_{t+1,j}\)) is **upper block-triangular** at every date \(t\):
\[
  F_t^{\rm full} \;=\; \begin{pmatrix} F_t^{\mathcal P} & L_t \\ 0 & F_t^{\mathcal N} \end{pmatrix},
  \qquad \mathbf 1^T F_t^{\mathcal P} = \mathbf 1^T,
  \qquad F_t^{\mathcal P} s_{t+1}^{\mathcal P} = s_t^{\mathcal P}.
\]
Because every column of \(F_t^{\mathcal P}\) sums to \(1\) and every entry of \(s_t^{\mathcal P} = F_t^{\mathcal P} s_{t+1}^{\mathcal P}\) is strictly positive, every label in \(\mathcal P_t\) has at least one incoming edge from \(\mathcal P_{t-1}\) and at least one outgoing edge into \(\mathcal P_{t+1}\). Consequently, the undirected positive-share transfer graph on \(\bigsqcup_{t\in\mathbb Z}\mathcal P_t\) decomposes into finitely many connected components, each meeting every date \(t\) and carrying a conserved positive share \(M(\mathcal P^*) = \sum_{i \in \mathcal P_t^*} s_{t,i} \in (0, 1]\). Select one connected positive-share component \(\mathcal P^*\) uniformly given the whole graph (preserving stationarity), and put
\[
  s_{t,i}^* := \frac{s_{t,i}}{M(\mathcal P^*)} > 0, \qquad u_{t,i}^* := \frac{s_{t,i}^*}{e_{t,i}} > 0 \qquad (i \in \mathcal P_t^*),
\]
so \(\sum_{i \in \mathcal P_t^*} s_{t,i}^* = 1\), \(\mathbf 1^T F_t^{\mathcal P^*} = \mathbf 1^T\), and \(F_t^{\mathcal P^*} s_{t+1}^* = s_t^*\).

---

## 2. Universal backward mixing across negligible leaks

Write \(P^{\rm full}[t, v] = F_t^{\rm full}\cdots F_{v-1}^{\rm full}\) and \(A^{\rm full}[t, v] = E_t^{-1} P^{\rm full}[t, v] E_v\). For any \(t < v\) and any \(i \in \mathcal P_t^*\):
* **Other positive-share components (\(j \in \mathcal P_v \setminus \mathcal P_v^*\)):** \(P^{\rm full}[t, v]_{i,j} = 0\) identically, because no path can return from \(\mathcal N\) to \(\mathcal P\) and \(\mathcal P^*\) is a connected component of \(\mathcal P\).
* **Same positive-share component (\(j \in \mathcal P_v^*\)):** \(P^{\rm full}[t, v]_{i,j} = P^{\mathcal P^*}[t, v]_{i,j}\). By [cp258/RETURN.md](../cp258/RETURN.md) §2 (13) applied to the connected positive-mass system \((F_r^{\mathcal P^*}, s_r^*)\),
  \[
    \Delta_t(r) := \max_{i \in \mathcal P_t^*} \left(\sum_{p \in \mathcal P_r^*} s_{r,p}^* \big(P^{\mathcal P^*}[t, r]_{i,p} - s_{t,i}^*\big)^2\right)^{1/2} \;\downarrow\; 0 \qquad (r \to +\infty)
  \]
  monotonically almost surely.
* **Negligible columns (\(l \in \mathcal N_v\)):** Decomposing each path from \(i \in \mathcal P_t^*\) to \(l \in \mathcal N_v\) by its unique last date \(r \in [t, v - 1]\) inside \(\mathcal P^*\) gives
  \[
    P^{\rm full}[t, v]_{i,l} = \sum_{r=t}^{v-1}\sum_{p \in \mathcal P_r^*} P^{\mathcal P^*}[t, r]_{i,p}\, w_{r,p}(v, l),
    \qquad
    w_{r,p}(v, l) := \sum_{l' \in \mathcal N_{r+1}} F_{r,p,l'}^{\rm full}\, P^{\mathcal N}[r+1, v]_{l', l} \ge 0.
  \]
  Put \(u_r^*(v, l) := \sum_{p \in \mathcal P_r^*} w_{r,p}(v, l) \ge 0\) and \(\beta_{t,v}^*(l) := \sum_{i \in \mathcal P_t^*} P^{\rm full}[t, v]_{i,l} = \sum_{r=t}^{v-1} u_r^*(v, l) \in [0, 1]\). By column stochasticity of \(P^{\rm full}[s, v]\) for all \(s < v\),
  \[
    \sum_{r = -\infty}^{v - 1} u_r^*(v, l) \;\le\; 1 \qquad \forall v \in \mathbb Z,\;\; \forall l \in \mathcal N_v. \tag{1}
  \]

For each \(\delta > 0\), define the measurable stationary **thin-leak functional**
\[
  \Phi_\delta(v) := \max_{l \in \mathcal N_v} \sum_{r < v} \sum_{\substack{p \in \mathcal P_r^* \\ s_{r,p}^* < \delta}} w_{r,p}(v, l) \;\in\; [0, 1] \qquad (\max\varnothing := 0).
\]

**Theorem 1 (Universal Backward Mixing Across Negligible Leaks).** Almost surely, for every fixed finite block \([t, t + k]\), there exists a strictly increasing sequence of dates \(v_n \to +\infty\) such that:
1. every \(v_n\) has the **exact same full single-date state** as date \(t\) (identical full width \(w_{v_n} = w_t\), full exponent list \(e_{v_n} = e_t\), partition \(\mathcal P_{v_n}^* \sqcup (\mathcal P_{v_n}\setminus\mathcal P_{v_n}^*) \sqcup \mathcal N_{v_n}\), and full rational single-date initial ideal of \(Y_{[v_n, v_n]} = Y_{[t, t]}\)), and
2. for every \(s \in [t, t + k]\) and every \(i \in \mathcal P_s^*\),
   \[
     \max_{j \in \mathcal P_{v_n}^*} \big|P^{\rm full}[s, v_n]_{i,j} - s_{s,i}^*\big| \;\longrightarrow\; 0,
     \qquad
     \max_{l \in \mathcal N_{v_n}} \big|P^{\rm full}[s, v_n]_{i,l} - s_{s,i}^* \beta_{s,v_n}^*(l)\big| \;\longrightarrow\; 0, \tag{2}
   \]
   while \(P^{\rm full}[s, v_n]_{i,j} = 0\) identically for \(j \in \mathcal P_{v_n} \setminus \mathcal P_{v_n}^*\).

Consequently, for any exponent row difference \(b_1 - b_2\) supported on \(\bigsqcup_{s=t}^{t+k} \mathcal P_s^*\) with \((b_1 - b_2) u_{[t,t+k]}^* = 0\), the full matrix product with the vertical stack \(\mathbf A^{\rm full}_{[t,t+k], v_n}\) satisfies
\[
  (b_1 - b_2)\, \mathbf A^{\rm full}_{[t,t+k], v_n} \;\longrightarrow\; 0 \qquad \text{entrywise on all } w_t \text{ terminal columns.} \tag{3}
\]

*Proof.*
**Step 1 (Mass transport for early leaks).** Fix an integer cutoff \(M \ge 1\) and put \(I_M(v) := \mathbf 1_{\{|\mathcal N_v| \le M\}}\). For \(r < v\) define the nonnegative stationary transport kernel \(m_M(r, v) := I_M(v)\sum_{l \in \mathcal N_v} u_r^*(v, l)\). By Tonelli's theorem, shift-invariance, and (1),
\[
  \mathbb E\!\left[\sum_{v > r} m_M(r, v)\right]
  = \sum_{d=1}^\infty \mathbb E[m_M(r, r+d)]
  = \sum_{d=1}^\infty \mathbb E[m_M(-d, 0)]
  = \mathbb E\!\left[\sum_{s < 0} m_M(s, 0)\right]
  \le \mathbb E\big[I_M(0)|\mathcal N_0|\big] \le M < \infty.
\]
Hence almost surely, for every \(r \in \mathbb Z\) and every \(M \ge 1\), \(\sum_{v > r} m_M(r, v) < \infty\), so
\[
  \lim_{\substack{v \to +\infty \\ |\mathcal N_v| \le M}} \max_{l \in \mathcal N_v} \sum_{r = s}^{R - 1} u_r^*(v, l) \;=\; 0 \qquad \forall\text{ fixed } s < R. \tag{4}
\]

**Step 2 (Dominated convergence for thin leaks).** At \(v = 0\), \(\mathcal N_0\) is finite, \(\sum_{r < 0}\sum_{p \in \mathcal P_r^*} w_{r,p}(0, l) = \sum_{r < 0} u_r^*(0, l) \le 1\), and for each fixed \(r < 0\) the finite set \(\mathcal P_r^*\) has \(\min_{p \in \mathcal P_r^*} s_{r,p}^* > 0\), so the inner sum over \(s_{r,p}^* < \delta\) vanishes for small \(\delta\). By the Dominated Convergence Theorem on \(\mathbb Z_{< 0}\), \(\lim_{\delta \downarrow 0} \Phi_\delta(0) = 0\) almost surely. By stationarity, \(\lim_{q \to \infty} \Phi_{1/q}(t) = 0\) almost surely as well.

**Step 3 (Diagonalized recurrence).** Remember that the initial ideal of \(Y_{[v, v]}\) is generated by rational subsums of the rational polynomials in the exact single-date ideal (depending only on the rational ideal and an integral weight realizing the finite comparisons, as in `TORUS.md` §2), so the full single-date state \(A(v)\) (width, exponents, partition, rational single-date initial ideal, and threshold \(\min_{p \in \mathcal P_v^*} s_{v,p}^* \ge 1/m_0\)) ranges over a countable alphabet. On a probability-1 path, let \(A_0 = A(t)\) and \(M := |\mathcal N_t|\). For each integer \(n \ge 1\), Step 2 supplies an integer \(q_n \ge 1\) such that the measurable event
\[
  E_n(v) := \{A(v) = A_0\} \cap \{\Phi_{1/q_n}(v) < 1/n\}
\]
holds at \(v = t\). By Poincaré recurrence for the countable family of stationary events, almost surely each \(E_n(v)\) occurs at arbitrarily large \(v > t + k\).

Set \(\delta_n := 1/q_n\). Choose \(R_n > t + k\) so large that \(\max_{s \in [t, t+k]} \delta_n^{-1/2} \Delta_s(R_n) < 1/n\). By (4), choose \(v_n > \max(v_{n-1}, R_n)\) in \(E_n\) so large that \(\max_{s \in [t, t+k]}\sqrt{m_0}\,\Delta_s(v_n) < 1/n\) and \(\max_{s \in [t, t+k]}\max_{l \in \mathcal N_{v_n}} \sum_{r=s}^{R_n - 1} u_r^*(v_n, l) < 1/n\). Then for every \(s \in [t, t+k]\), \(i \in \mathcal P_s^*\), and \(j \in \mathcal P_{v_n}^*\), \(|P^{\mathcal P^*}[s, v_n]_{i,j} - s_{s,i}^*| \le \sqrt{m_0}\,\Delta_s(v_n) < 1/n\). For every \(l \in \mathcal N_{v_n}\), splitting the leak sum at \(r = R_n\) and at \(s_{r,p}^* \ge \delta_n\) vs \(s_{r,p}^* < \delta_n\) (using monotonicity \(\Delta_s(r) \le \Delta_s(R_n)\) for \(r \ge R_n\), \(|P^{\mathcal P^*}[s, r]_{i,p} - s_{s,i}^*| \le 1\), and (1)):
\[
  \big|P^{\rm full}[s, v_n]_{i,l} - s_{s,i}^* \beta_{s,v_n}^*(l)\big|
  \;\le\; \sum_{r=s}^{R_n - 1} u_r^*(v_n, l)
        + \delta_n^{-1/2}\Delta_s(R_n)\sum_{r=R_n}^{v_n - 1} u_r^*(v_n, l)
        + \Phi_{\delta_n}(v_n)
  \;<\; \frac{3}{n}.
\]
This proves (2). Multiplying by \(e_{v_n, l} / e_{s, i} = e_{t, l} / e_{s, i}\) gives \(A^{\rm full}[s, v_n]_{i,j} = u_{s,i}^* e_{t,j} + o(1)\) on \(\mathcal P_{v_n}^*\), \(0\) on \(\mathcal P_{v_n} \setminus \mathcal P_{v_n}^*\), and \(u_{s,i}^* (\beta_{s,v_n}^*(l) e_{t,l}) + o(1)\) on \(\mathcal N_{v_n}\), proving (3). \(\square\)

---

## 3. Omitted-factor subtorus coset theorem

On any finite window \([t, v]\) of the full finite-shape system, let \(Y_{[t, v]} \subseteq (\mathbb C^\times)^{w_t + \cdots + w_v}\) be the full initial locus defined as in [cp260/TORUS.md](../cp260/TORUS.md) §1–2 (keeping all largest-scale monomials in every polynomial identity on the exact full window). Because negligible leaks can prevent `cp257 §3` from forcing tied monomial ratios to equal \(1\), let
\[
  R_{[t, v]}^{\rm prime} := \left\{a \in \mathbb Z^{w_t+\cdots+w_v} : \prod_{r, i} p_{r,i}^{a_{r,i}} \text{ is bounded above and away from } 0\right\},
  \qquad
  V_{[t, v]} := \big(R_{[t, v]}^{\rm prime}\big)^\perp.
\]
The lattice \(R_{[t, v]}^{\rm prime}\) is saturated in \(\mathbb Z^{w_t+\cdots+w_v}\) (if \(p^{k a}\) is bounded above and away from \(0\) for \(k > 0\), so is \(p^a\)), so the recorded limit homomorphism \(\chi(a) := \lim p^a \in \mathbb R_{>0}\) extends to a positive point \(\mathbf c_{[t, v]} \in (\mathbb R_{>0})^{w_t + \cdots + w_v}\) satisfying \(\mathbf c_{[t, v]}^a = \chi(a)\) for all \(a \in R_{[t, v]}^{\rm prime}\). Dividing any exact vanishing polynomial \(f(p) = 0\) by a maximal-scale monomial shows \(\operatorname{in}(f)(\mathbf c_{[t, v]}) = 0\), so \(\mathbf c_{[t, v]} \in Y_{[t, v]}\).

Any two extensions \(\mathbf c, \mathbf c'\) differ by an element of the connected real torus \(\exp(V_{[t, v]})\), which preserves every irreducible component of \(Y_{[t, v]}\). Thus the union \(Y_{[t, v]}^{\mathbf c}\) of irreducible components of \(Y_{[t, v]}\) containing \(\mathbf c_{[t, v]}\) is canonically defined, and for any fixed block \([t, t+k]\) the closures
\[
  Z_{[t, t+k], v}^{\mathcal P^*} := \overline{\operatorname{pr}_{\mathcal P_{[t, t+k]}^*}\big(Y_{[t, v]}^{\mathbf c}\big)} \;\subseteq\; (\mathbb C^\times)^{|\mathcal P_t^*|+\cdots+|\mathcal P_{t+k}^*|}
\]
decrease with \(v\) and stabilize by Noetherianity at a nonempty closed subset \(Z_{[t, t+k]}^{\mathcal P^*}\) (write \(Z_t^{\mathcal P^*}\) when \(k = 0\)).

**Theorem 2 (Omitted-Factor Subtorus Coset Theorem).** On any finite-shape stationary law (with arbitrary negligible primes \(\mathcal N_t\)), almost surely every irreducible component \(T\) of \(Z_{[t, t+k]}^{\mathcal P^*}\) is a **coset of a connected subtorus**:
\[
  T \;=\; \mathbf c_{[t, t+k]}^*\cdot T_0,
\]
where \(\mathbf c_{[t, t+k]}^* = \operatorname{pr}_{\mathcal P_{[t,t+k]}^*}(\mathbf c_{[t, v]}) \in (\mathbb R_{>0})^{|\mathcal P_{[t,t+k]}^*|}\) and \(T_0\) is a connected subtorus through \(\mathbf 1\) whose tangent space satisfies \(V_{[t, t+k]}^{\mathcal P^*} \subseteq D(T_0)\). Equivalently, the ideal of \(T\) is generated by saturated binomial equations \(X^a = (\mathbf c_{[t, t+k]}^*)^a\) (\(a \in D(T_0)^\perp \cap \mathbb Z^N\)).

*Proof.*
Every step of [cp260/TORUS.md](../cp260/TORUS.md) §2–4 carries over using Theorem 1:
1. `TORUS.md` §2 proves every component of \(Y_{[t, v]}\) has pure dimension \(h\) without using \(\chi = 1\) (needing only that \(Y_{[t, v]}\) is nonempty, which \(\mathbf c_{[t, v]} \in Y_{[t, v]}\) supplies). Because **every** prime \(p_{r,i}\) (both in \(\mathcal P\) and in \(\mathcal N\)) diverges and \(g_{r,i} \to 0\), the exact unrescaled ordinary initial equations \(X_{r,i}^{e_{r,i}} = \prod_l X_{r+1,l}^{m_{r,i,l}}\) hold with coefficient \(1\) on all of \(Y_{[t, v]}\), so the terminal projection from any component of \(Y_{[t, v]}\) is finite onto a component of \(Y_{[v, v]}\).
2. The connected torus with direction \(V_{[t, v]}\) acts on \(Y_{[t, v]}\) preserving every component, so \(T\) is invariant under the subtorus with direction \(V_{[t, t+k]}^{\mathcal P^*}\). Moreover, dividing any bounded log pairing \(\sum_{s, i \in \mathcal P_s^*} a_{s,i}\log p_{s,i} = O(1)\) by \(M(\mathcal P^*) L_t\) gives \(\sum a_{s,i} u_{s,i}^* = 0\), so \(u_{[t, t+k]}^* \in V_{[t, t+k]}^{\mathcal P^*}\); hence Laurent identities on \(T\) separate by \(u_{[t, t+k]}^*\)-weight.
3. Suppose a nontrivial linear combination of pairwise **non-proportional** monomial functions \(\sum_{i=1}^m \alpha_i X_{\mathcal P_{[t,t+k]}^*}^{b_i} = 0\) vanishes on \(T\), with all \(b_i\) in one \(u_{[t,t+k]}^*\)-weight class (\((b_i - b_j) u_{[t,t+k]}^* = 0\)). Apply Theorem 1 to obtain a recurrent sequence \(v_n \to +\infty\) with fixed full single-date rational initial locus \(Y_{[v_n, v_n]} = Y_{[t, t]}\) and satisfying (3). For each \(v_n\) beyond stabilization, pick a component \(B_n \subseteq Y_{[t, v_n]}^{\mathbf c}\) projecting densely onto \(T\). Passing to a subsequence with a fixed terminal component \(Y \subseteq Y_{[t, t]}\) and setting \(K = \mathbb C(Y)\), the unrescaled ordinary equations (coefficient \(1\)) give \(z_i^{n_v} = X_{v_n}^{n_v b_i \mathbf A^{\rm full}_{[t,t+k], v_n}} \in K\). Galois character averaging gives \(z_i / z_j \in K\) for a fixed pair \(i \ne j\). For every normalized discrete valuation \(\nu\) of \(K\),
   \[
     \nu(z_i / z_j) = \sum_{l=1}^{w_t} \big((b_i - b_j)\mathbf A^{\rm full}_{[t,t+k], v_n}\big)_l\,\nu(X_{v_n, l}) \;\longrightarrow\; 0
   \]
   by (3). Since \(\nu(z_i/z_j) \in \mathbb Z\), choosing a basis of the rational span of \((\nu(X_{t,l}))_l\) forces \(\nu(z_i/z_j) = 0\) at all valuations for large \(n\), so \(z_i / z_j\) is a nonzero constant on \(B_n\) (evaluating to \((\mathbf c_{[t,t+k]}^*)^{b_i - b_j}\) at \(\mathbf c_{[t,v_n]}\)), contradicting non-proportionality on \(T\).
4. Translating by \((\mathbf c_{[t,t+k]}^*)^{-1}\) maps \(T\) to \(T_0 = (\mathbf c_{[t,t+k]}^*)^{-1}\cdot T \ni \mathbf 1\), on which distinct monomial functions are \(\mathbb C\)-linearly independent, proving that \(T_0\) is a connected subtorus. \(\square\)

---

## 4. Galois sine-matrix invertibility and omitted-factor cyclotomic collapse

For an odd integer \(d \ge 3\), recall \(\mathcal U_d^+ = \{1 \le a < d/2 : \gcd(a, d) = 1\}\) and \(n_d = \varphi(d)/2\).

**Lemma 3 (Galois Sine-Matrix Invertibility).** The \(n_d \times n_d\) real matrix
\[
  M_d := \left(\sin\!\left(\frac{2\pi u a}{d}\right)\right)_{u, a \in \mathcal U_d^+}
\]
is invertible over \(\mathbb R\) (and over \(\mathbb C\)) **if and only if** \(d\) is squarefree.

*Proof.* If \(d\) is squarefree odd, `cp262/CYCLOTOMIC_TORUS_COLLAPSE` Lemma 1 shows that the \(\varphi(d)\) primitive roots \(\{\zeta_d^a : a \in (\mathbb Z/d\mathbb Z)^\times\}\) form a normal \(\mathbb Q\)-basis of \(K = \mathbb Q(\zeta_d)\). Hence the \(\varphi(d) \times \varphi(d)\) Galois matrix \(G_d := (\zeta_d^{u a})_{u, a \in (\mathbb Z/d\mathbb Z)^\times}\) has nonzero determinant (its square is the nonzero discriminant of the normal basis). Splitting \((\mathbb Z/d\mathbb Z)^\times = \mathcal U_d^+ \sqcup (-\mathcal U_d^+)\) and changing basis to the even and odd combinations \(\frac{1}{2}(\zeta_d^a + \zeta_d^{-a}) = \cos(2\pi a/d)\) and \(\frac{1}{2 i_{\mathbb C}}(\zeta_d^a - \zeta_d^{-a}) = \sin(2\pi a/d)\) block-diagonalizes \(G_d\) (up to invertible constants) into the \(n_d \times n_d\) cosine matrix \((\cos(2\pi u a/d))\) and the \(n_d \times n_d\) sine matrix \(M_d\). Thus \(\det M_d \ne 0\). Conversely, if \(\ell^2 \mid d\), the nontrivial \(\mathbb Q\)-linear relation of `cp262` Lemma 1 persists under every Galois multiplier \(u \in \mathcal U_d^+\), placing a nonzero vector in \(\ker M_d\). \(\square\)

Now fix a date \(t\), a squarefree odd \(d \ge 3\), and let \(P_{t,d}^{\mathcal P^*} := \{i \in \mathcal P_t^* : d \mid e_{t,i} + 1\}\) (size \(r_d^{\mathcal P^*}\)). Every prime dividing \(\Phi_d(p_{t,i})\) (\(i \in P_{t,d}^{\mathcal P^*}\)) lies either in \(Q_{t+1,d}^{\mathcal P^*} \subseteq \mathcal P_{t+1}^*\) (size \(s_d^{\mathcal P^*}\)) or in \(\mathcal N_{t+1}\) (negligible). Let \(S_{t,d}^{\mathcal P^*}\) be the \(r_d^{\mathcal P^*} n_d \times s_d^{\mathcal P^*} n_d\) signed ideal matrix **projected onto only the positive-share recipients \(Q_{t+1,d}^{\mathcal P^*}\)**, omitting all negligible recipients.

For any irreducible component \(T = \mathbf c_t^* \cdot T_0 \subseteq Z_t^{\mathcal P^*}\), define \(i \sim_T j \iff \mathbf e_i - \mathbf e_j \in D(T_0)^\perp\) (equivalently \(X_{t,i}/X_{t,j}\) is constant on \(T\), equal to \(c_{t,i}/c_{t,j} = \lim p_{t,i}/p_{t,j} \in (0, \infty)\)), and let \(m_d(T) := |P_{t,d}^{\mathcal P^*} / {\sim_T}|\).

**Theorem 4 (Omitted-Factor Cyclotomic Torus Collapse).** Almost surely, for every date \(t\), every squarefree odd \(d \ge 3\), and every irreducible component \(T = \mathbf c_t^* \cdot T_0 \subseteq Z_t^{\mathcal P^*}\):
1. *(Collapse inequality with all negligible recipients deleted)*
   \[
     r_d^{\mathcal P^*} - m_d(T) \;\ge\; \frac{\dim_{\mathbb Q}\ker\big((S_{t,d}^{\mathcal P^*})^T\big)}{\varphi(d)/2} \;\ge\; \big(r_d^{\mathcal P^*} - s_d^{\mathcal P^*}\big)_+. \tag{5}
   \]
   Every character tie \(i \sim_T j\) forces an actual asymptotic-scale tie \(p_{t,i} / p_{t,j} \to c_{t,i}/c_{t,j} \in (0, \infty)\).
2. *(Support lower bound and two-label rationality)* Every nonzero \(b \in \ker_{\mathbb Z}((S_{t,d}^{\mathcal P^*})^T)\) satisfies \(|\operatorname{supp}(b)| \ge 3\). If its minimal asymptotic-size support has size \(2\), say \(S_{\min}(b) = \{i_1, i_2\}\), then the limiting ratio \(\lambda := c_{t,i_2}/c_{t,i_1} = \lim p_{t,i_2}/p_{t,i_1}\) is **rational** (\(\lambda \in \mathbb Q_{>0}\)), \(b_{i_2, a} = -\lambda b_{i_1, a}\) for all \(a \in \mathcal U_d^+\), and
   \[
     \big|p_{t,i_2} - \lambda p_{t,i_1}\big| \;=\; O_b(1) + O_b\!\left(\frac{p_{t,i_1}^2}{p_{\rm next}}\right). \tag{6}
   \]

*Proof.*
Take any nonzero integral \(b \in \ker_{\mathbb Z}((S_{t,d}^{\mathcal P^*})^T)\). Because every source \(p_{t,i}\) (\(i \in P_{t,d}^{\mathcal P^*}\)) has \(\log p_{t,i} \ge \alpha L_t\) (\(\alpha > 0\)) while all omitted negligible factors have total log \(o(L_t)\), [cp259/OMITTED_FACTORS.md](../cp259/OMITTED_FACTORS.md) proves \((4\delta)^{\varphi(d)} D_{\rm omit} = \exp(-\varphi(d)\alpha L_t + o(L_t)) < 1\) eventually, forcing the **exact** identity
\[
  W := \prod_{i \in P_{t,d}^{\mathcal P^*}} \prod_{a \in \mathcal U_d^+} R_{p_{t,i}, a}^{b_{i,a}} \;=\; 1
\]
on all late actual realizations (involving **only** \(\mathcal P_t^*\)-coordinates).

For **every** Galois automorphism \(\sigma_u : \zeta_d \mapsto \zeta_d^u\) (\(u \in \mathcal U_d^+\)), applying \(\sigma_u\) to \(W = 1\) yields an exact polynomial identity \(P_b^{(u)}(X_{\mathcal P_t^*}) = 0\) on the exact single-date locus whose leading monomials are \(M(X)/X_i\) (\(i \in S_{\min}(b)\)) with coefficients \(c_i^{(u)}(b) = -\sum_{a \in \mathcal U_d^+} b_{i,a}\sin(2\pi u a/d)\). Taking the initial form on the subtorus coset \(T = \mathbf c_t^* \cdot T_0\) (where \(X_i|_T = (c_{t,i}/c_{t, i_C}) X_{i_C}|_T\) on each \(\sim_T\)-class \(C \subseteq S_{\min}(b)\)) and using linear independence of distinct characters on \(T_0\) gives, for every \(C \in S_{\min}(b)/{\sim_T}\) and every \(u \in \mathcal U_d^+\),
\[
  \sum_{a \in \mathcal U_d^+} \left(\sum_{i \in C} \frac{b_{i,a}}{c_{t,i}}\right)\sin\!\left(\frac{2\pi u a}{d}\right) \;=\; 0.
\]
By Lemma 3 (\(\det M_d \ne 0\)), this forces
\[
  \sum_{i \in C} \frac{b_{i,a}}{c_{t,i}} \;=\; 0 \qquad \forall C \in S_{\min}(b)/{\sim_T},\;\; \forall a \in \mathcal U_d^+. \tag{7}
\]
Because \(V_t^{\mathcal P^*} \subseteq D(T_0)\), \(i \sim_T j\) implies \(p_{t,i} \asymp p_{t,j}\), so \(\sim_T\) still refines the asymptotic-size partition \(\mathcal E_1 < \dots < \mathcal E_k\) of \(P_{t,d}^{\mathcal P^*}\). Filtering \(K_d := \ker_{\mathbb Q}((S_{t,d}^{\mathcal P^*})^T)\) by \(F_\alpha := \{b \in K_d : b_i = 0\ \forall i \in \mathcal E_1\cup\dots\cup\mathcal E_{\alpha-1}\}\) and noting that (7) imposes \(m_\alpha(T) n_d\) linearly independent real equations on \(\mathbb R^{\mathcal E_\alpha \times \mathcal U_d^+}\) (as all \(c_{t,i} > 0\)) gives \(\dim_{\mathbb Q}(F_\alpha/F_{\alpha+1}) = \dim_{\mathbb R}((F_\alpha/F_{\alpha+1})\otimes\mathbb R) \le (|\mathcal E_\alpha| - m_\alpha(T)) n_d\). Summing over \(\alpha\) yields (5).

For (2), \(|\operatorname{supp}(b)| \ge 3\) follows from \(W = 1\) verbatim as in [cp263/RANK_TWO_AND_RESULTANT_RIGIDITY.md](../cp263/RANK_TWO_AND_RESULTANT_RIGIDITY.md) Lemma 2. When \(S_{\min}(b) = \{i_1, i_2\}\), (7) gives \(b_{i_1, a}/c_{t,i_1} + b_{i_2, a}/c_{t,i_2} = 0\) for all \(a \in \mathcal U_d^+\); picking any \(a\) with \(b_{i_1, a} \ne 0\) forces \(\lambda = c_{t,i_2}/c_{t,i_1} = -b_{i_2, a}/b_{i_1, a} \in \mathbb Q_{>0}\) and \(b_{i_2, a} = -\lambda b_{i_1, a}\) for all \(a\). Thus \(f_{i_2} = -\lambda f_{i_1}\), and \(f_{i_1}(1/p_{t,i_1}) - \lambda f_{i_1}(1/p_{t,i_2}) = O_b(1/p_{\rm next})\). Expanding \(f_{i_1}(y) = c_1 y + O(y^2)\) with \(c_1 \ne 0\) gives \(|1/p_{t,i_1} - \lambda/p_{t,i_2}| = O_b(1/p_{t,i_1}^2) + O_b(1/p_{\rm next})\), yielding (6). \(\square\)

---

## 5. Effective small-multiplier (\(k \le 2\)) tie theorem and the \(k \ge 3\) boundary

**Corollary 5 (Effective Small-Multiplier Tie Theorem Across Arbitrary Negligible Primes).** On a connected positive-share component \(\mathcal P^*\) inside an arbitrary finite-shape stationary law (with arbitrary negligible primes \(\mathcal N_t\)), assume at every date \(t\):
1. every \(e_{t,i} + 1\) (\(i \in \mathcal P_t^*\)) is an odd prime power \(\ell^\nu\), and the positive-share \(\Phi_\ell\)-recipient sets \(Q_{t+1,\ell}^{\mathcal P^*}\) are pairwise disjoint across distinct odd primes \(\ell\) (automatic for any two-prime-power palette on \(\mathcal P^*\), including all \(\{2, 4\}\) positive-share components); and
2. whenever every \(S_{t,\ell}^{\mathcal P^*}\) is square invertible at date \(t\), the limit-minimizer \(q \in \mathcal P_{t+1}^*\) of \(b(q) u_{t+1,q}^*\) (with \(b(q) = \sqrt{2}\) if \(q \equiv 1 \pmod 3\), \(1\) otherwise) admits an integer row combination \(c^T S_{t,\ell}^{\mathcal P^*} = k \mathbf e_{\mathfrak q}^T\) with multiplier \(k \le 2\) (or more generally \(k \le 2\) for \(\ell = 3\) and \(k < \varphi(\ell)/\sqrt{2}\) for \(\ell \ge 5\); automatic whenever \(|\det S_{t,\ell}^{\mathcal P^*}| \le 2\)).

Then almost surely, on a **positive-density bi-infinite set of dates \(t\)**, for every component \(T \subseteq Z_t^{\mathcal P^*}\) there exist an odd prime \(\ell\) and distinct \(i \ne j\) in \(P_{t,\ell}^{\mathcal P^*}\) with \(i \sim_T j\) and \(p_{t,i} / p_{t,j} \to c_{t,i}/c_{t,j} \in (0, \infty)\).

*Proof.* On the shift-invariant event that at every date \(t\) some component \(T_t \subseteq Z_t^{\mathcal P^*}\) has \(m_\ell(T_t) = r_{t,\ell}^{\mathcal P^*}\) for every odd prime \(\ell\), Theorem 4(1) forces \(\ker((S_{t,\ell}^{\mathcal P^*})^T) = \{0\}\) everywhere. Summing \(r_{t,\ell}^{\mathcal P^*} \le s_{t,\ell}^{\mathcal P^*}\) over \(\ell\) gives \(|\mathcal P_t^*| \le |\mathcal P_{t+1}^*|\), so by stationarity \(|\mathcal P_t^*|\) is constant and every \(S_{t,\ell}^{\mathcal P^*}\) is square invertible.

At any date \(t\), let \(q \in Q_{t+1,\ell}^{\mathcal P^*}\) be a limit-minimizer of \(b(q) u_{t+1,q}^*\) (note that for \(\ell = 3\), since all primes in the finite shape diverge, \(3\) is absent at date \(t+1\), so every source in \(P_{t,3}^{\mathcal P^*}\) is \(\not\equiv 1 \pmod 3\) and has \(b(p) = 1\)). Applying the elementary norm bound of [cp259/OMITTED_FACTORS.md](../cp259/OMITTED_FACTORS.md) to \(W = \prod R_{p_{t,i}, a}^{c_{i,a}}\) (which is \(\ne 1\) since \(v_{\mathfrak q}(W) = k > 0\), and whose denominator ideal has norm at most \(q^k D_{\rm omit}\) with \(\log D_{\rm omit} = o(L_t)\)) yields
\[
  (4\delta)^{\varphi(\ell)}\, q^k\, D_{\rm omit} \;\ge\; 1.
\]
Taking \(\frac{1}{L_t}\log\) and passing to the limit (using \(\frac{1}{L_t}\log D_{\rm omit} \to 0\) and \(\frac{1}{L_t}\log(1/\delta) \to \min_{i \in P_{t,\ell}^{\mathcal P^*}} u_{t,i}\)) gives
\[
  u_{t+1,q}^* \;\ge\; \frac{\varphi(\ell)}{k} \min_{i \in P_{t,\ell}^{\mathcal P^*}} u_{t,i}^*.
\]
For \(\ell = 3\) (\(k \le 2\), \(b(q) = \sqrt{2}\), \(b(p) = 1\)) this gives \(z_{t+1}^* \ge (2\sqrt{2}/k) z_t^* \ge \sqrt{2} z_t^*\). For \(\ell \ge 5\) (\(b(q) \ge 1\), \(b(p) \le \sqrt{2}\)) it gives \(z_{t+1}^* \ge \frac{\ell - 1}{k\sqrt{2}} z_t^*\); for \(k \le 2\) this is \(\ge \sqrt{2} z_t^*\), and for any fixed \(k < (\ell - 1)/\sqrt{2}\) it is strictly \(> z_t^*\) (impossible along stationary paths by testing \(\lim z_{t+1}^*/z_t^* > 1\) everywhere on the invariant event, contradicting \(z_t^* \in (0, \sqrt{2}]\)). Birkhoff's ergodic theorem on the complementary event finishes the proof. \(\square\)

**Exact Diophantine boundary at \(k \ge 3\).** When \(k \ge 3\) (for \(\ell = 3, 5\)) and omitted negligible primes are present (\(D_{\rm omit} = \exp(o(L_t))\) moving with the realization), replacing Roth's theorem requires bounding \(|u \pi_q^k - \bar u \bar\pi_q^k|\) uniformly for moving algebraic integers \(u \in \mathcal O_{\mathbb Q(\zeta_\ell)}\) of small height \(h(u) = o(\log q)\). While the \(abc\) conjecture in \(\mathbb Q(\zeta_\ell)\) would rule out \(|u \pi_q^k - \bar u \bar\pi_q^k| \ll q^{k/2 - 1 - \varepsilon}\), neither ineffective Roth's theorem nor Baker's theorem yields such a bound unconditionally. Corollary 5 isolates the exact multiplier threshold \(k \le 2\) (more generally \(k < \varphi(\ell)/\sqrt{2}\)) where completely elementary norm bounds bypass Roth and handle arbitrary negligible factors.
