# Cp262. Cyclotomic torus collapse and universal asymptotic ties at arbitrary codimension

Solo paper work, independent review pending. This combines the subtorus classification of [cp260/TORUS.md](../cp260/TORUS.md) with the signed cyclotomic ideal matrices of [cp258/CYCLOTOMIC_GROWTH.md](../cp258/CYCLOTOMIC_GROWTH.md) and the split Eisenstein count of [cp255/SPLIT_RANK.md](../cp255/SPLIT_RANK.md) and [cp256/COUNT_CORRECTION.md](../cp256/COUNT_CORRECTION.md).

**No assumption** of bounded discrepancy (\(r = 1\)), integer log weights (\(l_{ti} = S u_{ti}\)), fixed width, square-invertible transfers, or codimension \(1\) (\(h \ge w - 1\)) is made. Everything holds unconditionally under the minimal hypotheses of [cp260/TORUS.md](../cp260/TORUS.md): a connected finite-shape stationary component with strictly positive normalized log shares \(s_{ti} > 0\) at every fixed date.

Three results are proved.

1. **Cyclotomic Torus Collapse (Theorem 1).** For every squarefree odd \(d \ge 3\), every date \(t\), and every irreducible component (subtorus) \(T \subseteq Z_t\), the number \(m_d(T)\) of distinct coordinate characters \(\{X_{t,i}|_T : d \mid e_{t,i}+1\}\) satisfies
   \[
     r_d - m_d(T) \ge \frac{\dim_{\mathbb Q} \ker(S_{t,d}^T)}{\varphi(d)/2} \ge (r_d - s_d)_+,
     \qquad\text{equivalently}\qquad
     m_d(T) \le \frac{\operatorname{rank}(S_{t,d})}{\varphi(d)/2} \le s_d,
   \]
   where \(r_d = |\{i : d \mid e_{t,i}+1\}|\), \(s_d\) is the number of distinct \(\Phi_d\)-recipients at date \(t+1\), and \(S_{t,d}\) is the \(r_d \frac{\varphi(d)}{2} \times s_d \frac{\varphi(d)}{2}\) signed ideal matrix. Every character equality \(X_{t,i}|_T = X_{t,j}|_T\) forces the actual asymptotic ratio tie \(p_{t,i}/p_{t,j} \to 1\).
2. **Universal Asymptotic-Tie Theorem (Corollary 2).** Whenever every \(e_{t,i}+1\) is an odd prime power and the \(\Phi_\ell\)-recipient sets are pairwise disjoint across distinct odd primes \(\ell\) (automatic for any two-prime-power palette, including all \(\{2, 4\}\) components), almost surely a positive-density bi-infinite set of dates \(t\) has distinct primes \(p_{t,i} \ne p_{t,j}\) with a common odd prime \(\ell \mid \gcd(e_{t,i}+1, e_{t,j}+1)\) satisfying \(X_{t,i}|_T = X_{t,j}|_T\) on every component \(T \subseteq Z_t\) and \(p_{t,i}/p_{t,j} \to 1\). This unconditionally strengthens [cp258/RETURN.md](../cp258/RETURN.md) §5 (which required fixed width, no row coincidences, and \(h \ge w - 1\)) to **arbitrary codimension, arbitrary varying finite width, and arbitrary singular transfers**, immediately ruling out all distinct-scale switching components such as [cp257/UNATTAINED.md](../cp257/UNATTAINED.md) §3 at any \(h\).
3. **Multi-Date Subtorus Extension and Split \(\{2, 4\}\) Quantitative Collapse (Theorem 3 & Corollary 4).** `cp260/TORUS.md` extends verbatim to any finite \(k\)-date block \(Z_{[t, t+k]}\). On any \(\{2, 4\}\) positive-share finite-shape component, splitting marked prime-packet rows \(q_i = G(p_i)\) via \(p_i - 1 - \omega\) forces at least \(\lceil W_t / 25 \rceil\) character ties among \(\{q_i\}_{i=1}^{A_t} \cup \{p_i\}_{i\text{ marked}}\) and at least \(\lceil W_t / 50 \rceil\) linearly independent persistent monomial identities of the form \(X_{q_i} = X_{q_j}\) or \(X_{q_i} = X_{q_j}^4\) (giving actual asymptotic ties \(q_i/q_j \to 1\) or \(q_i/q_j^4 \to 1\)) on at least \(1/9\) of all dates, bounding \(\dim T_t \le \frac{49}{50} W_t\) on every such surplus date.

Exact algebraic checks (including the squarefree sharpness at \(d = 9\)) are verified in [verify_cp262.py](../../experiments/cp262/verify_cp262.py) and [RESULT.json](../../experiments/cp262/RESULT.json).

---

## 1. Linear independence of cyclotomic sines

For an odd integer \(d \ge 3\), set \(\mathcal U_d^+ := \{1 \le a < d/2 : \gcd(a, d) = 1\}\) and \(n_d := |\mathcal U_d^+| = \varphi(d)/2\).

**Lemma 1.** The \(n_d\) real numbers \(\{\sin(2\pi a/d) : a \in \mathcal U_d^+\}\) are \(\mathbb Q\)-linearly independent **if and only if** \(d\) is squarefree.

*Proof.* Write \(2 i_{\mathbb C} \sin(2\pi a/d) = \zeta_d^a - \zeta_d^{-a}\). Because \(d \ge 3\) is odd, \(\mathcal U_d^+\) and \(-\mathcal U_d^+\) partition \((\mathbb Z/d\mathbb Z)^\times\). If \(d = \ell_1 \cdots \ell_k\) is a product of distinct odd primes, then \(\mathbb Q(\zeta_d) \cong \bigotimes_{j=1}^k \mathbb Q(\zeta_{\ell_j})\). For each prime \(\ell\), \(\Phi_\ell(x) = 1 + x + \cdots + x^{\ell-1}\) has degree \(\ell - 1\), so the \(\ell - 1\) primitive roots \(\{\zeta_\ell^c : 1 \le c \le \ell - 1\}\) form a \(\mathbb Q\)-basis of \(\mathbb Q(\zeta_\ell)\). By the Chinese Remainder Theorem, their tensor products—namely all \(\varphi(d)\) primitive \(d\)-th roots \(\{\zeta_d^u : u \in (\mathbb Z/d\mathbb Z)^\times\}\)—form a \(\mathbb Q\)-basis of \(\mathbb Q(\zeta_d)\). In particular \(\sum_{a \in \mathcal U_d^+} r_a (\zeta_d^a - \zeta_d^{-a}) = 0\) with \(r_a \in \mathbb Q\) forces \(r_a = 0\) for all \(a \in \mathcal U_d^+\).

Conversely, if \(\ell^2 \mid d\) for an odd prime \(\ell\), then \(\sum_{c=0}^{\ell-1} \zeta_d^{1 + c d/\ell} = 0\). Every residue \(1 + c d/\ell\) is coprime to \(d\) (since \(\ell \mid d/\ell\)), and no two are negatives modulo \(d\) (as \(2 \equiv -(c+c')d/\ell \pmod d\) would force \(\ell \mid 2\)). Taking imaginary parts gives a nontrivial \(\mathbb Q\)-linear relation among \(\{\sin(2\pi a/d) : a \in \mathcal U_d^+\}\) (e.g. at \(d=9\), \(\sin(2\pi/9) + \sin(8\pi/9) - \sin(4\pi/9) = 0\)). \(\square\)

---

## 2. Cyclotomic collapse on persistent subtori

Use the exact stationary setup and notation of [cp260/TORUS.md](../cp260/TORUS.md) §1 (with the cyclotomic orientation data of [cp258/RETURN.md](../cp258/RETURN.md) §1 recorded): a connected component of finite shapes with strictly positive normalized log shares \(s_{t,i} > 0\) at every fixed date \(t\), stabilized initial locus \(Z_t \subseteq (\mathbb C^\times)^{w_t}\) whose irreducible components \(T\) are subtori through \(\mathbf 1\) with direction space \(D(T) \supseteq V_t = (R_t^{\rm prime})^\perp\). Remember that on any fixed finite window the component is closed and every component prime \(p_{t,i}\) tends to \(\infty\) simultaneously ([cp257 §2](../cp257/STATIONARY_ERRORS.md)).

Fix a date \(t\) and a squarefree odd \(d \ge 3\). Let
\[
  P_{t,d} := \{i \in \{1,\dots,w_t\} : d \mid e_{t,i} + 1\},\qquad r_d := |P_{t,d}|,
\]
and let \(Q_{t+1, d} \subseteq \{1,\dots,w_{t+1}\}\) be the set of prime recipients dividing \(\Phi_d(p_{t,i})\) for at least one \(i \in P_{t,d}\), of size \(s_d := |Q_{t+1, d}|\). Because all primes in the component tend to \(\infty\), every \(q \in Q_{t+1, d}\) eventually satisfies \(q \nmid d\) and hence \(q \equiv 1 \pmod d\), splitting completely in \(K = \mathbb Q(\zeta_d)\) into \(n_d = \varphi(d)/2\) conjugate pairs of prime ideals, with no ramified or omitted factors. Let \(S_{t,d}\) be the \(r_d n_d \times s_d n_d\) integer signed ideal matrix whose \((i, a)\)-row records the valuations of \(R_{p_{t,i}, a} = (p_{t,i} - \zeta_d^a)/(p_{t,i} - \zeta_d^{-a})\) at one chosen prime ideal per conjugate pair above \(Q_{t+1, d}\) (as in `cp258/CYCLOTOMIC_GROWTH` §1). Put \(K_d := \ker_{\mathbb Q}(S_{t,d}^T) \subseteq \mathbb Q^{P_{t,d} \times \mathcal U_d^+}\).

For any irreducible component (subtorus) \(T \subseteq Z_t\), define the character equivalence relation \(\sim_T\) on \(P_{t,d}\) by
\[
  i \sim_T j \iff X_{t,i}|_T = X_{t,j}|_T \iff \mathbf e_i - \mathbf e_j \in D(T)^\perp,
\]
and let \(m_d(T) := |P_{t,d}/{\sim_T}|\) be the number of distinct coordinate characters on \(T\) among \(P_{t,d}\). Note that because \(V_t \subseteq D(T)\), we have \(D(T)^\perp \subseteq V_t^\perp = R_t^{\rm prime}\); hence by [cp257 §3](../cp257/STATIONARY_ERRORS.md) (1),
\[
  i \sim_T j \implies \log(p_{t,i}/p_{t,j}) \to 0 \iff p_{t,i}/p_{t,j} \to 1. \tag{1}
\]

**Theorem 1 (Cyclotomic Torus Collapse).** Almost surely, for every date \(t\), every squarefree odd \(d \ge 3\), and every irreducible component \(T \subseteq Z_t\),
\[
  r_d - m_d(T) \;\ge\; \frac{\dim_{\mathbb Q} \ker(S_{t,d}^T)}{\varphi(d)/2} \;\ge\; (r_d - s_d)_+,
  \qquad\text{equivalently}\qquad
  m_d(T) \;\le\; \frac{\operatorname{rank}(S_{t,d})}{\varphi(d)/2} \;\le\; s_d. \tag{2}
\]
In particular, if all \(e_{t,i}+1\) at date \(t\) are prime powers (so the sets \(P_{t,\ell}\) over odd primes \(\ell\) partition \(\{1,\dots,w_t\}\)), then
\[
  \dim T \;\le\; \sum_{\ell\text{ odd prime}} m_\ell(T) \;\le\; \sum_{\ell\text{ odd prime}} \frac{\operatorname{rank}(S_{t,\ell})}{(\ell-1)/2} \;\le\; \sum_{\ell\text{ odd prime}} s_{t,\ell}.
\]

*Proof.*
Take any nonzero integral vector \(b = (b_{i,a}) \in K_d \cap \mathbb Z^{P_{t,d} \times \mathcal U_d^+}\), with source support \(\operatorname{supp}(b) := \{i \in P_{t,d} : b_i \ne 0\}\). Since \(b S_{t,d} = 0\) and there are no omitted prime factors in the closed component, the algebraic integer quotient \(W := \prod_{i,a} R_{p_{t,i}, a}^{b_{i,a}}\) is a unit of \(\mathcal O_K\) with all complex absolute values \(1\), hence a root of unity. Because \(p_{t,i} \to \infty\), we have \(W \to 1\), so \(W = 1\) identically on all sufficiently late actual realizations.

Clearing denominators in \(W = 1\) and taking \(\frac{1}{2 i_{\mathbb C}}(\text{LHS} - \text{RHS})\) gives a polynomial with real algebraic coefficients vanishing identically on the exact single-date locus at date \(t\):
\[
  P_b(X) := \frac{1}{2 i_{\mathbb C}}\left(
    \prod_{b_{i,a}>0}(X_i - \zeta_d^a)^{b_{i,a}} \prod_{b_{i,a}<0}(X_i - \zeta_d^{-a})^{-b_{i,a}}
    - \prod_{b_{i,a}>0}(X_i - \zeta_d^{-a})^{b_{i,a}} \prod_{b_{i,a}<0}(X_i - \zeta_d^a)^{-b_{i,a}}
  \right).
\]
Set \(N_i := \sum_{a \in \mathcal U_d^+} |b_{i,a}|\) and \(M(X) := \prod_{i \in P_{t,d}} X_i^{N_i}\). Expanding both products:
* the leading monomial \(M(X)\) cancels (\(1 - 1 = 0\));
* choosing one constant term \(-\zeta_d^{\pm a}\) yields the pairwise distinct monomials \(M(X)/X_i\) (\(i \in \operatorname{supp}(b)\)) with exact real coefficients
  \[
    c_i(b) := -\sum_{a \in \mathcal U_d^+} b_{i,a} \sin\!\left(\frac{2\pi a}{d}\right);
  \]
* every remaining term has the form \(M(X)/(X_{i_1}\cdots X_{i_k})\) with \(k \ge 2\) and \(i_1,\dots,i_k \in \operatorname{supp}(b)\).

By Lemma 1 (using squarefreeness of \(d\)), \(c_i(b) \ne 0\) for every \(i \in \operatorname{supp}(b)\). Let \(S_{\min}(b) \subseteq \operatorname{supp}(b)\) be the minimal asymptotic-size class in \(\operatorname{supp}(b)\) (i.e. \(p_{t,i} \asymp p_{t,j}\) for \(i, j \in S_{\min}(b)\) and \(p_{t,i} = o(p_{t,k})\) for \(k \in \operatorname{supp}(b) \setminus S_{\min}(b)\)). Every \(k \ge 2\) term satisfies
\[
  \frac{M(p_t)/(p_{t,i_1}\cdots p_{t,i_k})}{M(p_t)/p_{t,i}} = \frac{p_{t,i}}{p_{t,i_1}}\cdot\frac{1}{p_{t,i_2}\cdots p_{t,i_k}} = O(1)\cdot o(1) = o(1) \qquad (i \in S_{\min}(b)),
\]
so no \(k \ge 2\) term can tie with or dominate \(S_{\min}(b)\). The exact initial form of \(P_b\) in [cp260/TORUS.md](../cp260/TORUS.md) §1–2 is therefore
\[
  \operatorname{in}(P_b)(X) = M(X) \sum_{i \in S_{\min}(b)} c_i(b) X_i^{-1}.
\]
Because \(P_b\) vanishes on the exact single-date locus (over \(\mathbb C\), by coefficient separation as in `TORUS.md` §2), \(\operatorname{in}(P_b)\) vanishes on \(Y_{[t,t]}\), hence on \(Z_t\), and hence on \(T\). Dividing by the unit \(M(X)\) gives \(\sum_{i \in S_{\min}(b)} c_i(b) X_i^{-1}|_T = 0\). By linear independence of distinct characters on the subtorus \(T\), the coefficient sum over every \(\sim_T\)-equivalence class \(C \subseteq S_{\min}(b)\) vanishes separately:
\[
  \sum_{i \in C} c_i(b) = -\sum_{a \in \mathcal U_d^+} \left(\sum_{i \in C} b_{i,a}\right) \sin\!\left(\frac{2\pi a}{d}\right) = 0.
\]
Applying Lemma 1 a second time forces
\[
  \sum_{i \in C} b_{i,a} = 0 \qquad \forall C \in S_{\min}(b)/{\sim_T},\;\; \forall a \in \mathcal U_d^+. \tag{3}
\]

Now partition \(P_{t,d}\) into its asymptotic-size classes \(\mathcal E_1 < \mathcal E_2 < \cdots < \mathcal E_k\), ordered from smallest to largest prime scale (\(p_{t,i}/p_{t,j} \to 0\) for \(i \in \mathcal E_\alpha,\ j \in \mathcal E_\beta,\ \alpha < \beta\)). By (1), \(\sim_T\) refines the partition \(\{\mathcal E_\alpha\}\), so each \(\sim_T\)-class \(C\) lies inside a single \(\mathcal E_\alpha\); let \(m_\alpha(T)\) be the number of \(\sim_T\)-classes contained in \(\mathcal E_\alpha\), so \(\sum_{\alpha=1}^k m_\alpha(T) = m_d(T)\). Filter the \(\mathbb Q\)-vector space \(K_d\) by
\[
  K_d = F_1 \supseteq F_2 \supseteq \cdots \supseteq F_k \supseteq F_{k+1} = \{0\},\qquad
  F_\alpha := \{b \in K_d : b_i = 0\ \forall i \in \mathcal E_1 \cup \cdots \cup \mathcal E_{\alpha-1}\}.
\]
The coordinate projection \(\pi_\alpha : F_\alpha/F_{\alpha+1} \hookrightarrow \mathbb Q^{\mathcal E_\alpha \times \mathcal U_d^+}\) is injective. For every nonzero \(b \in F_\alpha \setminus F_{\alpha+1}\), clearing denominators gives an integral vector with \(S_{\min}(b) = \operatorname{supp}(b) \cap \mathcal E_\alpha\), so (3) yields \(\sum_{i \in C} b_{i,a} = 0\) for every \(\sim_T\)-class \(C \subseteq \mathcal E_\alpha\) and every \(a \in \mathcal U_d^+\) (both when \(C\) meets \(S_{\min}(b)\) and trivially when it does not). These \(m_\alpha(T) n_d\) linear equations on \(\mathbb Q^{\mathcal E_\alpha \times \mathcal U_d^+}\) are linearly independent, giving
\[
  \dim_{\mathbb Q}(F_\alpha/F_{\alpha+1}) \le \big(|\mathcal E_\alpha| - m_\alpha(T)\big) n_d.
\]
Summing over \(\alpha = 1,\dots,k\) gives \(\dim_{\mathbb Q} K_d \le (r_d - m_d(T)) n_d\), which is (2). The final dimension bound follows because the distinct coordinate characters generate the character lattice of \(T\). \(\square\)

---

## 3. Universal asymptotic-tie theorem at arbitrary codimension

**Corollary 2 (Universal Asymptotic-Tie Theorem).** On a connected finite-shape positive-share stationary component, assume that at every date \(t\):
1. every \(e_{t,i} + 1\) is an odd prime power \(\ell^\nu\) (automatic whenever every \(e_{t,i}+1\) is prime, or whenever exponents lie in any set of \(\ell^\nu - 1\)), and
2. the \(\Phi_\ell\)-recipient sets \(Q_{t+1,\ell}\) are pairwise disjoint across distinct odd primes \(\ell\) (automatic whenever only two odd prime bases \(\ell_1, \ell_2\) occur across the component—in particular for all \(\{2, 4\}\) components—because a prime \(q \equiv 1 \pmod{\ell_1 \ell_2}\) cannot receive any power of \(\ell_1\) or \(\ell_2\) without forcing \(\ell_1\) or \(\ell_2\) at the next step).

Then almost surely, on a **bi-infinite set of dates of positive density**, for **every** irreducible component \(T \subseteq Z_t\), there exist an odd prime \(\ell\) and two distinct labels \(i \ne j\) in \(P_{t,\ell}\) such that
\[
  X_{t,i}|_T = X_{t,j}|_T \qquad\text{and}\qquad \frac{p_{t,i}}{p_{t,j}} \longrightarrow 1.
\]
In particular, **no** positive-share finite-shape component satisfying (1)–(2) can have pairwise distinct asymptotic scales within every \(P_{t,\ell}\) at all dates—at **any** algebraic codimension \(w_t - h\), arbitrary varying finite width \(w_t\), and arbitrary singular transfers \(M_t\).

*Proof.*
Let \(\mathcal E\) be the shift-invariant event that at every date \(t\), there exists at least one component \(T_t \subseteq Z_t\) with \(m_\ell(T_t) = r_{t,\ell}\) for every odd prime \(\ell\). Suppose \(\mathbb P(\mathcal E) > 0\) and condition on \(\mathcal E\).

By Theorem 1, at every date \(t\) and every odd prime \(\ell\), \(r_{t,\ell} - m_\ell(T_t) = 0\) forces \(\ker(S_{t,\ell}^T) = \{0\}\), hence \(r_{t,\ell} \le s_{t,\ell}\). By hypothesis (1), \(\{P_{t,\ell}\}_\ell\) partitions \(\{1,\dots,w_t\}\), and by hypothesis (2), \(\{Q_{t+1,\ell}\}_\ell\) are pairwise disjoint subsets of \(\{1,\dots,w_{t+1}\}\). Summing over \(\ell\) yields
\[
  w_t = \sum_\ell r_{t,\ell} \le \sum_\ell s_{t,\ell} \le w_{t+1}.
\]
By stationarity of the finite integer \(w_t\), equality \(w_t = w_{t+1}\) holds almost surely at every date \(t\). Therefore \(r_{t,\ell} = s_{t,\ell}\) for every \(\ell\), \(\bigsqcup_\ell Q_{t+1,\ell} = \{1,\dots,w_{t+1}\}\), and every matrix \(S_{t,\ell}\) is **square invertible**.

Consequently, at every date \(t\), every recipient \(q\) at date \(t+1\) belongs to a unique \(Q_{t+1,\ell}\) and admits a cyclotomic certificate (1) of [cp258/CYCLOTOMIC_GROWTH.md](../cp258/CYCLOTOMIC_GROWTH.md) with finite \(d=\ell, k, B\) (and for \(\ell = 3\), since all component primes diverge, \(3\) is absent at date \(t+1\), so no source in \(P_{t,3}\) is \(1 \bmod 3\)). By `cp258/CYCLOTOMIC_GROWTH` §4, the limiting weighted minimum \(z_t = \lim Z_t/L_t \in (0, \sqrt{2}]\) satisfies \(z_{t+1} \ge \sqrt{2}\, z_t\) at every date \(t\), contradicting stationarity.

Thus \(\mathbb P(\mathcal E) = 0\). On the complementary probability-\(1\) event, the event \(G_t := \{\forall T \subseteq Z_t,\ \exists \ell,\ \exists i\ne j\in P_{t,\ell},\ X_{t,i}|_T = X_{t,j}|_T\}\) occurs at some date, hence has positive probability at \(t=0\) by stationarity and occurs on a positive-density bi-infinite set of dates by Birkhoff's ergodic theorem (applied to the bounded indicator \(\mathbf 1_{G_t}\)). By (1), \(X_{t,i}|_T = X_{t,j}|_T\) forces \(p_{t,i}/p_{t,j} \to 1\). \(\square\)

*Remark.* Corollary 2 removes all three structural bottlenecks of [cp258/RETURN.md](../cp258/RETURN.md) §5 (fixed width, no row coincidences, and \(h \ge w - 1\)). For example, the distinct-scale switching architecture of [cp257/UNATTAINED.md](../cp257/UNATTAINED.md) §3 is now excluded unconditionally at every codimension \(h\), without assuming nonsingularity.

---

## 4. Multi-date subtorus extension and quantitative split \(\{2, 4\}\) collapse

### 4.1. Multi-date block subtori

For any fixed integer \(k \ge 0\) and \(v \ge t+k\), define
\[
  Z_{[t, t+k], v} := \overline{\operatorname{pr}_{[t, t+k]}\big(Y^1_{[t, v]}\big)} \subseteq (\mathbb C^\times)^{w_t + \cdots + w_{t+k}}.
\]
By Noetherianity these sets stabilize for large \(v\) at a nonempty closed subset \(Z_{[t, t+k]}\). Let \(V_{[t, t+k]} := (R_{[t, t+k]}^{\rm prime})^\perp\) be the real annihilator of the rational bounded-log relations across the block \([t, t+k]\).

**Theorem 3 (Multi-date subtorus classification).** Almost surely, every irreducible component \(T\) of \(Z_{[t, t+k]}\) is a subtorus containing \(\mathbf 1\) with \(V_{[t, t+k]} \subseteq D(T)\), and the projection \(\operatorname{pr}_{t+k} : T \to T_{t+k} := \operatorname{pr}_{t+k}(T) \subseteq Z_{t+k}\) is a finite surjection of subtori of equal dimension \(\dim T = \dim T_{t+k} \ge h + \rho - \min_j w_j\).

*Proof.*
The proof of [cp260/TORUS.md](../cp260/TORUS.md) §3–4 transfers verbatim to the block \([t, t+k]\). Specifically:
* Every initial form on \([t, v]\) is homogeneous for the subtorus with direction \(V_{[t, t+k]}\), which therefore leaves \(T\) invariant and is contained in \(T\). Since \(L_s - L_t \to 0\) for \(s \in [t, t+k]\), the block weight vector \(u_{[t, t+k]} = (u_t,\dots,u_{t+k})\) lies in \(V_{[t, t+k]}\), separating Laurent identities on \(T\) by \(u_{[t, t+k]}\)-weight.
* On \(Y^1_{[t, v]}\), iterating `TORUS.md` (2) expresses every coordinate \(X_{s,i}\) (\(s \in [t, t+k]\)) as a fractional monomial in \(X_v\) with exponent row \(A[s, v]_{i,*}\). Let \(\mathbf A_{[t, t+k], v}\) be the vertical stack of \(A[s, v]\) for \(s = t,\dots,t+k\). Along any recurrent sequence of dates \(v \to \infty\) with fixed terminal single-date initial ideal, width, exponent list, and \(\min_j s_{v,j} \ge 1/m\), applying `cp258/RETURN §2` (13) to each of the \(k+1\) fixed dates \(s \in [t, t+k]\) simultaneously gives \(\mathbf A_{[t, t+k], v} \to u_{[t, t+k]} e_v^T\). Hence for any two exponent rows \(b_1, b_2\) of equal \(u_{[t, t+k]}\)-weight, \((b_1 - b_2)\mathbf A_{[t, t+k], v} \to 0\). The Kummer and discrete-valuation argument of `TORUS.md` §4 then applies verbatim to prove linear independence of distinct monomial functions on \(T\), so \(T\) is a subtorus.
* Finally, `TORUS.md` (2) expresses every coordinate at dates \(t,\dots,t+k-1\) as a fractional monomial in \(X_{t+k}\), so \(\operatorname{pr}_{t+k} : T \to T_{t+k}\) is finite (preserving dimension), and \(\operatorname{rank} \mathbf A_{[t, t+k], v} = \operatorname{rank} A[t+k, v] = \rho\) for large \(v\), giving \(\dim T \ge h + \rho - \min_j w_j\) as in `TORUS.md` §3. \(\square\)

### 4.2. Quantitative split collapse for \(\{2, 4\}\) components

Restrict now to a connected finite-shape positive-share stationary component with all exponents in \(\{2, 4\}\). At each date \(t\), let \(A_t\) and \(B_t\) be the numbers of quadratic (\(e=2\)) and quartic (\(e=4\)) primes, \(W_t = A_t + B_t\), \(V_{t-1}\) the number of **marked** quadratic primes \(q_i\) at date \(t\) that are prime quartic outputs \(q_i = G(p_i)\) of a quartic prime \(p_i\) at date \(t-1\) (\(G(X) = X^4+X^3+X^2+X+1\)), \(R_t = A_t + V_{t-1}\), and \(Z_t = R_t + \frac{5}{4} B_t \in [W_t, 2W_t]\), as in [cp255/SPLIT_RANK.md](../cp255/SPLIT_RANK.md) §2. Call date \(t\) a **surplus date** if \(R_t - B_{t+1} \ge Z_t / 25\).

**Corollary 4 (Quantitative Split \(\{2, 4\}\) Torus Collapse).** On any \(\{2, 4\}\) connected finite-shape positive-share stationary component:
1. Almost surely the set of surplus dates has limiting density at least \(1/9\).
2. At every date \(t\) and for every irreducible component \(T \subseteq Z_{[t-1, t]}\), let \(\mathcal S_t := \{X_{t,i} : e_{t,i}=2\} \cup \{X_{t-1,\pi(i)} : i\text{ marked}\}\) (size \(R_t\)) and let \(m_{\rm split}(T)\) be the number of distinct characters on \(T\) among \(\mathcal S_t\). Then
   \[
     R_t - m_{\rm split}(T) \;\ge\; (R_t - B_{t+1})_+,
   \]
   and the projection \(T_{\rm quad} := \operatorname{pr}_{\rm quad}(T) \subseteq (\mathbb C^\times)^{A_t}\) onto the \(A_t\) quadratic coordinates at date \(t\) satisfies
   \[
     \operatorname{codim}_{(\mathbb C^\times)^{A_t}}(T_{\rm quad}) = A_t - \dim T_{\rm quad}
     \;\ge\; \frac{1}{2}\big(R_t - m_{\rm split}(T)\big)
     \;\ge\; \frac{1}{2}(R_t - B_{t+1})_+. \tag{4}
   \]
3. In particular, at every surplus date \(t\) (density \(\ge 1/9\) a.s.) and every component \(T \subseteq Z_{[t-1, t]}\), its date-\(t\) projection \(T_t = \operatorname{pr}_t(T) \subseteq Z_t\) obeys at least \(\lceil W_t / 50 \rceil\) linearly independent monomial identities of the form \(X_{q_i} = X_{q_j}\) or \(X_{q_i} = X_{q_j}^4\) (forcing at least \(\lceil W_t / 50 \rceil\) independent actual asymptotic ties \(q_i/q_j \to 1\) or \(q_i/q_j^4 \to 1\)), and
   \[
     h + \rho - \min_j w_j \;\le\; \dim T_t \;\le\; \frac{49}{50} W_t.
   \]

*Proof.*
For (1), because all component primes diverge, every fixed window satisfies the small-prime cutoff of `cp255 §2`. Put \(P_t = R_t + \frac{49}{40} B_t \in [W_t, 2W_t]\), \(u = \log(117/100)\), \(v = \log(160/49)\) as in [cp256/COUNT_CORRECTION.md](../cp256/COUNT_CORRECTION.md). Every nonsurplus step satisfies \(\log(P_{t+1}/P_t) \ge u\), and every surplus step satisfies \(\log(P_{t+1}/P_t) \ge -v\). Summing over \([0, N-1]\) with \(s_N\) surplus dates gives \((N - s_N) u - s_N v \le \log(P_N/P_0)\). Almost surely \(P_N = P_0\) along an unbounded sequence of \(N\) by Poincaré recurrence for the finite integer \(P_t\), giving \(s_N/N \ge u/(u+v) > 1/9\) along that sequence. By Birkhoff's ergodic theorem on the bounded indicator \(\mathbf 1_{\text{surplus}}(t)\), the limiting density exists and is at least \(u/(u+v) > 1/9\) almost surely (with no moment assumption on \(W_t\)).

For (2), let \(S_{\rm split} = \binom{V}{W}\) be the \(R_t \times B_{t+1}\) signed Eisenstein matrix whose top \(A_t\) rows record the valuations of \((q_i - \omega)/(q_i - \bar\omega)\) and whose bottom \(V_{t-1}\) rows record the valuations of \((p_i - 1 - \omega)/(p_i - 1 - \bar\omega)\) for marked \(q_i = G(p_i)\) (since \(p_i - 1 - \omega \mid G(p_i) - \omega = q_i - \omega\) in \(\mathbb Z[\omega]\), as in `cp255 §2`, this is unimodularly equivalent to `cp255`'s split matrix). Every integral vector \((a, b) \in \ker_{\mathbb Z}(S_{\rm split}^T)\) gives
\[
  \prod_{i=1}^{A_t}\left(\frac{q_i - \omega}{q_i - \bar\omega}\right)^{a_i}
  \prod_{i\text{ marked}}\left(\frac{p_i - 1 - \omega}{p_i - 1 - \bar\omega}\right)^{b_i} = 1
\]
on all late realizations. Clearing denominators and taking \(\frac{1}{2 i_{\mathbb C}}(\text{LHS}-\text{RHS})\) yields a polynomial \(P_{a,b}\) in the \(R_t\) distinct coordinates \(\mathcal S_t\) of the 2-date torus \((\mathbb C^\times)^{w_{t-1}+w_t}\). Crucially, the constant shift \(-1\) in \((X - 1 - \omega)\) cancels identically at the subleading order:
\[
  \frac{1}{2 i_{\mathbb C}}\big(-(1 + \omega) - (-(1 + \bar\omega))\big) = -\frac{\sqrt{3}}{2} = \frac{1}{2 i_{\mathbb C}}(-\omega - (-\bar\omega)).
\]
Every term choosing at least two non-variable pieces is strictly \(o(1)\) relative to the minimal asymptotic-size class in \(\operatorname{supp}(a, b)\). Because \(V_{[t-1, t]} \subseteq D(T)\) (Theorem 3), \(\sim_T\) on \(\mathcal S_t\) refines asymptotic-size equivalence; applying the exact filtration argument of Theorem 1 to \(\ker_{\mathbb Q}(S_{\rm split}^T)\) gives \(R_t - m_{\rm split}(T) \ge \dim_{\mathbb Q}\ker(S_{\rm split}^T) \ge (R_t - B_{t+1})_+\).

To translate this into codimension on \(T_{\rm quad} \subseteq (\mathbb C^\times)^{A_t}\), let \(Q := \{X_{q_i}|_T : 1\le i\le A_t\}\) (size \(m_q\)), \(Q_{\rm mk} := \{X_{q_i}|_T : i\text{ marked}\}\) (size \(m_{\rm mk}\)), and \(P_{\rm mk} := \{X_{p_i}|_T : i\text{ marked}\}\). Since \(q_i = G(p_i) = p_i^4 + \cdots + 1\) holds on the exact 2-date locus, its initial equation \(X_{q_i}|_T = (X_{p_i}|_T)^4\) holds on \(T\). Because the character group \(X^*(T)\) of a connected subtorus is torsion-free, the map \(\chi \mapsto \chi^4\) is a bijection from \(P_{\rm mk}\) onto \(Q_{\rm mk}\), so \(|P_{\rm mk}| = m_{\rm mk}\). Putting \(m_{\rm ov} := |Q \cap P_{\rm mk}|\), inclusion-exclusion gives \(m_{\rm split}(T) = m_q + m_{\rm mk} - m_{\rm ov}\). Since \(Q_{\rm mk} \subseteq Q\), the collisions among marked quadratics are a subset of all quadratic collisions: \(V_{t-1} - m_{\rm mk} \le A_t - m_q\). Hence
\[
  R_t - m_{\rm split}(T) = (A_t - m_q) + (V_{t-1} - m_{\rm mk}) + m_{\rm ov}
  \le 2(A_t - m_q) + m_{\rm ov} \le 2\big((A_t - m_q) + m_{\rm ov}\big).
\]
Consider the directed graph on vertex set \(Q\) with directed edges \((\chi, \chi^4)\) for each \(\chi \in Q \cap P_{\rm mk}\) (since \(\chi \in P_{\rm mk}\) implies \(\chi^4 \in Q_{\rm mk} \subseteq Q\)). Because \(\chi \mapsto \chi^4\) is injective and multiplies the strictly positive weight \(\langle \chi, u_{[t-1, t]}\rangle\) by \(4\), every vertex has in-degree and out-degree at most \(1\) and there are no cycles. The graph is therefore a disjoint union of directed paths with \(m_{\rm ov}\) edges and \(m_q - m_{\rm ov}\) connected components. Choosing one base character at the start of each path generates all of \(Q\) via powers of \(4\), so \(\dim T_{\rm quad} = \operatorname{rank}\langle Q\rangle \le m_q - m_{\rm ov}\). Consequently,
\[
  A_t - \dim T_{\rm quad} \ge (A_t - m_q) + m_{\rm ov} \ge \frac{1}{2}\big(R_t - m_{\rm split}(T)\big) \ge \frac{1}{2}(R_t - B_{t+1})_+,
\]
which is (4). Note that the \((A_t - m_q)\) character collisions yield equations \(X_{q_i} = X_{q_j}\) and the \(m_{\rm ov}\) edges yield independent equations \(X_{q_i} = X_{q_j}^4\) on \(T_{\rm quad}\), which pull back to actual asymptotic ties \(q_i/q_j \to 1\) and \(q_i/q_j^4 \to 1\) since \(V_t \subseteq D(T_t)\).

Finally, at a surplus date, \(R_t - B_{t+1} \ge Z_t/25 \ge W_t/25\), so (4) gives \(A_t - \dim T_{\rm quad} \ge W_t/50\) and \(\dim T_t \le \dim T_{\rm quad} + B_t \le A_t + B_t - W_t/50 = \frac{49}{50} W_t\), while Theorem 3 gives \(\dim T_t = \dim T \ge h + \rho - \min_j w_j\). \(\square\)

---

## 5. Next structural openings

Corollary 2 and Corollary 4 turn the purely local equation counts of `cp255` and `cp258` into **global future-persistent monomial equalities** on \(Z_t\) at arbitrary codimension and with arbitrary singular transfers:

1. **Pulling back character ties along \(A[t, v]\) and higher-order initial forms.** Every tie \(X_{t,i}|_T = X_{t,j}|_T\) forces \((\mathbf e_i - \mathbf e_j) A[t, v] \in D(T_v)^\perp\) for all \(v \ge t\), and gives exact actual closeness \(p_{t,i}/p_{t,j} \to 1\). Combining this with next-order (\(O(1/p)\)) expansions of \(P_b\) or with shared-supplier bounds (`cp243/CAPACITY`, `cp253`) is a direct route to closing positive-share finite-shape \(\{2, 4\}\) components.
2. **Unbounded width.** Theorems 1–3 and Corollaries 2 and 4 still live inside finite-shape positive-share stationary components. Achieving unconditional exponential growth for Erdős #410 also requires ruling out unbounded-width / diffuse regimes where no finite shape persists.
