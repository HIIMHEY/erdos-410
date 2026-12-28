# Verified Solver Repairs for Independent Audit Findings (`cp227`–`cp230`)

This note provides self-contained, exact-rational-verified Solver repairs for every finding recorded in the independent Verifier audit REVIEW_REPORT.md (local archive) covering sealed checkpoints `cp227`–`cp230`. All sealed files `cp001`–`cp230` are preserved byte-identically; repairs are credited here in `cp231` and verified in replay.py (local archive) / RESULT.json (local archive).

---

## 1. Repair of FG-1: Orientation Condition $p^{e+1} > q^{e'+1}$ vs $H_p > H_q$ in `CP229.sharpSquarePartCancel`

`CP229.sharpSquarePartCancel` (CP229.lean (local archive) L212) strictly requires `order : q ^ f < p ^ d`, i.e. $(1 + 1/e') H_q < (1 + 1/e) H_p$. Whenever $e > e'$ and $H_p \ge H_q$ lies in the narrow band $H_p / H_q \in [1, \frac{1 + 1/e'}{1 + 1/e})$, we have $p^{e+1} < q^{e'+1}$, so `CP229.sharpSquarePartCancel` applies only in the **reversed orientation** $(q, d = e'+1; p, f = e+1)$.

### 1.1 Explicit refutation of standalone maximal-height `(8, 4)` and `(12, 2)` claims
The standalone statements in cp229 HALF_OVERLAP §3 (local archive) (Claims 2–3) and cp230 COMPLETE_EXCLUSION §1 (local archive) (L39) are **FALSE** as stated for maximal row height $H_p \ge H_q$, as certified in RESULT.json (local archive):
* **Counterexample A (`(8, 4)` maximal height, even at $\eta = 1/500, k = 1000, P = 0$):** $e = 8, e' = 4$, $H_p = (1 + 10^{-6}) H > H = H_q$, $U_9(p) = D_1 D_2 w_p^2$, $U_5(q) = D_1 D_2^2$ with $\log D_1 = 0.496 H$, $\log D_2 = 0.252 H$, $D = D_1 D_2$ ($\log D = 0.748 H$), $S_p = 1$, $S_q = D_2$. Both rows pass Mark 3; $\log(p^9) < \log(q^5)$; in the reversed orientation $(q, 5; p, 9)$, $\mathrm{LHS}/1001 - \mathrm{RHS}/1001 = +0.00925 H > 0$ (escapes `CP229.sharpSquarePartCancel` and `CP229.sharpCofactorCancel`).
* **Counterexample B (`(12, 2)` maximal height, even with $S_p = S_q = 1$):** $e = 12, e' = 2$, $H_p = (1 + 10^{-6}) H > H = H_q$, $U_{13}(p) = D w_p^2$, $U_3(q) = D w_q^2$ with $\log D = 0.90 H$. Both rows pass Mark 3; $\log(p^{13}) < \log(q^3)$; in the reversed orientation $(q, 3; p, 13)$, $\mathrm{LHS}/1001 - \mathrm{RHS}/1001 = +0.37003 H > 0$ (escapes).

**Corrected statements (valid):** The standalone `(8, 4)` and `(12, 2)` caps of cp229 HALF_OVERLAP §3 (local archive) hold strictly for the **maximal prime-power row** ($p^{e+1} > q^{e'+1}$, where $e \ge e'$ forces $H_p > H_q$ and $t = H_q / H_p < (1 + 1/e)/(1 + 1/e') < 1$).

### 1.2 Complete repair of the `$E = 6$` single-group cap (`cp229/HALF_OVERLAP.md` §3 Claim 1)
Let $p^e, q^{e'} \parallel a_i$ be two distinct rows in the same $Y$-coverage group with $e, e' \ge 6$ and $H_p \ge H_q$ (at $\eta = 0.005, k = 1000, H_q \ge \max(M, 1000 P)$, or $Y_1$-rough at $\eta = 0.002, k = 1000, P = 0$):
* If $p^{e+1} > q^{e'+1}$ (which always holds when $e \le e'$), the forward-orientation bound of cp229 HALF_OVERLAP §3 (local archive) applies verbatim (margin $+0.0196 H_p$ general, $+0.0472 H_p$ $Y_1$-rough).
* If $p^{e+1} < q^{e'+1}$, then necessarily $e > e' \ge 6$ (hence $e \ge 8, e' \ge 6$) and $u := H_p / H_q \ge 1$. Apply `CP229.sharpSquarePartCancel` in the **reversed orientation** $(q, d = e'+1; p, f = e+1)$ with $D = D_i$. Since $2\log D - \log S_q - \log S_p \ge \log D_{\mathrm{odd}, q} + \log D_{\mathrm{odd}, p} - 2 P \ge y_{e'} H_q + y_e H_p - 4 P$, dropping the positive $\frac{2}{k+1}\log D$ term yields a contradiction whenever
  \[
    (y_e + B_e) u + (y_{e'} - A_{e'}) - 4 P / H_q > 0,
  \]
  where $A_{e'} = \frac{e'+4}{e'} + \frac{2(e'+1)}{(k+1)e'}$ and $B_e = \frac{e-2}{e} - \frac{2(e+1)}{(k+1)e}$. Because $y_e + B_e > 0$ increases with $e$, $y_{e'} - A_{e'}$ increases with $e'$, and $u \ge 1$, the minimum occurs at $(e', e, u) = (6, 8, 1)$, giving exact margins (RESULT.json (local archive)):
  * **General ($\eta = 0.005, k = 1000, P \le 10^{-3} H_q$):** $\ge +0.46542 H_q > 0$;
  * **$Y_1$-rough ($\eta = 0.002, k = 1000, P = 0$):** $\ge +0.48342 H_q > 0$.

Thus the single-group exponent cap **$E = 6$ ($k_6(t) \le 1$)** is unconditionally restored in both orientations (and cp229 COLLAPSE (local archive) stands intact).

### 1.3 Complete repair of `cp230` Theorem 1 and Corollaries 2–3
Every use of `(8, 4)` or `CP229.sharpSquarePartCancel` in cp230 COMPLETE_EXCLUSION (local archive) is repaired as follows (all verified in exact rational arithmetic in RESULT.json (local archive)):
1. **Delete the standalone maximal-height `(8, 4)` bullet in §1 (L39).**
2. **Subcase D1 Item 2 (L138):** For $a_{t-1} = R_0^4 q_0^{f_0}$ ($f_0 \ge 8$) with $U_{f_0+1}(q_0) = U_5(R_0) \cdot s^2$ ($D = U_5(R_0)$, $S_p = S_q = 1$, $\log D > H(R_0)$, $H(q_0) > H(R_0)$):
   * If $q_0^{f_0+1} > R_0^5$, apply `CP229.sharpSquarePartCancel` in forward orientation $(q_0, f_0+1; R_0, 5)$ (valid maximal-power `(8, 4)` cap).
   * If $q_0^{f_0+1} < R_0^5$, apply `CP229.sharpSquarePartCancel` in **reversed orientation** $(R_0, 5; q_0, f_0+1)$ with $D = U_5(R_0), S_p = S_q = 1, w_p = 1, w_q = s$: since $\log D > H(R_0)$, the $2\log D$ term cancels $2 H(R_0)$ on the LHS, leaving
     \[
       \frac{10}{4004} H(R_0) \le \left(\frac{f_0 - 2}{f_0} - \frac{2(f_0 + 1)}{1001 f_0}\right) H(q_0).
     \]
     Since $0.002498 H(R_0) < 0.74775 H(q_0)$ (for all $f_0 \ge 8$ and $H(q_0) > H(R_0)$), `CP229.sharpSquarePartCancel` fires with a $300\times$ margin.
3. **Subcase D2 Step 1 (L162 & `cp230/replay.py` L106):** Drop the `(8, 4)` restriction $r \ge f/4$ completely! Running exhaustive rational enumeration over all $f \in \{6, 8, 10, 12, 14\}$ with $r_{\mathrm{lo}} = c(f)f/4 - 10^{-4}$ and $r_{\mathrm{hi}} = f/(4 c(4)) + 10^{-4}$ confirms that **the exact same 4 transitions into $R_1^4 q_1^f$** (plus the 1 transition into $R_1^4 R_2^4$) survive, with identical bounds.
4. **Subcase D2 Step 3 (L186–196, regime $(e_1 \ge 6, e_2 = 4)$):** Here $D = U_2$, $S_p = S_q = 1$, $\log D > H_2$, $H_1 > H_2$.
   * If $p_1^{e_1+1} > p_2^5$, eq. (5) holds as written ($0.59962 > 0.51897$).
   * If $p_1^{e_1+1} < p_2^5$, apply `CP229.sharpSquarePartCancel` in **reversed orientation** $(p_2, 5; p_1, e_1+1)$: again $\log D > H_2$ cancels $2 H_2$, leaving $\frac{10}{4004} H_2 = 0.002498 H_2 < 0.66434 H_1 \le \big(\frac{e_1-2}{e_1} - \frac{2(e_1+1)}{1001 e_1}\big) H_1$, which fires since $e_1 \ge 6$ and $H_1 > H_2$.
   *(Note: every case with $e_1 = 4 \le e_2$ automatically satisfies $p_1^5 > p_2^{e_2+1}$ from $H_1 > H_2$.)*

---

## 2. Repairs of FG-2, FG-3, FG-4, and Minor Issues M1–M9

* **FG-2 (`cp230/COMPLETE_EXCLUSION.md` L23 & Lemma E L209):** Replace `Y_1 > exp(M/2)` by **`Y_1 > exp(50 M)`**. Because $\omega(a_1) \ge 2$, this gives $L = \log a_1 \ge 4\log Y_1 > 200 M$, hence $0.01 L > 2 M > M \ge 1000$, validating Lemma E's invocation of `cp227/ZEROSLOPE` Theorem 1. Corollaries 2–3 are unaffected since $Y_1(Y, M)$ remains a fixed constant.
* **FG-3 (`cp227/ZEROSLOPE.md` L48 positive-slope remark):** Replace `lower Banach density >= 1/4` by **`lower Banach density >= 1/5`**, formally certified by `CP231.disjointBlockDensity` at $W = 5$ (CP231.lean (local archive)). The zero-slope lower time density $\ge 1/4$ is unaffected and confirmed sound.
* **FG-4 (`cp228/CORE_GAIN.md` §3 width-3 period-2 barrier):** The mod-7 obstruction killing `(2, 2, \ell-1) \leftrightarrow (4, 4, 6)` (and the analogous mod-19 obstruction for `(4, 4, 18)`) is formally verified as `CP231.mod7Mod19BarrierObstruction` in CP231.lean (local archive), and replaced by the fully verified $Y$-rough `(2, 2, 1608) \leftrightarrow (4, 4, 12)` barrier in [BARRIER_AND_SLOPE.md](BARRIER_AND_SLOPE.md) §1 (fixing M5 simultaneously by checking all 6 pairwise ratios).
* **Minor issues M1–M9:**
  * **M1 (`cp227/OVERLAP.md` L132):** $H \ge \max(M, 1000 P)$ guarantees $\log z > 0.79 M$ (or take $H \ge \max(2M, 1000 P)$ for $\log z \ge M$).
  * **M2 (`cp227/MULTICLASS.md` L52–56):** In the $r = 2$ toy model, take $P \equiv 1 \pmod 3$, $F(P) = 3 t_1 Z^2$, and $w_1$ odd so $v_{q_1}(a_2) = v_3(a_2) = w_1 + 1$ is even.
  * **M3 (`cp227/ZEROSLOPE.md` L72, L89):** State $\Pr(v > 0, v' = 0) \ge 0.96 \Pr(v > 0)$ (valid even when $\Pr(v > 0) = 0$).
  * **M4 (`cp227/CONDITIONAL.md` L11, L48, L58):** Record $Y$-dependence of $M$ at L11; clarify $f \le c\ell^8/(\log\ell)^{13}$ grows with $\ell$ at L48; replace the signed product at L58 with the exact 16-subgroup inclusion-exclusion $(1_{A_1}-1_{B_1}-1_{C_1}+1_{\{1\bmod q_1^2\}})(1_{A_2}-1_{B_2}-1_{C_2}+1_{\{1\bmod q_2^2\}})$.
  * **M6 (`cp229/HALF_OVERLAP.md` L35–39, L42/L59):** Cor 1 upper endpoint is $(1/2+\varepsilon)/(1-\varepsilon)$ (assuming $H_1, H_2 \le H_3$); harmonize `1000 P` at L42/L59.
  * **M7 (`cp229/HALF_CORE.md` L35):** Cofactor threshold is `< 1/2 + 0.12 eps` (verified in RESULT.json (local archive) for $\varepsilon \in \{10^{-1}, 10^{-2}, 10^{-3}\}$, still far below `1/2 + 0.8 eps`).
  * **M8 (`cp230/COMPLETE_EXCLUSION.md` L64):** In Claim 0, $a_j = 2$ is excluded by Bennett–Levin nonsquareness ($3 \nmid a_t \implies U_j = q^{a_j}$ has $a_j$ odd), so $a_j \le 1/0.496 = 2.016 \implies a_j = 1$.
  * **M9 (`cp230/COMPLETE_EXCLUSION.md` L151, L174):** At L151, integer $a_j \ge 3$ with $a_j < 0.0082 f + 2.02$ forces $f \ge 120$ (ruling out $f = 4$ directly); at L174, include log-drift slack $h_3 \le 0.25 + 10^{-6}$, $Q_t \ge (0.75 - 10^{-6})\log a_t$ (all margins exceed $1.7 \times 10^{-3} > 1000\times$ slack).
