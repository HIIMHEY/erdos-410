# CP348 · Independent Paper Audit of CP252–CP258 and Post-CP238 Audit Coverage Reconciliation

Gemini, solo verifier mode. Scope is:

1. All **25 sealed claims** in **CP252–CP258** (`cp252.json`–`cp258.json`), an older Codex solver block that had no complete independent audit record;
2. The **2 remaining uncovered sealed post-CP238 claims** identified during full ledger reconciliation: `E410-cp239-residence` (`cp239_draft/RESIDENCE.md`) and `E410-cp259-comparison` (`cp259/COMPARISON.md`, skipped by `cp261`);
3. Full post-CP238 audit coverage reconciliation across **CP239–CP345**, separating sealed claims, prior audit records (`cp245, cp251, cp261, cp268, cp272, cp275, cp279, cp284, cp289, cp292, cp295, cp301, cp309, cp322`), our companion audits `cp346` (CP323–CP330) and `cp347` (CP331–CP345), unsealed submissions (`cp294`, `cp308`), and unsealed drafts / exploratory probes (`cp239_draft`, `cp259/MOVING_LAGS.md`, `cp261_draft`, `cp308` late exploratory outputs preserved at `cp322`, `cp333_draft`, `cp341_draft`).

All original sealed files, scripts, receipts, frozen targets, and the protected CP238 proof remain untouched verbatim. All 27 source SHA-256 digests were verified and all 6 supplied scripts in CP252–CP256 were replayed from disposable copies with exit code `0` and byte-for-byte JSON agreement, supplemented by independent zero-import exact checks in [independent_audit.py](../../experiments/cp348_audit/independent_audit.py) ([INDEPENDENT.json](../../experiments/cp348_audit/INDEPENDENT.json)).

The frozen target asks for $L_T/T \to \infty$ on every fixed seed $n > 1$ ($a_{t+1} = \sigma(a_t)$, $L_t = \log a_t$). A positive lower exponential rate is $\liminf L_T/T > 0$. Both remain **OPEN**. CP238 retains protected Comparator acceptance for uniform superpolynomial growth. [Frozen target](../../../reference/410.lean) · [Target wrappers](../../Research410/Targets.lean) · [CP238 receipt](../../../HANDOVER.md#cp238-uniform-superpolynomial-growth)

---

## 1. Claim Dispositions (CP252–CP258 and Uncovered Older Claims)

**Pass** means paper-checked within the recorded premises. **Qualified** retains the stated result while identifying a dependency or presentation defect. **Fail** identifies an unsupported mathematical step in the submitted proof (whether or not a separate later checkpoint supplies a valid repair).

| CP | Claim ID | Verdict and scope |
|---|---|---|
| [252](../checkpoints/cp252.json) | `E410-cp252-quartic` | **Pass.** Exact order-5 cyclic unit-group cases ($j \in \{1,2,3,4\}$) give $\max(xy, x^3) > 2m$ and $m < 3xy$ unconditionally. |
| 252 | `E410-cp252-switch` | **Pass.** Linear simplex margins $> 2/5$, total 3-step error $< 9\log 2$, $25 \nmid G(p) \implies q_{3,3} \ge 11$, and oddness of $R_1, R_2$ rule out $B_a A B_b A$ unconditionally. |
| 252 | `E410-cp252-switch2` | **Pass.** $5 \nmid U_{12}(r)$ forces $q_1, q_2 \equiv 1 \pmod 5$, yielding $s^8 \equiv 2 \pmod 5$ via left kernel $(3,-1) \bmod 4$; real switching control also verified. |
| 252 | `E410-cp252-products` | **Pass.** Symmetric convex orthant-simplex body volume $\binom{2r}{r} M^r / (r! \prod l_i)$ + Minkowski on index-$\le D$ lattice and $b$-subset pigeonhole bound both verify. |
| [253](../checkpoints/cp253.json) | `E410-cp253-independence` | **Pass.** Roth-based angle separation (1) ($\gcd(A,B) \mid 2$ preserves denominator order $\sqrt{q}$), $X_i \equiv \sqrt{-3} \pmod{\pi_b}$, and $b \mid E^2 + 3A^2$ obstruction (including zero-sum coefficients up to $R^{\delta+o(1)}$, $\delta < 1/2$) all verify. |
| 253 | `E410-cp253-cuts` | **Pass.** Shared-edge relative sign opposition, colour-1 triangle sum $3e_{d_1}$, $\mathbb{F}_2$ rank $\ge 5$ on all $\le 2$ deletions except $\{1,6\}, \{2,4\}$, and two-path span exclusion for $\{1,6\}, \{2,4\}$ all verify. |
| 253 | `E410-cp253-residence` | **Pass.** Slot double-sum dispersion $\sum D_t/s \le 4 L_N$, edge-difference bound $\le D_t + g_t$, connectivity of all $\le 2$-cut patterns, and prime-count threshold $2 s^{1/2}$ give $O_\eta((1+L_N)/\log(2+s))$. |
| [254](../checkpoints/cp254.json) | `E410-cp254-strip` | **Pass.** Fourier leading-mode decay $|\lambda(\theta)| \le e^{-c\theta^2}$, uniform-in-$M$ ring integral/sum bound $J(P^l x) \ll (1+l)^{-3/2}\|x\|_1$, 4th-moment martingale bound $J(P^l x) \le \epsilon_l G(x)$, nonlinear separation $e^{-X} \ll |D| + J$, cyclic zero-sum lift $G \ll J$, and $l$-step log contraction all verify. |
| 254 | `E410-cp254-examples` | **Pass.** Exact harmonic values $\mu = 17/160$, $H_P$, Hadamard bound $(\sqrt{3})^5 < 16$, exhaustive $74a_0 + 3024a_1 - 2475a_2 = 0$ exclusion, flat control ($\mu = h = 0$), and §6 $K \ge 2$ generic-displacement proof all verify. |
| 254 | `E410-cp254-curvature` | **Pass.** Second-order $(z-1)^2$ eigenvector with $\binom{-1}{2} = 1$, 10th-moment martingale bound $J_3(P^l x) = o_l(1) G_2(x)$, local-patch $G_2 \ll J_3$ bound, and exhaustive $|a_i| \le 9$ exclusion of $98a_0 + 612a_1 - 399a_2 = 0$ all verify. |
| [255](../checkpoints/cp255.json) | `E410-cp255-split` | **Fail (mathematical; repaired by `E410-cp256-count`).** In §2, the nonsurplus display claims $\frac{3}{2} B_t + \frac{5}{4} R_t - Z_t/20 \ge \frac{6}{5} Z_t$ with $Z_t = R_t + \frac{5}{4} B_t$. Exact expansion is $\frac{6}{5} Z_t - \frac{1}{16} B_t < \frac{6}{5} Z_t$ whenever $B_t > 0$ (witness: $B_t = 16, R_t = 20, Z_t = 40$ gives $47 < 48$). Section 2's row counts (1) and Eisenstein split survive intact; the $N/9 - O(1+L_N)$ density is recovered separately by `E410-cp256-count`. |
| 255 | `E410-cp255-rank` | **Qualified (single-window rank theorem passes; density requires `E410-cp256-count`; minor algebraic typo in §4).** On any surplus window ($R_t - B_{t+1} \ge Z_t/25$, primes $> 10^{100}$), §§3–4 establish $> W_t/100$ independent bounded-degree polynomial gradients. Note minor slip in §4 middle display: $1 \le (4+8\delta)^r \delta^d$ is false (witness $r=2, d=1$: true Hadamard sum is bounded by $(8+4\delta)^r \delta^d$), while the used bound $12^r \delta^d$ holds intact. |
| [256](../checkpoints/cp256.json) | `E410-cp256-count` | **Pass.** Replaces $Z_t$ by $P_t = R_t + \frac{49}{40} B_t$ while preserving the original surplus test $R_t - B_{t+1} \ge Z_t/25$; exact ratios $147/125 > 117/100$, $1151/980 > 117/100$, $(117/100)^8(49/160) > 1$, and $49/50 \le P_t/Z_t \le 1$ rigorously recover $N/9 - O_Y(1+L_N)$. |
| 256 | `E410-cp256-singular` | **Pass.** Multilinear determinant monomial extraction on external signs, Walsh orthogonality giving $|\det B| \ge 1$, tree-ball even-traversal trace identity $\operatorname{tr}(A^T A)^k - \operatorname{tr}(B^T B)^k = o(M)$, polynomial $(1-z/C^2)^k$ tail comparison, and block-triangular preservation of property (A) all verify. |
| 256 | `E410-cp256-pullback` | **Pass.** $96M \times 92M$ enlarged system surjects onto terminal kernel, $o(M)$ row deletion & operator-norm perturbation preserve nullity $o(M)$, $Q$-angle block + $P$-angle elimination + 59-column matching with $1 \times 1$ nonsingular internal anchor pivots verified across all $2^{12} = 4096$ 3-layer sign choices, and exact terminal null vector $(-1,1,1,1,1,1,-2,-2)$ confirmed. |
| 256 | `E410-cp256-reciprocals` | **Pass.** Modulo-$X_i$ divisibility with $\gcd(2q, X_i) = 1$, scale test at $T = 2^{100}, X \ge 200$ for $(4,3),(8,6)$, and exact pigeonhole fibre inequality $(T+1)^{11.9M}/(4T+1)^{8M} > 2^{3M}(T+1)^{3M}$ all verify. |
| [257](../checkpoints/cp257.json) | `E410-cp257-transport` | **Pass.** Compactified stationary realization, primal Hilbert norm $\|v\|_t^2 = \sum v_i^2/s_{ti}$ Jensen contraction eliminating bounded displacements ($c \in R_t \implies c h_t \to 0$), and dual norm $\sum s_{ti} v_{ti}^2$ contraction forcing stationary transported rational row classes to equal $m\mathbf{1}^T \bmod A_t$ with $m \in \mathbb{Q}$ all verify. |
| 257 | `E410-cp257-spacing` | **Pass.** Preimage isomorphism $R_t/B_t \xrightarrow{\sim} R_{t+1}/B_{t+1}$, elementary $\varphi(D)/D$ prime-spacing contradiction forcing $k > 0$, scaled homogeneous coset contradiction ruling out $D_t \asymp M_t$, algebraic independence $d \ge r + 1$, and leading-fraction corollary all verify. |
| 257 | `E410-cp257-floor` | **Pass.** $b < \mu$ coset contraction giving $\lim(-\log D_t)/L_t \ge \mu$, endpoint upgrades for both $\rho = r_0$ (unbounded left endpoints of rank-$r_0$ products) and $d = r_0$ (rationality of $\mu$ in span), both §2 arithmetic consequences ($< kv + \mu$ shell bound and $u < 2\mu$ parity exclusion), and §3 Cantor switching control ($\det = 1/3$, infimum $1/48$) all verify. |
| [258](../checkpoints/cp258.json) | `E410-cp258-isolate` | **Pass.** Cyclotomic unit-circle telescoping $|\sigma W - 1| \le 4\delta$, pigeonhole small element $\pi \in \mathfrak{q}$ giving $h(\pi/\bar\pi) \le n^{-1}\log q + O_d(1)$, finite-list quotient $\gamma = W/z^k$, and number-field Roth theorem at all $n/2$ complex places ($n_v/[K:\mathbb{Q}] = 2/n$) give (2) cleanly. |
| 258 | `E410-cp258-minimum` | **Pass.** Weight $b(p) = \sqrt{2}$ for $p \equiv 1 \bmod 3$ (else $1$) unifies $d=3$ and odd $d \ge 5$ to factor $2\sqrt{2}/(2+\epsilon) > \lambda$; uniform $N \ll 1 + L_N$ (logarithmic above threshold), exceptional-drop telescoping (6), and stationary limit contradiction all verify. |
| 258 | `E410-cp258-circles` | **Pass.** Canonical generator-independent circle vector $x_{\mathfrak{r}}$, Theorem 3 reciprocal sum (8), exact Hölder exponent identity $\frac{21}{10}\cdot\frac{5}{6} + \frac{3}{2}\cdot\frac{1}{6} = 2$ yielding two-step contraction $\nu = 100/63 > 1$, single-step AM-GM test, and §4 elementary Eisenstein free-angle lower bound $K_1 \gg \sqrt{Y}$ all verify. |
| 258 | `E410-cp258-return` | **Pass.** PSD monotone convergence $P[t,u] D_u P[t,u]^T \to s_t s_t^T$ via primal/dual Jensen contractions, smooth real pullback onto the connected positive hyperplane patch, monodromy loop separation around pairwise distinct coordinate hyperplanes ($|I| \ge 3$), vanishing row difference $\|A_i - A_j\|_\infty < 1$ along returns, and §4 prime-index two-label affine-pole exclusion all verify. |
| 258 | `E410-cp258-critical` | **Pass.** Independent two-variable gradient proportionality + residue recovery proving left nullity $\le 1$ and odd quadratic Galois character ($\ell \equiv 3 \bmod 4$); global forward analytic continuation of $G(y_t) = b^* y_s$ on $\mathbb{R}^{w_t}$ with nonnegative $J^{-1}$ and single-critical-angle construction in $(0, \pi)^{|I|}$ ruling out any first left kernel after an $S_3$ relation all verify. |
| 258 | `E410-cp258-dichotomy` | **Pass.** Constant width $w_t = w$ from $s_\ell \ge r_\ell$ ($\ell \ge 5$) and §3 at $s = t$, full row rank of $S_3$ from Theorem 4 + §3, square equality $s_\ell = r_\ell$, Galois-equivariant 1D right kernel for singular $\ell \ge 7, \ell \equiv 3 \bmod 4$ yielding pair-difference certificate (15) with height $2\log q/(\ell-1)$ and $z_{t+1} \ge \frac{3}{2\sqrt{2}} z_t$ contradiction all verify. |
| [239](../checkpoints/cp239.json) | `E410-cp239-residence` | **Pass.** Dyadic bounds $D/2 \le B \le 2D$, $g_t \le \log(1+L_t)$, $\log N = o(H)$ from Comparator-accepted CP238, and simultaneous roughness/slope-window counts in R1–R2 verify cleanly. |
| [259](../checkpoints/cp259.json) | `E410-cp259-comparison` | **Pass.** Scope comparison against preserved `backlands420` (`ff49acc`) and `cp106` is accurate; the extra `cp028` truncated-potential proof of (b) via $K/2$ adjacent bounded-ratio divisible pairs verifies directly against `cp028/finite-height.md`. |

---

## 2. Detailed Technical Findings on Defects and Subtle Steps

### 2.1. `E410-cp255-split` (Fail) and `E410-cp255-rank` (Qualified)

1. **First unsupported inference in `E410-cp255-split` (`research/notes/cp255/SPLIT_RANK.md`, §2):**
   With $Z_t = R_t + \frac{5}{4} B_t$ and the nonsurplus condition $R_t - B_{t+1} < Z_t/25$, the submitted proof asserts
   $$Z_{t+1} \ge \tfrac{3}{2} B_t + \tfrac{5}{4} B_{t+1} \ge \tfrac{3}{2} B_t + \tfrac{5}{4} R_t - Z_t/20 \ge \tfrac{6}{5} Z_t.$$
   Expanding the middle expression gives
   $$\tfrac{3}{2} B_t + \tfrac{5}{4} R_t - \tfrac{1}{20}\left(R_t + \tfrac{5}{4} B_t\right) = \tfrac{6}{5} R_t + \tfrac{23}{16} B_t = \tfrac{6}{5} Z_t - \tfrac{1}{16} B_t,$$
   which is strictly smaller than $\frac{6}{5} Z_t$ for every $B_t > 0$. Explicit rational counterexample (reproduced in `INDEPENDENT.json`): $B_t = 16, R_t = 20 \implies Z_t = 40$, middle bound $= 47 < 48 = \frac{6}{5} Z_t$.
   - **What survives in CP255 §2:** The window congruences ($1 \bmod 3$ quartics, $2 \bmod 3$ quadratics, odd quartic output counts), the Eisenstein divisibility $(p-1-\omega) \mid (G(p)-\omega)$ in $\mathbb{Z}[\omega]$, and the inequalities (1) ($R_t \ge \frac{3}{2} B_{t-1}$, $A_t \le R_t \le 2 A_t$, $4 B_{t+1} \ge R_t$) all hold unconditionally.
   - **Repair status / Repair suggestion.** Already repaired separately by `E410-cp256-count` (`research/notes/cp256/COUNT_CORRECTION.md`) via $P_t = R_t + \frac{49}{40} B_t$ while keeping the original surplus test $R_t - B_{t+1} \ge Z_t/25$, which we independently verified to pass with exact margin $(117/100)^8(49/160) - 1 = 120612105142776209/1600000000000000000 > 0$. **Repair suggestion.** Use `E410-cp256-count` whenever invoking the $N/9 - O_Y(1+L_N)$ surplus-window density.

2. **Minor algebraic typo in `E410-cp255-rank` (`research/notes/cp255/SPLIT_RANK.md`, §4):**
   In bounding $|\det M|$ by expanding $M = (M - E) + E$ over subsets $S$ of size $j \ge d$, Hadamard gives
   $$1 \le |\det M| \le \sum_{j=d}^r \binom{r}{j} (4 + 4\delta)^{r-j} (4\delta)^j = \delta^d \sum_{j=d}^r \binom{r}{j} (4 + 4\delta)^{r-j} 4^j \delta^{j-d} \le (8 + 4\delta)^r \delta^d \le 12^r \delta^d.$$
   The submitted middle expression $(4 + 8\delta)^r \delta^d$ drops a factor of $4$ at $j = d$ (explicit check in `INDEPENDENT.json` at $r=2, d=1, \delta=10^{-299}$: $(4+8\delta)^2 \delta < \sum_{j=1}^2 \binom{2}{j}(4+4\delta)^{2-j}(4\delta)^j$). Because $8 + 4\delta < 12$, the used inequality $1 \le 12^r \delta^d$ and the entire rank bound $> W_t/100$ on any surplus window remain valid.
   - **Downstream impact & Repair suggestion.** `E410-cp259-split` explicitly cites both `E410-cp255-split` and `E410-cp256-count` (and uses $c = 49/40$ from `cp256`, already audited in `cp261`); `E410-cp256-pullback` uses only the single-window short-vector bound (3) of `cp255` §3 (column $\ell^1$ bound $\le 4$ on $[0, T]^R$ giving $(4T+1)^{R-k}$ images, verified exact because $c_i \ge 0$ makes the signed range $[-n_j T, p_j T]$ of size $(p_j + n_j)T + 1 \le 4T + 1$). **Repair suggestion.** Replace the middle display $(4+8\delta)^r \delta^d$ in §4 with $(8+4\delta)^r \delta^d$ (leaving $12^r \delta^d$ untouched) and cite `E410-cp256-count` for the surplus-window density.

### 2.2. Verification Highlights on CP252–CP254 and CP256–CP258

- **CP252–CP254:** Independent pure-Python exact rational matrix multiplications (`cp252`), $\mathbb{F}_2$ Gaussian elimination (`cp253`), and pure-Python `Fraction` Gaussian elimination (`cp254`, independent of FLINT) reproduced every exact rational margin, harmonic velocity ($\mu = 17/160$, $\nu = 3/32$), and exhaustive zero-triple check (`29,790` and `6,858` triples).
- **CP256:** Independent enumeration over **all $2^{12} = 4096$ simultaneous 3-layer anchor sign assignments** (extending the supplied layer-by-layer check) confirmed nonzero pivots for every one of the 59 matched columns, unique unmatched row `P(1, 10)`, and exact cancellation on `(-1, 1, 1, 1, 1, 1, -2, -2)`.
- **CP257–CP258:** All measure-theoretic, Hilbert/dual-norm Jensen contraction, prime-spacing, number-field Roth normalization ($n_v/[K:\mathbb{Q}] = 2/n$), circle-norm Hölder ($\nu = 100/63$), PSD mixing, monodromy loop separation, and critical-angle continuation steps were checked line-by-line without finding any gap. In particular, `E410-cp258-isolate` is verified sound as a dependency of `E410-cp334-cyclotomic-spill` (audited in `cp347`).

---

## 3. Full Post-CP238 Audit Coverage Reconciliation (CP239–CP345)

After recording the independent blind first pass on all 94 primary claims (CP323–CP345 and CP252–CP258), we reconciled the entire post-CP238 ledger (`cp239.json`–`cp345.json`) against all existing audit checkpoints, archive inventories, and unsealed directories:

| Block | Claims | Independent Audit Record | Status & Notes |
|---|---:|---|---|
| **CP238** | — | Protected Comparator acceptance (`cp238_work/FINAL_VERIFICATION_AUDIT.md`) | Uniform superpolynomial growth; separately released outside checkpoint chain. |
| **CP239** | 1 | **CP348 (this audit)** | `E410-cp239-residence` passes; `cp239.json` preserves 6 Comparator-accepted auxiliaries and distinguishes local Q6/Z2 logs. Unsealed `cp239_draft/` files remain separate drafts. |
| **CP240–CP244** | 15 | `cp245` (`AUDIT_CP240_244.md`) | All 15 completed claims paper-checked in `AUDIT_CP240_244.md` (`cp244/FRONTIER.md` recorded as incomplete proposal). Note: `cp245.json` used 1 summary claim + 7 edges rather than 15 per-claim edges, but the audit report covers all 15 claims explicitly. |
| **CP246–CP250** | 10 | `cp251` (`AUDIT_CP246_250.md`) | 100% edge-covered; M5 nonexceptional expansion & modular matching failed, CP250 width-3 incomplete. |
| **CP252–CP258** | 25 | **CP348 (this audit)** | 23 Pass, 1 Fail (`cp255-split`, repaired by `cp256-count`), 1 Qualified (`cp255-rank`). |
| **CP259** | 6 | `cp261` (4 growth claims), `cp259` (`backlands` is an independent audit of `ff49acc`), **CP348** (`comparison`) | All 6 sealed claims now covered. Unsealed unused note `cp259/MOVING_LAGS.md` is separate from sealed claims. |
| **CP260** | 4 | `cp261` (`AUDIT_CP259_260.md`) | 100% covered; `cp260-germs`/`minimum` require $r = 1$ ($x_t = O(1)$). |
| **CP262–CP267** | 19 | `cp268` (`VERDICT.md`) | 100% covered (mixed verdict); unsealed `cp261_draft/SINGULAR.md` refuted in `cp262`. |
| **CP269–CP271** | 12 | `cp272` (`AUDIT_CP269_271.md`) | 100% covered. |
| **CP273–CP274** | 7 | `cp275` (`AUDIT_CP273_274.md`) | 100% covered (mixed verdict). |
| **CP276–CP278** | 7 | `cp279` (`AUDIT_CP276_278.md`) | 100% covered (source paths retain `_draft` suffix; `cp278` Thm 2 repaired in `cp280`). |
| **CP280–CP283** | 13 | `cp284` (`AUDIT_CP280_283.md`) | 100% covered. |
| **CP285–CP288** | 8 | `cp289` (`AUDIT_CP285_288.md`) | 100% covered. |
| **CP290–CP291** | 6 | `cp292` (`AUDIT_CP289_291.md`) | 100% covered. |
| **CP293 + unsealed CP294** | 3 + unsealed | `cp295` (`AUDIT_CP293_294.md`) | 100% covered; CP294 height-16.25 probe recorded inconclusive. |
| **CP296–CP300** | 16 | `cp301` (`AUDIT_CP296_300.md`) | 100% covered (10 Pass, 6 Limited) + `cp295` spot-check. |
| **CP302–CP307 + unsealed CP308** | 24 + unsealed | `cp309` (`AUDIT_CP301_308.md`) + `cp322` (`CP308_LATE_RUN.json`) | 100% covered; CP308 height-17 probes inconclusive; late exploratory CP308 outputs (`height17.log`, `survivors17.json`) preserved separately in `cp322_audit/cp308_late/`. |
| **CP310–CP321** | 34 | `cp322` (`AUDIT_CP310_321.md`) | 100% covered (17 Pass, 14 Qualified, 1 Gap, 2 False in part). Exact CP322 verdicts reconciled for all CP323–CP345 dependencies. |
| **CP323–CP330** | 27 | **CP346** (`AUDIT_CP323_330.md`) | 100% covered (27 Pass; minor $b=1$ note on `cp330-row-split`; all CP322/CP309 dependencies clean). |
| **CP331–CP345** | 42 | **CP347** (`AUDIT_CP331_345.md`) | 100% covered (42 Pass; unsealed `cp333_draft` and `cp341_draft` reviewed separately from sealed claims). |

**Coverage conclusion:** With `cp346`, `cp347`, and `cp348` sealed, **every sealed non-audit claim in CP239–CP345 now has a recorded independent audit verdict**. Remaining unsealed exploratory items (`cp239_draft` unsealed notes, `cp259/MOVING_LAGS.md`, `cp294` height-16.25 probe, `cp308` height-17 probes and late run `cp322_audit/cp308_late/`, `cp333_draft/ONE_PRECEDING_STEP.md`, `cp341_draft/RADICAL_AND_CLOCK_CONTROLS.md`) are explicitly tracked and separated from sealed claims.

---

## 4. Reproduction

From `erdos-410` in PowerShell using the pinned environment (CPython 3.12.13, SymPy 1.14.0, gmpy2 2.2.1, python-flint 0.7.1):

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp348_audit/independent_audit.py
~~~

Outputs are saved in [INDEPENDENT.json](../../experiments/cp348_audit/INDEPENDENT.json). All 27 source hashes match, all 6 supplied scripts in CP252–CP256 exit `0` with exact JSON agreement, and all independent exact checks pass.
