# CP346 · Independent Paper Audit of CP323–CP330

Gemini, solo verifier mode. Scope is all **27 sealed claims** in **CP323–CP330** (`cp323.json`–`cp330.json`), spanning Codex's two prefix completion arguments after the CP322 audit (`cp323`), short locked return deficits (`cp324`), rising quadratic collision forests and all-size quadratic mass shares (`cp325`–`cp326`), sparse-recipient and excess-flow estimates (`cp327`), crossing $\sqrt{L}\log L\log\log L$ via inverse frequencies (`cp328`), the two-interval coset-variance square-root threshold (`cp329`), and the unconditional escape to large prime factors on every long window (`cp330`).

The independent blind first pass was completed and recorded before consulting `cp309/AUDIT_CP301_308.md`, `cp322/AUDIT_CP310_321.md`, or `CHECKPOINT_INDEX.md`. Subsequently, every dependency edge into CP303–CP321 was reconciled against the exact sealed verdicts of CP309 and CP322. All 27 source SHA-256 digests match verbatim, all 7 supplied scripts (`cp324`–`cp330`) replayed with exit code `0` and exact `OUTPUT.txt` match, and independent zero-import exact checks passed in [independent_audit.py](../../experiments/cp346_audit/independent_audit.py) ([INDEPENDENT.json](../../experiments/cp346_audit/INDEPENDENT.json)).

All original sealed files, scripts, receipts, frozen targets, and the Comparator-accepted CP238 proof remain untouched verbatim. Neither unconditional exponential growth ($\liminf L_T/T > 0$) nor full Erdős #410 ($L_T/T \to \infty$) is proved by CP323–CP330. [Frozen target](../../../reference/410.lean) · [Target wrappers](../../Research410/Targets.lean) · [CP238 receipt](../../../HANDOVER.md#cp238-uniform-superpolynomial-growth)

---

## 1. Claim Dispositions (27 Sealed Claims in CP323–CP330)

**Pass** means paper-checked within the recorded premises (retaining conditional scope where explicitly stated).

| CP | Claim ID | Verdict and scope |
|---|---|---|
| [323](../checkpoints/cp323.json) | `E410-cp323-cp321-prefix-completion` | **Pass (conditional on fixed polynomial abc and CP321 Thm 2(1)).** Truncating the final band at $T-1$ and counting transitions $m_k - 1$ cleanly repairs CP321's global prefix step (8) on $(\log L_T)^2 = o(T)$ and gives $L_T \ge \exp(c\sqrt{T})$ under the eventual small upper-mass premise. Uses only the CP322-passed part of CP321. |
| 323 | `E410-cp323-cp320-pointwise-prefix` | **Pass (unconditional).** Direct prime count $\pi(P) \le P$ gives $\mu_t^{(\le E)}(P(L_t)) \le E/\sqrt{2 L_t} \to 0$ pointwise for every fixed $n \ge 2, E \ge 2$, independently of band assembly or slope. |
| [324](../checkpoints/cp324.json) | `E410-cp324-batch-return-deficit` | **Pass (unconditional).** Exact divisibility $(AI - BO)/\gcd(A,B) \ge 1$ for any nonempty list (allowing repeated bases) and complete-lap spill bound verify cleanly. |
| 324 | `E410-cp324-short-static-cycle-mass` | **Pass (unconditional).** Lap charging with $\min(K, N)$ tail trim keeps $t + k \le N - 1$; uses CP310 `static-graph-transfer` (CP322: Pass) and CP321 `zero-slowdown-locking` (CP322: Pass). |
| [325](../checkpoints/cp325.json) | `E410-cp325-quadratic-collision-forest` | **Pass (unconditional).** Exact partner separation $p' > 4r > 4p$, forest antichain, square-difference telescoping, and square-completion corollary ($b \in \{1,3\}$) all verify. |
| 325 | `E410-cp325-moving-quadratic-cloud` | **Pass (unconditional).** Retained odd-square phases give $W_t \le \frac{2}{5} L_{t+1}$, band mean $\frac{2}{5} + O((H+1)/N)$, and $\frac{2J}{2J+3}$ for covering number $J$; uses `E410-cp239-residence` (CP348: Pass). |
| [326](../checkpoints/cp326.json) | `E410-cp326-order-multiplicity` | **Pass (unconditional).** Packet expectation $\le 5\log\log(3d) + O(1)$, median cutoff $q m_q \ge d^2/(\log d)^{12}$, and small-prime input bound (6) all verify. |
| 326 | `E410-cp326-joint-scale` | **Pass (unconditional).** Almost-sure scale constraint $u' + v' \ge 2v + w$ on CP210 zero-slope log-profile laws and stationary $u \ge 1/2$ on $u + v = 1$ verify cleanly. |
| 326 | `E410-cp326-quadratic-shares` | **Pass (unconditional).** Inequalities (2)–(4) yield $29w + 7n \le 9 + O((H+1)/N)$ and $n + \frac{29}{24}z \ge \frac{1}{4} - O((H+1)/N)$; independent 10-vertex rational LP enumeration confirms exact sharpness at $(9,0,14,6,1)/29$. |
| 326 | `E410-cp326-small-copy-return` | **Pass (unconditional).** Two-step tracking (5) and fixed-seed positive exponential rate under eventual $\{2,4\}$ with non-rising quadratic bases $o(L_t^{3/2})$ verify cleanly. |
| [327](../checkpoints/cp327.json) | `E410-cp327-sparse-columns` | **Pass (unconditional).** Combines Shkredov (`arXiv:1311.5726` Thm 1) for $h \le q^{2/3}$ with Gauss $\sqrt{q}$ above, singular bound $D^2/Q \le D Q^{1/3}$; uses CP310 `static-graph-transfer` & CP311 `pair-discrepancy` (CP322: both Pass). |
| 327 | `E410-cp327-large-columns` | **Pass (unconditional; superseded by `E410-cp329-large-powers`).** Saves a power at sublinear cutoffs and vanishes in band mean at $Y = CH, \beta > 5/8$; uses CP305 `all-length-transfer` (CP309: Pass). |
| 327 | `E410-cp327-excess` | **Pass (excess budget & locking unconditional; polynomial abc consequence explicitly conditional).** Exact excess-mass bookkeeping and static locking verify; uses CP310 `heavy-light-rigidity` & CP321 `zero-slowdown-locking` (CP322: both Pass). |
| 327 | `E410-cp327-excess-cycles` | **Pass (unconditional).** Combines excess-flow budget with `E410-cp324-batch-return-deficit` to exclude positive mean share above $2B$ on short cycles at $Y = CH, \beta > 5/8$ with small upper imports. |
| [328](../checkpoints/cp328.json) | `E410-cp328-inverse-frequency` | **Pass (unconditional).** Elementary Kloosterman 4th-moment identity, Selberg upper sieve ($\varphi(h)/h$ cancellation), and positive Fejér kernel explicitly avoid CP318's half-center bug (`cp322`: False in part). |
| 328 | `E410-cp328-order-families` | **Pass (unconditional).** Four-family partition I–IV weight and tail bounds verify; uses CP304 `average-sieve` (CP309: Pass), CP305 `all-length-transfer` (CP309: Pass), and CP318 `bad-prime-narrow-strip` (CP322: Pass — avoids the defective CP318 Lemma 2). |
| 328 | `E410-cp328-strip` | **Pass (unconditional).** Normalized strip bound $O_C((R/R_*)^{2/3} + B A^{-1/4})$ verifies; uses CP303 `repeat-tail` & CP306 `fourier-pair` (CP309: both Pass). |
| 328 | `E410-cp328-all-orders` | **Pass (unconditional).** Crosses $\sqrt{L} \log L \log\log L$ at arbitrarily slow decay $G \to 0$ with band and prefix means; uses CP305 `slow-all-length` & CP306 `root-endpoint` (CP309: both Pass). |
| [329](../checkpoints/cp329.json) | `E410-cp329-coset-variance` | **Pass (unconditional).** Multiplicative large sieve, Fejér duality when $TM > Q$, and Shkredov–Vyugin (`arXiv:1102.1172` Statement 5.3 (50)) give the stated variance and squared Fourier sum bounds. |
| 329 | `E410-cp329-pair-error` | **Pass (unconditional).** Weighted two-prime discrepancy bound $Q^{o(1)}(sQ/D + s^{3/4} Q^{1/4}\sqrt{Y/(vD)})$ follows cleanly from `coset-variance` and CP306 `fourier-pair` (CP309: Pass). |
| 329 | `E410-cp329-sparse-transfer` | **Pass (unconditional).** Off-graph bound (1) and $O(L^{-c} + G^{1/4})$ at $Y = CL, s \le L^{1/2-\kappa}$ verify cleanly. |
| 329 | `E410-cp329-large-powers` | **Pass (unconditional; supersedes `E410-cp327-large-columns`).** Improves column-mass thresholds to $\beta > \alpha/2$ (sublinear) and $\beta > 1/2$ (linear), plus power slow-band saving for $\alpha \le 1, \alpha < 1/2 + \gamma$. |
| 329 | `E410-cp329-order-range` | **Pass (unconditional).** Shallow hits vanish on $q^2 \le L^{1-\varepsilon} h$ as $G \to 0$, and off-graph transfer to $q \le L^\alpha$ ($\alpha < 2/3$) from lengths $\ge L^\lambda$ ($\lambda > \max(0, 2\alpha-1)$) is $o(L)$. |
| [330](../checkpoints/cp330.json) | `E410-cp330-row-split` | **Pass (unconditional; minor technical note on $b = 1$).** Matveev II (2000) Cor. 2.3 with cofactor in final position yields $W(1+\log(P/W)) \gg m/A^2$ and $W \ge P/A^3$. See §2.2 regarding the $b = 1$ dummy-base phrasing. |
| 330 | `E410-cp330-graph-loss` | **Pass (unconditional).** Convex superadditive potential $\psi_B(x) = (x - B(1+\log(x/B)))_+$ and tangent-line comparison bound all graph paths and cycles in (3)–(5). |
| 330 | `E410-cp330-ordinary` | **Pass (unconditional).** Sifting exact-order representatives and splitting at a totient threshold yields $O(Y^{3/2} + Y H^{1/3}/\log H + H^{99/100})$ for $H^{3/5} \le Y \le H^{2/3}$. |
| 330 | `E410-cp330-escape` | **Pass (unconditional).** Every seed $n \ge 2$ has cumulative log-mass share $\ge 1$ above $c L^{2/3}/(\log L)^2$ on every sufficiently late window of $\lceil C(\log L)^3 \rceil$ steps and positive weighted prefix liminf (2). |

---

## 2. Dependency Reconciliation and Technical Notes

### 2.1. Exact Reconciliation Against CP309 and CP322 Verdicts

Every upstream claim in CP303–CP321 cited by CP323–CP330 was checked against the sealed verdicts of `cp309/AUDIT_CP301_308.md` and `cp322/AUDIT_CP310_321.md`:

- **CP303–CP306 dependencies** (`cp303-repeat-tail`, `cp304-average-sieve`, `cp305-all-length-transfer`, `cp305-shifted-divisors`, `cp305-slow-all-length`, `cp306-fourier-pair`, `cp306-root-endpoint`): **all Pass in CP309**.
- **CP310–CP321 dependencies** (`cp310-static-graph-transfer`, `cp310-heavy-light-rigidity`, `cp311-pair-discrepancy`, `cp318-bad-prime-narrow-strip`, `cp321-zero-slowdown-locking`): **all Pass in CP322**. Notably, CP327 uses only `cp311-pair-discrepancy` (not the Qualified `cp311-upper-annulus-transfer`), and CP328 uses only `cp318-bad-prime-narrow-strip` while explicitly avoiding and replacing the False-in-part Fejér center in `cp318-fejer-and-dyadic-l2` (9).
- **CP323 repairs to CP320–CP321:** CP322 qualified `E410-cp320-counterexample-bounded-exp-vanishing` and `E410-cp321-conditional-double-exp-and-410` specifically for their final-band assembly and dates-vs-steps confusion while passing CP321 Theorem 2(1) on finite bands under fixed polynomial abc. CP323 cleanly addresses both defects without modifying the sealed originals.

### 2.2. Minor Technical Note on `E410-cp330-row-split` ($b = 1$)

In `research/notes/cp330/SPLITTING.md` §1, when the cofactor $b = 1$ (so $\Lambda = d \log p - f \log q$ is a 2-term linear form), the text remarks that one may insert a dummy base $2$ with exponent $b_3 = 0$ into Matveev II (2000) Corollary 2.3 with normalized parameter (1.3). Strictly, Matveev's normalized $B$-parameter condition assumes $b_n \neq 0$ for the final coefficient $b_n$. However, for $b = 1$, $\Lambda = d \log p - f \log q$ is directly a 2-term linear form in logarithms to which unnormalized Matveev II Corollary 2.3 (with $n = 2$, $A_1 \asymp A, A_2 \asymp A$, $\log B \ll \log(eZ)$) applies verbatim and yields $Z \ll A^2 \log(eZ)$, matching (2) at $x = 1$ (as later notes CP334–CP335 state directly). Thus the stated conclusion of `E410-cp330-row-split` is completely unaffected. **Repair suggestion.** Cite unnormalized 2-term Matveev II Corollary 2.3 directly for $b = 1$ instead of inserting a dummy base with $b_3 = 0$ into the normalized 3-term form.

### 2.3. Primary Literature Checks

- **Shkredov (`arXiv:1311.5726`, Theorem 1)** and **Shkredov–Vyugin (`arXiv:1102.1172`, Statement 5.3 (50))**: verified hypotheses ($h \le q^{2/3}$ subgroup size range and additive-energy/exponential-sum bounds) as invoked in CP327 and CP329.
- **Matveev II (2000, *Izv. Math.* 64, Cor. 2.3) / Bugeaud (`arXiv:2209.00275`, Thm 1.1)**: verified exact dependence on $A_1 \cdots A_n$ and $\log B$ in CP330.

---

## 3. Reproduction

From `erdos-410` in PowerShell using the pinned environment (CPython 3.12.13, SymPy 1.14.0, gmpy2 2.2.1, python-flint 0.7.1):

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp346_audit/independent_audit.py
~~~

Outputs are saved in [INDEPENDENT.json](../../experiments/cp346_audit/INDEPENDENT.json). All 27 source hashes match, all 7 supplied scripts (`cp324`–`cp330`) exit `0` matching saved `OUTPUT.txt` files, and all independent exact checks (40 truncated-band checks, 15 pointwise checks, 796 exact rational CP324 batches, 976 CP325 partner-separation checks, exact 10-vertex CP326 LP enumeration confirming $\max(29w+7n) = 9$ and $\min(n + 29z/24) = 1/4$, 79 Kloosterman 4th-moment identities, exact CP318 Fejér counterexample `48 != 24`, and 30 CP330 convex superadditivity checks) pass.
