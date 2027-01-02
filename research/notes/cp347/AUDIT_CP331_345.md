# CP347 · Independent Paper Audit of CP331–CP345 (and Unsealed Drafts `cp333_draft`, `cp341_draft`)

Gemini, solo verifier mode. Scope is all **42 sealed claims** in **CP331–CP345** (`cp331.json`–`cp345.json`), spanning asymmetric inflow and the Linnik single-step obstruction (`cp331`), product thresholds for subexponential sources (`cp332`), local-square predecessors and bounded square pools (`cp333`), cyclotomic spill and two-step intermediate cancellation (`cp334`), net exchange and merged spill rebuilding (`cp335`), deep supplier lists and light-row band budgets (`cp336`), backward compression and wide-intermediate descendant reunions (`cp337`), traffic width and polynomial endpoint replacement (`cp338`), collective spill and medium predecessors (`cp339`), two-step scale spill (`cp340`), split-ideal class-order obstructions (`cp341`), quadratic projection and two-update sparse concentration exclusions (`cp342`), uniform band supplier lists and occupied heights (`cp343`), unique large predecessors and three-update prime-length counts (`cp344`), and height-independent predecessors and distinct-start budgets (`cp345`).

In addition, two unsealed drafts in this range — `research/notes/cp333_draft/ONE_PRECEDING_STEP.md` (superseded precursor draft preserved with `cp333.json` evidence) and `research/notes/cp341_draft/RADICAL_AND_CLOCK_CONTROLS.md` (unsealed post-CP340 diagnostic) — are fingerprinted and reviewed separately from the 42 sealed claims in §3 below.

The independent blind first pass was completed and recorded before consulting earlier verdicts (`cp309`, `cp322`) or `CHECKPOINT_INDEX.md`. All 42 sealed claim source SHA-256 digests match verbatim, all supplied scripts in CP331–CP345 replayed with exit code `0` and exact `OUTPUT.txt` agreement, and zero-import independent exact checks (including from-scratch reimplementations of all three CP333 bounded square pool eliminations and CP341's Lucas trace enumeration + 21 HNF ideal-class order checks) passed in [independent_audit.py](../../experiments/cp347_audit/independent_audit.py) ([INDEPENDENT.json](../../experiments/cp347_audit/INDEPENDENT.json)).

All original sealed files, scripts, receipts, frozen targets, and the Comparator-accepted CP238 proof remain untouched verbatim. Neither unconditional exponential growth ($\liminf L_T/T > 0$) nor full Erdős #410 ($L_T/T \to \infty$) is proved by CP331–CP345. [Frozen target](../../../reference/410.lean) · [Target wrappers](../../Research410/Targets.lean) · [CP238 receipt](../../../HANDOVER.md#cp238-uniform-superpolynomial-growth)

---

## 1. Claim Dispositions (42 Sealed Claims in CP331–CP345)

**Pass** means paper-checked within the recorded premises (including finite computational exclusions where stated).

| CP | Claim ID | Verdict and scope |
|---|---|---|
| [331](../checkpoints/cp331.json) | `E410-cp331-asymmetric-inflow` | **Pass (unconditional).** Asymmetric off-graph bound (1) and annulus saving (2) verify (explicitly $x=9/8, \alpha=13/20, \beta=3/5$ gives margins $\beta - x/2 = 3/80 > 1/100$ and $2\alpha - x = 7/40 > 1/100$); uses CP310 `static-graph-transfer` (CP322: Pass) and CP329 `pair-error` (CP346: Pass). |
| 331 | `E410-cp331-annulus-loss` | **Pass (unconditional).** Convex superadditive potential on the fixed prime annulus yields (3)–(4) with dyadic slice cost $O((\log H)^2(1+\log\log H))$. |
| 331 | `E410-cp331-linnik-import` | **Pass (unconditional).** CRT + Linnik/Xylouris prime-square construction gives vanishing reciprocal sum with macroscopic transfer $p^2 \to q^F$ at $q \asymp L^\rho$ and no direct return to $p$. |
| [332](../checkpoints/cp332.json) | `E410-cp332-product-threshold` | **Pass (unconditional).** Product-threshold counting of roots mod $q^e$ gives (1)–(2), suppressing moderate exponents up to $\log p \le H\exp(-C(\log H)^r \log\log H)$. |
| 332 | `E410-cp332-annular-return` | **Pass (unconditional).** Integrates `product-threshold` into the CP331 annulus convex budget (3) for $B = H/(\log H)^r$, $0 < r < 1, K_0 > k > 3$. |
| [333](../checkpoints/cp333.json) | `E410-cp333-local-square-predecessor` | **Pass (unconditional).** Hensel lift to $p^3$ with unit digit 1 + Linnik congruence $r \equiv -1 \bmod M'$ yields $p^2 \parallel U_5(r)$ passing all local square tests through $\lceil \log p \rceil$ and at $p$, while $(B_0 - 1)^2 < U_5(r) < B_0^2$ proves odd nonsquareness. |
| 333 | `E410-cp333-order-excluded-predecessors` | **Pass (unconditional).** Excluding small odd divisors of $p-1$ via $p \equiv -1 \bmod s$ and counting bounded-height packet primes against $R - 1$ Linnik classes proves $p \nmid \sigma(u)$ for odd $\sigma(u)$ with $\log u \le c(\log p)^2$. |
| 333 | `E410-cp333-bounded-square-pools` | **Pass (verified finite exclusion).** Independent zero-import $O(k\log k)$ divide-and-conquer bitmask elimination reproduces exact initial row counts (`5,656`, `8,311`, `12,007`) and `0` surviving rows across all three pools. |
| [334](../checkpoints/cp334.json) | `E410-cp334-cyclotomic-spill` | **Pass (unconditional).** Conjugate ratio in $\mathbb{Q}(\zeta_d)$ eliminates $\log p$ from linear-form height; BMS (2006) Thm 9.4 + ramification $v_\ell(\Phi_d(p)) \le 1$ give (1)–(4); uses `E410-cp258-isolate` (CP348: Pass). |
| 334 | `E410-cp334-uniform-index` | **Pass (unconditional).** Pigeonhole class-number bound $\log h_K = O(n\log(2n))$ + BMS Thm 9.4 yield spill $> H^{\theta-\varepsilon}$ for $d \le (\log H)^\kappa, |S| = O((\log H)^r), \kappa + r < 1$. |
| 334 | `E410-cp334-intermediate-cancellation` | **Pass (unconditional).** Exact ratio (6) cancels all selected huge intermediate powers (including mergers); parity guarantees $\Lambda \neq 0$, yielding spill/outside-supply bound (7). |
| 334 | `E410-cp334-heavy-alternation` | **Pass (unconditional).** Applies `intermediate-cancellation` to three-date odd-start alternation (9), forcing $> H^{\theta-\varepsilon}$ outside log size. |
| [335](../checkpoints/cp335.json) | `E410-cp335-reduced-exchange` | **Pass (unconditional).** Boundary product equals product of selected Euler factors after output-input cancellations; reduced height obeys (3) and matched returns force gain $\ge \log 2$. |
| 335 | `E410-cp335-compensating-exchanges` | **Pass (unconditional).** Carathéodory + Cramer + Hadamard construct a strictly positive separating functional on projected exchange vectors under (5) or rank condition (10). |
| 335 | `E410-cp335-massive-small-bases` | **Pass (unconditional).** 2-adic valuation positivity / strict Euler gain ensures nonvanishing after inverse Euler correction; pigeonhole base-size gap gives $\ge H^{1-\varepsilon}$ reduced boundary height (6)–(9). |
| 335 | `E410-cp335-two-date-rebuild` | **Pass (unconditional).** Congruence and odd-square parity yield nonreturning output + outside supply $\ge \log(p/2)/(F+1)^k$ in (6)–(7), plus singly-supplied variant without squareness. |
| [336](../checkpoints/cp336.json) | `E410-cp336-deep-supplier-lists` | **Pass (unconditional).** Product packing bounds aggregate intrinsic input after setting aside $m-1$ deepest suppliers and controls the $m$-th intrinsic depth in (1)–(2). |
| 336 | `E410-cp336-light-two-step-supply` | **Pass (unconditional).** Extends base-log allowance via `deep-supplier-lists` + `product-threshold`, proving deficit (5) for rebuilding a $> (1/4+\varepsilon)H$ odd-square power in two updates through light rows. |
| 336 | `E410-cp336-depth-cutoff-band` | **Pass (unconditional).** For $\theta + x/2 < 1$, charges only excess above $B$ of the single preferred outside supplier in band bound (6)–(7). |
| [337](../checkpoints/cp337.json) | `E410-cp337-backward-compression` | **Pass (unconditional).** Backward trimming selects bounded supplier lists per receiver with discarded mass $\le 4W + O(H^\beta)$ in (1)–(2). |
| 337 | `E410-cp337-wide-return-supply` | **Pass (unconditional).** After compression, pure rational separation and geometric base gap force outside supply (3) across arbitrarily wide odd-square intermediates of length $\le c\log\log H$. |
| 337 | `E410-cp337-descendant-reunion-budget` | **Pass (unconditional).** Charges disjoint near-reunion blocks of a single descendant family against one input budget (6)–(7). |
| [338](../checkpoints/cp338.json) | `E410-cp338-traffic-and-delay` | **Pass (unconditional).** Actual traffic width bounds (including $\ell = 1$ edge case) extend delay range and cover smaller-base endpoints in (1). |
| 338 | `E410-cp338-inventory-diversity` | **Pass (unconditional).** Bounds observed concentrated dates by number of distinct inventories / dominant labels times single-family budget (2). |
| 338 | `E410-cp338-polynomial-endpoint-replacement` | **Pass (unconditional).** Separating endpoint prime logs from spill cofactor prices label replacement in (3)–(4) under concentration. |
| [339](../checkpoints/cp339.json) | `E410-cp339-collective-spill` | **Pass (unconditional).** Combines deep-supplier compression with linear forms to bound collective odd-row stock in terms of full spill $W$ and $U$ in (1)–(3). |
| 339 | `E410-cp339-required-medium-predecessor` | **Pass (unconditional).** Concentrated successor ($\le H^{1-\delta}$ outside sparse polynomial primes) forces predecessor stock below $\exp(H^\alpha)$ ($\alpha < \min(\delta, 1/2)$) to be power-small, and for $\delta > 1/2$ forces intermediate bases with $A^\kappa$-rough full lengths. |
| [340](../checkpoints/cp340.json) | `E410-cp340-two-step-residual-debit` | **Pass (unconditional).** Initial residual cannot alter large intermediate columns above its packet size; corrected two-step stock identity yields lower bound (2) on both smaller-base spill and terminal feed. |
| 340 | `E410-cp340-interval-flow-attribution` | **Pass (unconditional).** Confines both flows to the stated base interval ($b > \rho, b < \alpha/2 < 1/2 \implies \delta = 1 - \rho > 1/2$ and $1 - \delta < b < 1/2$, matching CP339 §2) with full interval rows from original bundle when $b > \rho$. |
| [341](../checkpoints/cp341.json) | `E410-cp341-split-ideal-order` | **Pass (unconditional).** Unit absorption (including $b = 3$ in $\mathcal{O}_F/3\mathcal{O}_F$), BHV (2001) Thm 1.4 ($2j \le 30$), and independent exact trace enumeration across all odd $j \in \{3..15\}, a \in \{1,2\}$ confirm sole exception $(q, d) = (3, 5)$, backed by 21 direct HNF ideal-order checks. |
| 341 | `E410-cp341-dominant-square-completion` | **Pass (unconditional).** Imaginary quadratic class-number bound $h_F \ll \sqrt{b}\log(2b)$ yields $(q-1)\sigma(R) \gg d^2/(\log 2d)^2$ (1), forcing an even date within two updates when $q \le H^x, R \le H^\delta, x + \delta < 2$. |
| 341 | `E410-cp341-residual-square-class-reuse` | **Pass (unconditional).** Fixed $q$ and field $F$ fix the odd clock $d$ away from $(3,5)$; varying $q$ with pairwise coprime clocks in one field draws against $\log h_F = O(H^\rho + \log H)$. |
| [342](../checkpoints/cp342.json) | `E410-cp342-quadratic-projection` | **Pass (unconditional).** Quadratic subfield inside $\mathbb{Q}(\zeta_\ell)$, principal-relation lattice + regulator + Minkowski 2nd theorem + BMS Thm 9.4 (including ramified $\ell$ norm accounting) prove (1)–(3). |
| 342 | `E410-cp342-odd-spill` | **Pass (unconditional).** Combines `quadratic-projection` with `product-threshold` (including zero-spill CRT count and unrestricted binary row) to prove combined mass $\le H^{o(1)}(1+W)^4$ and $W \ge H^{1/4-o(1)}$ for any odd full successor. |
| 342 | `E410-cp342-two-updates` | **Pass (unconditional).** Rules out odd final date in two-update reconstruction under joint width range (11) without middle width assumption (binary row kept via $0 < 1 - p^{-e-1} < 1$ without parity), giving upper density $\le 1/3$ along zero-gain prefixes. |
| [343](../checkpoints/cp343.json) | `E410-cp343-band-suppliers` | **Pass (unconditional).** Combines `odd-spill` and `deep-supplier-lists` to prove $O(1)$ qualifying source bases per small recipient across the entire band and bounds (3), (6)–(8). |
| 343 | `E410-cp343-occupied-heights` | **Pass (unconditional).** Short-interval height cover for sparse profiles (9) ($\rho + 3y/2 < 1$) bounds actual cumulative gain, visits, nearby small-prime dates, and conditional-on-frequency prefix lower bound (12). |
| [344](../checkpoints/cp344.json) | `E410-cp344-unique-predecessor` | **Pass (unconditional).** Under single-recipient range (1), fixes one dominant prime-length predecessor power across the entire band with base bound (2) and outside log size $\le H^{\eta + o(1)}$. |
| 344 | `E410-cp344-three-step-lengths` | **Pass (unconditional).** Three-update segment (5) with two odd ending dates forces all but $O(H^{1-c})$ of date-1 log size onto prime-length suppliers dividing $q - 1$, yielding distinct-length counts (6), (8) and stronger matching-endpoint counts. |
| [345](../checkpoints/cp345.json) | `E410-cp345-across-heights` | **Pass (unconditional).** $r \le H^x \implies H \ge r^{1/x}$ closes small-$H$ variation and $v^2 - \frac{2}{3}(v - \rho) > 0$ gives $u + x/v < 2$; terminal prime fixes dominant predecessor across all admissible heights, injective on powers with height separation (1)–(3). |
| 345 | `E410-cp345-same-start-suppliers` | **Pass (unconditional).** Under $\rho_0 < 1/2$, each initial pair $(p_0, d_0)$ fixes its full intermediate supplier list above threshold, with disjoint lists for distinct lengths at one initial prime and logarithmic lower bound (5)–(6). |
| 345 | `E410-cp345-distinct-start-budget` | **Pass (unconditional).** Bounds distinct initial pairs at a fixed label or with large shared length divisor by $K / \log M$ (with $\log\log M$ loss for changing labels), where $K$ counts large prime factors of $q - 1$. |

---

## 2. Dependency Reconciliation and Independent Reimplementations

- **Upstream dependencies:** Every claim in CP331–CP345 depends solely on internal CP329–CP344 claims (all Pass in CP346/CP347), `E410-cp310-static-graph-transfer` (CP322: Pass), and `E410-cp258-isolate` (CP348: Pass). No claim in CP331–CP345 relies on any failed, gap, or qualified part of CP301–CP322.
- **Primary external citations checked:** Bugeaud–Mignotte–Siksek (2006, *Ann. of Math.* 163, Theorem 9.4) for CP334/CP342; Bilu–Hanrot–Voutier (2001, *J. Reine Angew. Math.* 539, Theorem 1.4) and Nagell/Cohn for CP341; Xylouris (2011) uniform Linnik constant for CP331/CP333.
- **Decisive independent exact reimplementations (`research/experiments/cp347_audit/independent_audit.py`):**
  1. **CP333 bounded square pools:** Completely independent $O(k \log k)$ divide-and-conquer bitmask elimination using FLINT factorization verified by exact multiplication back and GMP primality checks on every factor: reproduces `(20000, 3, {2,4,6}): 5656 -> 0`, `(50000, 11, {2,4,6}): 8311 -> 0`, and `(100000, 5, {2,4}): 12007 -> 0`.
  2. **CP341 Lucas trace enumeration & ideal-class orders:** Independent enumeration of all odd $j \in \{3, 5, 7, 9, 11, 13, 15\}$, $a \in \{1, 2\}$, and all odd divisors $Q \ge 3$ of $a^j \pm 2$ with $\gcd(a, Q) = 1$ (testing every odd divisor, not only prime powers) finds the **sole** hit $(j, a, Q, V_j) = (5, 2, 3, 2)$ with $a^2 - 4Q < 0$. Independent exact 2×2 HNF ideal multiplication and reduced binary quadratic form checks across all 21 pairs $(q, d) \in \{3, 5, 7, 11, 13, 17, 19\} \times \{3, 5, 7\}$ confirm exact order $1$ at $(3, 5)$ and exact order $d$ on all 20 other pairs.

---

## 3. Separate Review of Unsealed Drafts (Excluded from Sealed Claim Table)

Per verifier policy, unsealed drafts are tracked separately from sealed claims:

1. **`research/notes/cp333_draft/ONE_PRECEDING_STEP.md`** (unsealed precursor draft preserved in `cp333.json` evidence, superseded by sealed `cp333/PREDECESSOR_AND_SQUARE.md`):
   - **Status:** Unsealed superseded draft; paper argument and exact finite instance ($q = 7, F = 2, p = 1451, r = 113044883819869$, $7^2 \parallel U_3(p)$, $p^2 \parallel U_5(r)$, $U_5(r) \equiv 2 \bmod 3$) independently verified in `INDEPENDENT.json`. Its middle state fails squareness visibly mod 3; sealed `cp333` §1 upgrades it to pass all local square tests through $\lceil \log p \rceil$ and at $p$.
2. **`research/notes/cp341_draft/RADICAL_AND_CLOCK_CONTROLS.md`** (unsealed post-CP340 diagnostic, NOT in `cp341.json`):
   - **Status:** Unsealed diagnostic note. §1's unconditional implication (A)–(B) forcing $abc$-quality $\gg A^{\kappa - r_0}$ on a single initial packet (and its explicitly conditional contradiction against classical integer $abc$) follows cleanly from `CP339 §2` and `CP340 (1)`. §2's exact packet-gcd identity $\gcd(U_{d_u}(q), U_{d_v}(q)) = U_{\gcd(d_u, d_v)}(q)$ forcing identity or disjointness of large bases $\log p > H^\alpha$ when $L_v - L_u \le H^\rho$ ($\alpha > \rho$) is exact (verified independently across 390 $(q, a, b)$ triples in `INDEPENDENT.json`).

---

## 4. Reproduction

From `erdos-410` in PowerShell using the pinned environment (CPython 3.12.13, SymPy 1.14.0, gmpy2 2.2.1, python-flint 0.7.1):

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp347_audit/independent_audit.py
~~~

Outputs are saved in [INDEPENDENT.json](../../experiments/cp347_audit/INDEPENDENT.json). All 42 sealed source hashes and both unsealed draft hashes match, all supplied replays exit `0` matching archived `OUTPUT.txt` files, and all independent exact checks (including all three CP333 pool eliminations and CP341's Lucas trace and ideal-order checks) pass.
