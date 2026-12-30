# Architectural Obstruction Analysis of `constantterm/gln`'s Internal Proof Engine for Erdős Problem #410 (cp299)

**Mode:** Solo Solver (negative control / architectural feasibility audit following `cp298`)  
**Target repository audited:** `https://github.com/constantterm/gln`, pinned commit `9924a353b78b2920c20fdf585ae0e302d6206451` (`2026-12-29 01:49:26 -0500`)  
**Status:** Architectural source audit and negative control. No Lean builds, no Comparator runs, no new conditional assumptions on Erdős #410.

---

## 1. Objective and Binary Verdict

In `cp298`, we evaluated the *black-box* theorems of `constantterm/gln` (`abc`, `GRH`, `SharpHigherABC`, and quadratic large sieve) against Erdős #410 and found that even combining classical `abc` with Dirichlet/Dedekind `GRH` leaves three barriers open:

- **Regime I (Bounded-width real-weight boundary):** `AB[2] <-> BA[1], BA[2]` at $H = 50/3$ (survives plain `abc` and prime-power congruences; killed only by rational `SharpHigherABC` via `cp244`), plus higher-$H$ and width $k \ge 4$ squarefree 4-cycles.
- **Regime II (Sub-linear growing prime-length diffuse cloud):** primes $p \le L_t$ with $e_p + 1 = \ell > (\log U)^{1/2 - \delta}$ prime (e.g., $\ell \approx \log L_t$, $M \approx L_t / (\log L_t)^2$ primes), where $U_\ell(p) = (p^\ell - 1)/(p - 1)$ has a large $L_t$-smooth factor.
- **Regime III (Super-linear quadratic diffuse cloud):** primes $p \approx L_t^B$ ($B > 1$), $e_p = 2$, where $U_3(p) = 1 + p + p^2 = q_1 q_2$ is squarefree and collides across $M \approx L_t / (B \log L_t)$ primes into an odd square $a_{t+1}$.

The question tested here is binary:

> *Does reverse-engineering the internal mathematical engine of `GaussianModel/AbcAndZeta` (and `AbcConjecture/NumberFields`) yield either (B1) an elementary, finite-scale, unconditional inequality (analogous to `cp238`/ATG), or (B2) even conditionally on `gln`'s engine, a custom bound strictly stronger than black-box `abc` + `GRH` on Erdős #410's diffuse Regimes II–III?*

**Verdict: NO on both (B1) and (B2).**

1. **(B1) No elementary unconditional extraction:** Every nontrivial arithmetic conclusion in `GaussianModel/AbcAndZeta` (and `AbcConjecture/NumberFields`) passes through **four stacked non-constructive limit/diagonalization layers**. The characteristic-$p$ Witt-jet auxiliary polynomial stage (`gibbsMean` / `poleFactor`) is pure characteristic-$p$ linear algebra and carries zero global arithmetic content without the preceding four non-constructive layers.
2. **(B2) No gain over black-box `abc` + `GRH` on Regimes II–III:** Even treating `FiltrationCone` / `WittVanishing` / `CastelnuovoSeveri` as a black box, three mathematical obstructions—(i) radical-vs-smoothness mismatch, (ii) linearity of the Frobenius pairing in the Zeta branch, and (iii) dimension-vs-height scaling inversion ($M \approx e^{h/B} \gg h$ versus `WittVanishing`'s $h \ge Y^{2^{35} M}$)—prevent the engine from firing on Regimes II or III.
3. **Narrow Regime I exception (conditional only):** `WittJet.exists_isAuxiliary` (`GaussianModel/AbcAndZeta/Vojta/AuxiliaryPolynomial/Main.lean`) and `Atlas.hasForcedRelation` (`WittVanishing/ForcedRelation.lean`) are already formulated for arbitrary finite dimension $N = |\iota|$. In principle, a 2-variable ($N = 2$) Witt-jet atlas could target fixed-width `AB[2]` (`cp298` Theorem 3), where $N = 2$ is fixed and $L_t \to \infty$. However, this remains fully conditional on `gln`'s unreviewed engine and leaves Regimes II–III and unbounded-width Regime I untouched.

---

## 2. Plain-Mathematics Anatomy of `GaussianModel/AbcAndZeta`

Direct inspection of 25 core Lean modules in `GaussianModel/AbcAndZeta/` and `AbcConjecture/NumberFields/` establishes the exact five-stage architecture (called in `Model/Adelic/Defs.lean` *"Alpöge–Anonymous–Claude's Nov. 2026 'Number Theory of Everything'"*):

### Stage 0 — Non-Tree Asymptotic Tensor Functional via Planar Diagonalization
- **Files:** `NonTreeFunctional/Main.lean`, `NonTreeFunctional/Tensor/Functional.lean`, `NonTreeFunctional/VertexReduction/Defs.lean`.
- **Mechanism:** Defines multiplicative functionals $F : \mathrm{Classes}(O, P) \to \mathbb{R}_{\ge 0}$ monotone under Strassen-style asymptotic tensor restriction (`Obeys`), inducing the GHZ rate $\mathrm{ghzRate}_F(y) = \log_2 F(\mathrm{GHZ}_2(y))$ and pseudometric $d_F(p,q) = \mathrm{ghzRate}_F(p,q)$.
- `PlaneNet.hasNonTreeFunctional` proves by contradiction (`by_contra h` against `exists_not_reducesVertices`, using bounded planar Boolean/bit circuits `IsLocalValue`, `DiscModel`, and `DiagonalArgument`) that there *exists* a 4-point functional $F$ violating the tree condition:
  $$\max\big(d_F(0,1) + d_F(2,3),\; d_F(0,3) + d_F(1,2)\big) < d_F(0,2) + d_F(1,3).$$
- The parallel `AbcConjecture/NumberFields/` proof uses the exact same diagonalization root: `AbcConjecture/NumberFields/LiouvilleRule/Model.lean` builds `ModelExists` directly from `Diagonal.noRingIdentity.liouvilleClass` $\to$ `Tiling.model`.

### Stage 1 — Adelic Gaussian Model via Compactness, Markov–Kakutani, and Banach Limits
- **Files:** `Model/Gaussian/Spreading/Main.lean`, `Model/Gaussian/ProductFormula/Rank.lean`, `Model/Gaussian/ProductFormula/LocalDegree.lean`, `Model/Adelic/Defs.lean`, `Model/Adelic/Main.lean`, `Model/Adelic/Pencil/PencilLaw.lean`.
- **Mechanism:** Compactness of `spreadsOfFullRate` + Markov–Kakutani fixed-point theorem (`exists_spreadSizeLE`) + a stage ultrafilter (`stageUltrafilter₂`) convert the curved geodesic functional $F$ into a Sylvester-type `GaussianRank` satisfying a product-formula loss bound (`exists_gaussianRank_sum_loss_le`): the weighted sum of local rank drops at primes $\mathfrak{p} \in P$ is bounded by the archimedean row-norm Hadamard sum.
- Taking a **rotation-invariant generalized limit (Banach limit)** $\mu$ as scale $t \to 0^+$ (`RankFamily.exists_isGeneralizedLimit_hadamardSlack_nonneg`) produces an `AdelicModel K`: an infinite continuous-dimension `RankModule`, local $\mathfrak{p}$-adic lattices `GlobalLattices`, and an invariant global Arakelov `SubspaceHeight` satisfying a pencil capacity law (`height_harderNarasimhanAt_sub_sum_pair_le`).

### Stage 2 — Ultralimit CAT(0) Filtration Cone and Submodular Height
- **Files:** `Lift/FiltrationCone/Defs.lean`, `Lift/Height/Lipschitz.lean`, `WittVanishing/DigitHeight/DivisorPairing.lean`, `WittVanishing/FiltrationLiouville/Main.lean`, `Zeta/ApproximateHeightBound.lean`.
- **Mechanism:** Passes to the **non-principal ultralimit (`hyperfilter ℕ`)** of real filtrations of `M` rescaled by `dyadicScale k = 2^k` (`FiltrationCone F = FiltrationUltralimit M`).
- Regularized height $H_\Lambda(x) = \inf_{(\xi, c) \in \mathrm{limitHeightBounds}} (c + \Lambda\,\mathrm{dist}(\xi, x)) \ge 0$ is subadditive under CAT(0) cone addition (`lipschitzHeight_coneAdd_le`), 1-homogeneous, and submodular under lattice $\sqcap/\sqcup$ (`lipschitzHeight_inf_add_sup_le`).
- Twisting $H_\Lambda$ by local Busemann pairings $\beta_{\mathfrak{p}}$ produces the two master geometric inequalities:
  1. **Filtration Liouville / Slope-Amplification Inequality** (`WittVanishing/FiltrationLiouville/Main.lean`, `mul_relMean_le`): for coprime $u, v \in \mathcal{O}_F$,
     $$\big((a' - a)\nu(v) - (l - l'')r\nu(u)\big)\,\mathrm{relMean}(T \sqcap Y, K) \le 3(l - l')r\nu(u)\,\mathrm{relMean}(T, Y) + O(\text{residual heights}).$$
  2. **Cone-Sum Gain Inequality** (`Zeta/ApproximateHeightBound.lean`, `nearHeightLE_coneSum_sub_gain`): any local pairing gains extracted at primes $\mathfrak{p} \in S$ sum to at most the total cone height plus Lipschitz error.

### Stage 3A — Diophantine / `abc` Branch (`WittVanishing/` + `Vojta/`)
- **Files:** `WittVanishing/FiltrationLiouville/LiouvilleModPrimes.lean`, `WittVanishing/VanishingRange.lean`, `WittVanishing/ForcedRelation.lean`, `Vojta/AuxiliaryPolynomial/Main.lean`, `Vojta/Abc/Chart.lean`, `Vojta/Abc/WittVanishingOnLine.lean`, `Vojta/Abc/SlopeTwo.lean`, `Vojta/Abc/AuxiliaryPolynomial.lean`.
- **Mechanism:** A **third ultrafilter** (`stageUltrafilter F` over primes $p \to \infty$ and depths $k \to \infty$) transfers `mul_relMean_lt` via Jet Duality into `InVanishingRange` $\to$ `Atlas.hasForcedRelation`: an algebraic point $x$ admitting an atlas of local charts with positive average multiplier height forces any pole-clearing characteristic-$p$ Witt-jet auxiliary polynomial $P \in \mathbb{F}_p[X_0, \dots, X_m]$ to decay at $x$, contradicting `heightAtlas` after `JetElimination`.
- The auxiliary polynomial itself (`WittJet.exists_isAuxiliary`, `Abc.exists_isAuxiliary_two_pow`) is a pure characteristic-$p$ linear-algebra / Gibbs-weighted Siegel-lemma dimension count ($m = 2^l$, $D = 512(l+3)$, $M = D + 2984 \implies D/(2D-M) \to 1^+$).
- Effective thresholds are necessarily enormous: `InVanishingRange` (`VanishingRange.lean`) requires
  $$H \ge Y^{2^{35}(s+3)^2 a n}\,\big(1 + \log[F:\mathbb{Q}]\big)^{2^{30} n^2},$$
  where $a$ is the atlas width; even the $m = 1$ warm-up (`SlopeTwo.lean`, slope $2 + 1/(t+1)$) carries additive constant $2^{(4096(t+1))^{11}}(1 + \log[F:\mathbb{Q}])^{2^{60}}$.

### Stage 3B — Zeta / RH Branch (`Zeta/`)
- **Files:** `Zeta/HeightLowerBound/Main.lean`, `Zeta/HeightUpperBound/Main.lean`, `Zeta/HeightUpperBound/Integers.lean`, `Zeta/HeightUpperBound/Tree/FourLines.lean`, `Zeta/CastelnuovoSeveri.lean`.
- **Mechanism:** Upper-bounds `NearHeightLEOn` of `windowStack` on integer boxes `houseBall (exp(y n))` using a four-line parabolic pencil $\{x, x+y, x-y, y\}$ on $\mathbb{P}^1$ (`fibre_lines`) and Hermite trace interpolation (`of_jet`). Lower-bounds it via `nearHeightLE_coneSum_sub_gain` using local Frobenius actions `LocalFrame.IsFrobenius` at primes $\mathfrak{p} \in (Q, 2^w]$, which extract exact prime-power correlations of the Frobenius von Mangoldt function $\Lambda_L(\sigma, m)$. Cancelling the $r \log Q \cdot \mathrm{lebesgueWeight}$ main term yields `CastelnuovoSeveri` $\Rightarrow$ one-sided linear prime-error bound $\Rightarrow$ Dedekind/Artin RH.

---

## 3. Three Structural Obstructions Blocking Transfer to Erdős #410

1. **Non-constructivity / Non-extractability (kills B1):**
   `cp238` and `cp297` succeed unconditionally because every inequality acts directly on finite integers at explicit scale $X, Y$. By contrast, `gln`'s characteristic-$p$ Witt-jet counting (`gibbsMean` / `poleFactor`) has no standalone connection to $\mathbb{Z}$ or $\mathbb{Q}$: the bridge from characteristic $p$ back to global heights is `InVanishingRange`, which depends essentially on all four non-constructive layers (planar circuit diagonalization, Markov–Kakutani + Banach limit, `hyperfilter ℕ`, and `stageUltrafilter F`).

2. **Radical-vs-Smoothness Mismatch and Linearity of the Zeta Branch (kills B2 on Regime II):**
   - In Regime II ($p \le L_t$, prime $\ell = e_p + 1 > (\log U)^{1/2 - \delta}$), the adversarial obstruction is a large *squarefree* $L_t$-smooth factor $q_1 \cdots q_r \mid U_\ell(p)$ with $q_j \le L_t$ and $v_{q_j}(U_\ell(p)) = 1$. Since $\operatorname{rad}(q_1 \cdots q_r) = q_1 \cdots q_r$, there is zero multiplicity deficit (`rad - ℓ = 0` in `Vojta/Abc/Chart.lean`), so `WittVanishing` / `abc` / Vojta detects no multiplier gain.
   - Meanwhile, the Zeta branch (`CastelnuovoSeveri`) only measures multiplicative translations $x \mapsto p^j x$ induced by Frobenius (`LocalFrame.IsFrobenius`), giving linear prime-error bounds (Dedekind/Artin GRH), which `cp298` Theorem 2 already exhausted without touching smooth values of irreducible degree-$(\ell-1)$ cyclotomic polynomials $\Phi_\ell(p)$.

3. **Dimension-vs-Height Scaling Inversion (kills B2 on Regimes II–III):**
   - In `WittVanishing.inVanishingRange`, the height $H$ must dominate an exponential function of the variable/chart width $a$: $H \ge Y^{2^{35}(s+3)^2 a n}$.
   - In both open diffuse regimes of Erdős #410—Regime II ($M \approx L_t / (\log L_t)^2$ primes of height $\log p \approx \log L_t$) and Regime III ($M \approx L_t / (B \log L_t)$ primes $p \approx L_t^B$ with squarefree $1+p+p^2 = q_1 q_2$ colliding into an odd square $\prod_{i=1}^M (1+p_i+p_i^2) = \prod_{j=1}^M q_j^2$)—the exact opposite scaling holds:
     $$M \approx \frac{L_t}{\operatorname{polylog}(L_t)} \;\approx\; e^{h / B} \;\gg\; h = \log p.$$
   - Consequently, even multi-variable Vojta / `WittVanishing` cannot apply to unbounded-width diffuse collision clouds; only fixed-width $N = O(1)$ patterns (such as Regime I's $N = 2$ `AB[2]` barrier) have $h \gg Y^{2^{35} N}$.

---

## 4. Strategic Consequence for Subsequent Solver Work

Do **not** spend further solver time mining `constantterm/gln`'s `FiltrationCone` / `WittVanishing` / `CastelnuovoSeveri` internals for unconditional Erdős #410 bounds or for Regimes II–III. Return directly to unconditional elementary / analytic / multi-step $\sigma$-orbit methods (building on `cp297`'s composite-length Selberg sieve and `cp298` Proposition 4.1's odd-square quadratic reciprocity law) to attack the residual Regime II prime-length cloud on $p \le L_t$ and Regime III quadratic cloud.
