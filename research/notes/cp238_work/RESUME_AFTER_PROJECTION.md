# Solver Handoff · cp238 (Unpublished) — Resume at `CP238Projection.lean`

Stopped at operator's request (usage budget). Published head remains `cp237`. Erdős #410 remains **OPEN** in both polarities. Do **NOT** publish `cp238`. Keep `reference/410.lean`, frozen targets, sealed checkpoints, existing verifier records, `research/notes/cp238/`, `research/notes/cp238_work/PAPER_AUDIT.md`, ChatGPT Space, and `docs/paper-cp128/` untouched.

## Current File Status

Pinned environment: Ubuntu WSL2, Lean 4.33.1, Mathlib rev `0df444a360eaa60ab8c11dca51a86af692955474`, `autoImplicit = false`.
Build command from `C:\Users\chang\Projects\Math Proofs\erdos-410`:

```powershell
wsl.exe -d Ubuntu --cd "C:\Users\chang\Projects\Math Proofs\erdos-410" --exec bash research/scripts/run.sh lake build Research410.Lemmas.CP238Projection
```

### 13 Previously Compiled Green Modules (unchanged, verified & backed up)

All 13 modules listed in [RESUME_AFTER_EXACT.md](RESUME_AFTER_EXACT.md) remain green and untouched (`CP238Growth`, `CP238Transfers`, `CP238Spacing`, `CP238WeightedLen`, `CP238Rank`, `CP238CurveDef`, `CP238RealCurve`, `CP238Heights`, `CP238AlgGeom`, `CP238Poles`, `CP238Gauss`, `CP238Variety`, `CP238Exact`). Snapshotted in scratch backup `codex_13_green/`.

### Newly Authored Module (build interrupted at wrap-up; NOT yet compiled green)

- `research/Research410/Lemmas/CP238Projection.lean`
  - Size: `75,136` bytes | mtime: `2026-12-26T11:18:51.1916874+08:00`
  - SHA-256: `575E082551BA985C8F244A4D8CD16AD55E404DEED00C0702C0A1030033C0807C`
  - Backup copy saved at: `C:\Users\chang\.gemini\antigravity\brain\526b70d4-1a5d-4145-921b-aefc73626979\scratch\cp238_backups\wip\CP238Projection.lean`
  - Status: **DRAFTED, UNCOMPILED** (first Lake build was terminated cleanly before completion to respect session budget). Zero `sorry`/`admit`/custom axioms. No file reversion occurred.

### What `CP238Projection.lean` Implements (completes §4 + §8 geometry bridge)

Imports `Research410.Lemmas.CP238Exact`.

1. **Affine polynomial decomposition:** `eq_affine_of_totalDegree_le_one`, `affineMapOfPolys`, `affineMapOfPolys_coordPoly`, `affineMapOfPolys_pullback_X`, `affineMapOfPolys_eval`.
2. **Reachability → `FullFuture`:** `orderedWord_reaches_of_slice`, `orderedWord_isConnected_of_eq`, `fullFuture_of_b_connected_segments` (bridges `Realization.reachability` over `b` step-disjoint connected segments to `VarWordRep.FullFuture`).
3. **Pullback embeddings:** `isPrime_comap_pullback`, `projCoordHom`, `projCoordHom_injective`, `projFuncHom`, `projFuncHom_injective`, `projFuncHom_onVar`.
4. **§4 Projection curve theorem:** `exact_prefix_varDim_eq_one` (uses `VarWordRep.no_independent_pair`, `AlgebraicIndependent.iff_transcendental_adjoin_image`, `IntermediateField.finiteDimensional_adjoin`, denominator clearing to `Algebra.adjoin`, and `IsTranscendenceBasis.cardinalMk_eq_trdeg`).
5. **Subword projection packaging:** `VarWordRep.toCurveWordRep`, `VarWordRep.toCurveWordRep_isExact_iff`, `CurveWordRep.toVarWordRep`, `VarWordRep.projectSubword` (packages `ag3_linear_projection_curve`, `toAffineCurve`, `exactness_descends_projection`, and integer realization preservation).
6. **Affine span & §8 gluing bridge:**
   - `affineSpanOfFamily`, `ambientAffineSpan`, `CurveWordRep.spanSubmodule`, `CurveWordRep.rank` (`2 ≤ rank ≤ r + 1`).
   - `AffineCurve.projectOfInverse` and `AffineCurve.toAffineSpan` (inductive coordinate basis extraction with `1`, explicit right inverse `ψ`, `C'.InAffineSpan`, and `s' + 1 = finrank ℂ (ambientAffineSpan C.P)`).
   - `CurveWordRep.transportProj`, `CurveWordRep.transportProj_matches`, `CurveWordRep.transportProj_isExact`.
   - `affineIso_of_fullRank_projections` (builds `Φ : AffineIsoC r_plus r_minus` and right inverse `ψ_p : AffineMapC r_plus r_W` directly from two full-rank projections onto curves in their affine spans).

## Immediate Next Steps in Priority Order

1. **Compile & fix `CP238Projection.lean`:**
   Run `lake build Research410.Lemmas.CP238Projection` and fix any Lean 4.33.1 elaboration/API mismatches until it builds with 0 errors and 0 warnings.

2. **Create & build `CP238SingleWord.lean` (finishes §3/§5 bridge + `single_word_corollary`):**
   Import `CP238Projection`, `CP238Rank`, `CP238WeightedLen`.
   - Implement terminal log-box pigeonholing (`log p ∈ [0, b log X]`, mesh `X^(-κ)`, at most `(⌈b log X * X^κ⌉₊ + 1)^b` boxes).
   - Implement reusable `exists_varWordRep_of_box`: applies `real_taylor_rank_bound` + transfer equations of degree `≤ b` + `ag2_component_decomposition` (`D₀ := b ^ Nat.choose (R₀ + b) b`) + pigeonhole over minimal primes to extract `P` (`varDeg P ≤ D₀`), `R : VarWordRep P W`, and `≥ S.card / D₀` matching integral samples (nonconstancy / transcendence follows from `≥ 2` pairwise prime-disjoint samples).
   - Prove `single_word_corollary`: for fixed `b ≥ 2`, `ξ > 0`, pick `κ := ξ / (8 * b)`, get `R₀, X₀` from `real_taylor_rank_bound`, `D₀ := b ^ Nat.choose (R₀ + b) b`, `J₀ := Nat.choose (R₀ + b) b`, `S_max := b ^ 2 * D₀`, `A := Dexp S_max S_max + 1`; apply `R.simultaneous_exact_cuts`, find a contiguous exact gap of length `≥ ⌈(log X)^(Dexp S_max S_max)⌉₊`, apply `R.slice_exact`, `R.exact_interval_weights`, `Realization.toSlotData`, and contradict `weighted_slot_length_bound`.

3. **Create & build `CP238Words.lean` (§8 `unlabelled_word_count_bound`):**
   Import `CP238SingleWord`, `CP238RealCurve`, `CP238Heights`.
   - Strong induction on max width `w ≤ b` (universal in `A : ℕ`, `ξ > 0`, `ε > 0`).
   - Disconnected words & bounded connected segments (`≤ K` step-disjoint connected segments) via `restrictComponent` + `restrictComponent_width_lt` + peeling shortest connected prefixes/suffixes.
   - Pass to exact `CurveWordRep` class `𝒞(w, L, ξ/3, D, R₀)` via `exists_varWordRep_of_box`, `simultaneous_exact_cuts`, `fullFuture_of_b_connected_segments`, and `VarWordRep.projectSubword`.
   - **Tip (finitary rank induction):** Induct directly on `r` from `0` to `R₀ + 1` (for fixed `w, R₀, D`, universal in `A, ξ, ε`) instead of taking subsequences: at rank `r`, the IH immediately gives subpower count `≤ X^(ε')` for all rank `< r` words uniformly for large `X`.
   - Peel `J₁ = Nat.choose (R' + b) b + 1` `(rank-r block + b-connected right padding)` groups from left and right; fix ends & length & touching permutation; pair of end boxes; `exists_varWordRep_of_box` on combined end samples; pick common component pair `(V_-, V_+)` and exact block+padding; project to fixed curves `C_-, C_+` via `VarWordRep.projectSubword` + `AffineCurve.toAffineSpan`; identify individual word curves with `C_-, C_+` via `affineCurve_inter_card_le`; invoke `affineIso_of_fullRank_projections` + `CurveWordRep.transportProj`; pull back a pole `v` (from `exists_curveVal_pole_trivial_on`) and apply `exact_positive_total_forces_poles`; contradict with `curve_map_count_bound` + `card_unlabelled_words_of_fixed_map_le`.

4. **Create & build `CP238Window.lean` (§9):**
   Import `CP238Growth`, `CP238Words`.
   - Prove `rough_interval_length_bound` by induction on max width `w ≤ b` using `RoughOrbit.prime_visit_bound`, `RoughOrbit.greedy_disjoint_windows`, `single_word_corollary`, prefix-tree stopping at `< X^(δ/2)`, bounded branching, and `unlabelled_word_count_bound`.
   - Deduce `theorem window : Research410.CP238.Window` via `RoughOrbit.ofNotWindow`.
   - Deduce `theorem uniformSuperpolynomial : Research410.CP238.UniformGrowth := growth_of_window window`.

5. **Strict Verification & Protected Comparator:**
   - Run `lake env lean -DwarningAsError=true` on every `CP238*.lean` module.
   - Run `#print axioms Research410.CP238.window` and `#print axioms Research410.CP238.uniformSuperpolynomial` — verify ONLY `[propext, Classical.choice, Quot.sound]`.
   - Author `research/notes/cp238_work/verify_uniform.py` modeled on `research/notes/cp238/verify_aux.py`, staging all `CP238*.lean` modules in memory as `Submission.CP238*` targeting `Audit238.uniformSuperpolynomial` in `research/notes/cp238/Uniform.lean.in`.
   - Run as `erdos410-judge` and save canonical/staged hashes, seal output, exit code, and full JSON verdict under `research/notes/cp238_work/`.
