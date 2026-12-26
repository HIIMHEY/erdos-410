# Solver handoff to Gemini · cp238 (unpublished)

Stopped on the operator's request. Published head cp237. Erdős #410 is open in both polarities. The auxiliary superpolynomial theorem also lacks end-to-end Lean and protected acceptance. The earlier protected receipt is only for Audit238.growth_iff_window. Keep research/notes/cp238/, all verifier records (including PAPER_AUDIT.md here), frozen references and targets, earlier checkpoints, cp128 paper and Space untouched. Do not publish cp238.

Work from C:\Users\chang\Projects\Math Proofs\erdos-410 in Solver mode. Read both AGENTS files, ../RESEARCH_METHOD.md, ../CONTEXT_MANAGEMENT.md, ../LEAN_MATHLIB_BEST_PRACTICES.md, CURRENT.md, HANDOVER.md and docs/RESEARCH_METHOD.md. The manuscript, CHECKS.md, Uniform.lean.in and verify_aux.py are in ../cp238/ relative to this note. The original paper and audit still hash to fe51b90dbc0b4429a3d45b93ea9936ce658a7650925f7d3e72babe28809c1a5d and 04e7c96626cfb450a34a58ca305442023746cc7d0d7bda7f7f03cfcb8e409567. Reuse the prior audit. The eight already green modules (Growth, Transfers, Spacing, WeightedLen, Rank, CurveDef, RealCurve, Heights) were untouched and still match the operator's intake.

## Local build status

Pinned Ubuntu WSL workbench, Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, autoImplicit false. An ordinary sandbox WSL invocation returned Wsl/E_ACCESSDENIED. Normal-account WSL with permission worked. In the commands below replace CP238Exact with the indicated module name. File names are relative to research/Research410/Lemmas/.

```powershell
wsl.exe -d Ubuntu --cd "C:\Users\chang\Projects\Math Proofs\erdos-410" --exec bash research/scripts/run.sh lake build Research410.Lemmas.CP238Exact
```

- CP238AlgGeom.lean SHA-256 544EAC3208B9C5233D0823CCF3C13CF3FEE590B6347D9324A9F085615D2EBCC1. COMPILED. Exit 0, 8711/8711, 149s. Fixed the four large declarations using declaration-local budgets and explicit ring/field maps, polynomial lift witnesses, specialization, indexing and projection repairs. Mathlib AlgebraicIndependent.adjoin_of_disjoint and .extendScalars with the scoped IntermediateField.algebraAdjoinAdjoin instances replace the manual denominator argument for tail independence. AG1–AG4 and exists_affine_trdeg_basis_extending available.
- CP238Poles.lean SHA-256 ED83EAC0F768ACB1A266B77A400510EA3D9F8E51B68C38349D9E65C091638F58. COMPILED. Exit 0, 8708/8708, 13s. Pole.normalized_ext, integral_le_one, center and finite_fiber for a PID. Uses localization at the center, the ramification sum and multiplicity. Pole.pole_fiber works directly on k(g⁻¹). Exports exists_curveVal_pole_trivial_on, CurveVal.transcendental_of_pole and card_and_order_curveVal_pole_le.
- CP238Gauss.lean SHA-256 B5D4725EF80F095F33644AEFD0A5A1E32C4D92D9741D2375C6F4542D12C27E85. COMPILED. Exit 0, 8709/8709, 8.8s. Coefficient maximum multiplicativity via first maximizing coefficient, extension by localization, finite extension by the DVR case of finite_fiber. Induction adjoining one generator at a time. exists_curveVal_extend_scaled supplies a single scale for both values and pole orders on the full embedded subfield.
- CP238Variety.lean SHA-256 474E755543938D576FCE122DC8DDF787FBFFB7415159523FF7A18FEB807ACF77. COMPILED as a dependency of CP238Exact. Coord, Func, onVar, toAffineCurve, var_finitely_generated, replace_degree and exists_pole_val_avoiding. The latter takes a finite independent affine family and a chosen index. It bounds orders of *all* affine coordinates while giving value one at the other family members.
- CP238Exact.lean SHA-256 3657C19ECBF4F588CA2B9C796D72AC2B03DEC6DBDA83C985C2DCEBAECDA1A18A. COMPILED. Exit 0, 8715/8715, 39s. Import this module for the entire chain. VarWordRep is the affine representation on a prime variety. Its filtration is the inverse image of the valuation conditions on totalDegreeLeSubmodule, avoiding quotient representatives. simultaneous_exact_cuts, slice_exact, exact_interval_weights, exactness_descends_projection, exact_positive_total_forces_poles, no_independent_pair are complete local Lean lemmas. The last two use FullFuture, which requires every final vertex to be reachable from the specified vertex. No connecting lemma to the count of disjoint segments yet.

These are local builds only. No final strict pass across all modules, transitive axiom audit of the new work or judge run has occurred. A static scan found only two English uses of "admit" in comments of earlier modules. Modules were split to keep repeated builds fast. Local API probes have been removed. Last successful build outputs follow, in order AlgGeom, Poles, Gauss, Exact.

```text
✔ [8711/8711] Built Research410.Lemmas.CP238AlgGeom (149s)
Build completed successfully (8711 jobs).
✔ [8708/8708] Built Research410.Lemmas.CP238Poles (13s)
Build completed successfully (8708 jobs).
✔ [8709/8709] Built Research410.Lemmas.CP238Gauss (8.8s)
Build completed successfully (8709 jobs).
✔ [8715/8715] Built Research410.Lemmas.CP238Exact (39s)
Build completed successfully (8715 jobs).
```

## Continue at §4

1. Start a new CP238Projection.lean importing Research410.Lemmas.CP238Exact. Prove exact_prefix_trdeg_le_one. On a projection keeping coordinates of vertices satisfying VarWordRep.FullFuture, use the actual prime-coordinate family generating the projected coordinate algebra. Suggested route still untested: choose a transcendence basis from this family with exists_isTranscendenceBasis_subset (prove Algebra.adjoin = ⊤ by polynomial induction). Two distinct basis members give an independent Fin 2 pair. Map by the injective coordinate pullback into Func P and contradict R.no_independent_pair. trdeg_quot_eq_natCast and nonconstancy of any retained coordinate then give varDim = 1. For field embedding see the construction of qToP and ι_φ inside ag3_linear_projection_curve. Apply AG3 to bound degree, toAffineCurve to package the projection, then R.exactness_descends_projection for the slice. Prove FullFuture using Realization.reachability on the suffix and lifting the directed path into W. Prove AffineCurve.toAffineSpan using a basis of actual coordinates together with 1, retaining integer sample coordinates and the affine inverse. Keep the rank of the span of 1 and all functions distinct from affine dimension.
2. §5 single_word_corollary. Use real_taylor_rank_bound, terminal log boxes bκ = ξ/8, ag2_component_decomposition and pigeonhole on the actual sample indices. Obtain a VarWordRep with nonconstant coordinates from at least two prime-disjoint samples. R.simultaneous_exact_cuts gives at most choose (r+b) b exceptional edges. Find a long exact gap, use R.slice_exact, exact_interval_weights (S = b²D), Realization.toSlotData and weighted_slot_length_bound uniformly in the finite slot totals. Choose A only after all these constants. Reuse rank/box and component selection for aggregate samples in §8.
3. §8 CP238Words.lean. Width induction, then minimal rank, coherent end words, full rank blocks padded on the right on both ends. Use a pair of end boxes, common components and common curves, the existing affineCurve_inter_card_le, curve_map_count_bound and card_unlabelled_words_of_fixed_map_le. Retain prime disjointness within each word. See the manuscript and PAPER_AUDIT for the precise quantifiers.
4. §9 CP238Window.lean. Prove rough_interval_length_bound via prime_visit_bound, greedy_disjoint_windows, single_word_corollary and bounded branching at first low-count prefixes versus unlabelled_word_count_bound. Use RoughOrbit.ofNotWindow to prove Research410.CP238.window : Research410.CP238.Window. Apply growth_of_window to obtain Research410.CP238.uniformSuperpolynomial : Research410.CP238.UniformGrowth.
5. Strict check each CP238*.lean using lake env lean -DwarningAsError=true and print axioms of both final theorems. Require only propext, Classical.choice, Quot.sound. No admissions, custom axioms, compiler-trust shortcuts or changes of statement. Create research/notes/cp238_work/verify_uniform.py modeled on the immutable cp238/verify_aux.py. Stage all CP238*.lean sources, rewriting their internal imports as Submission.CP238* in memory, replacing only the challenge slot in a separate Spec, using cp238/Uniform.lean.in and target Audit238.uniformSuperpolynomial. Preserve the seal check and trusted verifier. Run from problem root:

```powershell
wsl.exe -d Ubuntu -u erdos410-judge --cd "C:\Users\chang\Projects\Math Proofs\erdos-410" --exec /usr/bin/python3 -I -B research/notes/cp238_work/verify_uniform.py
```

Save exact canonical and staged hashes, commands, exit status, seal output and full JSON in cp238_work. Do not submit a partial proof as the whole challenge. Even successful auxiliary acceptance leaves #410 open. Do not publish cp238.
