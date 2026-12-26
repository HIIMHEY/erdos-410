# cp238 · Solver continuation following Gemini's interrupted projection build

Unpublished local work on the uniform superpolynomial auxiliary theorem. Head cp237. Erdős #410 remains open. This record supplements RESUME_AFTER_PROJECTION.md. The incoming file was newer than the handoff, with SHA-256 89B0F3209785F3C7A777D1B445C7280E8726DBC02D32CF302DF93518106C0F45. The older copy was not restored. No change to the manuscript, the audit, frozen targets or the first thirteen modules.

## Compiled locally

Commands from the problem root in the pinned normal-user WSL environment of RESUME_AFTER_EXACT.md. Replace NAME by each listed suffix. Lean 4.33.1 and the same pinned Mathlib.

```powershell
wsl.exe -d Ubuntu --cd "C:\Users\chang\Projects\Math Proofs\erdos-410" --exec bash research/scripts/run.sh lake build Research410.Lemmas.CP238NAME
wsl.exe -d Ubuntu --cd "C:\Users\chang\Projects\Math Proofs\erdos-410" --exec bash research/scripts/run.sh lake env lean -DwarningAsError=true "/mnt/c/Users/chang/Projects/Math Proofs/erdos-410/research/notes/cp238_work/CheckSingleWord.lean"
```

All four builds exited 0 and printed no warnings.

- Projection 70CC99F445DE42B2C1021BBEB406FEA685E8F2ECF31904F30B439DCE29C31520 (8716 jobs). Gemini's §4 and affine span bridge repaired by Codex. The incoming file failed at lines 38, 45, 65, 67, 89, 124, 1091, 1093, 1104. Use explicit scalar identities, coefficient symmetry, the correct order in Finsupp.single_eq_of_ne and Algebra.finrank_eq_of_equiv_equiv for the commuting square of equivalent fields. Ordinary LinearEquiv.finrank_eq requires identical base fields.
- Components A72D3706CAC6BFA0A505C2870A265717EE81A57B6797AF099BCB20B9195DC34A (8716 jobs). Codex. Transfer polynomial degree and vanishing, minimal-prime colouring from AG2, integer samples and coordinate nonconstancy from a pair, rank theorem to ComponentBound.
- Boxes BBBA97B8667EE0630AA420F3B95132B387F8CC14BC113BE31335A68407D8FD8A (8717 jobs). Codex. For any η > 0 a fixed R gives a colouring of all realizations of each word of length ≤ floor(X^(1/8)) by ≤ X^η colours for sufficiently large X. Each colour with a coordinatewise distinct pair has a single component of degree ≤ chartDegree b R matching every member. §8 can first choose this on each fixed end and then pigeonhole pairs of colours across samples and words. No disjointness assumption across words.
- SingleWord 74E10A40FD6378A0E4ED3AA12AB1EEDFB9CD63993216ED2329EC920FD1AB7019 (8718 jobs). Codex. Uniform slot bound, uncut block, exclusion of long VarWordRep with a realization, single_word_corollary. Only two disjoint samples of one colour are needed to obtain a contradiction for a sufficiently long word.

CheckSingleWord.lean exited 0. Printing the transitive axioms of the six milestones returned

```text
'Research410.CP238.exact_prefix_varDim_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research410.CP238.VarWordRep.projectSubword' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research410.CP238.AffineCurve.toAffineSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research410.CP238.affineIso_of_fullRank_projections' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research410.CP238.component_colouring' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research410.CP238.single_word_corollary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are local checks of imported declarations. Strict source checks of all modules and protected verification of the full uniform theorem remain pending. The next obligations are §8 (many-word bound) and §9 (deducing a short rough interval and the window). No new protected acceptance is claimed. Do not publish cp238.
