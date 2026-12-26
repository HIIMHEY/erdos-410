# Local reduction of the uniform theorem to §8

Solver work, unpublished cp238. Continue from AFTER_SINGLE_WORD.md. Neither the full uniform auxiliary challenge nor Erdős #410 is certified. The implication below has a real premise and is not a submission for the unconditional theorem.

## Current precise obligation

Prove `∀ b : ℕ, 2 ≤ b → Research410.CP238.WordCount b` (definition in CP238WordMass.lean). For every fixed natural A and real ξ, ε > 0, uniformly for all lengths L ≤ ceil(log(X)^A), every finite set of unlabelled length-L words admitting X^ξ pairwise prime-disjoint realizations per word has cardinality ≤ X^ε for sufficiently large X. No cross-word disjointness is assumed. A per-length bound suffices because the number of levels is a fixed power of log X. CP238RunLength.window_of_wordCount and CP238Growth.growth_of_window then prove the exact uniform target.

## New local builds

Pinned environment and commands in AFTER_SINGLE_WORD.md. Each suffix below was built by Lake with exit 0, with no warnings in the listed final versions.

- WordKeys 23A3D048E4168DBB4EFCD482EE6F4D2F86841A4C03CE04A691DEA1B73B5AC532. Finite word encodings. Equal keys plus matching endpoint numberings give a rigid isomorphism. OnInterval.glue joins such maps. key_next gives a common finite bound on branching.
- PrefixMass B0F5B7A9122FF624F4882206B1AD401A600FB66CCB7A12E2ED1B484EE5C2CFF6. At a level count samples in classes of size ≤ K. The increase is bounded by the number of large parent classes times the branch bound times K. No assumption that the parents form an antichain.
- Subpower BBE79DDC99A02387FC34DB7FADD32189E3F9597B35049DC1504509D73D7EA4BE. Closure properties of integer functions of X bounded eventually by every positive power.
- WordMass 02544C059B5FEC8E324C62F911184DF216AAFD57FEF28691516472D3CA284907. Apply §5 at ξ = δ/3. A large prefix class transports to consistent numbering without changing prime sets. WordCount bounds the large parents. The terminal classes are small by single_word_corollary.
- RunLength FAC9C3E5511E97910DF984155E6D8FE0FC754F8FE9C2E0BBEDD45A3517FEBC46. Width induction with one plus the actual maximum over narrower runs, hence that many steps force connectivity. The prime-visit and greedy packing bounds then give a subpower maximum at the next width. The final window uses width ≤ b and X−1 steps, b = max B 2.

CheckReduction.lean was checked by the following command in the problem root, exit 0.

```powershell
wsl.exe -d Ubuntu --cd "C:\Users\chang\Projects\Math Proofs\erdos-410" --exec bash research/scripts/run.sh lake env lean -DwarningAsError=true "/mnt/c/Users/chang/Projects/Math Proofs/erdos-410/research/notes/cp238_work/CheckReduction.lean"
```

```text
Research410.CP238.WordCount (b : ℕ) : Prop
Research410.CP238.window_of_wordCount (hw : ∀ (b : ℕ), 2 ≤ b → WordCount b) : Window
'Research410.CP238.disjoint_packing_of_wordCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research410.CP238.RoughOrbit.longest_subpower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research410.CP238.window_of_wordCount' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The check includes an example of the exact auxiliary formula derived from the word-count hypothesis. A strict pass over all sources, final transitive axiom checks and the protected Comparator remain pending. The manuscript and the cp237 head have not been changed.
