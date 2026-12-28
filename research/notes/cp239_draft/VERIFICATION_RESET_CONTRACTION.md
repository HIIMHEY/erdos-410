# $L^2$ Reset-Contraction Theorem (W6 §4 / Z2 Part C), Independent Check

**Protected acceptance** for [Audit239.resetContraction](ResetContraction.lean.in), positive auxiliary target formalizing the exact $L^2$ reset-contraction inequality of [TWO_SAMPLES.md](TWO_SAMPLES.md) (W6 §4) and [JET_STOP.md](JET_STOP.md) (Z2 Part C) for arbitrary connected marked sequences of partitions on `Fin s`, using [the standalone proof](ResetContraction.lean). [Full protected receipt](RESET_CONTRACTION_COMPARATOR.log) and [strict workbench check including axioms](RESET_CONTRACTION_STRICT.log).

## Semantic and Integrity Audit

- The frozen challenge [ResetContraction.lean.in](ResetContraction.lean.in) was created and typechecked prior to writing [ResetContraction.lean](ResetContraction.lean), with its sole `sorry` in the target theorem slot.
- **Zero custom definitions in the frozen challenge.** Partitions at step $k \in \mathrm{Fin}\,L$ are represented by arbitrary maps `blk k : Fin s → ℕ`, mark sets by `mark k : Finset (Fin s)`, connectivity by `Relation.ReflTransGen`, and reverse-order composition $Q_{L-1} B_{L-1} \cdots Q_0 B_0 x$ by `(List.finRange L).foldl`.
- **Full generality:** Holds for all `s ≥ 1` (including the singleton case `s = 1`) and all signed real vectors `x : Fin s → ℝ`, strictly covering both the nonnegative deficit vectors of W6 §4 and the clipped positive parts $v_t^+$ of Z2 Part C.
- **Formalized mechanism:** Exact block-wise Pythagorean identity (`block_pythagoras`, `avgBlock_pythagoras`), elementary `Finset` gap partition on `insert 0 (univ.image x)` without list-sorting dependencies (`exists_large_gap`), step-by-step dichotomy between energy loss $\ge (b - a)^2 / 2$ and gap-side preservation (`step_drop_or_preserve`, `foldl_drop_or_preserve`), and contradiction with connectivity plus mark existence.
- No prior `cp238` or `cp239` proof module was imported or rebuilt.

## Environment and Receipts

- **Lean / Mathlib / Comparator:** Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Comparator commit `19e111e2141cf333c7daff0f64c5f24acc91dd2e`.
- **Strict check (`RESET_CONTRACTION_STRICT.log`):** `lake env lean -DautoImplicit=false -DwarningAsError=true --stdin`, exit code `0`, transitive axioms strictly `[propext, Classical.choice, Quot.sound]`.
- **Protected judge (`RESET_CONTRACTION_COMPARATOR.log`):** `wsl.exe -d Ubuntu -u erdos410-judge --exec /usr/bin/python3 -I -B erdos-410/research/notes/cp239_draft/verify_reset_contraction.py`, SEAL exit `0` (`checked_paths: 170384`, inventory `748eb522893e61aa5e89d9323873ba5b3055c746c7fdd2f1089d769ce6dd9552`), `accepted: true`, `comparator_exit: 0`, `source_check: null`, `elapsed_s: 25.59`, host exit code `0`.

## SHA-256 Hashes (Windows)

~~~text
0247EC86AAE55CB65B0EB57DD250B850C96F48D2D7CE778A99B690575EF7FA02  ResetContraction.lean.in
51CEC0B52EAF7C673EE3B1BA3F27211A8297017EE83FC2D26C5E252EF68EDF86  ResetContraction.lean
A71BBFCF3971F50B10EBFFDFD8C7538440630845CEC2C652A721A28DEC8B9B2A  verify_reset_contraction.py
84598F1A4957E0C2B898C9554DDA70C573EB7C39E2F99D7DD9578B612467DCDF  RESET_CONTRACTION_COMPARATOR.log
E081DE58AA0AF016BEF5A2982CA928D986364C3BE05C8B57EE21BB5E6FE13ABD  RESET_CONTRACTION_STRICT.log
~~~
