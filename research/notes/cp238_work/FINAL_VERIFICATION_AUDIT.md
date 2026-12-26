# Cp238 independent verification audit

**PASS.** The protected Comparator accepted `Audit238.uniformSuperpolynomial`, the exact uniform superpolynomial growth theorem for the inclusive divisor sum. All 50 live source modules match the accepted source manifest. The fresh Lean check found only the three permitted axioms.

The theorem gives a cutoff for each polynomial degree that works for every seed greater than one. Erdős #410 asks for divergence of the `T`-th roots and remains open. For example, `exp(√T)` eventually exceeds each fixed power while its `T`-th root tends to one.

## 1. Receipt, file integrity, and lockdown

- Before the lockdown, the WSL process inventory showed no running `verify_uniform`, `comparator`, `lean`, or `lake` process.
- `UNIFORM_COMPARATOR.log:1` records 50 canonical file hashes. The filenames and SHA-256 digests all matched the live `research/Research410/Lemmas/CP238*.lean` files, with zero missing, extra, or changed files. The staged manifest has 51 entries including `Spec.lean`. All 51 match the receipt's `modules_sha256` map.
- `UNIFORM_COMPARATOR.log:2` reads verbatim:

  ```text
  SEAL 0 {"checked_paths": 170384, "inventory_sha256": "748eb522893e61aa5e89d9323873ba5b3055c746c7fdd2f1089d769ce6dd9552"}
  ```

- The sole verdict on line 4 has `accepted: true`, `comparator_exit: 0`, and `elapsed_s: 1234.99`. Its diagnostic records `Build completed successfully (8758 jobs).`, including `Submission.Spec` and `AllInputs`, and ends with:

  ```text
  Running Lean default kernel on solution.
  Lean default kernel accepts the solution
  Your solution is okay!
  ```

- The live `research/notes/cp238/Uniform.lean.in` digest, initial manifest's two challenge digests, and final verdict's challenge digest agree with the pin below. The installed `/opt/erdos410-verifier/verify.py:184,253–260` writes the auxiliary `Challenge.lean` in a temporary directory using precisely the challenge text passed by the wrapper. The run's temporary file has expired. The snapshot contains the byte-identical reconstruction at `judge-input/Challenge.lean` and the separately digest-verified submission at `judge-input/Submission/Spec.lean`.
- The current `UNIFORM_COMPARATOR_STATUS.json:1` reads `{"exit_code":0,"target":"Audit238.uniformSuperpolynomial"}`. No stale nonzero status is visible in the current file. Its write provenance is unverified after the reported collision. The protected log supplies the verdict.

Snapshot path:

```text
C:\Users\chang\Projects\Math Proofs\backups\cp238_sealed_20261227_000745\
```

It contains 65 workspace copies, the two reconstructed judge inputs, this report, and the scan appendix. The 67 initial entries matched their sources or the judge receipt before and after locking. The final `SHA256SUMS.txt` covers all 69 payload files. Windows confirmed `attrib +R` on all 50 canonical modules in the workspace and on all 52 corresponding Lean files in the backup, including the two reconstructed judge inputs. WSL confirmed for each of those 102 files that the mode had no write bits and the ordinary account (UID 1000) had no write access.

I inspected `archive_uniform.py:25–95` without running it. It would create a ZIP and a restore record inside `cp238_work` using the 50 canonical modules, selected work logs and scripts, the challenge, manuscript, and build pins. It also gates on and includes `UNIFORM_COMPARATOR_STATUS.json`. This snapshot instead includes `CHECKS.md`, `PAPER_AUDIT.md`, and the exact staged spec, with the Comparator log as its receipt.

## 2. Exact statement and definition fidelity

`Uniform.lean.in:3–13` and the judge's `Challenge.lean:3–13` contain this exact declaration:

```lean
open ArithmeticFunction

namespace Audit238

/-- Independent auxiliary challenge for the entire cp238 paper claim.
The admission marks the challenge slot only. Replace it in the separate proof. -/
theorem uniformSuperpolynomial :
    ∀ d : ℕ, ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ n : ℕ, 1 < n → T ^ d < (sigma 1)^[T] n := by
  sorry

end Audit238
```

The staged `Submission/Spec.lean:10–12` uses the same namespace and states:

```lean
theorem uniformSuperpolynomial :
    ∀ d : ℕ, ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ n : ℕ, 1 < n → T ^ d < (sigma 1)^[T] n := by
  exact Research410.CP238.uniformSuperpolynomial
```

The canonical proof and its proposition in the namespace `Research410.CP238` are, verbatim:

```lean
theorem uniformSuperpolynomial : UniformGrowth := growth_of_window window
```

```lean
def UniformGrowth : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ n : ℕ, 1 < n → T ^ d < (sigma 1)^[T] n
```

These are `CP238Words.lean:160` and `CP238Growth.lean:14–15`, respectively.

- Lean's universal binders range over `Nat` and `∃ N` is standard `Exists`. The implication arrows carry the two inequalities as premises. The cutoff `N` is chosen after `d` and before both `T` and `n`. The domains have witnesses `T = N` and `n = 2`, and include arbitrarily large `T`. No other premises or hidden typeclass parameters occur.
- `sigma 1` elaborates to `ArithmeticFunction.sigma 1`. Mathlib defines `ArithmeticFunction ℕ` as `ZeroHom ℕ ℕ` and evaluation is the underlying function coercion (`ArithmeticFunction/Defs.lean:49–71`). `ArithmeticFunction/Misc.lean:143–144,169` defines the function by the sum of divisor powers and proves `sigma_one_apply`, namely `sigma 1 n = ∑ d ∈ n.divisors, d`. `Nat.divisors` filters `Finset.Ico 1 (n + 1)` by divisibility, including both 1 and `n` for positive `n` (`NumberTheory/Divisors.lean:51,108–121`). Thus `sigma` is inclusive; positivity persists by `sigma_pos_iff`.
- `f^[T]` expands to `Nat.iterate f T`. Its zero clause is `a ↦ a` and its successor clause is `iterate f k (f a)`. Mathlib's `Function.iterate_succ_apply'` gives the equivalent recursion `f^[k+1] a = f (f^[k] a)` (`Logic/Function/Iterate.lean:43–47,58–66,171–176`). There is no index shift.
- Lean core supplies ordinary natural numerals, `Nat.pow T d` with zero exponent equal to 1, `Nat.le`, and `Nat.lt a b = Nat.le (Nat.succ a) b` (`Init/Prelude.lean:1239,1278–1279,1806–1810,1898–1918`). The theorem uses no subtraction, division, or real coercion.
- A fresh Lean `rfl` check identified `UniformGrowth` with the proposition written using explicit `Nat.le`, `Nat.lt`, `Nat.pow`, `Nat.iterate`, and `ArithmeticFunction.sigma`. The same run checked the submitted theorem at that explicit type and checked the sigma sum, the two iterate equations, and inclusion of `n` among its divisors.
- `reference/410.lean:43–44` and `research/Research410/Targets.lean:11–12` use the identical orbit term `(sigma 1)^[k] n`. Their outer operation is the real root limit. The on disk reference and the judge's `410.lean` have the identical digest listed below.

## 3. Soundness and source checks

I read the integrity, anti-cheating, and verification sections of `LEAN_MATHLIB_BEST_PRACTICES.md`. For the fresh axiom check I fed the exact sealed spec to the pinned workbench's `lake env lean -DautoImplicit=false -DwarningAsError=true --stdin`, changing only the import path to the canonical `Research410.Lemmas.CP238Words`. Lean exited 0. The fresh `#print axioms Audit238.uniformSuperpolynomial` output, verbatim:

```text
'Audit238.uniformSuperpolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This agrees with `UNIFORM_AXIOMS.log:4` and `STRICT_SOURCES.log:106`. The closure contains no `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, generated native proof axiom, or custom axiom. The source contains no `native_decide` or `bv_decide` invocation. `eagerReduce` is an entry in the generic export list printed by Comparator. It contributes no additional axiom to this declaration's closure.

- **Source scan.** `LOOPHOLE_SCAN.tsv` in the snapshot lists all 81 hits across the 50 canonical modules, `Uniform.lean.in`, staged `Spec.lean`, and `CheckUniform.lean`, with file, line, column, context, and verbatim text. There are 22 prose hits and 59 code hits, including the one allowed challenge slot at `Uniform.lean.in:11`. All 21 ordinary `decide` calls discharge closed arithmetic or finite side conditions. The six scoped `maxHeartbeats` settings raise elaboration resource limits. The 17 instance declarations and 9 local instance bindings concern auxiliary types, ideal primality, coordinate rings, finite words, or a local decidability predicate. None overrides the target's natural arithmetic, order, sigma, or iteration. The remaining five code hits are two local abbreviations for `endPiece` and three `DFunLike` congruence references. There are zero unresolved hits.
- **Staging.** `verify_uniform.py:19,26–58` pins the challenge, rewrites anchored internal import prefixes, and constructs the spec by adding one import and replacing the one proof slot. An independent byte reconstruction found 79 such rewrites across 48 modules, all at top-level imports and all referencing another hashed module. Representative sites are `CP238Projection.lean:1` (`Research410.Lemmas.CP238Exact` to `Submission.CP238Exact`) and `CP238Words.lean:1–2` (the same prefix change for `CP238MarkedCount` and `CP238RunLength`). Every other canonical byte is identical. `CP238Growth.lean` and `CP238Transfers.lean` have no rewritten imports. The staged spec preserves the challenge's statement. The independent hashes and two `verify_uniform.py --manifest` runs (workspace and snapshot) match the log for all 51 entries.
- **Judge's `source_check: null`.** Installed `verify.py:208–250,253–264` runs `source_markers` when Comparator exits 0. That function returns a string for an encountered admission or axiom marker and `None` after a clean scan. I replayed only `source_markers` on all 51 digest-matched staged files and obtained `None`. The strict build separately enforces warning policy and typechecks each file. The explicit marker scan also checks for unused axiom or constant declarations that could compile under the strict flags.
- **Strict sources.** `check_strict.sh:7–24` invokes Lean with `-DautoImplicit=false -DwarningAsError=true` for the full glob and the supplied check file. The log contains 51 `Checking` and 51 `PASS` records, with an exact filename match for all 50 modules plus `CheckUniform.lean`. There are zero missing or duplicate files and zero warnings, errors, or failures. `STRICT_STATUS.json:1` records exit 0 and both flags. The strict log records filenames and diagnostics. The Comparator receipt supplies the per-source hashes and the independent kernel replay.

## 4. Reproduction pins

| Item | Value |
| --- | --- |
| `research/lean-toolchain` | `leanprover/lean4:v4.33.1` |
| Lean release commit, workbench and judge | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib, Lake lock and both installed checkouts | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Comparator commit, receipt and installed judge | `19e111e2141cf333c7daff0f64c5f24acc91dd2e` |
| Installed Comparator binary SHA-256, matches judge control | `514de8d2acbd6e0102575cd2c575e336b7c4a40daf3ae66abe97cef5e1e6b02a` |
| Installed `verify.py` SHA-256, matches judge control | `d44a895bd118958bfe146cbf411ecbcaee05e33a3a3cef9e99daf7b4c059d786` |
| Challenge SHA-256 | `964df6982b4f4c92b3d0ef33648706b96fb8e4db61de37701a1dca19e9f8afaf` |
| Staged `Spec.lean` SHA-256 | `d3e8bbb5a623cda5fadd1bc12e918a9d695176bd96e28edecb38e391a30dec18` |
| Judge inventory SHA-256, captured seal and live inventory | `748eb522893e61aa5e89d9323873ba5b3055c746c7fdd2f1089d769ce6dd9552` |
| Comparator log SHA-256 | `26787a325169b12fa1e46badcc0cefe2db1ad13bbb89b5d4a71578599e4013ff` |
| Frozen `reference/410.lean` SHA-256 | `da1fccaf21a342355937acdc1a6123de46811b99fb1ab0b93f8450142c1e656d` |
| Paper SHA-256 | `fe51b90dbc0b4429a3d45b93ea9936ce658a7650925f7d3e72babe28809c1a5d` |

The snapshot preserves `research/lean-toolchain`, `research/lakefile.toml`, and `research/lake-manifest.json` with the source tree. From the snapshot root, `sha256sum --check --strict SHA256SUMS.txt` checks the payload, and `python3 -I -B research/notes/cp238_work/verify_uniform.py --manifest` reproduces line 1 of the protected log. This audit used the recorded protected kernel verdict since the submitted file hashes matched.
