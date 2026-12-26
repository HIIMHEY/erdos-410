# Cp238 verification boundary

The [submitted argument](SUPERPOLYNOMIAL.md) is a solo solver paper candidate with no conjectural arithmetic assumptions. SHA-256 fe51b90dbc0b4429a3d45b93ea9936ce658a7650925f7d3e72babe28809c1a5d. Its proof of the small-prime assertion has no independent verdict yet. The [exact full auxiliary challenge](Uniform.lean.in) was prepared for the verifier. There is no end-to-end Lean proof or protected verdict for that challenge in cp238. Neither frozen polarity of #410 follows. See the [copyable verifier request](VERIFY_PROMPT.txt).

The eight original notes, beginning with [START_HERE](START_HERE.md), retain the text at the earlier pause. Their SHA-256 digests still match the [pause receipt](../checkpoints/PAUSE_RECEIPT_cp237_238.json). The older archive described there predates this manuscript and Lean work. The new version includes the spacing proof from cp235, uses a real Taylor proof of the cp237 rank estimate, and obtains positive pole orders from the reachability argument of §2. In particular §4 sums at most b valuations to obtain integer weights on disconnected intervals. No cp237 conclusion about growth below degree 32 or cp232 computation is assumed. The direct ATG motivation survives in the shared slots. The averaging estimates used by this paper are derived explicitly, with no appeal to an ATG existence theorem.

## Accepted auxiliary result

The [Lean module](../../Research410/Lemmas/CP238Growth.lean) proves the equivalence in §1 with all quantifiers over naturals, including degree zero. For the nontrivial direction, an upper bound at date T with degree d forces small-prime visits in all windows of X steps, using B = 8d and X the integer fourth root of T. Summation gives doubling and then multiplication by X. The reverse direction makes the hypothesis of the window assertion impossible for large X. The cutoff is uniform in the starting value. The window's small-prime index is strictly less than X.

[Challenge](Challenge.lean) and [submission wrapper](verify_aux.py) gave [the complete protected receipt](COMPARATOR.log) for Audit238.growth_iff_window, with seal exit 0 on 170384 paths, process exit 0, accepted true, comparator_exit 0 and default kernel acceptance. The reported dependencies of Research410.CP238.growth_iff_window were propext, Classical.choice and Quot.sound. The specification's one sorry is replaced in Submission.Spec. The distinct Uniform.lean.in was never submitted. Reconstructing the challenge, Spec and module bytes from the saved wrapper matched all three receipt digests. Module SHA-256 2f4dbdf0066c2787016c12bd2e20ea824a8d01d1d12f5033c1441faabc1a5c12. Comparator commit 19e111e2141cf333c7daff0f64c5f24acc91dd2e.

Commands from C:\Users\chang\Projects\Math Proofs\erdos-410, Ubuntu WSL, pinned Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Both final commands exited 0.

~~~powershell
wsl.exe -d Ubuntu --exec bash research/scripts/run.sh lake env lean -DwarningAsError=true Research410/Lemmas/CP238Growth.lean
wsl.exe -d Ubuntu -u erdos410-judge --cd "C:\Users\chang\Projects\Math Proofs\erdos-410" --exec /usr/bin/python3 -I -B research/notes/cp238/verify_aux.py
~~~

During local development the first compilation exited 1 at CP238Growth.lean:83:71 and 83:63. The rewrite pow_succ' had expanded the fixed time scale X^3 instead of X^(j+1), producing an application type mismatch (hX expected to prove X.pow j > 0) and an unsolved omega goal. The final file specializes the rewrite to pow_succ' X j on line 81. Only this corrected version entered the judge.

## Independent review

The paper's claims need review through §§2–9. A finite example cannot establish the little-o estimates. The two counts have different scopes. A word with many prime-disjoint samples cannot be too long (§5). The total number of such words up to that length must also be small (§8). Only the prefix-tree argument uses both. In the second count, individual word curves and aggregate varieties must be kept separate until projection to the full rank blocks. One trajectory is required in the visit count. In the common-curve argument the samples may belong to different trajectories.

The manuscript links the external results at their points of use. The projective degree inequality, Chevalley, discrete valuation extensions, the Weil norm and Milnor's bound require proof or established Lean imports before a full formal verdict can be claimed. Draft warnings and verdicts in the eight earlier working files apply to their own versions.
