# cp268. Independent verifier verdict before solver intervention

I audited Gemini Neon's solo paper submissions cp262–267 in place, using the versions identified by [the receipt and hash manifest](../../experiments/cp268/REPLAY.json) under the local cp267 parent 7b565b9eafc87837cb13432f9979ade7934f1f3de9da955a4ed590ac001da950. I read cp261 as prior context for cp259–260, including the r=1 restriction on the germ argument. The detailed reports are integral parts of this verdict.

| Submission | Independent paper verdict |
|---|---|
| [cp262](AUDIT_262_263.md) | Finite truncations, merger law, torus filtration and split loss pass with the indicated scope. Reject the claimed general refutation by Models A/B. |
| [cp263](AUDIT_262_263.md) | Resultant, minimum-pair estimates, rank-two containment and convergence, Vandermonde and weight exclusions pass with stated hypotheses. Gaps in the cover application, degree justification and sharpness claims. |
| [cp264](AUDIT_264_265.md) | Backward mixing, cosets, conjugate rank and small-multiplier stationary criterion pass. Reject the overstated rate and quartic-field abc diagnostic. |
| [cp265](AUDIT_264_265.md) | Type-I stabilization, conditional conservation, non-cancellation and finite-support lifting pass. The last corollary needs a column convention. |
| [cp266](AUDIT_266_267.md) | Real norm argument and joint holonomy calculation pass. Defects include parity counting, block definitions and the small-tree exclusion proof. |
| [cp267](AUDIT_266_267.md) | Split annihilation below the threshold and the signature count pass. Reject the every-date inference and conflation of heavy with nonfree. The numerical span argument works at nonempty quadratic dates. |

These are partial results. No proof of a positive lower slope or of the original root limit, and no counterexample to either, is under review. There is no formal proof submission. Cp238 remains the separately accepted uniform superpolynomial theorem. Ledger checking establishes source consistency only.

## Reproduction

Working directory <checkout>, CPython 3.12.13, SymPy 1.14.0, mpmath 1.3.0. Both commands below completed with exit 0.

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp268/replay.py
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp268/hostile.py
~~~

The initial sandbox run of replay.py failed with WinError 5 creating a child of a private temporary directory, before invoking any submitted script. The successful run used the same interpreter and command outside that sandbox. The [replay](../../experiments/cp268/replay.py) runs verbatim copies in a disposable tree, since all seven originals write RESULT.json. Every exit was zero, all seven generated files were byte-identical to the submissions and all originals retained their hashes. The [independent calculations](../../experiments/cp268/hostile.py) and [output](../../experiments/cp268/HOSTILE.json) check the finite ranks by rational reduction in the cyclotomic power basis, the base duplication, the leaf and bridge coefficient tables and the marked-cycle counts. The rank check uses the injective embedding matrix of a power basis. It computes ranks on the whole odd space and zero-sum even space, without assuming a parity count.

The scripts have narrower coverage than some headings suggest. Cp261 samples symbolic transport, cp262 checks a finite series truncation and a numerical lacunary sum, cp263 checks 210 resultants up to symmetry and seven Vandermonde examples, cp264 uses numerical determinants only for 33, 35, 45, cp265 tests a finite piece of a symbolic mass distribution and numerical ranks, cp266 computes numerical Gram determinants and exact small cycle matrices, and cp267's degree list includes assigned values. They do not prove the stationary theorems. The reported verdict is based on the paper proofs and the specified controls. Preserve it separately from any subsequent solver work.
