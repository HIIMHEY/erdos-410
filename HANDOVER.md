# Public research handover for Erdős #410

Start with the [public research status](CURRENT.md), the [GitHub checkpoint index](research/notes/GITHUB_CHECKPOINT_INDEX.md), and the [frozen problem statement](reference/410.lean). Read the original theorem together with its later audit before using an archived claim. The [research directions](research/notes/EXPONENTIAL.md#research-frontier-through-cp348) describe the current frontier. The [CP323 continuation note](research/handover/CONTINUE_AFTER_CP323.md) records the earlier state.

## CP238 uniform superpolynomial growth

The protected Comparator accepted `Audit238.uniformSuperpolynomial`. For each nonnegative integer $d$ there is one cutoff $T_0(d)$ such that $\sigma^{[T]}(n)>T^d$ for all $T\ge T_0(d)$ and $n>1$. [Original public proof snapshot](https://github.com/HIIMHEY/erdos-410/tree/d0a38c242234d9cd776a29955411655c1c274ea4) · [Paper and verification commands](README.md#proof-and-verification) · [Protected receipt](research/notes/cp238_work/UNIFORM_COMPARATOR.log)

## Where the open arguments stand

- **Start with the global obligations.** [CP239](research/notes/cp239_draft/RESIDENCE.md) reduces the problem to slow bands on a single fixed orbit. [CP326 §2](research/notes/cp326/QUADRATIC_ALTERNATIVE.md#2-the-size-of-the-missing-factor) gives three explicit remaining mass classes and the factor that amplifies the tail estimate when slowdown is arbitrarily slow.
- **Use the transfer and return results within their ranges.** [CP328](research/notes/cp328/ALL_ORDERS.md) gives an output cutoff on slow sequences, [CP330](research/notes/cp330/ESCAPE.md) proves escape to large prime bases, and [CP337](research/notes/cp337/REBUILD_WITH_WIDE_INTERMEDIATES.md) gives a cumulative budget for one descendant family. [CP342](research/notes/cp342/TWO_UPDATES.md) excludes a sparse concentration pattern. The obligation to control mean Euler gain on unrestricted bands remains.
- **Read corrections alongside the sources.** [CP322](research/notes/cp322/AUDIT_CP310_321.md) records the CP312 gap and the CP318 counterexample. [CP323](research/notes/cp323/PREFIX_BANDS.md) repairs prefix assembly under the stated polynomial abc assumption. [CP346](research/notes/cp346/AUDIT_CP323_330.md), [CP347](research/notes/cp347/AUDIT_CP331_345.md), and [CP348](research/notes/cp348/AUDIT_CP252_258_AND_COVERAGE.md) complete the later audit coverage.

## Replay CP346–CP348 in disposable checkouts

The records used Python 3.12.13 with SymPy 1.14.0, python-flint 0.7.1, and gmpy2 2.2.1. Read the audit reports for individual replay scopes. From the archive root, use a separate disposable checkout for each audit since the scripts write local outputs.

~~~sh
python -m pip install "sympy==1.14.0" "python-flint==0.7.1" "gmpy2==2.2.1"
python -I -B research/experiments/cp346_audit/independent_audit.py
python -I -B research/experiments/cp347_audit/independent_audit.py
~~~

CP348 also checks the SHA-256 of earlier sources. In its disposable checkout, restore the exact recorded inputs over the earlier public adaptations before running it.

~~~sh
cp -R research/experiments/cp348_audit/exact-inputs/. .
python -I -B research/experiments/cp348_audit/independent_audit.py
~~~

The CP346 report and script describe a different potential from CP330. Its 30 floating point checks do not test the potential used in the proof. Consult [CP330’s argument](research/notes/cp330/SPLITTING.md#2-a-convex-function-for-the-actual-transfers) for the analytic inequality and the [original CP330 script](research/experiments/cp330/check_split.py#L40) for the finite controls on the actual function.

## Replay CP322 in a disposable checkout

The recorded environment used Python 3.12.13 and SymPy 1.14.0. From the repository root, with SymPy installed in the chosen interpreter, run the following. The replay script verifies source hashes for its twelve submissions. It writes a fresh local `REPLAY.json` and the independent script prints the exact counterchecks.

~~~sh
python -m pip install "sympy==1.14.0"
python -I -B -u research/experiments/cp322_audit/replay.py
python -I -B -u research/experiments/cp322_audit/independent.py
~~~

[Recorded replay](research/experiments/cp322_audit/REPLAY.json) · [Recorded exact checks](research/experiments/cp322_audit/INDEPENDENT.txt)

Earlier audits have their own replay instructions and package requirements. Replace a historical pinned interpreter path with an interpreter containing the listed packages. Use a disposable checkout because several scripts write outputs beside their inputs. [CP284 reproduction](research/notes/cp284/REPRODUCTION.md) · [CP292 reproduction](research/notes/cp292/REPRODUCTION.md) · [CP301 reproduction](research/notes/cp301/REPRODUCTION.md) · [CP309 reproduction](research/notes/cp309/REPRODUCTION.md)

## Public provenance and checksums

The sealed JSON files here are an extract of the local ledger. Their parent hashes and evidence pointers refer to the canonical local records. The extract includes CP239, CP252–CP259, CP275, and the sealed CP276–CP348 records. Complete earlier parent chains, private handoffs, and local operational material are kept in the working archive. CP294 and CP308 are unsealed submissions with later reviews. The two CP308 files under `cp322_audit/cp308_late/` are separate late probe outputs. [GitHub checkpoint index](research/notes/GITHUB_CHECKPOINT_INDEX.md) · [CP308 provenance receipt](research/experiments/cp322_audit/CP308_LATE_RUN.json)

Run `sha256sum --check --strict research/notes/ARCHIVE_CP324_CP348.sha256` in a clean checkout to verify the current archive addition and its navigation. Verify the earlier archive manifest at its [pinned CP323 commit](https://github.com/HIIMHEY/erdos-410/tree/11290ec41d88c2ed46049b72dcedf0b05c5e4fc0). Use the [original manifest](SHA256SUMS.txt) separately for the protected CP238 snapshot. The files are committed byte for byte except for the public adaptations indicated here. Exact CP348 inputs for adapted older notes are available in the [replay overlay](research/experiments/cp348_audit/exact-inputs/). Canonical source and input hashes quoted inside historical receipts are kept as recorded.

| Public copy | Adaptation |
| --- | --- |
| [audit_cp285_288.py](research/experiments/cp289_audit/audit_cp285_288.py) | Resolve the witness path relative to the script. |
| [independent_cp288.py](research/experiments/cp289_audit/independent_cp288.py) | Resolve the CP288 input and helper paths relative to the script. |
| [cp291.log](research/experiments/cp292_audit/cp291.log) | Replace the workstation path with a placeholder. |
| [INTEGRITY.json](research/experiments/cp301_audit/INTEGRITY.json) | Replace the workstation path with a placeholder. |
| [REPLAY.json](research/experiments/cp322_audit/REPLAY.json) | Replace the workstation path with a placeholder. |
| [CODEX_AFTER_CP300.md](research/handover/CODEX_AFTER_CP300.md) | Public reading guide adapted from the historical handoff. |
| [CONTINUE_AFTER_CP323.md](research/handover/CONTINUE_AFTER_CP323.md) | Public reading guide adapted from the historical handoff. |
| [MINIMAL_CLOCK_COLLISION.md](research/notes/cp129/MINIMAL_CLOCK_COLLISION.md) | Replace the workstation path with a placeholder. |
| [SEPARATION.md](research/notes/cp208/SEPARATION.md) | Identify deeper historical references retained in the local archive. |
| [SUPPLY.md](research/notes/cp209/SUPPLY.md) | Identify deeper historical references retained in the local archive. |
| [QUAD_RATIO.md](research/notes/cp230/QUAD_RATIO.md) | Identify deeper historical references retained in the local archive. |
| [WIDTH2_AND_DEG16.md](research/notes/cp232/WIDTH2_AND_DEG16.md) | Identify deeper historical references retained in the local archive. |
| [AUDIT_CP276_278.md](research/notes/cp279/AUDIT_CP276_278.md) | Replace the workstation path with a placeholder. |
| [REPRODUCTION.md](research/notes/cp284/REPRODUCTION.md) | Replace the workstation path with a placeholder. |
| [AUDIT_CP285_288.md](research/notes/cp289/AUDIT_CP285_288.md) | Replace the workstation path with a placeholder. |
| [REAL_BOUNDARY_AND_RESULTANTS.md](research/notes/cp290/REAL_BOUNDARY_AND_RESULTANTS.md) | Replace the workstation path with a placeholder. |
| [REPRODUCTION.md](research/notes/cp292/REPRODUCTION.md) | Replace the workstation path with a placeholder. |
| [AUDIT_CP293_294.md](research/notes/cp295/AUDIT_CP293_294.md) | Replace the workstation path with a placeholder. |
| [THRESHOLD_50_3_AND_ODD_SLOTS.md](research/notes/cp296/THRESHOLD_50_3_AND_ODD_SLOTS.md) | Replace the workstation path with a placeholder. |
| [REPRODUCTION.md](research/notes/cp301/REPRODUCTION.md) | Replace the workstation path with a placeholder. |
| [REPRODUCTION.md](research/notes/cp309/REPRODUCTION.md) | Replace the workstation path with a placeholder. |
| [CP327 reading guide](research/handover/CONTINUE_AFTER_CP327.md) · [CP330 reading guide](research/handover/CONTINUE_AFTER_CP330.md) | Public guides for the cited historical handoffs. |
| [ITERATED_ABUNDANCE_STRIPPING.md](research/notes/cp119/solver/noether/ITERATED_ABUNDANCE_STRIPPING.md) | Use a portable Python command in place of the workstation path. |
