# Public research handover for Erdős #410

Start with the [public research status](CURRENT.md), the [GitHub checkpoint index](research/notes/GITHUB_CHECKPOINT_INDEX.md), and the [frozen problem statement](reference/410.lean). Read the original theorem together with its later audit before using an archived claim. The [CP323 continuation note](research/handover/CONTINUE_AFTER_CP323.md) locates the frontier.

## CP238 uniform superpolynomial growth

The protected Comparator accepted `Audit238.uniformSuperpolynomial`. For each nonnegative integer $d$ there is one cutoff $T_0(d)$ such that $\sigma^{[T]}(n)>T^d$ for all $T\ge T_0(d)$ and $n>1$. [Original public proof snapshot](https://github.com/HIIMHEY/erdos-410/tree/d0a38c242234d9cd776a29955411655c1c274ea4) · [Paper and verification commands](README.md#proof-and-verification) · [Protected receipt](research/notes/cp238_work/UNIFORM_COMPARATOR.log)

## Where the open arguments stand

- **Unrestricted transfer.** CP303–CP306 develop exact order bounds around the square root cutoff. CP310–CP318 push farther under additional order, gain, or slow band hypotheses. Read CP322 before using a mean statement or an endpoint bound from this range. The zero rate range around $\sqrt{L\log L}$ remains open. [CP309 audit](research/notes/cp309/AUDIT_CP301_308.md) · [CP322 audit](research/notes/cp322/AUDIT_CP310_321.md)
- **Locked support.** CP310 and CP321 prove locking results under their respective hypotheses. CP321 requires sufficiently small mean mass above the cutoff. The available growth deduction uses polynomial abc. Ruling out the high valuation configurations without abc is open. [CP310](research/notes/cp310/STATIC_GRAPH_TWO_THIRDS.md) · [CP321](research/notes/cp321/ZERO_SLOWDOWN_LOCKING_AND_410.md) · [CP323](research/notes/cp323/PREFIX_BANDS.md)
- **Unbounded exponents.** CP320 gives an arbitrary band bound within stated scales. CP323 establishes that the fixed bounded exponent mass at CP320's global cutoff vanishes pointwise. A global growth proof still needs control of the mass carried by larger bases or unbounded exponents. [CP320](research/notes/cp320/UNRESTRICTED_BOUNDED_EXPONENT_ESCAPE.md) · [CP323, section 3](research/notes/cp323/PREFIX_BANDS.md#3-the-adjacent-cp320-prefix-at-its-stated-cutoff)
- **Restricted odd square chains.** The range and quota conclusions in CP287–CP309 require the indicated exponents, leading balances, and weight or slot conditions. CP309 covers the stated strict height boundary. The exact height 17 work is exploratory. [CP288](research/notes/cp288/INTEGER_SLOTS.md) · [CP309](research/notes/cp309/AUDIT_CP301_308.md)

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

The sealed JSON files here are an extract of the local ledger. Their parent hashes and evidence pointers refer to the canonical local records. The extract begins with CP239 and CP275 anchors and includes the available sealed records for CP276–CP323. Complete earlier parent chains, private handoffs, and local operational material are kept in the working archive. CP294 and CP308 are unsealed submissions with later reviews. The two CP308 files under `cp322_audit/cp308_late/` are separate late probe outputs. [GitHub checkpoint index](research/notes/GITHUB_CHECKPOINT_INDEX.md) · [CP308 provenance receipt](research/experiments/cp322_audit/CP308_LATE_RUN.json)

Run `sha256sum --check --strict research/notes/ARCHIVE_CP276_CP323.sha256` from the repository root to verify the files added or updated in this archive refresh. Use the [original manifest](SHA256SUMS.txt) separately for the protected CP238 snapshot. GitHub uses the committed file bytes, including any original UTF-16 output. The table below identifies adapted public copies whose hashes may differ from the local originals. Canonical source and input hashes quoted inside historical receipts are kept as recorded.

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
