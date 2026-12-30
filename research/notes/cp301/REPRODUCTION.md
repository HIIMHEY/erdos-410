# Cp301 reproduction and provenance

Run in `<checkout-root>` with the pinned 64-bit Windows CPython 3.12.13, SymPy 1.14.0, mpmath 1.3.0 and python-flint 0.7.1. The original head, parent digest, relevant source and replay-script digests, and exit statuses are in the [integrity receipt](../../experiments/cp301_audit/INTEGRITY.json). Public mathematical and gln source checks are in the [source receipt](../../experiments/cp301_audit/SOURCE_RECEIPT.json).

## Submitted scripts

Each script writes its receipt adjacent to its own file, so the replays use source-identical copies. For a fresh replay, make new sibling `cp296`, `cp297`, `cp298`, and `cp300` folders under one scratch directory and copy the four originals into their respective folders. Cp298 imports the sibling copy of cp296. The preserved copy layout used for this audit was as follows, with stdout and stderr captured to the corresponding logs.

```powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp301_audit/replay/cp296/verify_relative_50_3.py
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp301_audit/replay/cp297/verify_composite_sieve.py
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp301_audit/replay/cp298/verify_gln_erdos410.py
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp301_audit/replay/cp300/verify_moment_repulsion.py
```

All four exited 0. The original exact notes, scripts and receipts remain at their submitted paths. [Cp296 log](../../experiments/cp301_audit/replay/cp296.log) · [Cp297 log](../../experiments/cp301_audit/replay/cp297.log) · [Cp298 log](../../experiments/cp301_audit/replay/cp298.log) · [Cp300 log](../../experiments/cp301_audit/replay/cp300.log)

## Independent checks

```powershell
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp301_audit/independent_windows.py
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp301_audit/independent_arithmetic.py
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp301_audit/independent_modular.py
```

- The windows script generates even exponent partitions of height sum at most 16, up to the full 66 shapes, and exhausts column allocations subject to the integer row caps. It uses lexicographic minimum over all equal-exponent relabelings via sorting one side after permuting the other. The raw inequality test is rational halfspace clipping of the height simplex. It uses no submitted simplex solver or canonicalizer. It conservatively skips the ordinary adjacency LP for a middle permutation group larger than 720, as the submitted code does. Passing such an edge retains an overapproximation. Every final \(BAB\) and ABC adjacency check is below that cap. Modular graphs are built from the geometric sums and unit residues. The final height inequality is a separate paper inference. The runtime here was 369 seconds. [Script](../../experiments/cp301_audit/independent_windows.py) · [Log](../../experiments/cp301_audit/independent_windows.log)
- The arithmetic script tests direct residue order sets and prime-power lifts, exact `fmpq_mat` Selberg normal equations, direct finite conductor avoidance, certified 192-bit Arb logarithm inequalities, exact rational fusion exponents, all idempotent functions through \(k=6\), binomial majorants and finite weighted moment expansions. It gives the modulo-1024 witness and every lower-level lift count, the exact fixed-labelling modulo-7 control, and the complete list of local contraction rates at a non-symmetric rational example. The 200-step real orbit control is numerical, with the existence of the exact real family justified separately on paper. [Script](../../experiments/cp301_audit/independent_arithmetic.py) · [Log](../../experiments/cp301_audit/independent_arithmetic.log)
- The modular script imports only the independent windows file. It reproduces nonempty recurrent support for the submitted unordered AB[1]/BA[1] conventions, and checks the eight AB[2]/BA[2] prime powers both as a residue relaxation and with the order rules and distinction between the two large and two small \(A\)-coordinates. Each row of the log gives counts for that particular quotient of the residue state. These tests assert finite modular feasibility only. [Script](../../experiments/cp301_audit/independent_modular.py) · [Log](../../experiments/cp301_audit/independent_modular.log)

All independent commands exited 0. The numeric grids and residues are finite controls. The asymptotic constants, implications and missing hypotheses are addressed in the [paper audit](AUDIT_CP296_300.md).
