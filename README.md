# Erdős Problem #410 · Cp238

Cp238 proves **uniform superpolynomial growth** under iteration of the inclusive sum of divisors, σ. For each natural degree d there is a cutoff N, depending only on d, such that T^d < σ iterated T times at n for every T ≥ N and every n > 1.

The protected Lean Comparator accepted `Audit238.uniformSuperpolynomial`. Erdős #410 asks whether the T-th roots of the iterates tend to infinity for every fixed seed. That problem remains open.

## Proof and verification

- [Paper proof](research/notes/cp238/SUPERPOLYNOMIAL.md)
- [Lean proof entry point](research/Research410/Lemmas/CP238Words.lean) and [exact theorem accepted by the judge](judge-input/Submission/Spec.lean)
- [Final verification audit](research/notes/cp238_work/FINAL_VERIFICATION_AUDIT.md), [Comparator receipt](research/notes/cp238_work/UNIFORM_COMPARATOR.log), and [source scan](LOOPHOLE_SCAN.tsv)
- [Original frozen problem statement](reference/410.lean) and [its two Lean target types](research/Research410/Targets.lean)

The original 69-file audit snapshot is preserved byte for byte and covered by [SHA256SUMS.txt](SHA256SUMS.txt). The additional notes preserve the development history. Their progress statements reflect when they were written. The final audit and protected log record the accepted result.

## Replay

From the repository root on a system with Python 3 and GNU coreutils:

```sh
sha256sum --check --strict SHA256SUMS.txt
python3 -I -B research/notes/cp238_work/verify_uniform.py --manifest
```

The generated manifest should match the first line of the protected log. The workspace-specific archive helper is retained as historical verification tooling.

Build and inspect the final theorem with the pinned Lean workbench:

```sh
cd research
lake build Research410.Lemmas.CP238Words
lake env lean -DautoImplicit=false -DwarningAsError=true notes/cp238_work/CheckUniform.lean
```

The checker prints `propext`, `Classical.choice`, and `Quot.sound` for `Audit238.uniformSuperpolynomial`. The Lean toolchain and package revisions are pinned under `research/`.
