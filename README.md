# Uniform superpolynomial growth of the iterated sum of divisors

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2027-01-01-000245.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000245)

**Gabriel Chan** · [Read the paper (PDF, 27 pages)](Erdos410_Uniform_Superpolynomial_Growth.pdf) · [LaTeX sources](paper/cp238/main.tex) · [Lean proof](research/Research410/Lemmas/CP238Words.lean#L160)

Let $\sigma(n)$ be the sum of all positive divisors of $n$, including $n$ itself. Write $\sigma^{[T]}$ for its $T$-fold iterate, starting with the identity at $T=0$.

**Theorem 1.1 (cp238).** For every integer $d\ge 0$ there is a cutoff $T_0(d)$ such that

$$
\sigma^{[T]}(n)>T^d \qquad \text{for all integers } T\ge T_0(d) \text{ and } n>1.
$$

The same cutoff works for every starting value. The protected Lean Comparator accepted `Audit238.uniformSuperpolynomial`. [Erdős Problem #410](https://www.erdosproblems.com/410) asks whether the $T$-th roots tend to infinity for every fixed seed greater than one. That stronger question remains open.

The paper starts with the reduction to orbit segments that avoid small primes. Sections 2–11 develop the transfer and counting arguments, and Section 12 completes the proof. Appendix A links the results to their Lean declarations and records the verification environment.

## Work toward exponential growth

[GitHub checkpoint index](research/notes/GITHUB_CHECKPOINT_INDEX.md) · [Current research status](CURRENT.md) · [Research by direction](research/notes/EXPONENTIAL.md) · [Handover and replay](HANDOVER.md)

For a fixed seed $n>1$, the next goal is a positive lower limit of $\log(\sigma^{[T]}(n))/T$. Erdős Problem #410 asks for this ratio to tend to infinity. Both questions remain open in this project.

The public archive covers selected research through **CP348**. [CP326](research/notes/cp326/QUADRATIC_ALTERNATIVE.md) gives quantitative alternatives for the mass that can survive on slow orbit segments. [CP330](research/notes/cp330/ESCAPE.md) forces some logarithmic mass onto large prime bases in every sufficiently late window. [CP342](research/notes/cp342/TWO_UPDATES.md) rules out two nearby sparse concentrations with an odd final value under its stated hypotheses. For the latest independent reviews and their qualifications, see [CP346–CP348](research/notes/GITHUB_CHECKPOINT_INDEX.md#cp346cp348--independent-audits).

The ideas and proof drafts were developed with AI assistance. Separate runs using models including Gemini and OpenAI models independently audited the recorded claims on paper. The index records the scope, gaps, and follow-up corrections. CP238, the stated CP104 recurrence theorem, and six CP239 auxiliary theorems have protected Lean Comparator acceptance. The CP240–CP348 archive contains paper mathematics, computations, and audit records. [All public checkpoint entries](research/notes/GITHUB_CHECKPOINT_INDEX.md)

## Proof and verification

- [Formal statement](research/Research410/Lemmas/CP238Growth.lean#L14) · [All 50 proof modules](research/Research410/Lemmas) · [Exact theorem accepted by the judge](judge-input/Submission/Spec.lean)
- [Earlier mathematical notes](research/notes/cp238/SUPERPOLYNOMIAL.md) predate the completed formalization. The PDF follows the final Lean proof, including the direct real-curve argument in Section 10.
- [Final verification audit](research/notes/cp238_work/FINAL_VERIFICATION_AUDIT.md), [Comparator receipt](research/notes/cp238_work/UNIFORM_COMPARATOR.log), and [source scan](LOOPHOLE_SCAN.tsv)
- [Original frozen problem statement](reference/410.lean) and [its two Lean target types](research/Research410/Targets.lean)

The original 69-file audit snapshot is preserved byte for byte and covered by [SHA256SUMS.txt](SHA256SUMS.txt). The additional notes preserve the development history. Their progress statements reflect when they were written. The final audit and protected log record the accepted result.

## Check the proof locally

With Git and [elan](https://github.com/leanprover/elan) installed, run the following in a fresh checkout. The project under `research/` pins Lean 4.33.1 and its dependencies. The first build requires network access.

```sh
git clone https://github.com/HIIMHEY/erdos-410.git
cd erdos-410/research
lake exe cache get
lake build Research410.Lemmas.CP238Words
lake env lean -DautoImplicit=false -DwarningAsError=true notes/cp238_work/CheckUniform.lean
```

[CheckUniform.lean](research/notes/cp238_work/CheckUniform.lean) imports the full proof and checks the explicit statement. The expected final axiom list is `[propext, Classical.choice, Quot.sound]`.

## Check the archived submission

From the repository root on a system with Python 3 and GNU coreutils:

```sh
sha256sum --check --strict SHA256SUMS.txt
python3 -I -B research/notes/cp238_work/verify_uniform.py --manifest
```

The manifest should match the first line of the protected log. The [staging script](research/notes/cp238_work/verify_uniform.py) rewrites the 50 modules’ internal imports for the judge and adds `Spec.lean` as file 51. Its `Submission.*` imports refer to these staged copies. For a local review, use the check above.

The [challenge template](research/notes/cp238/Uniform.lean.in) contains an open proof slot. The submitted wrapper fills it with the proved theorem. Running the protected Comparator itself requires the separately installed judge at `/opt/erdos410-verifier`. The manifest check runs independently of that installation.
