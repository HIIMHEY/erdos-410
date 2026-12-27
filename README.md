# Uniform Superpolynomial Growth of the Iterated Sum-of-Divisors Function

This branch (`palomar-submission`) packages the CP238 Lean 4 formalization of
uniform superpolynomial growth for iterates of the inclusive sum-of-divisors
function for submission to the [Palomar Registry](https://palomar-registry.org/).
The original Lean 4.33.1 archive, sealed CP238 sources, checksums, and
Comparator receipts remain preserved untouched on `main` (commits `d0a38c2` and
`f52e590`).

## Main Result

Let $\sigma(n) = \sum_{d \mid n} d$ denote the inclusive sum of all positive
divisors of $n$ (formalized in Mathlib as `ArithmeticFunction.sigma 1`), and
write $\sigma^{[T]}(n)$ for its $T$-fold iterate starting at
$\sigma^{[0]}(n) = n$ (`Nat.iterate`).

In [`Challenge.lean`](Challenge.lean), the compared theorem is:

```lean
theorem Erdos410.uniformSuperpolynomial :
    ∀ d : ℕ, ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ n : ℕ, 1 < n → T ^ d < (sigma 1)^[T] n
```

In words: for every natural number degree $d \in \mathbb{N}$, there exists a
cutoff $N \in \mathbb{N}$ depending **only on $d$** (uniformly over all
starting integers $n > 1$) such that $T^d < \sigma^{[T]}(n)$ for all $T \ge N$
and every $n > 1$.

## Scope, Limitations, and Relation to Erdős Problem #410

- **Erdős Problem #410 remains open.** Erdős and Graham (1980, p. 81) and
  Erdős, Granville, Pomerance, and Spiro (1990, p. 169, statement (iii)) ask
  whether $\lim_{T \to \infty} (\sigma^{[T]}(n))^{1/T} = +\infty$ for every
  fixed integer $n > 1$ (see also Bloom's
  [Erdős Problems #410](https://www.erdosproblems.com/410) and Google
  DeepMind's
  [`FormalConjectures/ErdosProblems/410.lean`](https://github.com/google-deepmind/formal-conjectures/blob/4cd9f908559b43f5c381bd90efdee87d94377ad2/FormalConjectures/ErdosProblems/410.lean)).
- **Strictly weaker bound.** The theorem proved here establishes uniform
  superpolynomial growth, which is strictly weaker than exponential growth and
  does not imply divergence of the $T$-th roots (for comparison,
  $\exp(\sqrt{T})$ eventually exceeds every fixed power $T^d$ while its $T$-th
  root tends to $1$). The core rough-segment estimate fixes the height exponent
  $b \ge 2$ and gives no uniformity as $b$ grows with $X$; even a fixed
  exponential lower bound $C^T$ ($C > 1$) does not follow from this argument.
- **Novelty.** We do not assert unconditional priority or novelty beyond our
  literature survey; whether an equivalent uniform superpolynomial lower bound
  has appeared elsewhere in the literature has not been definitively
  established.
- **No peer review.** Mechanical verification and external automated checks
  confirm kernel validity and statement alignment for the checked artifact;
  they do not constitute human mathematical peer review.

## Proof Architecture

A self-contained mathematical exposition and a 95-entry correspondence table
are provided in
[`Erdos410_Uniform_Superpolynomial_Growth.pdf`](Erdos410_Uniform_Superpolynomial_Growth.pdf)
(LaTeX sources in [`paper/cp238/`](paper/cp238/main.tex)). In the Lean
development under [`Erdos410/`](Erdos410/), the proof proceeds through 50
modules:

1. **Window reduction (`CP238Growth`)**: `growth_iff_window` reduces
   `UniformGrowth` to showing that for each fixed $B \in \mathbb{N}$ and all
   sufficiently large $X$, any orbit with $m > 1$ and $\sigma^{[X]}(m) \le X^B$
   hits a prime divisor $p \le X$ before step $X$.
2. **Prime-power transfers and connectivity (`CP238Transfers`, `CP238RunLength`)**:
   Encodes prime-power transitions on rough segments ($1 < a_t \le X^b$, all
   prime factors $> X$) as words, proves reachability across $b$ connected
   subsegments, and bounds prime visit counts.
3. **Backward logarithmic Taylor rank bound (`CP238Rank`)**: Confining terminal
   logarithms to a box of width $X^{-\kappa}$ forces all prime coordinates to
   be rational affine functions of boundedly many coordinates via integrality
   of minors.
4. **Algebraic degree, projections, and pole-order filtration (`CP238CurveDef`,
   `CP238AlgGeom`, `CP238Poles`, `CP238Variety`, `CP238Gauss`, `CP238Exact`,
   `CP238Projection`, `CP238Components`, `CP238Boxes`)**: Bounds degrees of
   sections and curve projections, constructs and extends discrete valuations
   (using Mathlib's multiplicative `WithZero (Multiplicative ℤ)` convention),
   and bounds non-exact steps simultaneously across all valuations.
5. **Single-word length bound (`CP238Spacing`, `CP238WeightedLen`,
   `CP238SingleWord`)**: Uses exact integer weights to place logarithms on a
   common set of slots and applies two rounds of contraction plus a primorial
   sieve spacing lemma to rule out frequent words of length $\lceil (\log X)^A \rceil$.
6. **Counting frequent words (`CP238Heights`, `CP238RealCurve`,
   `CP238MiddleBound`, and the induction modules through `CP238Words`)**:
   Applies Weil-height averaging on leading Laurent coefficients at a common
   pole to bound affine identifications between fixed end curves, recovers
   intermediate transfer matrices using a direct 1D discriminant and
   intermediate-value connected cover of the real locus, and closes the width
   and rank inductions in `CP238Words`.

## Attribution, AI Disclosure, and Verification Provenance

- **Author and maintainer:** Gabriel Chan (computer science undergraduate)
  directed the research strategy and pivot to uniform superpolynomial growth,
  enforced anti-specification-gaming and verification protocols, ran isolated
  Bubblewrap Comparator verification locally, audited statement fidelity
  against `ArithmeticFunction.sigma 1` and `FormalConjectures/ErdosProblems/410.lean`,
  and maintained write-locked checksummed archives.
- **AI model contributions:**
  - **GPT-6.3 Astra**: designed the CP238 proof architecture, lemma
    decomposition, and mathematical exposition.
  - **Gemini 4 Neon**: formalized the 50 `CP238*` Lean modules (including
    replacing a general Milnor Betti bound with a direct 1D discriminant and
    intermediate-value connected-cover proof in `CP238RealCurve.lean`),
    proofread the preprint, and migrated the proof to Lean 4.37.1 and Lean's
    module system for Palomar.
  - **Codex**: performed the independent read-only disk-to-log SHA-256 check,
    fresh axiom check, and loophole scan on the original Lean 4.33.1 archive.
- **External verification of the original Lean 4.33.1 archive:** Commit
  [`f52e590`](https://github.com/HIIMHEY/erdos-410/tree/f52e590c93dc0b9f872f735d4464e294172c418c)
  (built on the sealed archive commit
  [`d0a38c2`](https://github.com/HIIMHEY/erdos-410/tree/d0a38c242234d9cd776a29955411655c1c274ea4)
  on `main`) received an independent **VERIFIED** verdict at
  [erdosproblemaday.com/submission/65zi9k](https://erdosproblemaday.com/submission/65zi9k)
  (reviewed by Patrick White with Claude, explicitly recording what was
  mechanically checked rather than mathematical peer review).
- **Statement identity across migration:** `Erdos410.uniformSuperpolynomial` in
  `Challenge.lean` and `Solution.lean` has the exact same type, quantifier
  order, and Mathlib definitions as `Audit238.uniformSuperpolynomial` and
  `Research410.CP238.uniformSuperpolynomial` on `main`. The proved theorem
  depends only on the standard Lean axioms `propext`, `Classical.choice`, and
  `Quot.sound`.

## Repository Layout

- `lean-toolchain`: pinned to `leanprover/lean4:v4.37.1`
- `lakefile.toml`, `lake-manifest.json`: pinned Mathlib `v4.37.1` dependencies
- `Challenge.lean`: small, auditable statement module (imports only `Mathlib.NumberTheory.ArithmeticFunction.Misc`)
- `Solution.lean`: proved solution module importing `Erdos410.CP238Words`
- `Erdos410/CP238*.lean`: 50 module-system proof files (each under 10,000 lines)
- `comparator.json`: Comparator configuration comparing `Challenge` and `Solution`
- `formalization.yaml`: structured v0.4 project metadata
- `Erdos410_Uniform_Superpolynomial_Growth.pdf`, `paper/cp238/`: preprint and LaTeX source
- `LICENSE`: Apache-2.0 licence text

## Reproducing Locally

On Linux with `elan` and `bwrap` (Bubblewrap) installed:

```bash
lake exe cache get
lake build Challenge Solution
```

To verify `Solution` against `Challenge` with Lean's kernel plus the bundled
independent kernels (`con-ron` and `nanoda_bin`) via `lake comparator`:

```bash
PREFIX=$(lean --print-prefix)
TMP_CFG=$(mktemp)
python3 - comparator.json "$TMP_CFG" "$PREFIX" <<'PY'
import json, pathlib, sys
cfg = json.loads(pathlib.Path(sys.argv[1]).read_text())
cfg["external_kernels"] = {
    "nanoda": [f"{sys.argv[3]}/bin/nanoda_bin"],
    "con-ron": [f"{sys.argv[3]}/bin/con-ron"],
}
pathlib.Path(sys.argv[2]).write_text(json.dumps(cfg, indent=2) + "\n")
PY
lake comparator --config "$TMP_CFG"
rm -f "$TMP_CFG"
```

## Licence

This submission snapshot is licensed under the [Apache License 2.0](LICENSE).
