# Tensor-Square Diagonal-Loss Contraction (P1 / P2), Independent Check

**Protected acceptance** for [Audit239.tensorSquareContraction](TensorSquare.lean.in), positive auxiliary target formalizing the exact column-stochastic tensor-square diagonal-loss inequality of [PAIR.md](PAIR.md) (P1, equation (P)) and its probability-dominance contraction of [MIXING.md](MIXING.md) (P2), using [the standalone proof](TensorSquare.lean). [Full protected receipt](TENSOR_SQUARE_COMPARATOR.log) and [strict workbench check including axioms](TENSOR_SQUARE_STRICT.log).

## Semantic and Integrity Audit

- The frozen challenge [TensorSquare.lean.in](TensorSquare.lean.in) was created and typechecked prior to writing [TensorSquare.lean](TensorSquare.lean), with its sole `sorry` in the target theorem slot and zero custom definitions.
- **Conjunct 1 (P1 equation (P)):** For any column-stochastic matrix $A \in \mathbb{R}_{\ge 0}^{n \times m}$ and matrices $B_s \in \mathbb{R}^{n \times n}, B_t \in \mathbb{R}_{\ge 0}^{m \times m}$ satisfying $B_s(i, i) = 0$ and $B_s \le A B_t A^{\mathsf T}$ entrywise,
  \[
   \sum_{i_1, i_2} B_s(i_1, i_2) \;\le\; \sum_{j, k} B_t(j, k) \left(1 - \sum_i A_{ij} A_{ik}\right).
  \]
- **Conjunct 2 (P2 mixing contraction):** Whenever every column of $A$ dominates $c \cdot w$ for a probability vector $w \in \mathbb{R}_{\ge 0}^n$ ($\sum_i w_i = 1$) and $c \ge 0$, Cauchy–Schwarz on $\sum_i w_i^2 \ge 1/n$ yields
  \[
   \sum_{i_1, i_2} B_s(i_1, i_2) \;\le\; \left(1 - \frac{c^2}{n}\right) \sum_{j, k} B_t(j, k),
  \]
  recovering both P2's $1 - 1/(4b)$ ($c = 1/2$) and sharper $1 - 9/(16b)$ ($c = 3/4$) contractions directly.
- No prior `cp238` or `cp239` proof module was imported or rebuilt.

## Environment and Receipts

- **Lean / Mathlib / Comparator:** Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Comparator commit `19e111e2141cf333c7daff0f64c5f24acc91dd2e`.
- **Strict check (`TENSOR_SQUARE_STRICT.log`):** `lake env lean -DautoImplicit=false -DwarningAsError=true --stdin`, exit code `0`, transitive axioms strictly `[propext, Classical.choice, Quot.sound]`.
- **Protected judge (`TENSOR_SQUARE_COMPARATOR.log`):** `wsl.exe -d Ubuntu -u erdos410-judge --exec /usr/bin/python3 -I -B erdos-410/research/notes/cp239_draft/verify_tensor_square.py`, SEAL exit `0` (`checked_paths: 170384`, inventory `748eb522893e61aa5e89d9323873ba5b3055c746c7fdd2f1089d769ce6dd9552`), `accepted: true`, `comparator_exit: 0`, `source_check: null`, `elapsed_s: 20.67`, host exit code `0`.

## SHA-256 Hashes (Windows)

~~~text
ADF4C2052BCBEE9CBA3BB3C8FA52C7A52E3E428171F485184347688710911234  TensorSquare.lean.in
2DE868C12F8A299599C114136D5B6E6E0ABC95B0B5D5692DEB51125706EB9DC6  TensorSquare.lean
00228E3DEF68B26FA3439BFFA20CED3B92DF0E77331A0ADA3FBC0143B0417658  verify_tensor_square.py
1A1E36904CA90FF998DADA14DAD65BFF9D23489B301627E399E0F86FEF3C2A20  TENSOR_SQUARE_COMPARATOR.log
E391E27D68E2A83013BE98618E898B406A327BD883E093FC1541799614B2ECDE  TENSOR_SQUARE_STRICT.log
~~~
