# Universal Multiplicative Subset-Collision Bound, Independent Check

**Protected acceptance** for [Audit239.subsetCollisionBound](SubsetCollision.lean.in), positive auxiliary target formalizing Proposition 2b of [Q5_WIDTH_AND_ATG.md](Q5_WIDTH_AND_ATG.md) directly on `ArithmeticFunction.sigma 1` and `p ^ d - 1`, using [the standalone proof](SubsetCollision.lean). [Full protected receipt](SUBSET_COLLISION_COMPARATOR.log) and [strict workbench check including axioms](SUBSET_COLLISION_STRICT.log).

## Semantic and Integrity Audit

- The frozen challenge [SubsetCollision.lean.in](SubsetCollision.lean.in) was created and typechecked prior to writing [SubsetCollision.lean](SubsetCollision.lean), with its sole `sorry` in the target theorem slot, one standard Mathlib import (`Mathlib.NumberTheory.ArithmeticFunction.Misc`), and zero custom definitions.
- **Conjunct 1:** For any prime $q$, any $d \ge 1$, and any finite set $S$ of primes with $q \mid p^d - 1$ for all $p \in S$, if $2^{|S|} > d$ then $q \le \prod_{p \in S} p$.
- **Conjunct 2:** Directly on `ArithmeticFunction.sigma 1`: for any prime $q$, any $e \ge 1$, and any finite set $S$ of primes with $q \mid \sigma(p^e)$ for all $p \in S$, if $2^{|S|} > e + 1$ then $q \le \prod_{p \in S} p$. In particular, at most $\lfloor \log_2(e + 1) \rfloor$ distinct primes $p < q^{1/(\lfloor \log_2(e + 1) \rfloor + 1)}$ at exponent $e$ can supply the same receiver prime $q$.
- **Formalized mechanism:** Every subset product $\prod_{p \in T} p \pmod{q}$ ($T \subseteq S$) is a root of $X^d - 1$ in the field `ZMod q` (at most $d$ roots by `Polynomial.card_roots'`), so $2^{|S|} > d$ forces a modular collision between two distinct subsets $T_1 \ne T_2$; if $\prod_{p \in S} p < q$, both products lie in $[1, q - 1]$, forcing equality in $\mathbb{N}$ and contradicting Euclid's lemma (`Prime.dvd_finsetProd_iff`).
- No prior `cp238` or `cp239` proof module was imported or rebuilt.

## Environment and Receipts

- **Lean / Mathlib / Comparator:** Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Comparator commit `19e111e2141cf333c7daff0f64c5f24acc91dd2e`.
- **Strict check (`SUBSET_COLLISION_STRICT.log`):** `lake env lean -DautoImplicit=false -DwarningAsError=true --stdin`, exit code `0`, transitive axioms strictly `[propext, Classical.choice, Quot.sound]`.
- **Protected judge (`SUBSET_COLLISION_COMPARATOR.log`):** `wsl.exe -d Ubuntu -u erdos410-judge --exec /usr/bin/python3 -I -B erdos-410/research/notes/cp239_draft/verify_subset_collision.py`, SEAL exit `0` (`checked_paths: 170384`, inventory `748eb522893e61aa5e89d9323873ba5b3055c746c7fdd2f1089d769ce6dd9552`), `accepted: true`, `comparator_exit: 0`, `source_check: null`, `elapsed_s: 21.35`, host exit code `0`.

## SHA-256 Hashes (Windows)

~~~text
EBAD05B45C6815A14540357B0AE91BA2D2BF3C5833F7760A39FD3D7F253BE5A2  SubsetCollision.lean.in
FBF4EAC61777338BFFFF7AD2BA521AB607EF12AF979678DEA64E2C1515184279  SubsetCollision.lean
17FE55B4B4DCC884328B381ECC6BD16C1C9400D41E5DE72E1020855775BCCF50  verify_subset_collision.py
ACBB3C599BDC42AAA8D604966E2BD4F9B33611D7252E22A5918B3C7823F52652  SUBSET_COLLISION_COMPARATOR.log
7CFFA87252890F108B549D04CFEAE0DC9B99C51887BB53C863AD6ECFE3294C1E  SUBSET_COLLISION_STRICT.log
~~~
