# Q1 Quadratic Injection, Quartic Injection, and Q5 Width Bounds, Independent Check

**Protected acceptance** for [Audit239.largerReceiverAndQ5](LargerReceiverQ5.lean.in), positive auxiliary target combining:
1. the Q1 quadratic larger-receiver injection and `sigma 1` odd-square receiver exponent floor ($\ge 4$) of [QUADRATIC.md](QUADRATIC.md),
2. the new quartic larger-receiver injection for $\Phi_5(p)$ (Proposition 2 of [Q5_WIDTH_AND_ATG.md](Q5_WIDTH_AND_ATG.md)), and
3. the new exact Q5 factored receiver inequality and dual LP bounds tightening Q4 strictly on all $\sigma_* \in (0, 1)$ (Theorem 1 of [Q5_WIDTH_AND_ATG.md](Q5_WIDTH_AND_ATG.md)),

using [the standalone proof](LargerReceiverQ5.lean). [Full protected receipt](LARGER_RECEIVER_Q5_COMPARATOR.log) and [strict workbench check including axioms](LARGER_RECEIVER_Q5_STRICT.log).

## Semantic and Integrity Audit

- The frozen challenge [LargerReceiverQ5.lean.in](LargerReceiverQ5.lean.in) was finalized and typechecked prior to final compilation of [LargerReceiverQ5.lean](LargerReceiverQ5.lean) (an earlier draft lacked `0 ≤ K` in the `K ≤ lam` branch, which Lean caught before verification). Its sole `sorry` is in the target theorem slot, and it uses zero custom definitions.
- **Conjuncts 1–2 (Q1):** Proves via an elementary binomial Fermat's Little Theorem proof (`fermat_int`, `mod3_eq_one_of_dvd_quad`) that every prime $q \ne 3$ dividing $p^2 + p + 1$ satisfies $q \equiv 1 \pmod{3}$, that no two distinct primes $p_1, p_2 < q$ with $p_i \equiv 2 \pmod{3}$ can both satisfy $q \mid p_i^2 + p_i + 1$, and that on any $3$-free triple $a, \sigma(a), \sigma(\sigma(a))$ where $\sigma(a)$ is a square and $p^2 \parallel a$, we have $p \equiv 2 \pmod{3}$ and every prime $q \mid \sigma(p^2)$ satisfies $q \equiv 1 \pmod{3}$, $q \mid \sigma(a)$, and $4 \le v_q(\sigma(a))$.
- **Conjunct 3 (Quartic Injection):** Proves via the exact symmetric polynomial identity
  \[
   (y - x)(y - x^2)(y^2 - x)(x y - 1) = x(x^3 + y)\Phi_5(y) - y(y^3 + x)\Phi_5(x)
  \]
  that no two distinct primes $p_1, p_2 < \sqrt{q}$ can both divide $\Phi_5(p) \equiv 0 \pmod{q}$.
- **Conjuncts 4–5 (Q5):** Proves the exact factored receiver inequality for all $f \ge 4$, $K \ge 0$, $\sigma \in (0, 1]$, $\lambda \ge \sigma K$, and both dual LP width bounds ($1/3$ for $\sigma \ge 1/2$, and $\frac{3 - 4\sigma}{2(4 - 5\sigma)}$ for $\sigma \le 1/2$).
- No prior `cp238` or `cp239` proof module was imported or rebuilt.

## Environment and Receipts

- **Lean / Mathlib / Comparator:** Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Comparator commit `19e111e2141cf333c7daff0f64c5f24acc91dd2e`.
- **Strict check (`LARGER_RECEIVER_Q5_STRICT.log`):** `lake env lean -DautoImplicit=false -DwarningAsError=true --stdin`, exit code `0`, transitive axioms strictly `[propext, Classical.choice, Quot.sound]`.
- **Protected judge (`LARGER_RECEIVER_Q5_COMPARATOR.log`):** `wsl.exe -d Ubuntu -u erdos410-judge --exec /usr/bin/python3 -I -B erdos-410/research/notes/cp239_draft/verify_larger_receiver_q5.py`, SEAL exit `0` (`checked_paths: 170384`, inventory `748eb522893e61aa5e89d9323873ba5b3055c746c7fdd2f1089d769ce6dd9552`), `accepted: true`, `comparator_exit: 0`, `source_check: null`, `elapsed_s: 27.79`, host exit code `0`.

## SHA-256 Hashes (Windows)

~~~text
FCA3747BFE04A903FB48FA05F9FF5B8A8E5AB56C9005575630F68782429C4F0A  LargerReceiverQ5.lean.in
B61E40EF21D851D749BAAD7BA28796EE9033077A6F7435FC71FFDE1F0ACA1869  LargerReceiverQ5.lean
64C541E9174B8B43C585414EB49EEF450C8DD6C12F64B213EB3FEF0ABD3A6CE1  verify_larger_receiver_q5.py
EF51F9AE5A76C8244E617EBCD8C7D941DCA7EDA76CEF1EDF69FF9A731C1227B3  LARGER_RECEIVER_Q5_COMPARATOR.log
85A9F68A57EF6FA7A1365373925419B618421ECC3F7C05DB8EF6FA02EC0175CC  LARGER_RECEIVER_Q5_STRICT.log
~~~
