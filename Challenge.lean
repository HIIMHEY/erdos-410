module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

public section

/-!
# Uniform Superpolynomial Growth of the Iterated Sum-of-Divisors Function

Let $\sigma(n) = \sum_{d \mid n} d$ denote the inclusive sum of all positive
divisors of $n$ (`ArithmeticFunction.sigma 1`), and write $\sigma^{[T]}(n)$
for its $T$-fold iterate starting at $\sigma^{[0]}(n) = n$.

`Erdos410.uniformSuperpolynomial` states that for every natural number degree
$d \in \mathbb{N}$ there exists a cutoff $N \in \mathbb{N}$ (depending only on
$d$, uniformly over all seeds $n > 1$) such that
$$T^d < \sigma^{[T]}(n)$$
for all $T \ge N$ and all integers $n > 1$.

## Scope and relation to Erdős Problem #410

Erdős Problem #410 (Erdős–Graham 1980, p. 81; Erdős–Granville–Pomerance–Spiro
1990, p. 169, (iii)) asks whether $\lim_{T \to \infty} (\sigma^{[T]}(n))^{1/T} = +\infty$
for every fixed integer $n > 1$. That problem remains open; superpolynomial
growth does not imply divergence of the $T$-th roots (for comparison,
$\exp(\sqrt{T})$ exceeds every fixed power $T^d$ while its $T$-th root tends
to $1$).
-/

open ArithmeticFunction

namespace Erdos410

/-- For every degree `d : ℕ`, there is a uniform cutoff `N : ℕ` (independent of
the starting seed `n > 1`) such that `T ^ d < (sigma 1)^[T] n` for all
`T ≥ N` and all `n > 1`.

Here `ArithmeticFunction.sigma 1` is the inclusive sum of positive divisors
(including `1` and `n`), and `f^[T]` is the `T`-fold iterate (`Nat.iterate`).
This is a partial result toward Erdős Problem #410; the root-divergence
conjecture itself remains open. -/
theorem uniformSuperpolynomial :
    ∀ d : ℕ, ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ n : ℕ, 1 < n → T ^ d < (sigma 1)^[T] n := by
  sorry

end Erdos410
