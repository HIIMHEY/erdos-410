module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Erdos410.CP238Words

public section

/-!
# Proved Solution for Uniform Superpolynomial Growth of Iterated `sigma 1`

This module supplies the complete, axiom-clean proof of
`Erdos410.uniformSuperpolynomial`, migrated from the verified CP238
formalization (`Research410.CP238.uniformSuperpolynomial` /
`Audit238.uniformSuperpolynomial` at commit `f52e590`).
-/

open ArithmeticFunction

namespace Erdos410

theorem uniformSuperpolynomial :
    ∀ d : ℕ, ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ n : ℕ, 1 < n → T ^ d < (sigma 1)^[T] n :=
  Research410.CP238.uniformSuperpolynomial

end Erdos410
