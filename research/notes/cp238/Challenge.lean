import Mathlib

open ArithmeticFunction

namespace Audit238

/-- Auxiliary equivalence only. All indices and the window cutoff are natural. -/
theorem growth_iff_window :
    (∀ d : ℕ, ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ n : ℕ, 1 < n → T ^ d < (sigma 1)^[T] n) ↔
    (∀ B : ℕ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ m : ℕ, 1 < m →
      (sigma 1)^[X] m ≤ X ^ B →
      ∃ i < X, ∃ p : ℕ, p.Prime ∧ p ∣ (sigma 1)^[i] m ∧ p ≤ X) := by
  sorry

end Audit238
