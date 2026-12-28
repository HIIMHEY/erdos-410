import Mathlib

namespace Solver6.SamePhaseIncomparability

open ArithmeticFunction

theorem sigma_orbit_incomparable_full_clocks_same_phase
    (n s h : ℕ) (hn : 2 ≤ n) (hh : 0 < h) :
    ∃ p t u : ℕ,
      Nat.Prime p ∧ s ≤ t ∧ s ≤ u ∧ t % h = u % h ∧
      p ∣ (sigma 1)^[t] n ∧ p ∣ (sigma 1)^[u] n ∧
      ¬ ((((sigma 1)^[t] n).factorization p + 1) ∣
        (((sigma 1)^[u] n).factorization p + 1)) ∧
      ¬ ((((sigma 1)^[u] n).factorization p + 1) ∣
        (((sigma 1)^[t] n).factorization p + 1)) := by
  sorry

end Solver6.SamePhaseIncomparability
