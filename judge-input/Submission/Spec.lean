import Submission.CP238Words
import Mathlib

open ArithmeticFunction

namespace Audit238

/-- Independent auxiliary challenge for the entire cp238 paper claim.
The admission marks the challenge slot only. Replace it in the separate proof. -/
theorem uniformSuperpolynomial :
    ∀ d : ℕ, ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ n : ℕ, 1 < n → T ^ d < (sigma 1)^[T] n := by
  exact Research410.CP238.uniformSuperpolynomial

end Audit238
