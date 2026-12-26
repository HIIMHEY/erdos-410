import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Types for the two possible resolutions. Neither declaration asserts a resolution. -/

open ArithmeticFunction Filter

namespace Research410

/-- The proposition in the pinned upstream declaration. -/
abbrev Assertion : Prop := ∀ n > 1,
    Tendsto (fun k : ℕ ↦ ((sigma 1)^[k] n : ℝ) ^ (1 / (k : ℝ))) atTop atTop

/-- Classical or constructive evidence for this type is a disproof. -/
abbrev Refutation : Prop := ¬ Assertion

end Research410
