import Research410.Lemmas.CP238RunLength

open Research410.CP238

#check WordCount
#check window_of_wordCount
#print axioms Research410.CP238.disjoint_packing_of_wordCount
#print axioms Research410.CP238.RoughOrbit.longest_subpower
#print axioms Research410.CP238.window_of_wordCount

example (count : ∀ b : ℕ, 2 ≤ b → WordCount b) :
    ∀ d : ℕ, ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ n : ℕ, 1 < n →
      T ^ d < (ArithmeticFunction.sigma 1)^[T] n :=
  growth_of_window (window_of_wordCount count)
