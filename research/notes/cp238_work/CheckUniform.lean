import Research410.Lemmas.CP238Words

open ArithmeticFunction

#print axioms Research410.CP238.unlabelled_word_count_bound
#print axioms Research410.CP238.window
#print axioms Research410.CP238.uniformSuperpolynomial

namespace Audit238

theorem uniformSuperpolynomial :
    ∀ d : ℕ, ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ n : ℕ, 1 < n → T ^ d < (sigma 1)^[T] n :=
  Research410.CP238.uniformSuperpolynomial

#print axioms Audit238.uniformSuperpolynomial

end Audit238
