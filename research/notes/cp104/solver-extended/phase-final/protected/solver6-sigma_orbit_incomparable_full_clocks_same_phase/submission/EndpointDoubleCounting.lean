import Mathlib

namespace Solver6.EndpointDoubleCounting

open scoped BigOperators

private theorem column_log_le (S : Finset ℕ) (q : ℕ → ℕ) (a : ℕ)
    (ha : 0 < a) (hinj : Set.InjOn q (S : Set ℕ))
    (hprime : ∀ s ∈ S, Nat.Prime (q s)) (hdiv : ∀ s ∈ S, q s ∣ a) :
    (∑ s ∈ S, Real.log (q s : ℝ)) ≤ Real.log (a : ℝ) := by
  let Q := S.image q
  have hQ : ∀ p ∈ Q, Nat.Prime p ∧ p ∣ a := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hprime s hs, hdiv s hs⟩
  have hdvd : (∏ p ∈ Q, p) ∣ a := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp r hr hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hQ p hp).1 (hQ r hr).1).2 hne)
    · exact fun p hp => (hQ p hp).2
  have hrealpos : ∀ p ∈ Q, (0 : ℝ) < (p : ℝ) := by
    intro p hp
    exact_mod_cast (hQ p hp).1.pos
  calc
    (∑ s ∈ S, Real.log (q s : ℝ)) = ∑ p ∈ Q, Real.log (p : ℝ) :=
      by simp only [Q, Finset.sum_image hinj]
    _ = Real.log (∏ p ∈ Q, (p : ℝ)) :=
      (Real.log_prod (fun p hp => ne_of_gt (hrealpos p hp))).symm
    _ ≤ Real.log (a : ℝ) := by
      apply Real.log_le_log (Finset.prod_pos hrealpos)
      rw [← Nat.cast_prod]
      exact_mod_cast (Nat.le_of_dvd ha hdvd)

private theorem row_log_ge (U : Finset ℕ) (q : ℕ → ℕ) (h K : ℕ)
    (hpos : ∀ u ∈ U, 0 < q u)
    (hfiber : ∀ p, (U.filter (fun u => q u = p)).card ≤ h) :
    ((U.card - h * K : ℕ) : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) ≤
      ∑ u ∈ U, Real.log (q u : ℝ) := by
  let small := U.filter (fun u => q u ≤ K)
  let large := U.filter (fun u => K < q u)
  have hfilter : U.filter (fun u => q u ∈ Finset.Icc 1 K) = small := by
    ext u
    change (u ∈ U.filter (fun u => q u ∈ Finset.Icc 1 K)) ↔
      (u ∈ U.filter (fun u => q u ≤ K))
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun hu => ⟨hu.1, hu.2.2⟩, fun hu => ⟨hu.1, hpos u hu.1, hu.2⟩⟩
  have hsmall : small.card ≤ h * K := by
    calc
      small.card = ∑ p ∈ Finset.Icc 1 K, (U.filter (fun u => q u = p)).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter, hfilter]
      _ ≤ ∑ _p ∈ Finset.Icc 1 K, h := Finset.sum_le_sum (fun p _ => hfiber p)
      _ = h * K := by simp [Nat.card_Icc, Nat.mul_comm]
  have hunion : small ∪ large = U := by
    ext u
    simp only [small, large, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hu | hu) <;> exact hu.1
    · intro hu
      by_cases hq : q u ≤ K
      · exact Or.inl ⟨hu, hq⟩
      · exact Or.inr ⟨hu, by omega⟩
  have hlarge : U.card - h * K ≤ large.card := by
    have hcard := Finset.card_union_le small large
    rw [hunion] at hcard
    omega
  have hK : 0 ≤ Real.log ((K + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ K + 1 by omega))
  calc
    ((U.card - h * K : ℕ) : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) ≤
        (large.card : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlarge) hK
    _ = ∑ _u ∈ large, Real.log ((K + 1 : ℕ) : ℝ) := by simp
    _ ≤ ∑ u ∈ large, Real.log (q u : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      apply Real.log_le_log (by positivity)
      exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_filter.mp hu).2)
    _ ≤ ∑ u ∈ U, Real.log (q u : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro u hu _
      exact Real.log_nonneg (by exact_mod_cast (hpos u hu))

/-- Distinct prime divisors at each endpoint bound a double sum from above.
A cap on the repetitions of each label for each origin gives a lower bound. -/
theorem endpoint_log_double_count (S U : Finset ℕ) (label : ℕ → ℕ → ℕ)
    (a : ℕ → ℕ) (h K : ℕ)
    (ha : ∀ u ∈ U, 0 < a u)
    (hinj : ∀ u ∈ U, Set.InjOn (fun s => label s u) (S : Set ℕ))
    (hprime : ∀ s ∈ S, ∀ u ∈ U, Nat.Prime (label s u))
    (hdiv : ∀ s ∈ S, ∀ u ∈ U, label s u ∣ a u)
    (hfiber : ∀ s ∈ S, ∀ p, (U.filter (fun u => label s u = p)).card ≤ h) :
    (S.card : ℝ) * ((U.card - h * K : ℕ) : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) ≤
      ∑ u ∈ U, Real.log (a u : ℝ) := by
  calc
    (S.card : ℝ) * ((U.card - h * K : ℕ) : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) =
      ∑ _s ∈ S, ((U.card - h * K : ℕ) : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) := by
        simp [mul_assoc]
    _ ≤ ∑ s ∈ S, ∑ u ∈ U, Real.log (label s u : ℝ) :=
      Finset.sum_le_sum fun s hs =>
        row_log_ge U (label s) h K (fun u hu => (hprime s hs u hu).pos) (hfiber s hs)
    _ = ∑ u ∈ U, ∑ s ∈ S, Real.log (label s u : ℝ) := Finset.sum_comm
    _ ≤ ∑ u ∈ U, Real.log (a u : ℝ) :=
      Finset.sum_le_sum fun u hu =>
        column_log_le S (fun s => label s u) (a u) (ha u hu) (hinj u hu)
          (fun s hs => hprime s hs u hu) (fun s hs => hdiv s hs u hu)

end Solver6.EndpointDoubleCounting

#check @Solver6.EndpointDoubleCounting.endpoint_log_double_count
#print axioms Solver6.EndpointDoubleCounting.endpoint_log_double_count