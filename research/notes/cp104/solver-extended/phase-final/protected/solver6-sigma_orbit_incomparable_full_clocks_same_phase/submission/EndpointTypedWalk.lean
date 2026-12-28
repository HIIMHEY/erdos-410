import Submission.EndpointDoubleCounting

namespace Solver6.EndpointDoubleCounting

open scoped BigOperators

/-- The age map of a walk with injective (phase, prime) labels yields both
the distinct divisors at each endpoint and the repetition cap for each origin. -/
theorem endpoint_log_bound_of_typed_walk (S U : Finset ℕ) (h K i : ℕ)
    (phase : ℕ → Fin h) (primeLabel a : ℕ → ℕ)
    (hwalk : Function.Injective (fun age => (phase age, primeLabel age)))
    (hphase : ∀ age, (phase age).val = (i + age) % h)
    (hstarts : ∀ s ∈ S, s % h = i)
    (htime : ∀ s ∈ S, ∀ u ∈ U, s ≤ u)
    (ha : ∀ u ∈ U, 0 < a u)
    (hprime : ∀ age, Nat.Prime (primeLabel age))
    (hdiv : ∀ s ∈ S, ∀ u ∈ U, primeLabel (u - s) ∣ a u) :
    (S.card : ℝ) * ((U.card - h * K : ℕ) : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) ≤
      ∑ u ∈ U, Real.log (a u : ℝ) := by
  have phase_at (s : ℕ) (hs : s ∈ S) (u : ℕ) (hu : u ∈ U) :
      (phase (u - s)).val = u % h := by
    have hadd : s + (u - s) = u := by
      have hs_le := htime s hs u hu
      omega
    rw [hphase, ← hstarts s hs, Nat.mod_add_mod, hadd]
  apply endpoint_log_double_count S U (fun s u => primeLabel (u - s)) a h K ha
  · intro u hu s hs t ht hlabels
    have hsame : phase (u - s) = phase (u - t) :=
      Fin.ext ((phase_at s hs u hu).trans (phase_at t ht u hu).symm)
    have hage : u - s = u - t := hwalk (Prod.ext hsame hlabels)
    have hs_le := htime s hs u hu
    have ht_le := htime t ht u hu
    omega
  · intro s _ u _
    exact hprime (u - s)
  · exact hdiv
  · intro s hs p
    let row := U.filter (fun u => primeLabel (u - s) = p)
    have hphase_inj : Set.InjOn (fun u => phase (u - s)) (row : Set ℕ) := by
      intro u hu v hv heq
      have hu' := Finset.mem_filter.mp hu
      have hv' := Finset.mem_filter.mp hv
      have hage : u - s = v - s := hwalk (Prod.ext heq (hu'.2.trans hv'.2.symm))
      have hs_le_u := htime s hs u hu'.1
      have hs_le_v := htime s hs v hv'.1
      omega
    calc
      row.card = (row.image (fun u => phase (u - s))).card :=
        (Finset.card_image_of_injOn hphase_inj).symm
      _ ≤ Fintype.card (Fin h) := Finset.card_le_univ _
      _ = h := Fintype.card_fin h

end Solver6.EndpointDoubleCounting

#check @Solver6.EndpointDoubleCounting.endpoint_log_bound_of_typed_walk
#print axioms Solver6.EndpointDoubleCounting.endpoint_log_bound_of_typed_walk