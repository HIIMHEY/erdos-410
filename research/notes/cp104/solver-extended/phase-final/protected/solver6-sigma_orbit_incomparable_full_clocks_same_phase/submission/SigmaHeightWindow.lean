import Submission.SigmaOrbitHeight

namespace Solver6.SigmaHeight

open Filter
open scoped Topology BigOperators

theorem orbit_phase_window_eventually_le {n : ℕ} (hn : n ≠ 0) (s h : ℕ)
    (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      (∑ i : Fin h, orbitLogHeight n (s + j + i.val)) ≤
        ε * ((j : ℝ) * Real.log (j : ℝ)) := by
  let η := ε / (4 * (h : ℝ))
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨B, hB⟩ := eventually_atTop.1 (orbit_log_height_eventually_le hn hη)
  filter_upwards [eventually_ge_atTop (max B (max (s + h) 2))] with j hj
  have hB_le : B ≤ j := (le_max_left _ _).trans hj
  have hsh : s + h ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
  have hj2 : 2 ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
  have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have each (i : Fin h) :
      orbitLogHeight n (s + j + i.val) ≤ 4 * η * ((j : ℝ) * Real.log (j : ℝ)) := by
    let k := s + j + i.val
    have hki : j ≤ k := by dsimp [k]; omega
    have hk2 : k ≤ 2 * j := by
      have hi := i.isLt
      dsimp [k]
      omega
    have hk2R : (k : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hk2
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hksq : (k : ℝ) ≤ (j : ℝ) ^ 2 := by
      have hprod := mul_nonneg (sub_nonneg.mpr hjR) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      nlinarith only [hk2R, hprod]
    have hlog : Real.log (k : ℝ) ≤ 2 * Real.log (j : ℝ) := by
      have H := Real.log_le_log (by positivity : (0 : ℝ) < (k : ℝ)) hksq
      simpa only [Real.log_pow, Nat.cast_ofNat] using H
    have hmul :
        (k : ℝ) * Real.log (k : ℝ) ≤
          (2 * (j : ℝ)) * (2 * Real.log (j : ℝ)) :=
      mul_le_mul hk2R hlog (Real.log_nonneg hk1R) (by positivity)
    calc
      orbitLogHeight n k ≤ η * ((k : ℝ) * Real.log (k : ℝ)) :=
        hB k (hB_le.trans hki)
      _ ≤ η * ((2 * (j : ℝ)) * (2 * Real.log (j : ℝ))) :=
        mul_le_mul_of_nonneg_left hmul hη.le
      _ = 4 * η * ((j : ℝ) * Real.log (j : ℝ)) := by ring
  calc
    (∑ i : Fin h, orbitLogHeight n (s + j + i.val)) ≤
        ∑ _i : Fin h, 4 * η * ((j : ℝ) * Real.log (j : ℝ)) :=
      Finset.sum_le_sum fun i _ => each i
    _ = ε * ((j : ℝ) * Real.log (j : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [η]
      field_simp [ne_of_gt hhR]

end Solver6.SigmaHeight

#check @Solver6.SigmaHeight.orbit_phase_window_eventually_le
#print axioms Solver6.SigmaHeight.orbit_phase_window_eventually_le