import Submission.ResidueCalendar
import Submission.ClockPromotionBudget
import Submission.SigmaHeightWindow

namespace Solver6.RejectPersistentPhase

open ArithmeticFunction Filter
open Solver6.ClockRounding Solver6.SynchronizedPromotion Solver6.SigmaHeight
open scoped Topology BigOperators

/-- Refining to a multiple of the period and shifting the origin preserves
coincidence of calendar phase in the earlier period. -/
theorem congruent_in_shift_of_period_dvd {h k s t u : ℕ}
    (hdiv : h ∣ k) (heq : t % k = u % k) :
    (s + t) % h = (s + u) % h := by
  have hmod : t % h = u % h := by
    calc
      t % h = (t % k) % h := (Nat.mod_mod_of_dvd t hdiv).symm
      _ = (u % k) % h := congrArg (fun l : ℕ => l % h) heq
      _ = u % h := Nat.mod_mod_of_dvd u hdiv
  rw [Nat.add_mod s t h, Nat.add_mod s u h, hmod]

/-- A fixed recurrent prime at phase zero of the refined period is
inconsistent with comparability at every occupied site of the coarser period.
The recurrence is the ordinary inclusive divisor-sum function. -/
theorem forbid_persistent_phase (a : ℕ → ℕ) (h : ℕ)
    (hpos : ∀ t, a t ≠ 0) (hstep : ∀ t, sigma 1 (a t) = a (t + 1))
    (hchain : ∀ p t u : ℕ, t % h = u % h →
      p ∈ (a t).primeFactors → p ∈ (a u).primeFactors →
      clock (a t) p ∣ clock (a u) p ∨ clock (a u) p ∣ clock (a t) p)
    (s k : ℕ) (hk : 0 < k) (hdiv : h ∣ k) (anchor : Fin k → ℕ)
    (hanchor : ∀ i : Fin k, ∀ j : ℕ, (anchor i).Prime ∧ anchor i ∣ a (s + i.val + j * k)) :
    False := by
  classical
  let _ : NeZero k := ⟨hk.ne'⟩
  let tail (t : ℕ) := a (s + t)
  have htail0 : ∀ t, tail t ≠ 0 := fun t => hpos (s + t)
  have htailStep : ∀ t, tail (t + 1) = sigma 1 (tail t) := by
    intro t
    simpa only [tail, Nat.add_assoc] using (hstep (s + t)).symm
  let A := residueCalendar k tail htail0 htailStep
  have hAchain : A.ChainAfter 0 := by
    intro t u p _ _ hphase hp hu
    have hmod : t % k = u % k := congrArg Fin.val hphase
    exact hchain p (s + t) (s + u) (congruent_in_shift_of_period_dvd hdiv hmod) hp hu
  let zeroPhase : Fin k := ⟨0, hk⟩
  have hseen : ∀ t, 0 ≤ t → A.phase t = zeroPhase → anchor zeroPhase ∣ A.state t := by
    intro t _ ht
    have hmod : t % k = 0 := congrArg Fin.val ht
    obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hseen' := (hanchor zeroPhase v).2
    change anchor zeroPhase ∣ a (s + t)
    change anchor zeroPhase ∣ a (s + 0 + v * k) at hseen'
    simpa only [Nat.add_zero, hv, Nat.mul_comm] using hseen'
  obtain ⟨b, hb, hnontrivial⟩ := A.initial_layer_of_persistent_prime 0 hAchain
    zeroPhase (anchor zeroPhase) (hanchor zeroPhase 0).1 hseen
  obtain ⟨B, hB0, hlayer, hcomp, htransport⟩ := A.synchronized_layers 0 hAchain b hb
  have hBpositive (j : ℕ) (i : Fin k) : 0 < B j i :=
    Nat.pos_of_ne_zero ((hlayer j).1 i)
  have hBnontrivial (j : ℕ) : 1 < B j zeroPhase := by
    induction j with
    | zero => simpa only [hB0] using hnontrivial
    | succ j ih =>
      exact ih.trans_le (Nat.le_of_dvd (hBpositive (j + 1) zeroPhase) (hcomp j zeroPhase).1)
  have hclocks (j : ℕ) (i : Fin k) (p : ℕ) :
      (B j i).factorization p + 1 ∣ (B (j + 1) i).factorization p + 1 :=
    (hcomp j i).clock_dvd p
  have hmono : Monotone a := by
    apply monotone_nat_of_le_succ
    intro t
    rw [← hstep]
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hOrbit (t : ℕ) : a t = (sigma 1)^[t] (a 0) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact (hstep t).symm
  refine no_small_sigma_synchronized_system B A.step.symm hBpositive
    (fun j => ⟨zeroPhase, hBnontrivial j⟩) hclocks htransport ?_
  intro ε hε
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let δ := ε / (k : ℝ)
  have hδ : 0 < δ := div_pos hε hkR
  have hwin : ∀ᶠ j : ℕ in atTop,
      orbitLogHeight (a 0) (s + 2 * k + j) ≤ δ * ((j : ℝ) * Real.log (j : ℝ)) := by
    filter_upwards [orbit_phase_window_eventually_le (hpos 0) (s + 2 * k) 1 (by decide) hδ] with j hj
    simpa only [Fin.sum_univ_one, Fin.val_zero, Nat.add_zero] using hj
  obtain ⟨M, hM⟩ := eventually_atTop.1 hwin
  refine ⟨M, fun j hj => ?_⟩
  have hbase : 0 ≤ phaseLogHeight B 0 := by
    exact Finset.sum_nonneg fun i _ =>
      Real.log_nonneg (by exact_mod_cast (hBpositive 0 i))
  have hpoint (i : Fin k) : Real.log (B j i : ℝ) ≤
      orbitLogHeight (a 0) (s + 2 * k + j) := by
    let t := k * (j / k + 1) + i.val
    have hdecomp : j % k + k * (j / k) = j := Nat.mod_add_div j k
    have hrem := Nat.mod_lt j hk
    have hi := i.isLt
    have ht_eq : t = k * (j / k) + k + i.val := by
      dsimp [t]
      rw [Nat.mul_add, Nat.mul_one]
    have ht' : 0 + j ≤ t := by omega
    have htop : t ≤ j + 2 * k := by omega
    have hsame : A.phase t = i :=
      (residue_calendar_time k tail htail0 htailStep (j / k + 1) i).2
    have hb := (hlayer j).2 t ht'
    rw [hsame] at hb
    have hdvd : B j i ∣ a (s + t) := hb.1
    have hval : B j i ≤ a (s + 2 * k + j) :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (hpos _)) hdvd).trans (hmono (by omega))
    change Real.log (B j i : ℝ) ≤ Real.log (((sigma 1)^[s + 2 * k + j] (a 0) : ℕ) : ℝ)
    rw [← hOrbit]
    exact Real.log_le_log (by exact_mod_cast (hBpositive j i)) (by exact_mod_cast hval)
  have hsummed :
      phaseLogHeight B j ≤ (k : ℝ) * orbitLogHeight (a 0) (s + 2 * k + j) := by
    calc
      phaseLogHeight B j ≤ ∑ _i : Fin k, orbitLogHeight (a 0) (s + 2 * k + j) :=
        Finset.sum_le_sum fun i _ => hpoint i
      _ = _ := by simp
  calc
    phaseLogHeight B j - phaseLogHeight B 0 ≤ phaseLogHeight B j := sub_le_self _ hbase
    _ ≤ (k : ℝ) * orbitLogHeight (a 0) (s + 2 * k + j) := hsummed
    _ ≤ (k : ℝ) * (δ * ((j : ℝ) * Real.log (j : ℝ))) :=
      mul_le_mul_of_nonneg_left (hM j hj) hkR.le
    _ = ε * (j : ℝ) * Real.log (j : ℝ) := by
      dsimp [δ]
      field_simp [ne_of_gt hkR]

end Solver6.RejectPersistentPhase

#check @Solver6.RejectPersistentPhase.congruent_in_shift_of_period_dvd
#print axioms Solver6.RejectPersistentPhase.congruent_in_shift_of_period_dvd
#check @Solver6.RejectPersistentPhase.forbid_persistent_phase
#print axioms Solver6.RejectPersistentPhase.forbid_persistent_phase