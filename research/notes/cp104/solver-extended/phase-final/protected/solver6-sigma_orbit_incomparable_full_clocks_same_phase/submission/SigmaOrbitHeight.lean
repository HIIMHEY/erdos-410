import Submission.SigmaHeightStep
import Submission.PrimeHarmonic

namespace Solver6.SigmaHeight

open ArithmeticFunction Filter Asymptotics
open scoped Topology

noncomputable section

def orbitLogHeight (n t : ℕ) : ℝ := Real.log (((sigma 1)^[t] n : ℕ) : ℝ)

private theorem iterate_ne_zero {n : ℕ} (hn : n ≠ 0) (t : ℕ) :
    (sigma 1)^[t] n ≠ 0 := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (sigma_pos 1 _ ih).ne'

private theorem orbit_height_nonneg {n : ℕ} (hn : n ≠ 0) (t : ℕ) :
    0 ≤ orbitLogHeight n t := by
  apply Real.log_nonneg
  exact_mod_cast (Nat.pos_of_ne_zero (iterate_ne_zero hn t))

private theorem sigma_gain_le_sqrt {n : ℕ} (hn : n ≠ 0) :
    Real.log (sigma 1 n : ℝ) - Real.log (n : ℝ) ≤
      (3 + 3 / Real.log 2) * Real.sqrt (Real.log (n : ℝ) + 1) := by
  have hL : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero hn))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u := Real.sqrt (Real.log (n : ℝ) + 1)
  let K := ⌊u⌋₊
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hsq : u ^ 2 = Real.log (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hlo : (K : ℝ) ≤ u := Nat.floor_le hu
  have hhi : u < (K : ℝ) + 1 := Nat.lt_floor_add_one u
  have hmain : Real.log (n : ℝ) / ((K : ℝ) + 1) ≤ u := by
    apply (div_le_iff₀ (by positivity)).2
    have hprod := mul_le_mul_of_nonneg_left hhi.le hu
    nlinarith only [hsq, hprod]
  have htail := div_le_div_of_nonneg_right hmain hlog2.le
  have hgain := sigma_log_gain_le_prime_cutoff hn K
  rw [div_right_comm (Real.log (n : ℝ)) (Real.log 2) ((K : ℝ) + 1)] at hgain
  have hsmall := (shifted_prime_harmonic_le_self K).trans hlo
  change _ ≤ (3 + 3 / Real.log 2) * u
  have heq : (3 + 3 / Real.log 2) * u = 3 * u + 3 * (u / Real.log 2) := by ring
  rw [heq]
  linarith only [hgain, hsmall, htail]

theorem orbit_quadratic_envelope {n : ℕ} (hn : n ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, orbitLogHeight n t ≤ C * ((t : ℝ) + 1) ^ 2 := by
  let D := (3 : ℝ) + 3 / Real.log 2
  let A := Real.sqrt (orbitLogHeight n 0 + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = orbitLogHeight n 0 + 1 :=
    Real.sq_sqrt (by linarith [orbit_height_nonneg hn 0])
  have hnonneg (t : ℕ) : 0 ≤ A + D * (t : ℝ) :=
    add_nonneg hA (mul_nonneg hD.le (Nat.cast_nonneg t))
  have hstep (t : ℕ) :
      orbitLogHeight n (t + 1) - orbitLogHeight n t ≤
        D * Real.sqrt (orbitLogHeight n t + 1) := by
    simpa only [orbitLogHeight, Function.iterate_succ_apply'] using
      sigma_gain_le_sqrt (iterate_ne_zero hn t)
  have hbound (t : ℕ) : orbitLogHeight n t + 1 ≤ (A + D * (t : ℝ)) ^ 2 := by
    induction t with
    | zero => simpa only [Nat.cast_zero, mul_zero, add_zero] using hAsq.symm.le
    | succ t ih =>
      have hsqrt : Real.sqrt (orbitLogHeight n t + 1) ≤ A + D * (t : ℝ) := by
        exact (Real.sqrt_le_sqrt ih).trans_eq (Real.sqrt_sq (hnonneg t))
      have hfee := mul_le_mul_of_nonneg_left hsqrt hD.le
      have hinc := hstep t
      have hcross := mul_nonneg hD.le (hnonneg t)
      have hDsq := sq_nonneg D
      rw [Nat.cast_succ]
      nlinarith only [ih, hinc, hfee, hcross, hDsq]
  refine ⟨(A + D) ^ 2, pow_pos (by linarith) _, fun t => ?_⟩
  have hlin : A + D * (t : ℝ) ≤ (A + D) * ((t : ℝ) + 1) := by
    nlinarith only [mul_nonneg hA (Nat.cast_nonneg t), hD]
  have hsquared := pow_le_pow_left₀ (hnonneg t) hlin 2
  rw [mul_pow] at hsquared
  linarith only [hbound t, hsquared]

theorem orbit_finite_cutoff_bound {n : ℕ} (hn : n ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 1 ≤ T →
      orbitLogHeight n T ≤ orbitLogHeight n 0 +
        (T : ℝ) * (3 * shiftedPrimeHarmonic (T ^ 3) + C) := by
  obtain ⟨B, hB, henvelope⟩ := orbit_quadratic_envelope hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := 3 * (B / Real.log 2)
  refine ⟨C, by dsimp [C]; positivity, fun T hT => ?_⟩
  let K := T ^ 3
  let fee := 3 * shiftedPrimeHarmonic K + C
  have hstep (t : ℕ) (ht : t < T) :
      orbitLogHeight n (t + 1) - orbitLogHeight n t ≤ fee := by
    have htR : (t : ℝ) + 1 ≤ (T : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt ht)
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hpoly : ((t : ℝ) + 1) ^ 2 ≤ (K : ℝ) + 1 := by
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (t : ℝ) + 1) htR 2
      have hcube := mul_nonneg (sq_nonneg (T : ℝ)) (sub_nonneg.mpr hT1)
      dsimp [K]
      push_cast
      nlinarith only [hpow, hcube]
    have hheight : orbitLogHeight n t ≤ B * ((K : ℝ) + 1) :=
      (henvelope t).trans (mul_le_mul_of_nonneg_left hpoly hB.le)
    have htail : orbitLogHeight n t / Real.log 2 / ((K : ℝ) + 1) ≤ B / Real.log 2 := by
      apply (div_le_iff₀ (by positivity)).2
      calc
        orbitLogHeight n t / Real.log 2 ≤ B * ((K : ℝ) + 1) / Real.log 2 :=
          div_le_div_of_nonneg_right hheight hlog2.le
        _ = B / Real.log 2 * ((K : ℝ) + 1) := by ring
    have hcut (t : ℕ) :
        orbitLogHeight n (t + 1) - orbitLogHeight n t ≤
          3 * shiftedPrimeHarmonic K + 3 * (orbitLogHeight n t / Real.log 2 / ((K : ℝ) + 1)) := by
      simpa only [orbitLogHeight, Function.iterate_succ_apply'] using
        sigma_log_gain_le_prime_cutoff (iterate_ne_zero hn t) K
    dsimp [fee, C]
    linarith only [hcut t, htail]
  have hsummed (t : ℕ) (ht : t ≤ T) :
      orbitLogHeight n t ≤ orbitLogHeight n 0 + (t : ℝ) * fee := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hprevious := ih (by omega)
      have hnext := hstep t (by omega)
      rw [Nat.cast_succ]
      nlinarith only [hprevious, hnext]
  exact hsummed T le_rfl

theorem orbit_log_height_eventually_le {n : ℕ} (hn : n ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, orbitLogHeight n T ≤ ε * ((T : ℝ) * Real.log (T : ℝ)) := by
  obtain ⟨C, hC, hfinite⟩ := orbit_finite_cutoff_bound hn
  have hε18 : 0 < ε / 18 := by linarith
  have hε2 : 0 < ε / 2 := by linarith
  have hL0 := orbit_height_nonneg hn 0
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (Solver6.PrimeHarmonic.shifted_prime_harmonic_eventually_le hε18)
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max M 1),
    hlog.eventually (eventually_ge_atTop ((C + orbitLogHeight n 0) / (ε / 2)))] with T hT hlogT
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  have hR1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hMle : M ≤ T ^ 3 :=
    ((le_max_left _ _).trans hT).trans (Nat.le_self_pow (by decide) T)
  have hpsum : shiftedPrimeHarmonic (T ^ 3) ≤ (ε / 18) * (3 * Real.log (T : ℝ)) := by
    simpa only [shiftedPrimeHarmonic, primeWeight, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      using hM _ hMle
  have hconst : C + orbitLogHeight n 0 ≤ (ε / 2) * Real.log (T : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hε2).1 hlogT
  have htotal : orbitLogHeight n 0 + (3 * shiftedPrimeHarmonic (T ^ 3) + C) ≤
      ε * Real.log (T : ℝ) := by
    linarith only [hpsum, hconst]
  have htimes := mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg T)
  have hinit : orbitLogHeight n 0 ≤ (T : ℝ) * orbitLogHeight n 0 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR1 hL0
  nlinarith only [hfinite T hT1, htimes, hinit]

theorem sigma_orbit_log_height_isLittleO {n : ℕ} (hn : n ≠ 0) :
    (fun t : ℕ => Real.log (((sigma 1)^[t] n : ℕ) : ℝ)) =o[atTop]
      (fun t : ℕ => (t : ℝ) * Real.log (t : ℝ)) := by
  refine isLittleO_iff.mpr ?_
  intro ε hε
  filter_upwards [orbit_log_height_eventually_le hn hε, eventually_ge_atTop (1 : ℕ)] with t ht h1
  have hL := orbit_height_nonneg hn t
  have hden : 0 ≤ (t : ℝ) * Real.log (t : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast h1))
  change ‖orbitLogHeight n t‖ ≤ ε * ‖(t : ℝ) * Real.log (t : ℝ)‖
  simpa only [Real.norm_of_nonneg hL, Real.norm_of_nonneg hden] using ht

end

end Solver6.SigmaHeight

#check @Solver6.SigmaHeight.orbit_quadratic_envelope
#print axioms Solver6.SigmaHeight.orbit_quadratic_envelope
#check @Solver6.SigmaHeight.orbit_finite_cutoff_bound
#print axioms Solver6.SigmaHeight.orbit_finite_cutoff_bound
#check @Solver6.SigmaHeight.sigma_orbit_log_height_isLittleO
#print axioms Solver6.SigmaHeight.sigma_orbit_log_height_isLittleO