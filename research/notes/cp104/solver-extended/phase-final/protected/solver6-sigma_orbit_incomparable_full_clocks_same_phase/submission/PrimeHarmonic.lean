import Mathlib

namespace Solver6.PrimeHarmonic

open Filter
open scoped BigOperators Topology

private theorem prime_density_zero_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting' n : ℝ) ≤ ε * (n : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  have hCheb := ht.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  filter_upwards [hCheb, hl.eventually (eventually_ge_atTop ((Real.log 4 + 1) / ε)),
    eventually_ge_atTop (2 : ℕ)] with n hnπ hnlog hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hc : Real.log 4 + 1 ≤ ε * Real.log (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hε).1 hnlog
  have hpi : (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := by
    simpa using hnπ
  have hcomp : (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) ≤ ε * (n : ℝ) := by
    apply (div_le_iff₀ hlog).2
    nlinarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hprim : (Nat.primeCounting' n : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact_mod_cast (Nat.monotone_primeCounting' (Nat.le_succ n))
  exact hprim.trans (hpi.trans hcomp)

private theorem weighted_prefix_bound (f : ℕ → ℝ) (N : ℕ) (C : ℝ)
    (hprefix : ∀ n, (∑ j ∈ Finset.range n, f j) ≤ C) :
    (∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1)) * f j) ≤ C := by
  let w (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hnonneg (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have hw (j : ℕ) : w (j + 1) ≤ w j := by
    dsimp [w]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have hab := Finset.sum_range_by_parts w f N
  simp only [smul_eq_mul] at hab
  change (∑ j ∈ Finset.range N, w j * f j) ≤ C
  rw [hab]
  have hlast := mul_le_mul_of_nonneg_left (hprefix N) (hnonneg (N - 1))
  have hsum :
      (∑ i ∈ Finset.range (N - 1), (w (i + 1) - w i) * C) ≤
        ∑ i ∈ Finset.range (N - 1), (w (i + 1) - w i) * ∑ j ∈ Finset.range (i + 1), f j :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonpos_left (hprefix (i + 1)) (sub_nonpos.mpr (hw i))
  calc
    _ ≤ w (N - 1) * C - ∑ i ∈ Finset.range (N - 1), (w (i + 1) - w i) * C :=
      sub_le_sub hlast hsum
    _ = C := by
      rw [← Finset.sum_mul, Finset.sum_range_sub]
      have hw0 : w 0 = 1 := by norm_num [w]
      rw [hw0]
      ring

private theorem shifted_bound_linear_log {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, (∑ p ∈ n.primesBelow, (1 : ℝ) / ((p : ℝ) + 1)) ≤ C + ε * (1 + Real.log (n : ℝ)) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (prime_density_zero_bound hε)
  let g (p : ℕ) : ℝ := if p.Prime then 1 else 0
  have hg (n : ℕ) : (∑ p ∈ Finset.range n, g p) = (Nat.primeCounting' n : ℝ) := by
    change (∑ p ∈ Finset.range n, (if p.Prime then (1 : ℝ) else 0)) = _
    rw [← Finset.sum_filter]
    change (∑ _p ∈ n.primesBelow, (1 : ℝ)) = _
    simp [Nat.primesBelow_card_eq_primeCounting']
  have hpref (n : ℕ) : (∑ p ∈ Finset.range n, (g p - ε)) ≤ (M : ℝ) := by
    rw [Finset.sum_sub_distrib, hg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    by_cases hn : M ≤ n
    · linarith only [hM n hn, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    · have hcard : n.primesBelow.card ≤ n := by
        have hsub : n.primesBelow ⊆ Finset.range n :=
          fun _ hp => Finset.mem_range.mpr (Nat.lt_of_mem_primesBelow hp)
        simpa only [Finset.card_range] using Finset.card_le_card hsub
      rw [Nat.primesBelow_card_eq_primeCounting'] at hcard
      have hcardReal : (Nat.primeCounting' n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
      have hnReal : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show n ≤ M by omega)
      have hnonnegative : 0 ≤ (n : ℝ) * ε := mul_nonneg (Nat.cast_nonneg n) hε.le
      linarith
  refine ⟨(M : ℝ), Nat.cast_nonneg _, fun n => ?_⟩
  have hweighted := weighted_prefix_bound (fun p => g p - ε) n (M : ℝ) hpref
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hweighted
  have hs : (∑ p ∈ Finset.range n, (1 / ((p : ℝ) + 1)) * g p) =
      ∑ p ∈ n.primesBelow, (1 : ℝ) / ((p : ℝ) + 1) := by
    unfold g
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    rfl
  have hh : (∑ p ∈ Finset.range n, (1 : ℝ) / ((p : ℝ) + 1)) ≤ 1 + Real.log (n : ℝ) := by
    convert harmonic_le_one_add_log n using 1
    simp [harmonic, one_div, Rat.cast_sum]
  rw [hs] at hweighted
  have hprod := mul_le_mul_of_nonneg_right hh hε.le
  linarith only [hweighted, hprod]

theorem shifted_prime_harmonic_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∑ p ∈ n.primesBelow, (1 : ℝ) / ((p : ℝ) + 1)) ≤ ε * Real.log (n : ℝ) := by
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨C, _hC, h⟩ := shifted_bound_linear_log hhalf
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop ((C + ε / 2) / (ε / 2)))] with n hn
  have hterm : C + ε / 2 ≤ (ε / 2) * Real.log (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hhalf).1 hn
  linarith only [hterm, h n]

end Solver6.PrimeHarmonic

#check @Solver6.PrimeHarmonic.shifted_prime_harmonic_eventually_le
#print axioms Solver6.PrimeHarmonic.shifted_prime_harmonic_eventually_le