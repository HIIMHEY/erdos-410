import Mathlib

namespace Solver6.SigmaHeight

open ArithmeticFunction
open scoped BigOperators

noncomputable section

def primeWeight (p : ℕ) : ℝ := 1 / ((p : ℝ) + 1)

def shiftedPrimeHarmonic (K : ℕ) : ℝ :=
  ∑ p ∈ K.primesBelow, primeWeight p

private theorem prime_weight_nonneg (p : ℕ) : 0 ≤ primeWeight p := by
  unfold primeWeight
  positivity

theorem shifted_prime_harmonic_le_self (K : ℕ) : shiftedPrimeHarmonic K ≤ (K : ℝ) := by
  have hsub : K.primesBelow ⊆ Finset.range K :=
    fun _ hp => Finset.mem_range.mpr (Nat.lt_of_mem_primesBelow hp)
  have hcard : K.primesBelow.card ≤ K := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  calc
    shiftedPrimeHarmonic K ≤ ∑ _p ∈ K.primesBelow, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p]) (by positivity)
    _ = (K.primesBelow.card : ℝ) := by simp
    _ ≤ (K : ℝ) := by exact_mod_cast hcard

private theorem gain_prime_power_le {p e : ℕ} (hp : Nat.Prime p) :
    Real.log (sigma 1 (p ^ e) : ℝ) - Real.log (p ^ e : ℕ) ≤ 3 * primeWeight p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hpden : 0 < (p : ℝ) - 1 := by linarith
  have hpow : 0 < (p : ℝ) ^ e := pow_pos hp0 _
  have hspos : 0 < (sigma 1 (p ^ e) : ℝ) := by
    exact_mod_cast (sigma_pos 1 (p ^ e) (pow_ne_zero _ hp.ne_zero))
  have hgeom : (sigma 1 (p ^ e) : ℝ) * ((p : ℝ) - 1) = (p : ℝ) ^ (e + 1) - 1 := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
    simp only [Nat.cast_pow]
    exact geom_sum_mul _ _
  have hratio : (sigma 1 (p ^ e) : ℝ) / (p : ℝ) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    apply (div_le_div_iff₀ hpow hpden).2
    rw [hgeom, pow_succ]
    linarith only
  have heuler : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by
    field_simp [ne_of_gt hpden]
    ring
  have hbound : (1 : ℝ) / ((p : ℝ) - 1) ≤ 3 / ((p : ℝ) + 1) :=
    (div_le_div_iff₀ hpden (by positivity)).2 (by linarith)
  rw [Nat.cast_pow, ← Real.log_div hspos.ne' hpow.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hspos hpow)
  simp only [primeWeight, mul_one_div]
  linarith only [hratio, heuler, hbound, hlog]

private theorem sigma_eq_factorization_product {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
  rw [sigma_one_apply n, Nat.sum_divisors hn]
  exact Finset.prod_congr rfl fun p hp =>
    (sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)).symm

theorem sigma_log_gain_le_three_prime_weight {n : ℕ} (hn : n ≠ 0) :
    Real.log (sigma 1 n : ℝ) - Real.log (n : ℝ) ≤
      3 * ∑ p ∈ n.primeFactors, primeWeight p := by
  have hlogSigma : Real.log (sigma 1 n : ℝ) =
      ∑ p ∈ n.primeFactors, Real.log (sigma 1 (p ^ n.factorization p) : ℝ) := by
    rw [sigma_eq_factorization_product hn, Nat.cast_prod]
    apply Real.log_prod
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact_mod_cast (sigma_pos 1 (p ^ n.factorization p) (pow_ne_zero _ hpr.ne_zero)).ne'
  have hlogN : Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, Real.log (p ^ n.factorization p : ℕ) := by
    calc
      Real.log (n : ℝ) = Real.log ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) := by
        exact congrArg (fun m : ℕ => Real.log (m : ℝ)) (Nat.prod_primeFactors_pow_factorization hn)
      _ = ∑ p ∈ n.primeFactors, Real.log (p ^ n.factorization p : ℕ) := by
        rw [Nat.cast_prod]
        apply Real.log_prod
        intro p hp
        exact_mod_cast (pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [hlogSigma, hlogN, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp =>
    gain_prime_power_le (Nat.prime_of_mem_primeFactors hp)

theorem card_prime_factors_le_log_div_log_two {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have htwo : 2 ^ n.primeFactors.card ≤ n := by
    calc
      2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) n.prod_primeFactors_dvd
  have hlog : Real.log ((2 : ℝ) ^ n.primeFactors.card) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast htwo)
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hlog

theorem sigma_log_gain_le_prime_cutoff {n : ℕ} (hn : n ≠ 0) (K : ℕ) :
    Real.log (sigma 1 n : ℝ) - Real.log (n : ℝ) ≤
      3 * shiftedPrimeHarmonic K + 3 * (Real.log (n : ℝ) / Real.log 2 / ((K : ℝ) + 1)) := by
  let S := n.primeFactors.filter (fun p => p < K)
  have hsub : S ⊆ K.primesBelow := by
    intro p hp
    have hpair := Finset.mem_filter.mp hp
    exact Nat.mem_primesBelow.mpr ⟨hpair.2, Nat.prime_of_mem_primeFactors hpair.1⟩
  have hsmall : (∑ p ∈ S, primeWeight p) ≤ shiftedPrimeHarmonic K :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => prime_weight_nonneg p
  have hcut : ∑ p ∈ n.primeFactors, primeWeight p ≤
      (∑ p ∈ S, primeWeight p) + (n.primeFactors.card : ℝ) / ((K : ℝ) + 1) := by
    calc
      ∑ p ∈ n.primeFactors, primeWeight p ≤
          ∑ p ∈ n.primeFactors, ((if p < K then primeWeight p else 0) + primeWeight K) := by
        apply Finset.sum_le_sum
        intro p _
        by_cases hp : p < K
        · rw [if_pos hp]
          exact le_add_of_nonneg_right (prime_weight_nonneg K)
        · rw [if_neg hp, zero_add]
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast (show K + 1 ≤ p + 1 by omega)
      _ = (∑ p ∈ S, primeWeight p) + (n.primeFactors.card : ℝ) / ((K : ℝ) + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [S, primeWeight, div_eq_mul_inv]
  have hcard := card_prime_factors_le_log_div_log_two hn
  have hdiv := div_le_div_of_nonneg_right hcard (by positivity : 0 ≤ (K : ℝ) + 1)
  linarith only [sigma_log_gain_le_three_prime_weight hn, hsmall, hcut, hdiv]

end

end Solver6.SigmaHeight

#check @Solver6.SigmaHeight.sigma_log_gain_le_prime_cutoff
#print axioms Solver6.SigmaHeight.sigma_log_gain_le_prime_cutoff