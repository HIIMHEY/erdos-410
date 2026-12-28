import Submission.Research410.Lemmas.CP031Repunit
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace Solver6.ClockPacketTransport

open ArithmeticFunction Research410.CP031

theorem sigma_prime_power_dvd_of_exponent_succ_dvd {p e a : ℕ}
    (hp : Nat.Prime p) (hclock : e + 1 ∣ a + 1) :
    sigma 1 (p ^ e) ∣ sigma 1 (p ^ a) := by
  simpa only [sigma_one_apply_prime_pow hp, repunit] using
    repunit_dvd_of_dvd hp.two_le hclock

theorem sigma_prime_power_dvd_of_clock_dvd {p c d : ℕ}
    (hp : Nat.Prime p) (hc : 0 < c) (hd : 0 < d) (hclock : c ∣ d) :
    sigma 1 (p ^ (c - 1)) ∣ sigma 1 (p ^ (d - 1)) := by
  apply sigma_prime_power_dvd_of_exponent_succ_dvd hp
  simpa only [Nat.sub_add_cancel hc, Nat.sub_add_cancel hd] using hclock

private theorem sigma_factorization_product {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
  rw [sigma_one_apply n, Nat.sum_divisors hn]
  exact Finset.prod_congr rfl fun p hp =>
    (sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)).symm

/-- A selected collection of whole lower packets divides the actual ambient
divisor sum. The product preserves multiplicities when recipient primes merge. -/
theorem lower_packets_dvd_sigma {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : S ⊆ n.primeFactors)
    (hclock : ∀ p ∈ S, e p + 1 ∣ n.factorization p + 1) :
    (∏ p ∈ S, sigma 1 (p ^ e p)) ∣ sigma 1 n := by
  rw [sigma_factorization_product hn]
  calc
    (∏ p ∈ S, sigma 1 (p ^ e p)) ∣
        ∏ p ∈ S, sigma 1 (p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
        sigma_prime_power_dvd_of_exponent_succ_dvd
          (Nat.prime_of_mem_primeFactors (hS hp)) (hclock p hp)
    _ ∣ ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_subset S n.primeFactors
        (fun p => sigma 1 (p ^ n.factorization p)) hS

theorem sigma_dvd_of_clock_compatible_divisor {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hdiv : m ∣ n)
    (hclock : ∀ p ∈ m.primeFactors, m.factorization p + 1 ∣ n.factorization p + 1) :
    sigma 1 m ∣ sigma 1 n := by
  rw [sigma_factorization_product hm]
  exact lower_packets_dvd_sigma hn m.primeFactors m.factorization
    (Nat.primeFactors_mono hdiv hn) hclock

end Solver6.ClockPacketTransport

#check @Solver6.ClockPacketTransport.sigma_prime_power_dvd_of_exponent_succ_dvd
#print axioms Solver6.ClockPacketTransport.sigma_prime_power_dvd_of_exponent_succ_dvd
#check @Solver6.ClockPacketTransport.sigma_prime_power_dvd_of_clock_dvd
#print axioms Solver6.ClockPacketTransport.sigma_prime_power_dvd_of_clock_dvd
#check @Solver6.ClockPacketTransport.lower_packets_dvd_sigma
#print axioms Solver6.ClockPacketTransport.lower_packets_dvd_sigma
#check @Solver6.ClockPacketTransport.sigma_dvd_of_clock_compatible_divisor
#print axioms Solver6.ClockPacketTransport.sigma_dvd_of_clock_compatible_divisor