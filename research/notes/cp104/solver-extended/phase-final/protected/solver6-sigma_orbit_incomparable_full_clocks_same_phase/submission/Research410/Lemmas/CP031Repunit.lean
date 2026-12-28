import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.GCD.Basic

namespace Research410.CP031

/-- The base-b integer with E digits equal to one. Length zero is allowed. -/
def repunit (b E : ℕ) : ℕ := ∑ i ∈ Finset.range E, b ^ i

theorem repunit_mul_pred {b : ℕ} (hb : 2 ≤ b) (E : ℕ) :
    repunit b E * (b - 1) = b ^ E - 1 :=
  geom_sum_mul_of_one_le (by omega) E

theorem repunit_eq_quotient {b : ℕ} (hb : 2 ≤ b) (E : ℕ) :
    repunit b E = (b ^ E - 1) / (b - 1) := by
  rw [← repunit_mul_pred hb]
  exact (Nat.mul_div_cancel _ (by omega)).symm

theorem gcd_repunit {b : ℕ} (hb : 2 ≤ b) (E F : ℕ) :
    Nat.gcd (repunit b E) (repunit b F) = repunit b (Nat.gcd E F) := by
  apply Nat.mul_right_cancel (show 0 < b - 1 by omega)
  rw [← Nat.gcd_mul_right, repunit_mul_pred hb, repunit_mul_pred hb,
      repunit_mul_pred hb, Nat.pow_sub_one_gcd_pow_sub_one]

theorem repunit_dvd_of_dvd {b E F : ℕ} (hb : 2 ≤ b) (h : E ∣ F) :
    repunit b E ∣ repunit b F := by
  apply Nat.gcd_eq_left_iff_dvd.mp
  rw [gcd_repunit hb, Nat.gcd_eq_left h]

#print axioms repunit_eq_quotient
#print axioms gcd_repunit
#print axioms repunit_dvd_of_dvd

end Research410.CP031
