import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots

open ArithmeticFunction
namespace Audit239

/-! Standalone proof of the universal multiplicative subset-collision bound for
high-exponent divisor-sum suppliers (Q5_WIDTH_AND_ATG.md Prop. 2b).
No prior cp238/cp239 proof modules are imported. -/

private lemma prod_subset_le {S T : Finset ℕ} (hTS : T ⊆ S) (hpos : ∀ p ∈ S, 0 < p) :
    ∏ p ∈ T, p ≤ ∏ p ∈ S, p := by
  have hdvd : ∏ p ∈ T, p ∣ ∏ p ∈ S, p := Finset.prod_dvd_prod_of_subset T S id hTS
  have hSpos : 0 < ∏ p ∈ S, p := Finset.prod_pos hpos
  exact Nat.le_of_dvd hSpos hdvd

private lemma prime_set_eq_of_prod_eq {S T1 T2 : Finset ℕ}
    (h1 : T1 ⊆ S) (h2 : T2 ⊆ S) (hprime : ∀ p ∈ S, p.Prime)
    (heq : ∏ p ∈ T1, p = ∏ p ∈ T2, p) : T1 = T2 := by
  ext p
  constructor
  · intro hp1
    have hp : p.Prime := hprime p (h1 hp1)
    have hdvd : p ∣ ∏ r ∈ T2, r := heq ▸ Finset.dvd_prod_of_mem id hp1
    obtain ⟨r, hr2, hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
    have hr : r.Prime := hprime r (h2 hr2)
    have hEq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    exact hEq ▸ hr2
  · intro hp2
    have hp : p.Prime := hprime p (h2 hp2)
    have hdvd : p ∣ ∏ r ∈ T1, r := heq.symm ▸ Finset.dvd_prod_of_mem id hp2
    obtain ⟨r, hr1, hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
    have hr : r.Prime := hprime r (h1 hr1)
    have hEq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    exact hEq ▸ hr1

private lemma subset_collision_pow {q d : ℕ} {S : Finset ℕ} (hq : q.Prime) (hd : 1 ≤ d)
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, q ∣ p ^ d - 1) (hcard : d < 2 ^ S.card) :
    q ≤ ∏ p ∈ S, p := by
  by_contra hlt
  have hprod_lt : ∏ p ∈ S, p < q := Nat.lt_of_not_ge hlt
  have : Fact q.Prime := ⟨hq⟩
  let P : Polynomial (ZMod q) := Polynomial.X ^ d - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff d = 0 := by rw [h0]; simp
    have h1 : P.coeff d = 1 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, show d ≠ 0 by omega]
    rw [h1] at hcoeff
    exact one_ne_zero hcoeff
  have hP_deg : P.natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp
  have hroots_card : P.roots.toFinset.card ≤ d :=
    (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hP_deg)
  have hmaps : ∀ T ∈ S.powerset, ((∏ p ∈ T, p : ℕ) : ZMod q) ∈ P.roots.toFinset := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hpow1 : ((∏ p ∈ T, p : ℕ) : ZMod q) ^ d = 1 := by
      rw [Nat.cast_prod, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun p hpT => ?_
      have hpS : p ∈ S := hTS hpT
      have hp : p.Prime := hprime p hpS
      have hge1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.pos
      have hzero : ((p ^ d - 1 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff (p ^ d - 1) q).mpr (hdvd p hpS)
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hzero
      exact hzero
    rw [hpow1, sub_self]
  have hlt_card : P.roots.toFinset.card < S.powerset.card := by
    rw [Finset.card_powerset]
    exact lt_of_le_of_lt hroots_card hcard
  obtain ⟨T1, hT1, T2, hT2, hne, hcast_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
  have hT1S : T1 ⊆ S := Finset.mem_powerset.mp hT1
  have hT2S : T2 ⊆ S := Finset.mem_powerset.mp hT2
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hprime p hp).pos
  have h1lt : ∏ p ∈ T1, p < q := (prod_subset_le hT1S hpos).trans_lt hprod_lt
  have h2lt : ∏ p ∈ T2, p < q := (prod_subset_le hT2S hpos).trans_lt hprod_lt
  have hval := congrArg ZMod.val hcast_eq
  rw [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hval
  exact hne (prime_set_eq_of_prod_eq hT1S hT2S hprime hval)

private lemma sigma_prime_pow_dvd_pow_sub_one {p e : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ e) ∣ p ^ (e + 1) - 1 := by
  rw [sigma_apply_prime_pow hp]
  refine ⟨p - 1, ?_⟩
  simp only [mul_one]
  have hgeom : (∑ i ∈ Finset.range (e + 1), p ^ i) * (p - 1) = p ^ (e + 1) - 1 := by
    have h1 := geom_sum_mul_add (p - 1) (e + 1)
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    rw [hp1] at h1
    omega
  exact hgeom.symm

/-- Independent frozen statement for the universal multiplicative subset-collision bound
for high-exponent divisor-sum suppliers (Q5_WIDTH_AND_ATG.md Prop. 2b).
Uses only standard Lean/Mathlib primitives and no custom definitions. -/
theorem subsetCollisionBound :
    (∀ (q d : ℕ) (S : Finset ℕ), q.Prime → 1 ≤ d →
      (∀ p ∈ S, p.Prime) → (∀ p ∈ S, q ∣ p ^ d - 1) →
      d < 2 ^ S.card → q ≤ ∏ p ∈ S, p) ∧
    (∀ (q e : ℕ) (S : Finset ℕ), q.Prime → 1 ≤ e →
      (∀ p ∈ S, p.Prime) → (∀ p ∈ S, q ∣ sigma 1 (p ^ e)) →
      e + 1 < 2 ^ S.card → q ≤ ∏ p ∈ S, p) := by
  refine ⟨fun _ _ _ hq hd hp hdvd hc => subset_collision_pow hq hd hp hdvd hc,
    fun _ e _ hq _ hp hsig hc => ?_⟩
  refine subset_collision_pow hq (by omega : 1 ≤ e + 1) hp ?_ hc
  intro p hpS
  exact (hsig p hpS).trans (sigma_prime_pow_dvd_pow_sub_one (hp p hpS))

end Audit239
