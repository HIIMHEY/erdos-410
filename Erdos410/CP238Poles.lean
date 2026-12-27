module

public import Erdos410.CP238CurveDef

@[expose] public section

/-!
# Discrete poles of affine functions

We first work over an arbitrary field. A normalized valuation centered over the
origin on a finite cover of the line is the valuation of its height-one prime.
The ramification sum bounds both the number and the orders of these poles.
-/

noncomputable section

namespace Research410.CP238

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Pole

variable {E : Type*} [Field E]

/-- A normalized discrete valuation is determined by the elements of value at
most one. Even one containment suffices when both valuations are onto. -/
lemma normalized_ext (v w : Valuation E (WithZero (Multiplicative ℤ)))
    (hv : ∀ n : ℤ, ∃ x : E, v x = WithZero.exp n)
    (hw : ∀ n : ℤ, ∃ x : E, w x = WithZero.exp n)
    (hle : ∀ x, v x ≤ 1 → w x ≤ 1) : v = w := by
  obtain ⟨π, hπ⟩ := hv 1
  have hne : π ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hu : ∀ x, v x = 1 → w x = 1 := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, map_zero] at hx
      exact zero_ne_one hx
    have h := hle x⁻¹ (by rw [map_inv₀, hx, inv_one])
    rw [map_inv₀, inv_le_one₀ (w.pos_iff.mpr hx0)] at h
    exact le_antisymm (hle x hx.le) h
  have hpow : ∀ (x : E) (n : ℤ), v x = WithZero.exp n → w x = w π ^ n := by
    intro x n hx
    have he : v (x / π ^ n) = 1 := by
      rw [map_div₀, map_zpow₀, hx, hπ, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_one]
      exact div_self WithZero.exp_ne_zero
    have h := hu _ he
    rw [map_div₀, map_zpow₀, div_eq_one_iff_eq (zpow_ne_zero n (w.zero_iff.not.mpr hne))] at h
    exact h
  let m := WithZero.log (w π)
  have hπw : w π = WithZero.exp m := (WithZero.exp_log (w.zero_iff.not.mpr hne)).symm
  have hm : 0 ≤ m := by
    have h := hle π⁻¹ (by
      rw [map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp]
      decide)
    rw [map_inv₀, hπw, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
    omega
  have h1 : m = 1 := by
    obtain ⟨x, hx⟩ := hw 1
    have h0 : x ≠ 0 := fun he => WithZero.exp_ne_zero (hx.symm.trans (w.zero_iff.mpr he))
    have h := hpow x _ (WithZero.exp_log (v.zero_iff.not.mpr h0)).symm
    rw [hx, hπw, ← WithZero.exp_zsmul, zsmul_eq_mul, WithZero.exp_inj] at h
    have hd : m ∣ 1 := ⟨_, h.trans (mul_comm _ _)⟩
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd
    have hn : m ≠ 0 := by intro he; simp [he] at h
    omega
  ext x
  by_cases hx : x = 0
  · simp [hx]
  rw [hpow x _ (WithZero.exp_log (v.zero_iff.not.mpr hx)).symm, hπw, h1,
    ← WithZero.exp_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, WithZero.exp_log (v.zero_iff.not.mpr hx)]

/-- A valuation bounded on the base ring is bounded on every element
integral over it. -/
lemma integral_le_one {R : Type*} [CommRing R] [Algebra R E]
    (v : Valuation E (WithZero (Multiplicative ℤ)))
    (h : ∀ a : R, v (algebraMap R E a) ≤ 1) {x : E} (hx : IsIntegral R x) :
    v x ≤ 1 := by
  let f : R →+* v.integer := (algebraMap R E).codRestrict v.integer h
  let := f.toAlgebra
  let : IsScalarTower R v.integer E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp hx.tower_top

section Center

variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra S E] [IsFractionRing S E]
  (v : Valuation E (WithZero (Multiplicative ℤ)))
  (hS : ∀ s : S, v (algebraMap S E s) ≤ 1)

/-- The center of a bounded valuation is the prime of strict inequality. -/
def center (h : ∀ s : S, v (algebraMap S E s) ≤ 1) : Ideal S where
  carrier := {s | v (algebraMap S E s) < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change v (algebraMap S E (x + y)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt hx hy)
  smul_mem' a x hx := by
    change v (algebraMap S E (a * x)) < 1
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (h a)) hx

omit [IsDedekindDomain S] [IsFractionRing S E] in
lemma center_prime : (center v hS).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : S) ∈ center v hS := h.symm ▸ Submodule.mem_top
    change v (algebraMap S E 1) < 1 at h1
    simp at h1
  mem_or_mem' {x y} h := by
    change v (algebraMap S E (x * y)) < 1 at h
    rw [map_mul, map_mul] at h
    change v (algebraMap S E x) < 1 ∨ v (algebraMap S E y) < 1
    by_contra! hn
    exact h.not_ge (by simpa only [one_mul] using mul_le_mul' hn.1 hn.2)

lemma eq_of_center (hv : ∀ n : ℤ, ∃ x : E, v x = WithZero.exp n)
    (q : HeightOneSpectrum S) (hq : q.asIdeal = center v hS) :
    v = q.valuation E := by
  symm
  refine normalized_ext _ _ (fun n => q.valuation_surjective E _) hv ?_
  intro x hx
  obtain ⟨a, d, had⟩ := q.exists_primeCompl_mul_eq_of_integer x hx
  have hd : v (algebraMap S E d.val) = 1 := by
    refine le_antisymm (hS _) (le_of_not_gt ?_)
    intro hd
    apply (show d.val ∉ q.asIdeal from d.property)
    exact (show center v hS ≤ q.asIdeal from hq.ge) hd
  have h := congrArg v had
  rw [map_mul, hd, mul_one] at h
  exact h.le.trans (hS a)

end Center

/-- The normalized discrete valuations extending a finite place of a PID.
The second assertion characterizes the whole set, so it applies to an
arbitrary valuation supplied later by a different choice of coordinate. -/
theorem finite_fiber {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra R E] [Algebra K E]
    [IsScalarTower R K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    {t : R} (ht : Irreducible t) :
    ∃ V : Finset (Valuation E (WithZero (Multiplicative ℤ))),
      V.Nonempty ∧ V.card ≤ Module.finrank K E ∧
      (∀ v, v ∈ V ↔ (∀ n : ℤ, ∃ x : E, v x = WithZero.exp n) ∧
        (∀ a : R, v (algebraMap R E a) ≤ 1) ∧ v (algebraMap R E t) < 1) ∧
      ∀ v ∈ V, ∃ e : ℕ, 0 < e ∧ e ≤ Module.finrank K E ∧
        v (algebraMap R E t) = WithZero.exp (-(e : ℤ)) := by
  classical
  let : IsDedekindDomain R := IsPrincipalIdealRing.isDedekindDomain R
  let S := integralClosure R E
  let : IsDedekindDomain S := integralClosure.isDedekindDomain R K E
  let : IsFractionRing S E := integralClosure.isFractionRing_of_finite_extension K E
  let : Module.Finite R S := IsIntegralClosure.finite R K E S
  let : Module.IsTorsionFree R E := Module.IsTorsionFree.trans K
  let : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (by
      intro a b h
      apply FaithfulSMul.algebraMap_injective R E
      rw [IsScalarTower.algebraMap_apply R S E, IsScalarTower.algebraMap_apply R S E, h])
  let : Module.Free R S := Module.free_of_finite_type_torsion_free'
  let p : Ideal R := Ideal.span {t}
  have hp : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ht
  have hp0 : p ≠ ⊥ := by simpa only [p, ne_eq, Ideal.span_singleton_eq_bot] using ht.ne_zero
  let I := ↥(p.primesOver S)
  let : Fintype I := (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  let q : I → HeightOneSpectrum S := fun i =>
    ⟨i.val, i.property.1, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 i.val⟩
  let vv := fun i : I => (q i).valuation E
  let e := fun i : I => i.val.ramificationIdx R
  let ef := fun i : I => e i * i.val.inertiaDeg R
  have hs : ∑ i, ef i = Module.finrank K E :=
    (Ideal.sum_ramification_inertia_eq_finrank p S).trans (IsIntegralClosure.rank R K E S)
  have hep : ∀ i, 0 < e i := fun i => i.val.ramificationIdx_pos R
  have hle : ∀ i, e i ≤ ef i := fun i =>
    Nat.le_mul_of_pos_right _ (i.val.inertiaDeg_pos R)
  have hcard : Fintype.card I ≤ Module.finrank K E := by
    rw [← hs]
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : I => 1) (g := ef) fun i _ => (hep i).trans_le (hle i))
  have hv : ∀ i, vv i (algebraMap R E t) = WithZero.exp (-(e i : ℤ)) := by
    intro i
    have ht' := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mpr ht.ne_zero
    rw [IsScalarTower.algebraMap_apply R S E]
    change (q i).valuation E (algebraMap S E _) = _
    rw [valuation_of_algebraMap, intValuation_eq_exp_neg_multiplicity _ ht']
    have heq := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p i.val
      (Ideal.map_ne_bot_of_ne_bot hp0)
    dsimp only [p] at heq
    rw [Ideal.map_span, Set.image_singleton] at heq
    exact congrArg (fun n : ℕ => WithZero.exp (-(n : ℤ))) heq.symm
  refine ⟨Finset.univ.image vv, Finset.univ_nonempty.image vv, Finset.card_image_le.trans hcard,
    ?_, ?_⟩
  · intro v
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      refine ⟨fun _ => (q i).valuation_surjective E _, fun a => ?_, ?_⟩
      · rw [IsScalarTower.algebraMap_apply R S E]
        exact (q i).valuation_le_one _
      · rw [hv, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        exact neg_neg_of_pos (Int.natCast_pos.mpr (hep i))
    · rintro ⟨hn, hR, htlt⟩
      have hS : ∀ s : S, v (algebraMap S E s) ≤ 1 :=
        fun s => integral_le_one v hR s.property
      let Q := center v hS
      have hQ : Q.IsPrime := center_prime v hS
      have hover : Q.LiesOver p := by
        refine ⟨hp.eq_of_le (Ideal.IsPrime.ne_top (inferInstance : (Q.under R).IsPrime))
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))⟩
        change v (algebraMap S E (algebraMap R S t)) < 1
        rwa [← IsScalarTower.algebraMap_apply]
      let i : I := ⟨Q, hQ, hover⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (eq_of_center v hS hn (q i) rfl).symm⟩
  · intro v h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨e i, hep i, (hle i).trans ((Finset.single_le_sum (f := ef)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs), hv i⟩

open Polynomial

variable {k : Type*} [Field k] [CharZero k] [Algebra k E]

/-- A coordinate and its inverse generate the same field. -/
lemma adjoin_inv (k : Type*) [Field k] [Algebra k E] (g : E) :
    IntermediateField.adjoin k ({g⁻¹} : Set E) = IntermediateField.adjoin k ({g} : Set E) := by
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (inv_mem (IntermediateField.subset_adjoin k _ (Set.mem_singleton g))))
  · apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    change g ∈ IntermediateField.adjoin k ({g⁻¹} : Set E)
    simpa only [inv_inv] using (IntermediateField.adjoin k ({g⁻¹} : Set E)).inv_mem
      (IntermediateField.subset_adjoin k _ (Set.mem_singleton g⁻¹))

/-- Prescribe a pole of a transcendental over the constant field `k`. -/
theorem pole_fiber {g : E} (hg : Transcendental k g)
    (hf : Module.Finite (IntermediateField.adjoin k ({g} : Set E)) E) :
    ∃ V : Finset (Valuation E (WithZero (Multiplicative ℤ))),
      V.Nonempty ∧ V.card ≤ Module.finrank (IntermediateField.adjoin k ({g} : Set E)) E ∧
      (∀ v, v ∈ V ↔ (∀ n : ℤ, ∃ x : E, v x = WithZero.exp n) ∧
        (∀ c : k, c ≠ 0 → v (algebraMap k E c) = 1) ∧ 1 < v g) ∧
      ∀ v ∈ V, ∃ e : ℕ, 0 < e ∧ e ≤ Module.finrank (IntermediateField.adjoin k ({g} : Set E)) E ∧
        v g = WithZero.exp (e : ℤ) := by
  classical
  let t := g⁻¹
  have ht : Transcendental k t := fun h => hg (IsAlgebraic.inv_iff.mp h)
  have hg0 : g ≠ 0 := by
    intro h
    exact hg (h.symm ▸ isAlgebraic_zero)
  rw [← adjoin_inv k g] at hf ⊢
  let K := IntermediateField.adjoin k ({t} : Set E)
  let u : K := ⟨t, IntermediateField.subset_adjoin k _ (Set.mem_singleton t)⟩
  let : Algebra (Polynomial k) K := (aeval u : Polynomial k →ₐ[k] K).toRingHom.toAlgebra
  let : Algebra (Polynomial k) E := (aeval t : Polynomial k →ₐ[k] E).toRingHom.toAlgebra
  have hcoe : ∀ p : Polynomial k, algebraMap K E (algebraMap (Polynomial k) K p) = aeval t p :=
    fun p => (aeval_algebraMap_apply E u p).symm
  let : IsScalarTower (Polynomial k) K E :=
    IsScalarTower.of_algebraMap_eq fun p => (hcoe p).symm
  let : FaithfulSMul (Polynomial k) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      intro p q hpq
      apply transcendental_iff_injective.mp ht
      rw [← hcoe, ← hcoe, hpq])
  let : IsFractionRing (Polynomial k) K := IsFractionRing.of_field _ _ (by
    intro z
    obtain ⟨p, q, he⟩ := (IntermediateField.mem_adjoin_simple_iff k (α := t) z.val).mp z.property
    refine ⟨p, q, (algebraMap K E).injective ?_⟩
    rw [map_div₀, hcoe, hcoe]
    exact he)
  have : Module.Finite K E := hf
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨V, hn, hcard, hmem, he⟩ :=
    finite_fiber (E := E) K (t := (X : Polynomial k)) prime_X.irreducible
  have hX : algebraMap (Polynomial k) E X = g⁻¹ := aeval_X t
  refine ⟨V, hn, hcard, ?_, ?_⟩
  · intro v
    rw [hmem, hX, map_inv₀, inv_lt_one₀ (v.pos_iff.mpr hg0)]
    constructor
    · rintro ⟨h, ha, hgt⟩
      refine ⟨h, fun c hc => ?_, hgt⟩
      have hle : ∀ c : k, v (algebraMap k E c) ≤ 1 := fun c => by
        have h' : v (aeval t (C c)) ≤ 1 := ha (C c)
        rwa [aeval_C] at h'
      exact Valuation.Integers.one_of_isUnit' (isUnit_iff_ne_zero.mpr hc) hle
    · rintro ⟨h, hc, hgt⟩
      refine ⟨h, fun p => ?_, hgt⟩
      change v (aeval t p) ≤ 1
      have hC : ∀ c : k, v (aeval t (C c)) ≤ 1 := by
        intro c
        rw [aeval_C]
        by_cases h0 : c = 0
        · simp [h0]
        · exact (hc _ h0).le
      induction p using Polynomial.induction_on with
      | C c => exact hC c
      | add p q hp hq =>
        rw [map_add]
        exact (v.map_add _ _).trans (max_le hp hq)
      | monomial n c _ =>
        rw [map_mul, map_pow, aeval_X, map_mul, map_pow]
        have hinv : v t ≤ 1 := by
          rw [show t = g⁻¹ from rfl, map_inv₀]
          exact ((inv_lt_one₀ (v.pos_iff.mpr hg0)).mpr hgt).le
        exact (mul_le_of_le_one_left' (hC c)).trans (pow_le_one' hinv _)
  · intro v hv
    obtain ⟨e, hpos, hb, hvx⟩ := he v hv
    rw [hX, map_inv₀, WithZero.exp_neg, inv_inj] at hvx
    exact ⟨e, hpos, hb, hvx⟩

end Pole

section FieldPoles

variable {E k : Type*} [Field E] [Algebra ℂ E] [Field k] [Algebra k E]

/-- A pole can be chosen to avoid all the prescribed independent coordinates,
by taking the field that they generate as the constant field. -/
theorem exists_curveVal_pole_trivial_on [Algebra ℂ k] [IsScalarTower ℂ k E]
    {g : E} (hg : Transcendental k g)
    (hf : Module.Finite (IntermediateField.adjoin k ({g} : Set E)) E) :
    ∃ v : CurveVal E, 0 < v.poleOrder g ∧
      ∀ c : k, c ≠ 0 → v.val (algebraMap k E c) = 1 := by
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ k).injective
  obtain ⟨V, ⟨v, hv⟩, _, hm, _⟩ := Pole.pole_fiber hg hf
  obtain ⟨hs, ht, hp⟩ := (hm v).mp hv
  have hc : ∀ c : ℂ, c ≠ 0 → v (algebraMap ℂ E c) = 1 := by
    intro c hn
    rw [IsScalarTower.algebraMap_apply ℂ k E]
    exact ht _ ((map_ne_zero_iff _ (algebraMap ℂ k).injective).mpr hn)
  let w : CurveVal E := ⟨v, hc, hs⟩
  exact ⟨w, (w.poleOrder_pos_iff g).mpr hp, ht⟩

lemma CurveVal.transcendental_of_pole (v : CurveVal E)
    (hc : ∀ c : k, c ≠ 0 → v.val (algebraMap k E c) = 1)
    {g : E} (hp : 0 < v.poleOrder g) : Transcendental k g := by
  intro h
  exact ((v.poleOrder_pos_iff g).mp hp).not_ge (Pole.integral_le_one v.val (fun c : k => by
    by_cases hz : c = 0
    · simp [hz]
    · exact (hc c hz).le) h.isIntegral)

/-- This applies also when just one distinguished normalized valuation
is trivial on the larger field `k`. -/
theorem card_and_order_curveVal_pole_le [CharZero k]
    {D : ℕ} {g : E} (hg : Transcendental k g)
    (hf : Module.Finite (IntermediateField.adjoin k ({g} : Set E)) E)
    (hd : Module.finrank (IntermediateField.adjoin k ({g} : Set E)) E ≤ D) :
    ∃ V : Finset (Valuation E (WithZero (Multiplicative ℤ))), V.card ≤ D ∧
      ∀ v : CurveVal E, (∀ c : k, c ≠ 0 → v.val (algebraMap k E c) = 1) →
        v.poleOrder g ≤ D ∧ (0 < v.poleOrder g → v.val ∈ V) := by
  obtain ⟨V, _, hb, hm, he⟩ := Pole.pole_fiber hg hf
  refine ⟨V, hb.trans hd, fun v hc => ?_⟩
  have hmem : 0 < v.poleOrder g → v.val ∈ V :=
    fun h => (hm v.val).mpr ⟨v.surj_int, hc, (v.poleOrder_pos_iff g).mp h⟩
  refine ⟨?_, hmem⟩
  by_cases hp : 0 < v.poleOrder g
  · obtain ⟨e, _, hle, heq⟩ := he v.val (hmem hp)
    have h : (v.poleOrder g : ℤ) = (e : ℤ) :=
      WithZero.exp_inj.mp ((v.val_eq_exp_poleOrder hp).symm.trans heq)
    exact (Int.ofNat_inj.mp h).le.trans (hle.trans hd)
  · exact (Nat.eq_zero_of_not_pos hp).le.trans (Nat.zero_le D)

end FieldPoles

end Research410.CP238
