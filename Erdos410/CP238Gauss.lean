module

public import Erdos410.CP238Poles

@[expose] public section

/-!
# Extending a discrete pole across coordinate projections

An algebraic generator gives a finite cover of the valuation ring.
A transcendental generator uses the maximum of the coefficient values.
We track the scale on the entire base field at every step.
-/

noncomputable section

namespace Research410.CP238

open Polynomial
open scoped Multiplicative

namespace Pole

variable {F : Type*} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))

def coeffMax (p : F[X]) : (WithZero (Multiplicative ℤ)) := p.support.sup fun i => v (p.coeff i)

lemma le_coeffMax (p : F[X]) (i : ℕ) : v (p.coeff i) ≤ coeffMax v p := by
  by_cases hi : i ∈ p.support
  · exact Finset.le_sup (f := fun j => v (p.coeff j)) hi
  · rw [notMem_support_iff.mp hi, map_zero]
    exact zero_le

lemma coeffMax_le (p : F[X]) {a : (WithZero (Multiplicative ℤ))} (h : ∀ i : ℕ, v (p.coeff i) ≤ a) :
    coeffMax v p ≤ a := Finset.sup_le fun i _ => h i

lemma coeffMax_C (x : F) : coeffMax v (C x) = v x := by
  refine le_antisymm (coeffMax_le v _ fun i => ?_) ?_
  · rw [coeff_C]
    split
    · exact le_rfl
    · rw [map_zero]
      exact zero_le
  · simpa only [coeff_C_zero] using le_coeffMax v (C x) 0

lemma first_max {p : F[X]} (h : p ≠ 0) :
    0 < coeffMax v p ∧ ∃ i, v (p.coeff i) = coeffMax v p ∧
      ∀ a < i, v (p.coeff a) < coeffMax v p := by
  classical
  obtain ⟨i, hi, he⟩ := p.support.exists_mem_eq_sup (support_nonempty.mpr h)
    (fun j => v (p.coeff j))
  have hpos : 0 < coeffMax v p :=
    (v.pos_iff.mpr (mem_support_iff.mp hi)).trans_eq he.symm
  have hex : ∃ j, v (p.coeff j) = coeffMax v p := ⟨i, he.symm⟩
  exact ⟨hpos, Nat.find hex, Nat.find_spec hex,
    fun a ha => lt_of_le_of_ne (le_coeffMax v p a) (Nat.find_min hex ha)⟩

lemma coeffMax_zero : coeffMax v 0 = 0 := by
  rw [← map_zero (C : F →+* F[X]), coeffMax_C, map_zero]

lemma coeffMax_mul (p q : F[X]) :
    coeffMax v (p * q) = coeffMax v p * coeffMax v q := by
  by_cases hp : p = 0
  · rw [hp, zero_mul, coeffMax_zero, zero_mul]
  by_cases hq : q = 0
  · rw [hq, mul_zero, coeffMax_zero, mul_zero]
  refine le_antisymm (coeffMax_le v _ fun n => ?_) ?_
  · rw [coeff_mul]
    refine v.map_sum_le fun a _ => ?_
    rw [map_mul]
    exact mul_le_mul' (le_coeffMax v _ _) (le_coeffMax v _ _)
  obtain ⟨hpv, i, hi, hi'⟩ := first_max v hp
  obtain ⟨hqv, j, hj, hj'⟩ := first_max v hq
  refine le_trans ?_ (le_coeffMax v (p * q) (i + j))
  rw [coeff_mul]
  have hm : (i,j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by simp
  rw [← Finset.sum_erase_add _ _ hm]
  have hlt : v (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i,j),
      p.coeff x.1 * q.coeff x.2) < coeffMax v p * coeffMax v q := by
    refine v.map_sum_lt (mul_pos hpv hqv).ne' ?_
    rintro ⟨a,b⟩ hab
    obtain ⟨hne, he⟩ := Finset.mem_erase.mp hab
    have hs : a + b = i + j := by simpa using he
    rw [map_mul]
    change v (p.coeff a) * v (q.coeff b) < _
    rcases lt_or_ge a i with ha | ha
    · exact (mul_le_mul' (le_refl (v (p.coeff a))) (le_coeffMax v q b)).trans_lt
        (mul_lt_mul_of_pos_right (hi' _ ha) hqv)
    · have hb : b < j := by
        by_contra! hb
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      exact (mul_le_mul' (le_coeffMax v p a) (le_refl (v (q.coeff b)))).trans_lt
        (mul_lt_mul_of_pos_left (hj' _ hb) hpv)
  have he : v (p.coeff i * q.coeff j) = coeffMax v p * coeffMax v q := by rw [map_mul, hi, hj]
  exact (v.map_add_eq_of_lt_right (hlt.trans_eq he.symm)).trans he |>.symm.le

def gauss : Valuation F[X] (WithZero (Multiplicative ℤ)) where
  toFun := coeffMax v
  map_zero' := coeffMax_zero v
  map_one' := by rw [← map_one (C : F →+* F[X]), coeffMax_C, map_one]
  map_mul' := coeffMax_mul v
  map_add_le_max' p q := coeffMax_le v _ fun i => by
    rw [coeff_add]
    exact (v.map_add _ _).trans (max_le_max (le_coeffMax v _ _) (le_coeffMax v _ _))


/-- Extend the coefficient valuation from a polynomial ring to the simple
transcendental subfield. -/
lemma gauss_simple {E : Type*} [Field E] [Algebra F E] {t : E}
    (ht : Transcendental F t) :
    ∃ w : Valuation (IntermediateField.adjoin F ({t} : Set E)) (WithZero (Multiplicative ℤ)),
      ∀ x : F, w (algebraMap F (IntermediateField.adjoin F ({t} : Set E)) x) = v x := by
  let K := IntermediateField.adjoin F ({t} : Set E)
  let u : K := ⟨t, IntermediateField.subset_adjoin F _ (Set.mem_singleton t)⟩
  let : Algebra F[X] K := (aeval u : F[X] →ₐ[F] K).toRingHom.toAlgebra
  have hcoe : ∀ p : F[X], algebraMap K E (algebraMap F[X] K p) = aeval t p :=
    fun p => (aeval_algebraMap_apply E u p).symm
  let : FaithfulSMul F[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
    intro p q hpq
    apply transcendental_iff_injective.mp ht
    rw [← hcoe, ← hcoe, hpq])
  let : IsFractionRing F[X] K := IsFractionRing.of_field _ _ (by
    intro z
    obtain ⟨p, q, he⟩ := (IntermediateField.mem_adjoin_simple_iff F (α := t) z.val).mp z.property
    refine ⟨p, q, (algebraMap K E).injective ?_⟩
    rw [map_div₀, hcoe, hcoe]
    exact he)
  have hs : nonZeroDivisors F[X] ≤ (gauss v).supp.primeCompl := by
    intro p hp
    change coeffMax v p ≠ 0
    exact (first_max v (nonZeroDivisors.ne_zero hp)).1.ne'
  refine ⟨(gauss v).extendToLocalization hs K, fun x => ?_⟩
  have hx : algebraMap F K x = algebraMap F[X] K (C x) := (aeval_C (A := K) u x).symm
  rw [hx, Valuation.extendToLocalization_apply_map_apply]
  exact coeffMax_C v x

end Pole

namespace CurveVal

variable {F E : Type*} [Field F] [Field E] [Algebra ℂ F] [Algebra ℂ E]
  [Algebra F E] [IsScalarTower ℂ F E]

/-- A choice of uniformizer also identifies a generator of the maximal ideal. -/
lemma valuation_uniformizer (v : CurveVal F) :
    ∃ π : v.val.valuationSubring, Irreducible π ∧ v.val π = WithZero.exp (-1) := by
  obtain ⟨x, hx⟩ := v.surj_int (-1)
  have hlt : v.val x < 1 := by
    rw [hx, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
  have h0 : x ≠ 0 := fun h => WithZero.exp_ne_zero (hx.symm.trans (v.val.zero_iff.mpr h))
  have : v.val.IsNontrivial := (Valuation.isNontrivial_iff_exists_lt_one _).mpr ⟨x,h0,hlt⟩
  let π : v.val.valuationSubring := ⟨x, hlt.le⟩
  refine ⟨π, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ?_, hx⟩
  apply le_antisymm
  · intro y hy
    rw [Valuation.mem_maximalIdeal_iff] at hy
    rw [Ideal.mem_span_singleton, (Valuation.valuationSubring.integers v.val).dvd_iff_le]
    change v.val (y : F) ≤ v.val x
    by_cases h : (y : F) = 0
    · rw [h, map_zero]
      exact zero_le
    rw [v.val_eq_exp_log h, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hy
    rw [v.val_eq_exp_log h, hx, WithZero.exp_le_exp]
    omega
  · exact (Ideal.span_singleton_le_iff_mem _).mpr ((Valuation.mem_maximalIdeal_iff F _).mpr hlt)


/-- At a finite extension the order scales by a single positive integer. -/
lemma extend_finite (v : CurveVal F) [FiniteDimensional F E] :
    ∃ (w : CurveVal E) (e : ℕ), 0 < e ∧
      ∀ x : F, w.val (algebraMap F E x) = v.val x ^ e := by
  let R := v.val.valuationSubring
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨π, hπ, hvπ⟩ := v.valuation_uniformizer
  have : v.val.IsNontrivial := (Valuation.isNontrivial_iff_exists_lt_one _).mpr
    ⟨π, fun h => WithZero.exp_ne_zero (hvπ.symm.trans (v.val.zero_iff.mpr h)), by
      rw [hvπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      decide⟩
  let : Algebra R E := (algebraMap F E |>.comp (algebraMap R F)).toAlgebra
  let : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨V, ⟨w, hw⟩, _, hm, he⟩ := Pole.finite_fiber (E := E) F hπ
  obtain ⟨hs, hR, _⟩ := (hm w).mp hw
  obtain ⟨e, hepos, _, hwe⟩ := he w hw
  have hunit : ∀ x : F, v.val x = 1 → w (algebraMap F E x) = 1 := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro heq
      rw [heq, map_zero] at hx
      exact zero_ne_one hx
    have hxi : v.val x⁻¹ ≤ 1 := by rw [map_inv₀, hx, inv_one]
    have h : w (algebraMap F E x⁻¹) ≤ 1 := hR ⟨x⁻¹, hxi⟩
    rw [map_inv₀, map_inv₀, inv_le_one₀ (w.pos_iff.mpr
      ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hx0))] at h
    exact le_antisymm (hR ⟨x, hx.le⟩) h
  have hc : ∀ c : ℂ, c ≠ 0 → w (algebraMap ℂ E c) = 1 := by
    intro c hn
    rw [IsScalarTower.algebraMap_apply ℂ F E]
    exact hunit _ (v.trivial_C _ hn)
  refine ⟨⟨w, hc, hs⟩, e, hepos, fun x => ?_⟩
  change w (algebraMap F E x) = v.val x ^ e
  by_cases hx : x = 0
  · simp [hx, zero_pow hepos.ne']
  let n := WithZero.log (v.val x)
  have hn : v.val x = WithZero.exp n := v.val_eq_exp_log hx
  have heq : v.val (x * (π : F) ^ n) = 1 := by
    rw [map_mul, map_zpow₀, hn, hvπ, ← WithZero.exp_zsmul, zsmul_eq_mul,
      Int.cast_id, mul_neg_one, WithZero.exp_neg, mul_inv_cancel₀ WithZero.exp_ne_zero]
  have h := hunit _ heq
  change w (algebraMap F E (π : F)) = _ at hwe
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀, hwe, ← WithZero.exp_zsmul,
    zsmul_eq_mul, Int.cast_id, mul_neg, WithZero.exp_neg, ← div_eq_mul_inv,
    div_eq_one_iff_eq WithZero.exp_ne_zero] at h
  rw [h, hn, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_comm]

/-- Simple extensions, including trivial ones, with the scaling recorded
as an equality for every field element. -/
lemma extend_simple (v : CurveVal F) (t : E) :
    let K := IntermediateField.adjoin F ({t} : Set E)
    ∃ (w : CurveVal K) (e : ℕ), 0 < e ∧
      ∀ x : F, w.val (algebraMap F K x) = v.val x ^ e := by
  let K := IntermediateField.adjoin F ({t} : Set E)
  by_cases ht : IsAlgebraic F t
  · have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional ht.isIntegral
    exact v.extend_finite (E := K)
  obtain ⟨w, hw⟩ := Pole.gauss_simple v.val (t := t) ht
  have hc : ∀ c : ℂ, c ≠ 0 → w (algebraMap ℂ K c) = 1 := by
    intro c hn
    rw [IsScalarTower.algebraMap_apply ℂ F K, hw]
    exact v.trivial_C _ hn
  have hs : ∀ n : ℤ, ∃ x : K, w x = WithZero.exp n := by
    intro n
    obtain ⟨x, hx⟩ := v.surj_int n
    exact ⟨algebraMap F K x, (hw x).trans hx⟩
  exact ⟨⟨w, hc, hs⟩, 1, Nat.zero_lt_one, fun x => (hw x).trans (pow_one _).symm⟩


/-- Finite generation suffices, with no algebraicity assumption on E/F. -/
lemma extend_generators {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L]
    (s : Finset L) (htop : IntermediateField.adjoin K (s : Set L) = ⊤) (v : CurveVal K) :
    ∃ (w : CurveVal L) (e : ℕ), 0 < e ∧
      ∀ x : K, w.val (algebraMap K L x) = v.val x ^ e := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    let f := IsScalarTower.toAlgHom ℂ K L
    have hsurj : Function.Surjective f := by
      intro y
      have hy : y ∈ IntermediateField.adjoin K ((∅ : Finset L) : Set L) := htop.symm ▸
        (show y ∈ (⊤ : IntermediateField K L) from trivial)
      rw [Finset.coe_empty, IntermediateField.adjoin_empty] at hy
      exact hy
    let a : K ≃ₐ[ℂ] L := AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩
    refine ⟨v.comapEquiv a.symm, 1, by decide, fun x => ?_⟩
    change v.val (a.symm (a x)) = v.val x ^ 1
    rw [a.symm_apply_apply, pow_one]
  | @insert t s _ ih =>
    let M := IntermediateField.adjoin K ({t} : Set L)
    obtain ⟨u, e, he, hu⟩ := v.extend_simple t
    have htop' : IntermediateField.adjoin M (s : Set L) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      change y ∈ (IntermediateField.adjoin M (s : Set L)).restrictScalars K
      rw [IntermediateField.adjoin_adjoin_left, Set.singleton_union, ← Finset.coe_insert, htop]
      trivial
    let : IsScalarTower ℂ M L := IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply ℂ K L c, IsScalarTower.algebraMap_apply ℂ K M c,
        ← IsScalarTower.algebraMap_apply K M L]
    obtain ⟨w, m, hm, hw⟩ := ih htop' u
    refine ⟨w, e * m, Nat.mul_pos he hm, fun x => ?_⟩
    rw [IsScalarTower.algebraMap_apply K M L, hw, hu, pow_mul]

/-- Restricting any projected prime function preserves its pole order
up to a common positive integer factor. -/
lemma poleOrder_scaled {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    {v : CurveVal K} {w : CurveVal L} {m : ℕ} (f : K →ₐ[ℂ] L)
    (h : ∀ x : K, w.val (f x) = v.val x ^ m) (x : K) :
    w.poleOrder (f x) = m * v.poleOrder x := by
  rw [← v.poleOrder_pow]
  by_cases hx : x = 0
  · subst x
    by_cases hm : m = 0 <;> simp [hm, zero_pow]
  have hf : f x ≠ 0 := (map_ne_zero_iff _ f.injective).mpr hx
  simp only [poleOrder, hf, pow_ne_zero _ hx, ↓reduceIte, map_pow, h]

end CurveVal

theorem exists_curveVal_extend_scaled {F E : Type} [Field F] [Field E] [Algebra ℂ F]
    [Algebra ℂ E] (ι : F →ₐ[ℂ] E) (v : CurveVal F)
    (hgen : ∃ s : Finset E, IntermediateField.adjoin ℂ (s : Set E) = ⊤) :
    ∃ (w : CurveVal E) (m : ℕ), 0 < m ∧
      (∀ x : F, w.val (ι x) = v.val x ^ m) ∧
      (∀ x : F, w.poleOrder (ι x) = m * v.poleOrder x) := by
  let := ι.toRingHom.toAlgebra
  let : IsScalarTower ℂ F E := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  obtain ⟨s, hs⟩ := hgen
  have hs' : IntermediateField.adjoin F (s : Set E) = ⊤ := by
    rw [← IntermediateField.adjoin_adjoin_right F (K := ℂ) (s : Set E), hs]
    exact top_unique (fun y _ => IntermediateField.subset_adjoin F _ (show y ∈ (⊤ : IntermediateField ℂ E) from trivial))
  obtain ⟨w, m, hm, hw⟩ := CurveVal.extend_generators s hs' v
  exact ⟨w, m, hm, hw, CurveVal.poleOrder_scaled ι (v := v) (w := w) hw⟩

end Research410.CP238
