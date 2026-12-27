module

public import Erdos410.CP238AlgGeom
public import Erdos410.CP238Gauss

@[expose] public section

/-!
# From affine varieties to the curve interface

Coordinates are always evaluated in the fraction field of the same prime
quotient. AG4 controls pole orders after adjoining all but one member
of an affine transcendence basis to the constants.
-/

noncomputable section
namespace Research410.CP238

open scoped IntermediateField
open MvPolynomial

abbrev Coord {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) :=
  MvPolynomial (Fin r) ℂ ⧸ P

abbrev Func {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime] :=
  FractionRing (Coord P)

variable {r D : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]

def onVar (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime] :
    MvPolynomial (Fin r) ℂ →ₐ[ℂ] Func P :=
  (IsScalarTower.toAlgHom ℂ (Coord P) (Func P)).comp (Ideal.Quotient.mkₐ ℂ P)

lemma onVar_zero_iff (f : MvPolynomial (Fin r) ℂ) : onVar P f = 0 ↔ f ∈ P :=
  (map_eq_zero_iff (algebraMap (Coord P) (Func P))
    (IsFractionRing.injective (Coord P) (Func P))).trans Ideal.Quotient.eq_zero_iff_mem

lemma onVar_transcendental_iff (f : MvPolynomial (Fin r) ℂ) :
    Transcendental ℂ (onVar P f) ↔
    ∀ c : ℂ, Ideal.Quotient.mk P f ≠ Ideal.Quotient.mk P (C c) := by
  have hc : ∀ c : ℂ, onVar P (C c) = algebraMap ℂ (Func P) c := fun c => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  constructor
  · intro h c he
    have hx : onVar P f = onVar P (C c) := congrArg (algebraMap (Coord P) (Func P)) he
    rw [hc] at hx
    apply h
    rw [hx]
    exact isAlgebraic_algebraMap c
  · intro h ha
    let K := IntermediateField.adjoin ℂ ({onVar P f} : Set (Func P))
    have : Module.Finite ℂ K := IntermediateField.adjoin.finiteDimensional ha.isIntegral
    have hbot : K = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic K
    have hm : onVar P f ∈ K := IntermediateField.subset_adjoin ℂ _ rfl
    rw [hbot] at hm
    obtain ⟨z, hz⟩ := hm
    apply h z
    apply IsFractionRing.injective (Coord P) (Func P)
    change onVar P f = onVar P (C z)
    rw [hc]
    exact hz.symm

lemma var_has_coordinate (hd : 0 < varDim P) :
    ∃ a : Fin r, ∀ c : ℂ, Ideal.Quotient.mk P (X a) ≠ Ideal.Quotient.mk P (C c) := by
  by_contra! h
  have : Algebra.IsIntegral ℂ (Coord P) := ⟨fun x => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C c => exact (show IsIntegral ℂ (algebraMap ℂ (Coord P) c) from isIntegral_algebraMap)
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p a hp =>
      obtain ⟨c, hc⟩ := h a
      rw [map_mul, hc]
      exact hp.mul (show IsIntegral ℂ (algebraMap ℂ (Coord P) c) from isIntegral_algebraMap)⟩
  apply hd.ne'
  rw [varDim_eq_zero_iff_isMaximal, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (Algebra.IsIntegral.isField_iff_isField (R := ℂ) (S := Coord P)
    (FaithfulSMul.algebraMap_injective ℂ _)).mp (Field.toIsField ℂ)

lemma curve_finrank (h1 : varDim P = 1) (hd : varDeg P ≤ D)
    (g : MvPolynomial (Fin r) ℂ) (hdeg : g.totalDegree ≤ 1)
    (ht : Transcendental ℂ (onVar P g)) :
    Module.Finite (IntermediateField.adjoin ℂ ({onVar P g} : Set (Func P))) (Func P) ∧
      Module.finrank (IntermediateField.adjoin ℂ ({onVar P g} : Set (Func P))) (Func P) ≤ D := by
  let h := fun _ : Fin (varDim P) => g
  have hi : AlgebraicIndependent ℂ (fun j => onVar P (h j)) := by
    suffices AlgebraicIndependent ℂ (fun _ : Fin (varDim P) => onVar P g) from this
    rw [h1]
    exact algebraicIndependent_unique_type_iff.mpr ht
  have hr : Set.range (fun j => onVar P (h j)) = {onVar P g} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rfl
    · intro hx
      exact ⟨⟨0, by omega⟩, (Set.mem_singleton_iff.mp hx).symm⟩
  obtain ⟨hf, he⟩ := ag4_field_degree_le (P := P) h (fun _ => hdeg) hi
  rw [← hr]
  exact ⟨hf, he.trans hd⟩

def toAffineCurve (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime]
    (h1 : varDim P = 1) (hd : varDeg P ≤ D) : AffineCurve r D where
  P := P
  isPrime := inferInstance
  D_pos := (varDeg_pos P).trans hd
  exists_nonconst := var_has_coordinate (by omega)
  vanish_of_card_gt f S hS hcard := ag1_vanish_of_card_gt h1 f S hS
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ hd) hcard)
  finrank_le g he hn := curve_finrank h1 hd g he ((onVar_transcendental_iff _).mpr hn)
  pole_card_le g he hn := by
    have ht := (onVar_transcendental_iff (P := P) g).mpr hn
    obtain ⟨hf, hb⟩ := curve_finrank h1 hd g he ht
    obtain ⟨V, hc, hv⟩ := card_and_order_curveVal_pole_le (E := Func P) ht hf hb
    exact ⟨fun v => (hv v v.trivial_C).1, V, hc, fun v => (hv v v.trivial_C).2⟩


lemma var_finitely_generated (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime] :
    ∃ s : Finset (Func P), IntermediateField.adjoin ℂ (s : Set (Func P)) = ⊤ := by
  classical
  let s := Finset.univ.image fun a : Fin r => onVar P (X a)
  let K := IntermediateField.adjoin ℂ (s : Set (Func P))
  have hm : ∀ f, onVar P f ∈ K := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact K.algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p a hp =>
      rw [map_mul]
      exact mul_mem hp (IntermediateField.subset_adjoin ℂ _ (Finset.mem_image_of_mem
        (fun a : Fin r => onVar P (X a)) (Finset.mem_univ a)))
  refine ⟨s, top_unique fun y _ => ?_⟩
  obtain ⟨x, z, _, rfl⟩ := IsFractionRing.div_surjective (Coord P) y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact div_mem (hm f) (hm g)

open scoped IntermediateField.algebraAdjoinAdjoin

lemma family_size_le {m : ℕ} {f : Fin m → Func P} (hi : AlgebraicIndependent ℂ f) :
    m ≤ varDim P := by
  have h := hi.cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype, Fintype.card_fin, trdeg_funcField_eq_varDim P] at h
  exact_mod_cast h

/-- Replace the distinguished coordinate in a transcendence basis by
any affine function transcendental over the other coordinates. -/
lemma replace_degree (g : Fin (varDim P) → MvPolynomial (Fin r) ℂ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (hi : AlgebraicIndependent ℂ (onVar P ∘ g))
    (a : Fin (varDim P)) (f : MvPolynomial (Fin r) ℂ) (hf : f.totalDegree ≤ 1) :
    let k := IntermediateField.adjoin ℂ ((onVar P ∘ g) '' {a}ᶜ)
    let L := IntermediateField.adjoin k ({onVar P f} : Set (Func P))
    Transcendental k (onVar P f) → Module.Finite L (Func P) ∧
      Module.finrank L (Func P) ≤ varDeg P := by
  let S := (onVar P ∘ g) '' {a}ᶜ
  let k := IntermediateField.adjoin ℂ S
  let L := IntermediateField.adjoin k ({onVar P f} : Set (Func P))
  intro _ _ ht
  let y := Function.update g a f
  have hya : y a = f := Function.update_self _ _ _
  have hye : ∀ j, j ≠ a → y j = g j := fun _ h => Function.update_of_ne h _ _
  have hy : ∀ j, (y j).totalDegree ≤ 1 := by
    intro j
    by_cases h : j = a
    · rwa [h, hya]
    · rw [hye _ h]
      exact hg j
  have hS : (onVar P ∘ y) '' {a}ᶜ = S :=
    Set.image_congr fun j hj => congrArg (onVar P) (hye j hj)
  have hind : AlgebraicIndependent ℂ (onVar P ∘ y) := by
    rw [AlgebraicIndependent.iff_transcendental_adjoin_image a, hS]
    constructor
    · have heq : (fun j : {j // j ≠ a} => (onVar P ∘ y) j) =
          (fun j : {j // j ≠ a} => (onVar P ∘ g) j) :=
        funext fun j => congrArg (onVar P) (hye _ j.property)
      rw [heq]
      exact ((AlgebraicIndependent.iff_transcendental_adjoin_image a).mp hi).1
    · rw [Function.comp_apply, hya]
      exact Transcendental.restrictScalars (FaithfulSMul.algebraMap_injective (Algebra.adjoin ℂ S) k) ht
  have hL : L.restrictScalars ℂ = IntermediateField.adjoin ℂ (Set.range (onVar P ∘ y)) := by
    rw [show L = IntermediateField.adjoin (IntermediateField.adjoin ℂ S)
        ({onVar P f} : Set (Func P)) from rfl, IntermediateField.adjoin_adjoin_left]
    congr 1
    rw [← hS]
    ext z
    constructor
    · rintro (⟨i, _, rfl⟩ | hz)
      · exact ⟨i, rfl⟩
      · exact ⟨a, by rw [Function.comp_apply, hya]; exact (Set.mem_singleton_iff.mp hz).symm⟩
    · rintro ⟨i, rfl⟩
      by_cases h : i = a
      · exact Or.inr (by rw [Function.comp_apply, h, hya]; rfl)
      · exact Or.inl ⟨i, h, rfl⟩
  have hres : Module.Finite (L.restrictScalars ℂ) (Func P) ∧
      Module.finrank (L.restrictScalars ℂ) (Func P) ≤ varDeg P := by
    rw [hL]
    exact ag4_field_degree_le y hy hind
  exact hres


/-- A pole at one member of the specified independent family with all other
members of value one, uniformly bounded on *every* affine polynomial. -/
theorem exists_pole_val_avoiding {m : ℕ} (f : Fin m → MvPolynomial (Fin r) ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (hi : AlgebraicIndependent ℂ (onVar P ∘ f))
    (a : Fin m) :
    ∃ v : CurveVal (Func P), 0 < v.poleOrder (onVar P (f a)) ∧
      (∀ j, j ≠ a → v.val (onVar P (f j)) = 1) ∧
      (∀ z : MvPolynomial (Fin r) ℂ, z.totalDegree ≤ 1 → v.poleOrder (onVar P z) ≤ varDeg P) := by
  have hm := family_size_le hi
  obtain ⟨g, he, hg, hind⟩ := exists_affine_trdeg_basis_extending (P := P) hm f hf hi
  let i : Fin (varDim P) := ⟨a.val, lt_of_lt_of_le a.isLt hm⟩
  let y := onVar P ∘ g
  have hy : AlgebraicIndependent ℂ y := hind
  let S := y '' {i}ᶜ
  let k := IntermediateField.adjoin ℂ S
  have ht : Transcendental k (y i) :=
    ((AlgebraicIndependent.iff_transcendental_adjoin_image i).mp hy).2.extendScalars k
  have hfin := (replace_degree g hg hy i (g i) (hg i) ht).1
  obtain ⟨v, hp, hc⟩ := exists_curveVal_pole_trivial_on ht hfin
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [← he a]
    exact hp
  · intro j hj
    let l : Fin (varDim P) := ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
    have hl : l ≠ i := fun h => hj (Fin.ext (congrArg (@Fin.val (varDim P)) h))
    have hmem : y l ∈ k := IntermediateField.subset_adjoin ℂ _ ⟨l, hl, rfl⟩
    have hn : (⟨y l, hmem⟩ : k) ≠ 0 := by
      intro hz
      have hz' : y l = 0 := congrArg Subtype.val hz
      exact hy.transcendental l (by rw [hz']; exact isAlgebraic_zero)
    rw [← he j]
    exact hc _ hn
  · intro z hz
    by_cases h : 0 < v.poleOrder (onVar P z)
    · have ht' := v.transcendental_of_pole hc h
      obtain ⟨hF, hD⟩ := replace_degree g hg hy i z hz ht'
      let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ k).injective
      obtain ⟨_, _, hb⟩ := card_and_order_curveVal_pole_le (E := Func P) ht' hF hD
      exact (hb v hc).1
    · exact (Nat.eq_zero_of_not_pos h).le.trans (Nat.zero_le _)

end Research410.CP238
