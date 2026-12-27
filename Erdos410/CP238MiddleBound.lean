module

public import Erdos410.CP238FullRep
public import Erdos410.CP238Heights
public import Erdos410.CP238RealCurve

@[expose] public section

/-!
# CP238 §8. Counting the middle after fixing the two end curves
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord

structure CurveEnd {r D : ℕ} (C : AffineCurve r D) (b : ℕ) where
  width : ℕ
  width_pos : 1 ≤ width
  exp : Fin width → ℕ
  exp_pos : ∀ i, 1 ≤ exp i
  exp_sum : ∑ i, exp i ≤ b
  poly : Fin width → MvPolynomial (Fin r) ℂ
  degree : ∀ i, (poly i).totalDegree ≤ 1
  nonconst : ∀ i c, Ideal.Quotient.mk C.P (poly i) ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c)

def middleThreshold (r D b : ℕ) :=
  max (2*D*D) (realCurveCoverBound r D * realCurveSampleThreshold r D b)

variable {r_left r_right D b L X : ℕ} {C_left : AffineCurve r_left D} {C_right : AffineCurve r_right D}
  {E_left : CurveEnd C_left b} {E_right : CurveEnd C_right b} {v : CurveVal C_right.FuncField}

structure MiddleRep (E_left : CurveEnd C_left b) (E_right : CurveEnd C_right b) (v : CurveVal C_right.FuncField)
    (X : ℕ) (φ : AffineIsoC r_right r_left) (W : OrderedWord b L) where
  sameIdeal : C_left.P = C_right.P.comap φ.toFun.pullback.toRingHom
  rep : CurveWordRep C_right W
  leftWidth : W.w 0 = E_left.width
  rightWidth : W.w (Fin.last L) = E_right.width
  initial : ∀ i, W.e 0 i = E_left.exp (Fin.cast leftWidth i) ∧
    Ideal.Quotient.mk C_right.P (rep.poly 0 i) =
      Ideal.Quotient.mk C_right.P (φ.toFun.pullback (E_left.poly (Fin.cast leftWidth i)))
  terminal : ∀ j, W.e (Fin.last L) j = E_right.exp (Fin.cast rightWidth j) ∧
    Ideal.Quotient.mk C_right.P (rep.poly (Fin.last L) j) =
      Ideal.Quotient.mk C_right.P (E_right.poly (Fin.cast rightWidth j))
  poles : ∀ t i, 0 < v.poleOrder (rep.func t i)
  samples : ∃ S : Finset (Fin r_right → ℤ), middleThreshold r_right D b < S.card ∧
    ∀ z ∈ S, ∃ s : Realization X b L W, rep.MatchesIntRealization z s

namespace MiddleRep
variable {φ : AffineIsoC r_right r_left} {W : OrderedWord b L}

private lemma bound_integral_value (s : Realization X b L W) (t : Fin (L+1)) (i : Fin (W.w t)) :
    |(s.P t i : ℤ)| ≤ (X : ℤ)^b := by
  rw [abs_of_nonneg (by positivity : 0 ≤ (s.P t i : ℤ))]
  exact_mod_cast s.prime_le_cap t i

lemma height_points (M : MiddleRep E_left E_right v X φ W) (j : Fin E_right.width) :
    ∃ S : Finset (Fin r_right → ℂ), 2*D*D < S.card ∧
      ∀ z ∈ S, z ∈ MvPolynomial.zeroLocus ℂ C_right.P ∧
        (∃ n : ℤ, MvPolynomial.eval z (E_right.poly j) = (n : ℂ) ∧ |n| ≤ (X : ℤ)^b) ∧
        ∀ t i, ∃ n : ℤ, MvPolynomial.eval z (M.rep.poly t i) = (n : ℂ) ∧ |n| ≤ (X : ℤ)^b := by
  classical
  obtain ⟨S,hS,hs⟩ := M.samples
  let asComplex : (Fin r_right → ℤ) → Fin r_right → ℂ := fun z a => (z a : ℂ)
  have hi : Function.Injective asComplex := by
    intro z z' h
    funext a
    have ha := congrFun h a
    change (z a : ℂ) = (z' a : ℂ) at ha
    exact_mod_cast ha
  refine ⟨S.image asComplex, ?_,?_⟩
  · rw [Finset.card_image_of_injOn hi.injOn]
    exact (le_max_left _ _).trans_lt hS
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨s,hs'⟩ := hs y hy
    have hm (t : Fin (L+1)) (i : Fin (W.w t)) := hs'.2 t i
    let i := Fin.cast M.rightWidth.symm j
    have he : Ideal.Quotient.mk C_right.P (M.rep.poly (Fin.last L) i) = Ideal.Quotient.mk C_right.P (E_right.poly j) := by
      simpa [i] using (M.terminal i).2
    have hev := eval_of_quotient_eq hs'.1 he
    refine ⟨hs'.1,⟨s.P _ i,?_,bound_integral_value s _ i⟩,fun t i' =>
      ⟨s.P t i',by simpa using hm t i',bound_integral_value s t i'⟩⟩
    simpa [asComplex] using hev.symm.trans (hm _ i)

end MiddleRep

/-- Each map has only boundedly many middle words. The number of maps
has subpower growth by the arithmetic estimate. -/
theorem middle_word_map_count_bound (A : ℕ) (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε)
    (hD : 1 ≤ D) : ∃ N : ℕ, 2 ≤ N ∧
    ∀ {X L r_left r_right : ℕ}, N ≤ X → 1 ≤ L → L ≤ logLength A X →
      ∀ (C_left : AffineCurve r_left D) (C_right : AffineCurve r_right D), C_right.InAffineSpan →
      ∀ (E_left : CurveEnd C_left b) (E_right : CurveEnd C_right b) (v : CurveVal C_right.FuncField),
        (∀ j, 0 < v.poleOrder (C_right.toFunc (E_right.poly j))) →
      ∀ Ω : Finset (UnlabelledWord b L × AffineIsoC r_right r_left),
        (∀ u ∈ Ω, ∃ W : OrderedWord b L, W.key = u.1 ∧ Nonempty (MiddleRep E_left E_right v X u.2 W)) →
        (Ω.card : ℝ) ≤ (realCurveCoverBound r_right D : ℝ) * (X : ℝ)^ε := by
  classical
  obtain ⟨N,hN,hmap⟩ := curve_map_count_bound b D A hb hD hε
  refine ⟨N,hN,?_⟩
  intro X L r_left r_right hX hL hLA C_left C_right hspan E_left E_right v hf Ω hΩ
  let M := Ω.image Prod.snd
  let j₀ : Fin E_right.width := ⟨0,E_right.width_pos⟩
  have hm : (M.card : ℝ) ≤ (X : ℝ)^ε := by
    refine hmap hX hL hLA C_left C_right hspan v (E_right.poly j₀) (E_right.degree j₀) (E_right.nonconst j₀)
      (hf j₀) E_left.width E_left.width_pos E_left.exp E_left.exp_pos E_left.exp_sum E_left.poly E_left.degree E_left.nonconst
      E_right.width E_right.width_pos E_right.exp E_right.exp_pos E_right.exp_sum E_right.poly E_right.degree E_right.nonconst hf M ?_
    intro ψ hψ
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hψ
    obtain ⟨W,_,⟨T⟩⟩ := hΩ u hu
    rw [← he]
    exact ⟨T.sameIdeal,W,T.rep,T.leftWidth,T.rightWidth,T.initial,T.terminal,T.poles,T.height_points j₀⟩
  have hK (φ : AffineIsoC r_right r_left) : (Ω.filter fun u => u.2 = φ).card ≤ realCurveCoverBound r_right D := by
    let F := Ω.filter fun u => u.2 = φ
    have hinj : Set.InjOn Prod.fst (F : Set (UnlabelledWord b L × AffineIsoC r_right r_left)) := by
      intro u hu u' hu' he
      exact Prod.ext he ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hu').2.symm)
    rw [← Finset.card_image_of_injOn hinj]
    refine card_unlabelled_words_of_fixed_map_le hb (hN.trans hX) C_left C_right hspan φ E_left.width E_left.exp E_left.poly
      E_right.width E_right.exp E_right.poly (F.image Prod.fst) ?_
    intro k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    have hu' := Finset.mem_filter.mp hu
    obtain ⟨W,hW,⟨T⟩⟩ := hΩ u hu'.1
    obtain ⟨S,hS,hsm⟩ := T.samples
    rw [← hu'.2]
    exact ⟨W,hW,T.rep,T.leftWidth,T.rightWidth,T.initial,T.terminal,S,(le_max_right _ _).trans_lt hS,hsm⟩
  have hh := card_le_fibres Ω M Prod.snd (realCurveCoverBound r_right D)
    (fun u hu => Finset.mem_image_of_mem Prod.snd hu) (fun u _ => hK u.2)
  calc
    (Ω.card : ℝ) ≤ (M.card : ℝ) * (realCurveCoverBound r_right D : ℝ) := by exact_mod_cast hh
    _ ≤ (realCurveCoverBound r_right D : ℝ) * (X : ℝ)^ε := by rw [mul_comm]; gcongr

end Research410.CP238
