module

public import Erdos410.CP238ExactClass

@[expose] public section

/-!
# CP238 §8. Recovering the whole representation from a spanning block

The ambient variety may have dimension greater than one. Once the chosen
coordinates span the prime functions, the whole representation transfers
to their image. This is applied to a curve obtained from a padded block.
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial

variable {r s t b L : ℕ} {W : OrderedWord b L}
  {P : Ideal (MvPolynomial (Fin r) ℂ)}

lemma exists_affine_pullback (φ : AffineMapC r s) {f : MvPolynomial (Fin r) ℂ}
    (hf : Ideal.Quotient.mk P f ∈ affineSpanOfFamily P φ.coordPoly) :
    ∃ q : MvPolynomial (Fin s) ℂ, q.totalDegree ≤ 1 ∧
      Ideal.Quotient.mk P (φ.pullback q) = Ideal.Quotient.mk P f := by
  let F := (Ideal.Quotient.mkₐ ℂ P).comp φ.pullback
  have hspan : affineSpanOfFamily P φ.coordPoly ≤ (totalDegreeLeSubmodule s 1).map F.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro x (rfl | ⟨j,rfl⟩)
    · exact ⟨1, by simp [mem_totalDegreeLeSubmodule], by simp [F]⟩
    · refine ⟨MvPolynomial.X j,by simp [mem_totalDegreeLeSubmodule,totalDegree_X],?_⟩
      change Ideal.Quotient.mk P (φ.pullback (MvPolynomial.X j)) = _
      rw [AffineMapC.pullback_X]
  exact hspan hf

lemma eval_of_quotient_eq {x : Fin r → ℂ} (hx : x ∈ MvPolynomial.zeroLocus ℂ P)
    {p q : MvPolynomial (Fin r) ℂ} (h : Ideal.Quotient.mk P p = Ideal.Quotient.mk P q) :
    MvPolynomial.eval x p = MvPolynomial.eval x q := by
  have hz := (MvPolynomial.mem_zeroLocus_iff.mp hx) _ (Ideal.Quotient.eq.mp h)
  rw [map_sub, sub_eq_zero] at hz
  exact hz

lemma eval_mem_projection (φ : AffineMapC r s) {x : Fin r → ℂ} (hx : x ∈ MvPolynomial.zeroLocus ℂ P) :
    φ.eval x ∈ MvPolynomial.zeroLocus ℂ (P.comap φ.pullback.toRingHom) := by
  refine MvPolynomial.mem_zeroLocus_iff.mpr fun f hf => ?_
  change MvPolynomial.eval (φ.eval x) f = 0
  rw [← AffineMapC.eval_pullback]
  exact MvPolynomial.mem_zeroLocus_iff.mp hx (φ.pullback f) hf

lemma pullback_eq_of_coordinates (φ : AffineMapC r s) (ψ : AffineMapC s t) (χ : AffineMapC r t)
    (h : ∀ j, Ideal.Quotient.mk P (φ.pullback (ψ.coordPoly j)) = Ideal.Quotient.mk P (χ.coordPoly j))
    (f : MvPolynomial (Fin t) ℂ) :
    Ideal.Quotient.mk P (φ.pullback (ψ.pullback f)) = Ideal.Quotient.mk P (χ.pullback f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [AffineMapC.pullback_C]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,AffineMapC.pullback_X,hf,h]

lemma projection_ideal_of_coordinates (φ : AffineMapC r s) (ψ : AffineMapC s t) (χ : AffineMapC r t)
    (h : ∀ j, Ideal.Quotient.mk P (φ.pullback (ψ.coordPoly j)) = Ideal.Quotient.mk P (χ.coordPoly j)) :
    (P.comap φ.pullback.toRingHom).comap ψ.pullback.toRingHom = P.comap χ.pullback.toRingHom := by
  ext f
  change φ.pullback (ψ.pullback f) ∈ P ↔ χ.pullback f ∈ P
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    pullback_eq_of_coordinates φ ψ χ h f]

lemma map_affineSpanOfFamily (φ : AffineMapC r s) {m : ℕ} (g : Fin m → MvPolynomial (Fin s) ℂ) :
    (affineSpanOfFamily (P.comap φ.pullback.toRingHom) g).map (projCoordHom P φ).toLinearMap =
      affineSpanOfFamily P (fun i => φ.pullback (g i)) := by
  rw [affineSpanOfFamily,Submodule.map_span,affineSpanOfFamily]
  congr 1
  ext z
  simp only [Set.image_insert_eq, Set.mem_insert_iff, Set.mem_image,
    Set.mem_range, AlgHom.toLinearMap_apply, map_one]
  constructor
  · rintro (rfl | ⟨_,⟨i,rfl⟩,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨_,⟨i,rfl⟩,rfl⟩

variable [P.IsPrime]

/-- A spanning projection lets all the original word's functions be
written on the image, and preserves both exactness and the sample rows. -/
theorem VarWordRep.of_spanning_projection (V : VarWordRep P W) (φ : AffineMapC r s)
    (hspan : V.span ≤ affineSpanOfFamily P φ.coordPoly) :
    ∃ R' : VarWordRep (P.comap φ.pullback.toRingHom) W,
      (∀ t i, Ideal.Quotient.mk P (φ.pullback (R'.poly t i)) = Ideal.Quotient.mk P (V.poly t i)) ∧
      (V.Exact → R'.Exact) ∧
      (∀ {X : ℕ} (z : Fin r → ℂ) (s' : Realization X b L W), z ∈ MvPolynomial.zeroLocus ℂ P →
        (∀ t i, MvPolynomial.eval z (V.poly t i) = (s'.P t i : ℂ)) →
        φ.eval z ∈ MvPolynomial.zeroLocus ℂ (P.comap φ.pullback.toRingHom) ∧
        ∀ t i, MvPolynomial.eval (φ.eval z) (R'.poly t i) = (s'.P t i : ℂ)) := by
  classical
  let Q := P.comap φ.pullback.toRingHom
  let ι : Func Q →ₐ[ℂ] Func P := projFuncHom P φ
  have hs (t : Fin (L+1)) (i : Fin (W.w t)) :=
    exists_affine_pullback φ (hspan (V.coord_mem_span t i))
  choose q hq he using hs
  have hy (t : Fin (L+1)) (i : Fin (W.w t)) : ι (onVar Q (q t i)) = onVar P (V.poly t i) := by
    rw [projFuncHom_onVar]
    exact congrArg (algebraMap (Coord P) (Func P)) (he t i)
  let R' : VarWordRep Q W :=
    { poly := q
      deg := hq
      trans := fun t i ha => by
        obtain ⟨p,hp,hp0⟩ := ha
        refine V.trans t i ⟨p,hp,?_⟩
        rw [← hy, Polynomial.aeval_algHom_apply, hp0, map_zero]
      row := fun t i => by
        apply projFuncHom_injective P φ
        change ι (U (W.e t.castSucc i) (onVar Q (q t.castSucc i))) =
          ι (∏ j : Fin (W.w t.succ), onVar Q (q t.succ j) ^ W.m t i j)
        simp only [U,map_prod,map_sum,map_pow,hy]
        exact V.row t i }
  refine ⟨R',he,fun h => V.exactness_descends_projection R' ι hy h,?_⟩
  intro X z s' hz hm
  refine ⟨eval_mem_projection φ hz,fun t i => ?_⟩
  rw [← AffineMapC.eval_pullback, eval_of_quotient_eq hz (he t i)]
  exact hm t i

end Research410.CP238
