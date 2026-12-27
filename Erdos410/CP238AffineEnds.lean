module

public import Erdos410.CP238FullRep

@[expose] public section

/-!
# CP238 §8. Affine coordinates on the two end curves
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial

variable {r s t D D' : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)}

lemma AffineMapC.coordPoly_comp (ψ : AffineMapC s t) (φ : AffineMapC r s) (i : Fin t) :
    (ψ.comp φ).coordPoly i = φ.pullback (ψ.coordPoly i) := by
  rw [← AffineMapC.pullback_X,AffineMapC.pullback_comp,AlgHom.comp_apply,AffineMapC.pullback_X]

lemma AffineMapC.coordPoly_id (i : Fin r) : (AffineMapC.id r).coordPoly i = MvPolynomial.X i := by
  rw [← AffineMapC.pullback_X,AffineMapC.pullback_id,AlgHom.id_apply]

lemma affine_mem_span (φ : AffineMapC r s) {f : MvPolynomial (Fin s) ℂ} (h : f.totalDegree ≤ 1) :
    Ideal.Quotient.mk P (φ.pullback f) ∈ affineSpanOfFamily P φ.coordPoly := by
  have hC (c : ℂ) : Ideal.Quotient.mk P (MvPolynomial.C c) = c • (1 : Coord P) :=
    (mul_one (algebraMap ℂ (Coord P) c)).symm.trans (Algebra.smul_def c (1 : Coord P)).symm
  rw [eq_affine_of_totalDegree_le_one f h, map_add, map_sum, AffineMapC.pullback_C, map_add, map_sum, hC]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert 1 _)))
    (Submodule.sum_mem _ fun j _ => ?_)
  rw [map_mul, AffineMapC.pullback_C, AffineMapC.pullback_X, map_mul, hC, smul_mul_assoc, one_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨j,rfl⟩))

lemma affineSpan_le_ambient {g : Fin s → MvPolynomial (Fin r) ℂ} (h : ∀ i, (g i).totalDegree ≤ 1) :
    affineSpanOfFamily P g ≤ ambientAffineSpan P := by
  refine Submodule.span_le.mpr ?_
  rintro x (rfl | ⟨i,rfl⟩)
  · exact Submodule.subset_span (Set.mem_insert 1 _)
  · have hmem := affine_mem_span (P := P) (AffineMapC.id r) (h i)
    have hid : (AffineMapC.id r).coordPoly = MvPolynomial.X := funext AffineMapC.coordPoly_id
    rw [AffineMapC.pullback_id,AlgHom.id_apply,hid] at hmem
    exact hmem

lemma finrank_ambient_projection (φ : AffineMapC r s) :
    Module.finrank ℂ (ambientAffineSpan (P.comap φ.pullback.toRingHom)) =
      Module.finrank ℂ (affineSpanOfFamily P φ.coordPoly) := by
  have h := (Submodule.equivMapOfInjective (projCoordHom P φ).toLinearMap
    (projCoordHom_injective P φ) (ambientAffineSpan (P.comap φ.pullback.toRingHom))).finrank_eq
  rw [ambientAffineSpan,map_affineSpanOfFamily] at h
  have he : (fun i => φ.pullback (MvPolynomial.X i)) = φ.coordPoly := funext φ.pullback_X
  rw [he] at h
  exact h

structure AffineCurve.CoordinateModel (C : AffineCurve r D) where
  dim : ℕ
  index : Fin dim → Fin r
  forward : AffineMapC r dim
  backward : AffineMapC dim r
  curve : AffineCurve dim D
  coord : ∀ i, forward.coordPoly i = MvPolynomial.X (index i)
  eval : ∀ x, forward.eval x = fun i => x (index i)
  ideal : curve.P = C.P.comap forward.pullback.toRingHom
  span : curve.InAffineSpan
  inverse : ∀ f, f - forward.pullback (backward.pullback f) ∈ C.P
  rank : dim + 1 = Module.finrank ℂ (ambientAffineSpan C.P)

theorem AffineCurve.exists_coordinateModel (C : AffineCurve r D) : Nonempty C.CoordinateModel := by
  obtain ⟨s,_,idx,φ,ψ,C',_,hc,he,hP,hspan,hInv,_,hr⟩ := C.toAffineSpan
  exact ⟨⟨s,idx,φ,ψ,C',hc,he,hP,hspan,hInv,hr⟩⟩

namespace AffineCurve.CoordinateModel
variable {C : AffineCurve s D} (M : C.CoordinateModel)

lemma original_span : affineSpanOfFamily C.P M.forward.coordPoly = ambientAffineSpan C.P := by
  refine le_antisymm (affineSpan_le_ambient M.forward.coordPoly_totalDegree_le) ?_
  apply Submodule.span_le.mpr
  rintro x (rfl | ⟨i,rfl⟩)
  · exact Submodule.subset_span (Set.mem_insert 1 _)
  · have h := Ideal.Quotient.eq.mpr (M.inverse (MvPolynomial.X i))
    change Ideal.Quotient.mk C.P (MvPolynomial.X i) ∈ _
    rw [h, AffineMapC.pullback_X]
    exact affine_mem_span M.forward (M.backward.coordPoly_totalDegree_le i)

lemma span_composed (φ : AffineMapC r s) (hφ : C.P = P.comap φ.pullback.toRingHom) :
    affineSpanOfFamily P (M.forward.comp φ).coordPoly = affineSpanOfFamily P φ.coordPoly := by
  have h := M.original_span
  rw [hφ] at h
  have hmap := congrArg (fun S : Submodule ℂ (Coord (P.comap φ.pullback.toRingHom)) =>
    S.map (projCoordHom P φ).toLinearMap) h
  simp only [ambientAffineSpan,map_affineSpanOfFamily,AffineMapC.pullback_X] at hmap
  rw [funext (M.forward.coordPoly_comp φ)]
  exact hmap

lemma ideal_composed (φ : AffineMapC r s) (hφ : C.P = P.comap φ.pullback.toRingHom) :
    M.curve.P = P.comap (M.forward.comp φ).pullback.toRingHom := by
  rw [M.ideal,hφ,AffineMapC.pullback_comp]
  rfl

lemma rank_composed (φ : AffineMapC r s) (hφ : C.P = P.comap φ.pullback.toRingHom) :
    M.dim+1 = Module.finrank ℂ (affineSpanOfFamily P φ.coordPoly) := by
  rw [M.rank,hφ,finrank_ambient_projection]

end AffineCurve.CoordinateModel

/-- Two projections of one variety with identical spans of affine
coordinate classes give an affine isomorphism of their image curves
once each image is written in coordinates on its affine span. -/
theorem affineIso_of_equal_spans (C_left : AffineCurve s D) (C_right : AffineCurve t D)
    (hleft : C_left.InAffineSpan) (hright : C_right.InAffineSpan)
    (φ_left : AffineMapC r s) (φ_right : AffineMapC r t)
    (hL : C_left.P = P.comap φ_left.pullback.toRingHom) (hR : C_right.P = P.comap φ_right.pullback.toRingHom)
    (hs : affineSpanOfFamily P φ_left.coordPoly = affineSpanOfFamily P φ_right.coordPoly) :
    ∃ Φ : AffineIsoC t s, C_left.P = C_right.P.comap Φ.toFun.pullback.toRingHom ∧
      ∀ i, Ideal.Quotient.mk P (φ_right.pullback (Φ.toFun.coordPoly i)) =
        Ideal.Quotient.mk P (φ_left.coordPoly i) := by
  classical
  have hm (i : Fin s) : Ideal.Quotient.mk P (φ_left.coordPoly i) ∈ affineSpanOfFamily P φ_right.coordPoly := by
    rw [← hs]
    exact Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨i,rfl⟩)
  choose q hq he using fun i => exists_affine_pullback φ_right (hm i)
  let θ := affineMapOfPolys q
  have hcoord (i : Fin s) : Ideal.Quotient.mk P (φ_right.pullback (θ.coordPoly i)) =
      Ideal.Quotient.mk P (φ_left.coordPoly i) := by
    rw [affineMapOfPolys_coordPoly q hq]
    exact he i
  have hCp : C_left.P = C_right.P.comap θ.pullback.toRingHom := by
    rw [hR,projection_ideal_of_coordinates φ_right θ φ_left hcoord, hL]
  have hspan : affineSpanOfFamily C_right.P θ.coordPoly = ambientAffineSpan C_right.P := by
    rw [hR]
    apply Submodule.map_injective_of_injective (f := (projCoordHom P φ_right).toLinearMap)
      (projCoordHom_injective P φ_right)
    rw [ambientAffineSpan,map_affineSpanOfFamily,map_affineSpanOfFamily]
    simp only [AffineMapC.pullback_X]
    unfold affineSpanOfFamily at hs ⊢
    simp only [hcoord,hs]
  have hid : C_right.P = C_right.P.comap (AffineMapC.id t).pullback.toRingHom := by
    rw [AffineMapC.pullback_id]
    rfl
  obtain ⟨Φ,_,hΦ,hm',_⟩ := affineIso_of_fullRank_projections C_right C_left C_right hleft hright
    θ (.id t) hCp hid hspan (by simp only [funext AffineMapC.coordPoly_id,ambientAffineSpan])
  refine ⟨Φ,hΦ,fun i => ?_⟩
  have hp := Ideal.Quotient.eq.mpr (hm' i)
  rw [AffineMapC.pullback_id,AlgHom.id_apply,hR] at hp
  have hh := congrArg (projCoordHom P φ_right) hp
  rw [projCoordHom_mk,projCoordHom_mk] at hh
  exact hh.trans (hcoord i)

end Research410.CP238
