module

public import Erdos410.CP238AffineEnds
public import Erdos410.CP238BlockCurves
public import Erdos410.CP238MiddleBound

@[expose] public section

/-!
# CP238 §8. The fixed end coordinates and their prime functions
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord

variable {b l L D X r : ℕ}

def OrderedWord.blockVertices (Y : OrderedWord b l) : Fin (Fintype.card Y.Vertex) → Y.Vertex :=
  (Fintype.equivFin Y.Vertex).symm

lemma OrderedWord.blockVertices_surjective (Y : OrderedWord b l) : Function.Surjective Y.blockVertices :=
  (Fintype.equivFin Y.Vertex).symm.surjective

lemma OrderedWord.card_vertex_pos (Y : OrderedWord b l) : 0 < Fintype.card Y.Vertex := by
  have : Nonempty Y.Vertex := ⟨⟨0,⟨0,Y.w_pos 0⟩⟩⟩
  exact Fintype.card_pos

/-- The original coordinates fix the numbering of every prime in the
block. The model uses a subset of these integer coordinates. -/
structure CurveBlock (Y : OrderedWord b l) (D : ℕ) where
  raw : AffineCurve (Fintype.card Y.Vertex) D
  model : raw.CoordinateModel
  nonconst : ∀ j c, Ideal.Quotient.mk raw.P (MvPolynomial.X j) ≠ Ideal.Quotient.mk raw.P (MvPolynomial.C c)

namespace CurveBlock
variable {Y : OrderedWord b l} (B : CurveBlock Y D)

theorem of_points (C : AffineCurve (Fintype.card Y.Vertex) D) (s u : Realization X b l Y)
    (hs : (fun j => (s.blockPoint Y.blockVertices j : ℂ)) ∈ MvPolynomial.zeroLocus ℂ C.P)
    (hu : (fun j => (u.blockPoint Y.blockVertices j : ℂ)) ∈ MvPolynomial.zeroLocus ℂ C.P)
    (hd : ∀ t i, s.P t i ≠ u.P t i) : ∃ B : CurveBlock Y D, B.raw = C := by
  obtain ⟨M⟩ := C.exists_coordinateModel
  refine ⟨⟨C,M,fun j c he => ?_⟩,rfl⟩
  have h₁ := eval_of_quotient_eq hs he
  have h₂ := eval_of_quotient_eq hu he
  simp only [MvPolynomial.eval_X,MvPolynomial.eval_C,Realization.blockPoint,Int.cast_natCast] at h₁ h₂
  exact hd _ _ (by exact_mod_cast h₁.trans h₂.symm)

abbrev dim := B.model.dim
abbrev curve := B.model.curve

def poly (u : Y.Vertex) : MvPolynomial (Fin B.dim) ℂ :=
  B.model.backward.coordPoly ((Fintype.equivFin Y.Vertex) u)

lemma poly_nonconst (u : Y.Vertex) (c : ℂ) :
    Ideal.Quotient.mk B.curve.P (B.poly u) ≠ Ideal.Quotient.mk B.curve.P (MvPolynomial.C c) := by
  intro he
  let j := Fintype.equivFin Y.Vertex u
  change Ideal.Quotient.mk B.curve.P (B.model.backward.coordPoly j) = _ at he
  rw [B.model.ideal] at he
  have h := congrArg (projCoordHom B.raw.P B.model.forward) he
  rw [projCoordHom_mk,projCoordHom_mk,AffineMapC.pullback_C] at h
  have hinv := Ideal.Quotient.eq.mpr (B.model.inverse (MvPolynomial.X j))
  rw [AffineMapC.pullback_X] at hinv
  exact B.nonconst j c (hinv.trans h)

def first : CurveEnd B.curve b where
  width := Y.w 0
  width_pos := Y.w_pos 0
  exp := Y.e 0
  exp_pos := Y.e_pos 0
  exp_sum := Y.e_sum_le 0
  poly i := B.poly ⟨0,i⟩
  degree _ := B.model.backward.coordPoly_totalDegree_le _
  nonconst i := B.poly_nonconst ⟨0,i⟩

lemma first_has_pole (i : Fin B.first.width) :
    ∃ v : CurveVal B.curve.FuncField, 0 < v.poleOrder (B.curve.toFunc (B.first.poly i)) := by
  let : B.curve.P.IsPrime := B.curve.isPrime
  let g := B.first.poly i
  have ht : Transcendental ℂ (B.curve.toFunc g) := (onVar_transcendental_iff g).mpr (B.first.nonconst i)
  have hf := (B.curve.finrank_le g (B.first.degree i) (B.first.nonconst i)).1
  obtain ⟨v,hv,_⟩ := exists_curveVal_pole_trivial_on ht hf
  exact ⟨v,hv⟩

variable {W : OrderedWord b L} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
  (V : VarWordRep P W) (v : Fin (Fintype.card Y.Vertex) → W.Vertex)

def map : AffineMapC r B.dim := B.model.forward.comp (V.blockMap v)

lemma map_ideal (h : B.raw.P = P.comap (V.blockMap v).pullback.toRingHom) :
    B.curve.P = P.comap (B.map V v).pullback.toRingHom := B.model.ideal_composed (V.blockMap v) h

lemma map_span (h : B.raw.P = P.comap (V.blockMap v).pullback.toRingHom) :
    affineSpanOfFamily P (B.map V v).coordPoly = affineSpanOfFamily P (V.blockMap v).coordPoly :=
  B.model.span_composed (V.blockMap v) h

lemma map_eval {z : Fin r → ℂ} (s : Realization X b L W)
    (hm : ∀ t i, MvPolynomial.eval z (V.poly t i) = (s.P t i : ℂ)) :
    (B.map V v).eval z = fun i => (s.blockPoint v (B.model.index i) : ℂ) := by
  rw [map, AffineMapC.eval_comp,V.blockMap_eval v s hm,B.model.eval]

lemma map_poly (h : B.raw.P = P.comap (V.blockMap v).pullback.toRingHom) (u : Y.Vertex) :
    Ideal.Quotient.mk P ((B.map V v).pullback (B.poly u)) =
      Ideal.Quotient.mk P (V.poly (v (Fintype.equivFin Y.Vertex u)).1 (v (Fintype.equivFin Y.Vertex u)).2) := by
  let j := Fintype.equivFin Y.Vertex u
  have hg := B.model.inverse (MvPolynomial.X j)
  rw [h] at hg
  change (V.blockMap v).pullback (MvPolynomial.X j -
    B.model.forward.pullback (B.model.backward.pullback (MvPolynomial.X j))) ∈ P at hg
  rw [map_sub,AffineMapC.pullback_X,AffineMapC.pullback_X,V.blockMap_coord] at hg
  rw [map,AffineMapC.pullback_comp,AlgHom.comp_apply]
  exact (Ideal.Quotient.eq.mpr hg).symm

end CurveBlock
end Research410.CP238
