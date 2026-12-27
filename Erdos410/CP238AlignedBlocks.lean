module

public import Erdos410.CP238CurveBlocks
public import Erdos410.CP238Relabel

@[expose] public section

/-!
# CP238 §8. Applying the fixed coordinate model to an individual word
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord Family

variable {b L l a c D X r : ℕ} {W : OrderedWord b L} {Y : OrderedWord b l}

def blockDate (a : ℕ) (h : a+l ≤ L) (t : Fin (l+1)) : Fin (L+1) :=
  ⟨a+t.val,by have := t.isLt; omega⟩

structure AlignedBlock (W : OrderedWord b L) (a c : ℕ) (Y : OrderedWord b l) where
  size : a+l = c
  bound : c ≤ L
  label : ∀ t, Fin (W.w (blockDate a (size.trans_le bound) t)) ≃ Fin (Y.w t)
  exp : ∀ t i, W.e (blockDate a (size.trans_le bound) t) i = Y.e t (label t i)

namespace AlignedBlock
variable (E : AlignedBlock W a c Y)

include E in
lemma le : a ≤ c := (Nat.le_add_right a l).trans E.size.le

def date (t : Fin (l+1)) : Fin (L+1) := blockDate a (E.size.trans_le E.bound) t

def start : Fin (L+1) := E.date 0

def initial : Fin (W.w E.start) ≃ Fin (Y.w 0) := E.label 0

lemma initial_exp (i : Fin (W.w E.start)) : W.e E.start i = Y.e 0 (E.initial i) :=
  E.exp 0 i

def liftVertex (u : Y.Vertex) : W.Vertex := ⟨E.date u.1,(E.label u.1).symm u.2⟩

def vertices : Fin (Fintype.card Y.Vertex) → W.Vertex :=
  fun j => E.liftVertex (Y.blockVertices j)

lemma vertices_le (j : Fin (Fintype.card Y.Vertex)) : (E.vertices j).1.val ≤ c := by
  have h := (Y.blockVertices j).1.isLt
  have he := E.size
  change a + (Y.blockVertices j).1.val ≤ c
  omega

lemma vertices_initial (i : Fin (W.w E.start)) :
    E.vertices (Fintype.equivFin Y.Vertex ⟨0,E.initial i⟩) = ⟨E.start,i⟩ := by
  rw [vertices, OrderedWord.blockVertices, Equiv.symm_apply_apply]
  exact congrArg (fun j : Fin (W.w E.start) => (⟨E.start,j⟩ : W.Vertex)) ((E.label 0).symm_apply_apply i)

variable {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime] (V : VarWordRep P W)

lemma spans (h : (V.slice a c E.le E.bound).rank = V.rank) :
    affineSpanOfFamily P (V.blockMap E.vertices).coordPoly = V.span := by
  refine V.spans_of_slice E.vertices E.le E.bound (fun u => ?_) h
  have hsize := E.size
  let t : Fin (l+1) := ⟨u.1.val,by have := u.1.isLt; omega⟩
  let y : Y.Vertex := ⟨t,E.label t u.2⟩
  obtain ⟨j,hj⟩ := Y.blockVertices_surjective y
  refine ⟨j,?_⟩
  rw [vertices,hj]
  exact congrArg (fun i : Fin (W.w (E.date t)) => (⟨E.date t,i⟩ : W.Vertex)) ((E.label t).symm_apply_apply u.2)

lemma fullFuture {d : ℕ} (pad : Chain W.ConnectedInterval b c d) (hX : 1 ≤ X) (s : Realization X b L W)
    (j : Fin (Fintype.card Y.Vertex)) : VarWordRep.FullFuture W (E.vertices j) :=
  pad.fullFuture hX s (E.vertices_le j) _

end AlignedBlock

namespace VarWordRep
variable {P Q : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime] [Q.IsPrime]

def changeIdeal (V : VarWordRep P W) (h : P = Q) : VarWordRep Q W := by subst Q; exact V

@[simp] lemma changeIdeal_poly (V : VarWordRep P W) (h : P = Q) : (V.changeIdeal h).poly = V.poly := by
  subst Q; rfl

lemma changeIdeal_exact (V : VarWordRep P W) (h : P = Q) (he : V.Exact) : (V.changeIdeal h).Exact := by
  subst Q; exact he

end VarWordRep

namespace CurveWordRep

def ofVar {C : AffineCurve r D} (V : @VarWordRep r b L C.P C.isPrime W) : CurveWordRep C W := by
  letI : C.P.IsPrime := C.isPrime
  refine ⟨V.poly,V.deg,fun t i => (onVar_transcendental_iff (P := C.P) (V.poly t i)).mp (V.trans t i),?_⟩
  intro t i
  apply IsFractionRing.injective (Coord C.P) (Func C.P)
  simpa [U,onVar,map_sum,map_pow,map_prod] using V.row t i

lemma ofVar_exact {C : AffineCurve r D} (V : @VarWordRep r b L C.P C.isPrime W)
    (h : @VarWordRep.Exact r b L C.P C.isPrime W V) :
    (ofVar V).IsExact := fun v t i => h t v i

def slice {C : AffineCurve r D} (R : CurveWordRep C W) (a c : ℕ) (ha : a ≤ c) (hc : c ≤ L) :
    CurveWordRep C (W.slice a c ha hc) where
  poly t := R.poly ⟨a+t.val,by omega⟩
  deg_le t := R.deg_le ⟨a+t.val,by omega⟩
  nonconst t := R.nonconst ⟨a+t.val,by omega⟩
  transfer_eq t := R.transfer_eq ⟨a+t.val,by omega⟩

lemma slice_matches {C : AffineCurve r D} (R : CurveWordRep C W) {z : Fin r → ℤ} {s : Realization X b L W}
    (h : R.MatchesIntRealization z s) (ha : a ≤ c) (hc : c ≤ L) :
    (R.slice a c ha hc).MatchesIntRealization z (s.slice a c ha hc) :=
  ⟨h.1,fun t i => h.2 ⟨a+t.val,by omega⟩ i⟩

end CurveWordRep

namespace CurveBlock
variable {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
  (B : CurveBlock Y D) (E : AlignedBlock W a c Y) (V : VarWordRep P W)

lemma pullback_eq_iff (h : B.raw.P = P.comap (V.blockMap E.vertices).pullback.toRingHom)
    {p q : MvPolynomial (Fin B.dim) ℂ} : Ideal.Quotient.mk B.curve.P p = Ideal.Quotient.mk B.curve.P q ↔
      Ideal.Quotient.mk P ((B.map V E.vertices).pullback p) =
        Ideal.Quotient.mk P ((B.map V E.vertices).pullback q) := by
  rw [B.map_ideal V E.vertices h, ← projCoordHom_mk, ← projCoordHom_mk]
  exact (projCoordHom_injective P (B.map V E.vertices)).eq_iff.symm

lemma pullback_initial (h : B.raw.P = P.comap (V.blockMap E.vertices).pullback.toRingHom) (i : Fin (W.w E.start)) :
    Ideal.Quotient.mk P ((B.map V E.vertices).pullback (B.first.poly (E.initial i))) =
      Ideal.Quotient.mk P (V.poly E.start i) := by
  have he := B.map_poly V E.vertices h ⟨0,E.initial i⟩
  rw [E.vertices_initial i] at he
  exact he

theorem represent_whole (h : B.raw.P = P.comap (V.blockMap E.vertices).pullback.toRingHom)
    (hr : (V.slice a c E.le E.bound).rank = V.rank) :
    ∃ R : CurveWordRep B.curve W,
      (∀ t i, Ideal.Quotient.mk P ((B.map V E.vertices).pullback (R.poly t i)) = Ideal.Quotient.mk P (V.poly t i)) ∧
      (V.Exact → R.IsExact) ∧
      (∀ {X : ℕ} (s : Realization X b L W), V.Matches s →
        R.MatchesIntRealization (s.blockPoint (E.vertices ∘ B.model.index)) s) := by
  have hs : V.span ≤ affineSpanOfFamily P (B.map V E.vertices).coordPoly := by
    rw [B.map_span V E.vertices h,E.spans V hr]
  obtain ⟨V',hprop,hex,hm⟩ := V.of_spanning_projection (B.map V E.vertices) hs
  let : B.curve.P.IsPrime := B.curve.isPrime
  let R := V'.changeIdeal (B.map_ideal V E.vertices h).symm
  have hpoly : R.poly = V'.poly := V'.changeIdeal_poly _
  refine ⟨CurveWordRep.ofVar R,?_,fun he => CurveWordRep.ofVar_exact R (V'.changeIdeal_exact _ (hex he)),?_⟩
  · intro t i
    change Ideal.Quotient.mk P ((B.map V E.vertices).pullback (R.poly t i)) = _
    rw [hpoly]
    exact hprop t i
  · intro X s hs
    obtain ⟨z,hz,hz'⟩ := hs
    obtain ⟨hz₁,hz₂⟩ := hm (fun i => (z i : ℂ)) s hz hz'
    rw [B.map_eval V E.vertices s hz'] at hz₁ hz₂
    rw [← B.map_ideal V E.vertices h] at hz₁
    refine ⟨hz₁,fun t i => ?_⟩
    change MvPolynomial.eval _ (R.poly t i) = _
    rw [hpoly]
    exact hz₂ t i

end CurveBlock
end Research410.CP238
