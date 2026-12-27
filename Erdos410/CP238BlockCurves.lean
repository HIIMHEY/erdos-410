module

public import Erdos410.CP238MarkedEnds
public import Erdos410.CP238FullRep
public import Erdos410.CP238RealCurve

@[expose] public section

/-!
# CP238 §8. A shared curve from a block of prime coordinates
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord

variable {r b L X m D : ℕ} {W : OrderedWord b L}
  {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]

def OrderedWord.sliceVertex (W : OrderedWord b L) {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L)
    (u : (W.slice a c ha hc).Vertex) : W.Vertex := ⟨⟨a+u.1.val,by have := u.1.isLt; omega⟩,u.2⟩

def OrderedWord.WordIso.vertexEquiv {T : OrderedWord b L} (f : WordIso W T) : W.Vertex ≃ T.Vertex :=
  Equiv.sigmaCongrRight f.perm

def Realization.blockPoint (u : Realization X b L W) (v : Fin m → W.Vertex) : Fin m → ℤ :=
  fun j => (u.P (v j).1 (v j).2 : ℤ)

lemma Realization.blockPoint_injective {I : Type} (u : I → Realization X b L W) (v : Fin m → W.Vertex)
    (hm : 0 < m) (hd : ∀ i j, i ≠ j → Disjoint (u i).primeSet (u j).primeSet) :
    Function.Injective (fun i => (u i).blockPoint v) := by
  intro i j he
  by_contra h
  let a : Fin m := ⟨0,hm⟩
  have ha := congrFun he a
  change ((u i).P (v a).1 (v a).2 : ℤ) = ((u j).P (v a).1 (v a).2 : ℤ) at ha
  exact Realization.ne_of_disjoint (hd i j h) _ _ (by exact_mod_cast ha)

namespace VarWordRep
variable (V : VarWordRep P W) (v : Fin m → W.Vertex)

def blockMap : AffineMapC r m := affineMapOfPolys fun j => V.poly (v j).1 (v j).2

lemma blockMap_coord (j : Fin m) : (V.blockMap v).coordPoly j = V.poly (v j).1 (v j).2 :=
  affineMapOfPolys_coordPoly _ (fun j' => V.deg (v j').1 (v j').2) j

lemma blockMap_eval {z : Fin r → ℂ} (s : Realization X b L W)
    (hz : ∀ t i, MvPolynomial.eval z (V.poly t i) = (s.P t i : ℂ)) :
    (V.blockMap v).eval z = fun j => (s.blockPoint v j : ℂ) := by
  funext j
  rw [← AffineMapC.eval_coordPoly, V.blockMap_coord, hz]
  simp [Realization.blockPoint]

lemma blockPoint_mem {s : Realization X b L W} (h : V.Matches s) :
    (fun j => (s.blockPoint v j : ℂ)) ∈ MvPolynomial.zeroLocus ℂ (P.comap (V.blockMap v).pullback.toRingHom) := by
  obtain ⟨z,hz,hm⟩ := h
  rw [← V.blockMap_eval v s hm]
  exact eval_mem_projection (V.blockMap v) hz

theorem blockCurve (hE : V.Exact) (hD : varDeg P ≤ D) (hm : 0 < m) (hf : ∀ i, FullFuture W (v i)) :
    ∃ C : AffineCurve m D, C.P = P.comap (V.blockMap v).pullback.toRingHom := by
  let φ := V.blockMap v
  let Q := P.comap φ.pullback.toRingHom
  have hdim : varDim Q = 1 := exact_prefix_varDim_eq_one V hE hm v hf
  have hdeg : varDeg Q ≤ D := (ag3_linear_projection_curve φ Q rfl hdim).trans hD
  exact ⟨toAffineCurve Q hdim hdeg,rfl⟩

theorem blockCurve_ideal_eq {I : Type} [Fintype I] {D' : ℕ} (C' : AffineCurve m D')
    (hE : V.Exact) (hD : varDeg P ≤ D) (hm : 0 < m) (hf : ∀ i, FullFuture W (v i))
    (u : I → Realization X b L W) (hu : ∀ i, V.Matches (u i))
    (hd : ∀ i j, i ≠ j → Disjoint (u i).primeSet (u j).primeSet)
    (hjoin : ∀ i, (fun j => ((u i).blockPoint v j : ℂ)) ∈ MvPolynomial.zeroLocus ℂ C'.P)
    (hI : 2 * D * D' + D + D' < Fintype.card I) :
    C'.P = P.comap (V.blockMap v).pullback.toRingHom := by
  classical
  obtain ⟨C,hC⟩ := V.blockCurve v hE hD hm hf
  rw [← hC]
  by_contra hne
  let point := fun (i : I) j => ((u i).blockPoint v j : ℂ)
  have hinj : Function.Injective point := by
    intro i j he
    apply Realization.blockPoint_injective u v hm hd
    funext a
    have h := congrFun he a
    change ((u i).blockPoint v a : ℂ) = ((u j).blockPoint v a : ℂ) at h
    exact_mod_cast h
  have h := affineCurve_inter_card_le C C' (fun he => hne he.symm) (Finset.univ.image point) (by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨?_,hjoin i⟩
    rw [hC]
    exact V.blockPoint_mem v (hu i))
  rw [Finset.card_image_of_injOn hinj.injOn,Finset.card_univ] at h
  omega

lemma block_span_subset : affineSpanOfFamily P (V.blockMap v).coordPoly ≤ V.span := by
  apply Submodule.span_le.mpr
  rintro z (rfl | ⟨i,rfl⟩)
  · exact V.one_mem_span
  · dsimp only
    rw [V.blockMap_coord]
    exact V.coord_mem_span _ _

lemma spans_of_slice {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L)
    (hv : ∀ u : (W.slice a c ha hc).Vertex, ∃ i, v i = W.sliceVertex ha hc u)
    (he : (V.slice a c ha hc).rank = V.rank) :
    affineSpanOfFamily P (V.blockMap v).coordPoly = V.span := by
  refine le_antisymm (V.block_span_subset v) ?_
  rw [← V.span_slice_eq_of_rank ha hc he]
  apply Submodule.span_le.mpr
  rintro z (rfl | ⟨u,rfl⟩)
  · exact Submodule.subset_span (Set.mem_insert 1 _)
  · obtain ⟨i,hi⟩ := hv u
    have h : (V.blockMap v).coordPoly i = (V.slice a c ha hc).poly u.1 u.2 := by
      rw [V.blockMap_coord]
      exact congrArg (fun u' : W.Vertex => V.poly u'.1 u'.2) hi
    dsimp only
    rw [← h]
    exact Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨i,rfl⟩)

end VarWordRep
end Research410.CP238
