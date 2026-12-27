module

public import Erdos410.CP238AlignedBlocks

@[expose] public section

/-!
# CP238 §8. The middle of a candidate with two shared end curves
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord Family

variable {b L r X D a c d e z l_left l_right : ℕ} {W : OrderedWord b L}
  {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
  {Y_left : OrderedWord b l_left} {Y_right : OrderedWord b l_right}

namespace AlignedBlock

structure Fit (V : VarWordRep P W) {a c l : ℕ} {Y : OrderedWord b l}
    (E : AlignedBlock W a c Y) (B : CurveBlock Y D) : Prop where
  ideal : B.raw.P = P.comap (V.blockMap E.vertices).pullback.toRingHom
  rank : (V.slice a c E.le E.bound).rank = V.rank

lemma Fit.span {V : VarWordRep P W} {a c l : ℕ} {Y : OrderedWord b l}
    {E : AlignedBlock W a c Y} {B : CurveBlock Y D} (h : E.Fit V B) :
    affineSpanOfFamily P (B.map V E.vertices).coordPoly = V.span :=
  (B.map_span V E.vertices h.ideal).trans (E.spans V h.rank)

end AlignedBlock

lemma OrderedWord.vertex_eq_of_date {t t' : Fin (L+1)} (h : t = t') (i : Fin (W.w t)) :
    (⟨t,i⟩ : W.Vertex) = ⟨t',Fin.cast (congrArg W.w h) i⟩ := by subst t'; rfl

/-- After both end blocks have been identified, construct the middle
representation to which the height and word count estimates apply. -/
theorem construct_middle (V : VarWordRep P W) (hE : V.Exact) (hX : 1 ≤ X)
    (E_left : AlignedBlock W a c Y_left) (E_right : AlignedBlock W d e Y_right) (hsep : a < d)
    (B_left : CurveBlock Y_left D) (B_right : CurveBlock Y_right D)
    (hleft : E_left.Fit V B_left) (hright : E_right.Fit V B_right)
    (pad : Chain W.ConnectedInterval b e z)
    {I : Type} [Fintype I] (s : I → Realization X b L W) (hs : ∀ i, V.Matches (s i))
    (hdis : ∀ i j, i ≠ j → Disjoint (s i).primeSet (s j).primeSet)
    (hI : middleThreshold B_right.dim D b < Fintype.card I)
    (v : CurveVal B_right.curve.FuncField) (j : Fin B_right.first.width)
    (hp : 0 < v.poleOrder (B_right.curve.toFunc (B_right.first.poly j))) :
    (∀ j', 0 < v.poleOrder (B_right.curve.toFunc (B_right.first.poly j'))) ∧
    ∃ (φ : AffineIsoC B_right.dim B_left.dim) (M : OrderedWord b (d-a)),
      M.key = (W.slice a d hsep.le (E_right.le.trans E_right.bound)).key ∧
      Nonempty (MiddleRep B_left.first B_right.first v X φ M) := by
  classical
  let : B_right.curve.P.IsPrime := B_right.curve.isPrime
  let φl := B_left.map V E_left.vertices
  let φr := B_right.map V E_right.vertices
  obtain ⟨φ,hφ,hcoords⟩ := affineIso_of_equal_spans B_left.curve B_right.curve
    B_left.model.span B_right.model.span φl φr (B_left.map_ideal V E_left.vertices hleft.ideal)
    (B_right.map_ideal V E_right.vertices hright.ideal) (hleft.span.trans hright.span.symm)
  obtain ⟨R,hR,hRe,hm⟩ := B_right.represent_whole E_right V hright.ideal hright.rank
  have hrl (i : Fin (W.w E_left.start)) : Ideal.Quotient.mk B_right.curve.P (R.poly E_left.start i) =
      Ideal.Quotient.mk B_right.curve.P (φ.toFun.pullback (B_left.first.poly (E_left.initial i))) := by
    apply (B_right.pullback_eq_iff E_right V hright.ideal).mpr
    have he := pullback_eq_of_coordinates φr φ.toFun φl hcoords (B_left.first.poly (E_left.initial i))
    exact (hR _ _).trans ((B_left.pullback_initial E_left V hleft.ideal i).symm.trans he.symm)
  have hrr (i : Fin (W.w E_right.start)) : Ideal.Quotient.mk B_right.curve.P (R.poly E_right.start i) =
      Ideal.Quotient.mk B_right.curve.P (B_right.first.poly (E_right.initial i)) :=
    (B_right.pullback_eq_iff E_right V hright.ideal).mpr
      ((hR _ _).trans (B_right.pullback_initial E_right V hright.ideal i).symm)
  have hright_func (i : Fin (W.w E_right.start)) : R.func E_right.start i =
      B_right.curve.toFunc (B_right.first.poly (E_right.initial i)) :=
    congrArg (algebraMap B_right.curve.CoordRing B_right.curve.FuncField) (hrr i)
  let i₀ := E_right.initial.symm j
  have hi₀ : 0 < v.poleOrder (R.func E_right.start i₀) := by
    have hi : E_right.initial i₀ = j := E_right.initial.apply_symm_apply j
    rw [hright_func,hi]
    exact hp
  have htot : 0 < R.toVarWordRep.total v E_right.start :=
    (Nat.mul_pos (W.e_pos _ _) hi₀).trans_le (Finset.single_le_sum
      (f := fun i => W.e E_right.start i * v.poleOrder (R.func E_right.start i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
  obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hI)
  have hpol (t : Fin (L+1)) (i' : Fin (W.w t)) (ht : t.val ≤ e) : 0 < v.poleOrder (R.func t i') :=
    R.toVarWordRep.exact_positive_total_forces_poles (fun t' v' i' => hRe hE v' t' i') v htot
      (pad.fullFuture hX (s i) ht i')
  have hright_poles (j' : Fin B_right.first.width) : 0 < v.poleOrder (B_right.curve.toFunc (B_right.first.poly j')) := by
    obtain ⟨i',rfl⟩ := E_right.initial.surjective j'
    rw [← hright_func]
    exact hpol _ _ E_right.le
  refine ⟨hright_poles,φ,?_⟩
  let hbound : d ≤ L := E_right.le.trans E_right.bound
  let M := W.slice a d hsep.le hbound
  let T := R.slice a d hsep.le hbound
  have hdate : shiftDate a d L hsep.le hbound (Fin.last (d-a)) = E_right.start :=
    Fin.ext (Nat.add_sub_of_le hsep.le)
  let pre : Fin (M.w 0) ≃ Fin B_left.first.width := E_left.initial
  let post : Fin (M.w (Fin.last (d-a))) ≃ Fin B_right.first.width :=
    (finCongr (congrArg W.w hdate)).trans E_right.initial
  refine MiddleRep.of_endpoint_equivs (by omega) T pre post hφ (fun i' => ⟨E_left.initial_exp i',hrl i'⟩) ?_ ?_ ?_
  · intro i'
    have hvertex := vertex_eq_of_date hdate i'
    have h_exp := congrArg (fun u : W.Vertex => W.e u.1 u.2) hvertex
    have h_poly := congrArg (fun u : W.Vertex => R.poly u.1 u.2) hvertex
    exact ⟨h_exp.trans (E_right.initial_exp _),
      (congrArg (Ideal.Quotient.mk B_right.curve.P) h_poly).trans (hrr _)⟩
  · intro t i'
    exact hpol (shiftDate a d L hsep.le hbound t) i' (by
      have := t.isLt
      have := E_right.le
      change a+t.val ≤ e
      omega)
  · let point (i : I) := (s i).blockPoint (E_right.vertices ∘ B_right.model.index)
    obtain ⟨i',_⟩ := B_right.curve.exists_nonconst
    have hd : 0 < B_right.dim := i'.isLt.pos
    have hinj : Function.Injective point := Realization.blockPoint_injective s _ hd hdis
    refine ⟨Finset.univ.image point,?_,?_⟩
    · rwa [Finset.card_image_of_injOn hinj.injOn,Finset.card_univ]
    · intro z' hz
      obtain ⟨i',_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨(s i').slice a d hsep.le hbound,R.slice_matches (hm (s i') (hs i')) _ _⟩

end Research410.CP238
