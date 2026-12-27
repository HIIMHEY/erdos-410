module

public import Erdos410.CP238MiddleConstruct

@[expose] public section

/-!
# CP238 §8. Finding a curve on one of the marked end blocks
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord Family

variable {b l X D r J : ℕ} {Y : OrderedWord b l} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]

structure EndRanges (Y : OrderedWord b l) (J : ℕ) where
  groups : Chain (fun _ c => c ≤ l) J 0 l
  middle : Fin J → ℕ
  start_le : ∀ i, groups.point i.val ≤ middle i
  middle_le : ∀ i, middle i ≤ groups.point (i.val+1)
  padding : ∀ i, Nonempty (Chain Y.ConnectedInterval b (middle i) (groups.point (i.val+1)))

namespace EndRanges
variable (E : EndRanges Y J)

def lo (i : Fin J) := E.groups.point i.val
def hi (i : Fin J) := E.groups.point (i.val+1)

lemma hi_le (i : Fin J) : E.hi i ≤ l := E.groups.edge i.val i.isLt

lemma mid_le (i : Fin J) : E.middle i ≤ l := (E.middle_le i).trans (E.hi_le i)

def block (i : Fin J) := Y.slice (E.lo i) (E.middle i) (E.start_le i) (E.mid_le i)

def slice (i : Fin J) (s : Realization X b l Y) : Realization X b (E.middle i - E.lo i) (E.block i) :=
  s.slice (E.lo i) (E.middle i) (E.start_le i) (E.mid_le i)

theorem common_curve (V : VarWordRep P Y) (hD : varDeg P ≤ D) (hJ : Nat.choose (r+b) b < J)
    (hX : 1 ≤ X) (s u : Realization X b l Y) (hs : V.Matches s) (hu : V.Matches u)
    (hd : Disjoint s.primeSet u.primeSet) :
    ∃ i : Fin J, ∃ B : CurveBlock (E.block i) D, B.dim ≤ r ∧
      ∀ t : Realization X b l Y, V.Matches t →
        (fun j => ((E.slice i t).blockPoint (E.block i).blockVertices j : ℂ)) ∈ MvPolynomial.zeroLocus ℂ B.raw.P := by
  obtain ⟨cuts,hcuts,hgood⟩ := V.simultaneous_exact_cuts
  obtain ⟨i,hi⟩ := E.groups.find_uncut cuts (hcuts.trans_lt hJ)
  let a := E.lo i
  let m := E.middle i
  let c := E.hi i
  have ham : a ≤ m := E.start_le i
  have hmc : m ≤ c := E.middle_le i
  have hc : c ≤ l := E.hi_le i
  have hac := ham.trans hmc
  let Y' := Y.slice a c hac hc
  let V' := V.slice a c hac hc
  have he : V'.Exact := V.slice_exact hac hc (fun t ht ht' => hgood t (hi t ht ht'))
  let vtx : Fin (Fintype.card (E.block i).Vertex) → Y'.Vertex := fun j =>
    let u' := (E.block i).blockVertices j
    ⟨⟨u'.1.val,by have ht := u'.1.isLt; change u'.1.val < m-a+1 at ht; omega⟩,u'.2⟩
  obtain ⟨p⟩ := E.padding i
  let p' := p.shift hac hc ham le_rfl
  have hff (j : Fin (Fintype.card (E.block i).Vertex)) : VarWordRep.FullFuture Y' (vtx j) := by
    apply p'.fullFuture hX (s.slice a c hac hc)
    change ((E.block i).blockVertices j).1.val ≤ m-a
    exact Nat.le_of_lt_succ ((E.block i).blockVertices j).1.isLt
  obtain ⟨C,hC⟩ := V'.blockCurve vtx he hD (E.block i).card_vertex_pos hff
  have hpt (t : Realization X b l Y) (ht : V.Matches t) :
      (fun j => ((E.slice i t).blockPoint (E.block i).blockVertices j : ℂ)) ∈ MvPolynomial.zeroLocus ℂ C.P := by
    rw [hC]
    have hpoint : (t.slice a c hac hc).blockPoint vtx = (E.slice i t).blockPoint (E.block i).blockVertices := by
      funext j
      rfl
    have h' := V'.blockPoint_mem vtx (s := t.slice a c hac hc) (V.matches_slice ht hac hc)
    rw [hpoint] at h'
    exact h'
  have hdu := hd.mono (s.slice_subset ham (E.mid_le i)) (u.slice_subset ham (E.mid_le i))
  obtain ⟨B,hB⟩ := CurveBlock.of_points C (E.slice i s) (E.slice i u) (hpt s hs) (hpt u hu)
    (Realization.ne_of_disjoint hdu)
  have hdim : B.dim+1 = Module.finrank ℂ (affineSpanOfFamily P (V'.blockMap vtx).coordPoly) :=
    B.model.rank_composed (V'.blockMap vtx) ((congrArg AffineCurve.P hB).trans hC)
  have : FiniteDimensional ℂ (ambientAffineSpan P) := affineSpanOfFamily_finiteDimensional P _
  have hle := (Submodule.finrank_mono (affineSpan_le_ambient (P := P)
    (V'.blockMap vtx).coordPoly_totalDegree_le)).trans (ambientAffineSpan_finrank_le P)
  refine ⟨i,B,Nat.le_of_succ_le_succ (hdim.le.trans hle),fun t ht => ?_⟩
  rw [hB]
  exact hpt t ht

end EndRanges
end Research410.CP238
