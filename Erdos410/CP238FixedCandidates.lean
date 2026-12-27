module

public import Erdos410.CP238FrameCount
public import Erdos410.CP238SampleColours

@[expose] public section

/-!
# CP238 §8. Candidates with fixed marked ends
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord Family

variable {b L a c X r D J : ℕ} {ξ : ℝ} {W : OrderedWord b L} {Y : OrderedWord b (c-a)}

namespace EndView

def block (E : EndView W a c Y) (F : EndRanges Y J) (i : Fin J) :
    AlignedBlock W (a+F.lo i) (a+F.middle i) (F.block i) := E.align (F.start_le i) (F.mid_le i)

lemma block_point (E : EndView W a c Y) (F : EndRanges Y J) (i : Fin J) (s : Realization X b L W) :
    s.blockPoint (E.block F i).vertices = (F.slice i (E.realization s)).blockPoint (F.block i).blockVertices :=
  E.align_point (F.start_le i) (F.mid_le i) s

variable {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]

structure Link (E : EndView W a c Y) (V : VarWordRep P W) (F : EndRanges Y J) : Prop where
  rank : ∀ i, (V.slice (a+F.lo i) (a+F.middle i) (E.block F i).le (E.block F i).bound).rank = V.rank
  padding : ∀ i, Nonempty (Chain W.ConnectedInterval b (a+F.middle i) (a+F.hi i))

theorem Link.fit {E : EndView W a c Y} {V : VarWordRep P W} {F : EndRanges Y J} (h : E.Link V F)
    (hE : V.Exact) (hD : varDeg P ≤ D) (hX : 1 ≤ X) (S : SamplePack V X ξ)
    (hS : 2*D*D+D+D < S.size) (i : Fin J) (B : CurveBlock (F.block i) D)
    (hm : ∀ j, (fun k => ((F.slice i (E.realization (S.sample j))).blockPoint (F.block i).blockVertices k : ℂ)) ∈
      MvPolynomial.zeroLocus ℂ B.raw.P) : (E.block F i).Fit V B := by
  obtain ⟨p⟩ := h.padding i
  let j₀ : Fin S.size := ⟨0,(Nat.zero_le _).trans_lt hS⟩
  have hff := (E.block F i).fullFuture p hX (S.sample j₀)
  have hm' (j : Fin S.size) :
      (fun k => ((S.sample j).blockPoint (E.block F i).vertices k : ℂ)) ∈ MvPolynomial.zeroLocus ℂ B.raw.P := by
    rw [E.block_point F i]
    exact hm j
  exact ⟨V.blockCurve_ideal_eq (E.block F i).vertices B.raw hE hD (F.block i).card_vertex_pos hff
    S.sample S.onVariety S.pairwiseDisjoint hm' (by rwa [Fintype.card_fin]),h.rank i⟩

end EndView

structure FixedCandidate {l u : ℕ} {Y_left : OrderedWord b (l-0)} {Y_right : OrderedWord b (L-u)}
    (W : OrderedWord b L) (X D : ℕ) (ξ : ℝ) (F_left : EndRanges Y_left J) (F_right : EndRanges Y_right J) where
  ambient : ℕ
  P : Ideal (MvPolynomial (Fin ambient) ℂ)
  [prime : P.IsPrime]
  V : VarWordRep P W
  degree : varDeg P ≤ D
  exact : V.Exact
  samples : SamplePack V X ξ
  leftView : EndView W 0 l Y_left
  rightView : EndView W u L Y_right
  leftLink : leftView.Link V F_left
  rightLink : rightView.Link V F_right

instance {l u : ℕ} {Y_left : OrderedWord b (l-0)} {Y_right : OrderedWord b (L-u)}
    {F_left : EndRanges Y_left J} {F_right : EndRanges Y_right J}
    (K : FixedCandidate W X D ξ F_left F_right) : K.P.IsPrime := K.prime

end Research410.CP238
