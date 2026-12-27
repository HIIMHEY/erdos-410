module

public import Erdos410.CP238ExactClass
public import Erdos410.CP238Peel

@[expose] public section

/-!
# CP238 §8. Full-rank blocks and their right padding
-/

noncomputable section
namespace Research410.CP238
open OrderedWord MvPolynomial

namespace Family

def endBase (b w R D k : ℕ) (ξ : ℝ) : Family b :=
  either (brief b) (either (exactClass b (w+1) R D k ξ) (broken b (w+1) ξ))

def endPiece (b w R D k : ℕ) (ξ : ℝ) : Family b :=
  let Q := endBase b w R D k ξ
  either Q (either (joined Q (brief b)) (joined (brief b) Q))

lemma few_endPiece {b w R D k A : ℕ} {ξ : ℝ}
    (hw : Few A (widthClass b w ξ)) (hr : Few A (exactClass b (w+1) R D k ξ)) :
    Few A (endPiece b w R D k ξ) := by
  have h0 := few_brief A b
  have h1 := h0.either (hr.either (few_broken hw))
  exact h1.either ((h1.joined h0).either (h0.joined h1))

variable {b X L w R D k : ℕ} {ξ : ℝ} {W : OrderedWord b L}

lemma Piece.brief_of_le {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) (h : c-a ≤ 1) :
    Piece (brief b) X W a c := ⟨ha,hc,h⟩

lemma Piece.end_of_base {a c : ℕ} (h : Piece (endBase b w R D k ξ) X W a c) :
    Piece (endPiece b w R D k ξ) X W a c := by
  obtain ⟨ha,hc,hp⟩ := h
  exact ⟨ha,hc,Or.inl hp⟩

lemma Piece.end_of_left {a m c : ℕ} (h : Piece (endBase b w R D k ξ) X W a m)
    (he : Piece (brief b) X W m c) : Piece (endPiece b w R D k ξ) X W a c := by
  obtain ⟨ha,hc,hp⟩ := h.join he
  exact ⟨ha,hc,Or.inr (Or.inl hp)⟩

lemma Piece.end_of_right {a m c : ℕ} (h : Piece (endBase b w R D k ξ) X W m c)
    (he : Piece (brief b) X W a m) : Piece (endPiece b w R D k ξ) X W a c := by
  obtain ⟨ha,hc,hp⟩ := he.join h
  exact ⟨ha,hc,Or.inr (Or.inr hp)⟩

end Family

def OrderedWord.ConnectedInterval {b L : ℕ} (W : OrderedWord b L) (a c : ℕ) : Prop :=
  ∃ (ha : a < c) (hc : c ≤ L), (W.slice a c ha.le hc).IsConnected

namespace VarWordRep
open Family
variable {b L r X w R D k : ℕ} {ξ : ℝ} {W : OrderedWord b L}
  {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]

def FullRank (V : VarWordRep P W) (k a c : ℕ) : Prop :=
  ∃ (ha : a ≤ c) (hc : c ≤ L), (V.slice a c ha hc).rank = k

structure RankData (V : VarWordRep P W) (X w R D k : ℕ) (ξ : ℝ) : Prop where
  width : W.width ≤ w+1
  ambient : r < R
  degree : varDeg P ≤ D
  rank : V.rank ≤ k+1
  exact : V.Exact
  many : V.Many X ξ

namespace RankData
variable {V : VarWordRep P W} (hV : RankData V X w R D k ξ)

include hV in
private lemma base_of_no_conn {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) (h : ¬ W.ConnectedInterval a c) :
    Piece (endBase b w R D k ξ) X W a c := by
  refine ⟨ha,hc,?_⟩
  by_cases h' : a < c
  · exact Or.inr (Or.inr ⟨⟨(W.slice_width_le a c ha hc).trans hV.width,
      (hV.many.rich V).slice ha hc⟩,fun hc' => h ⟨h',hc,hc'⟩⟩)
  · exact Or.inl (show c-a ≤ 1 by omega)

include hV in
private lemma base_of_no_rank {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) (h : ¬ V.FullRank (k+1) a c) :
    Piece (endBase b w R D k ξ) X W a c := by
  have hr := (V.rank_slice_le ha hc).trans hV.rank
  have hn : (V.slice a c ha hc).rank ≠ k+1 := fun he => h ⟨ha,hc,he⟩
  exact ⟨ha,hc, Or.inr (Or.inl ⟨(W.slice_width_le a c ha hc).trans hV.width,
    r,hV.ambient,P,inferInstance,V.slice a c ha hc,hV.degree,by omega,
    V.slice_exact ha hc (fun t _ _ => hV.exact t),hV.many.slice V ha hc⟩)⟩

private lemma choose_first {a c : ℕ} {Q : ℕ → Prop} (h : ∃ d, a ≤ d ∧ d ≤ c ∧ Q d) :
    ∃ d, a ≤ d ∧ d ≤ c ∧ Q d ∧ ∀ e, a ≤ e → e < d → ¬ Q e := by
  classical
  obtain ⟨ha,hc,hp⟩ := Nat.find_spec h
  exact ⟨Nat.find h,ha,hc,hp,fun e he' he hp' => Nat.find_min h he ⟨he',he.le.trans hc,hp'⟩⟩

private lemma choose_last {a c : ℕ} {Q : ℕ → Prop} (h : ∃ d, a ≤ d ∧ d ≤ c ∧ Q d) :
    ∃ d, a ≤ d ∧ d ≤ c ∧ Q d ∧ ∀ e, d < e → e ≤ c → ¬ Q e := by
  classical
  let s := (Finset.Icc a c).filter Q
  have hm {e : ℕ} : e ∈ s ↔ a ≤ e ∧ e ≤ c ∧ Q e := by simp [s,and_assoc]
  have hs : s.Nonempty := by obtain ⟨d,hd⟩ := h; exact ⟨d, hm.mpr hd⟩
  obtain ⟨ha,hc,hp⟩ := hm.mp (s.max'_mem hs)
  exact ⟨s.max' hs,ha,hc,hp,fun e he hc' hq =>
    he.not_ge (s.le_max' e (hm.mpr ⟨ha.trans he.le,hc',hq⟩))⟩

local notation "Cheap" => endPiece b w R D k ξ

include hV in
lemma take_left_conn {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    Piece Cheap X W a c ∨ ∃ d ≤ c, W.ConnectedInterval a d ∧ Piece Cheap X W a d := by
  classical
  by_cases h : ∃ d, a ≤ d ∧ d ≤ c ∧ W.ConnectedInterval a d
  · obtain ⟨d,_,hcd,hp,hmin⟩ := choose_first h
    have hd : a < d := hp.choose
    have hb := hV.base_of_no_conn (a := a) (c := d-1) (by omega) (by omega)
      (hmin (d-1) (by omega) (by omega))
    exact Or.inr ⟨d,hcd,hp,hb.end_of_left (Piece.brief_of_le (by omega) (by omega) (by omega))⟩
  · exact Or.inl ((hV.base_of_no_conn ha hc (fun hp => h ⟨c,ha,le_rfl,hp⟩)).end_of_base)

include hV in
lemma take_right_conn {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    Piece Cheap X W a c ∨ ∃ d, a ≤ d ∧ W.ConnectedInterval d c ∧ Piece Cheap X W d c := by
  classical
  by_cases h : ∃ d, a ≤ d ∧ d ≤ c ∧ W.ConnectedInterval d c
  · obtain ⟨d,had,_,hp,hmax⟩ := choose_last h
    have hd : d < c := hp.choose
    have hb := hV.base_of_no_conn (a := d+1) (c := c) (by omega) hc
      (hmax (d+1) (by omega) (by omega))
    exact Or.inr ⟨d,had,hp,hb.end_of_right (Piece.brief_of_le (by omega) (by omega) (by omega))⟩
  · exact Or.inl ((hV.base_of_no_conn ha hc (fun hp => h ⟨a,le_rfl,ha,hp⟩)).end_of_base)

include hV in
lemma take_left_rank {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    Piece Cheap X W a c ∨ ∃ d ≤ c, V.FullRank (k+1) a d ∧ Piece Cheap X W a d := by
  classical
  by_cases h : ∃ d, a ≤ d ∧ d ≤ c ∧ V.FullRank (k+1) a d
  · obtain ⟨d,had,hcd,hp,hmin⟩ := choose_first h
    refine Or.inr ⟨d,hcd,hp,?_⟩
    by_cases hd : a = d
    · exact ⟨had,hcd.trans hc,Or.inl (Or.inl (show d-a ≤ 1 by omega))⟩
    · have hb := hV.base_of_no_rank (a := a) (c := d-1) (by omega) (by omega)
        (hmin (d-1) (by omega) (by omega))
      exact hb.end_of_left (Piece.brief_of_le (by omega) (by omega) (by omega))
  · exact Or.inl ((hV.base_of_no_rank ha hc (fun hp => h ⟨c,ha,le_rfl,hp⟩)).end_of_base)

include hV in
lemma take_right_rank {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    Piece Cheap X W a c ∨ ∃ d, a ≤ d ∧ V.FullRank (k+1) d c ∧ Piece Cheap X W d c := by
  classical
  by_cases h : ∃ d, a ≤ d ∧ d ≤ c ∧ V.FullRank (k+1) d c
  · obtain ⟨d,had,hdc,hp,hmax⟩ := choose_last h
    refine Or.inr ⟨d,had,hp,?_⟩
    by_cases hd : d = c
    · exact ⟨hdc,hc,Or.inl (Or.inl (show c-d ≤ 1 by omega))⟩
    · have hb := hV.base_of_no_rank (a := d+1) (c := c) (by omega) hc
        (hmax (d+1) (by omega) (by omega))
      exact hb.end_of_right (Piece.brief_of_le (by omega) (by omega) (by omega))
  · exact Or.inl ((hV.base_of_no_rank ha hc (fun hp => h ⟨a,le_rfl,ha,hp⟩)).end_of_base)

end RankData
end VarWordRep
end Research410.CP238
