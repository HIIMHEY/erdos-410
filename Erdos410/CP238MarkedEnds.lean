module

public import Erdos410.CP238EndPlan
public import Erdos410.CP238Alignment

@[expose] public section

/-!
# CP238 §8. Marking the two ends of a word

Both scans put the connected padding after the full-rank block in the
forward order. If a scan stops too soon, the whole word is a bounded
concatenation of pieces already counted by the two inductions.
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord Family

namespace Family.Chain

variable {R S : ℕ → ℕ → Prop} {n a c : ℕ}

def map (p : Chain R n a c) (h : ∀ i j, R i j → S i j) : Chain S n a c :=
  ⟨p.point,p.first,p.last,p.step,fun i hi => h _ _ (p.edge i hi)⟩

lemma find_uncut {L : ℕ} (p : Chain R n a c) (cuts : Finset (Fin L)) (hc : cuts.card < n) :
    ∃ i : Fin n, ∀ t : Fin L, p.point i.val ≤ t.val → t.val < p.point (i.val+1) → t ∉ cuts := by
  by_contra! h
  choose t ht ht' hm using h
  have hmono : StrictMono t := fun i j hij =>
    (ht' i).trans_le ((p.mono (show i.val+1 ≤ j.val from hij) j.isLt.le).trans (ht j))
  have hle := Fintype.card_le_of_injective (fun i => (⟨t i,hm i⟩ : ↥cuts))
    (fun _ _ he => hmono.injective (congrArg Subtype.val he))
  simp only [Fintype.card_fin,Fintype.card_coe] at hle
  omega

variable {b L X : ℕ} {W T : OrderedWord b L}

lemma connected_length (p : Chain W.ConnectedInterval n a c) (hn : 0 < n) : a < c := by
  obtain ⟨h,_,_⟩ := p.edge 0 hn
  exact (p.first.symm.le.trans_lt h).trans_le (p.bounds (show 1 ≤ n from hn)).2

def aligned (p : Chain W.ConnectedInterval n a c) (f : WordIso W T) : Chain T.ConnectedInterval n a c :=
  p.map fun _ _ ⟨h,hL,hconn⟩ => ⟨h,hL,(f.connected_slice h.le hL).mp hconn⟩

def shift (p : Chain W.ConnectedInterval n a c) {s t : ℕ} (hs : s ≤ t) (ht : t ≤ L)
    (ha : s ≤ a) (hc : c ≤ t) : Chain (W.slice s t hs ht).ConnectedInterval n (a-s) (c-s) where
  point i := p.point i-s
  first := congrArg (· - s) p.first
  last := congrArg (· - s) p.last
  step i hi := Nat.sub_le_sub_right (p.step i hi) _
  edge i hi := by
    obtain ⟨hlt,hp,hconn⟩ := p.edge i hi
    have h1 : s ≤ p.point i := ha.trans (p.bounds hi.le).1
    have h2 : p.point (i+1) ≤ t := (p.bounds (Nat.succ_le_of_lt hi)).2.trans hc
    have hlt' : p.point i-s < p.point (i+1)-s := by omega
    have hle' : p.point (i+1)-s ≤ t-s := Nat.sub_le_sub_right h2 _
    refine ⟨hlt',hle',?_⟩
    have heq : (p.point (i+1)-s) - (p.point i-s) = p.point (i+1) - p.point i := by omega
    exact (heq_property (fun l (Y : OrderedWord b l) => Y.IsConnected) heq
      (W.slice_nested hs ht hlt'.le hle' hlt.le hp (by omega) (by omega))).mpr hconn

lemma fullFuture (p : Chain W.ConnectedInterval b a c) (hX : 1 ≤ X) (s : Realization X b L W)
    {t : Fin (L+1)} (ht : t.val ≤ a) (i : Fin (W.w t)) : VarWordRep.FullFuture W ⟨t,i⟩ := by
  let seg := fun j : Fin b => (p.point j.val, p.point (j.val+1))
  have hlt (j : Fin b) : (seg j).1 < (seg j).2 := (p.edge j.val j.isLt).choose
  have hle (j : Fin b) : (seg j).2 ≤ L := (p.edge j.val j.isLt).choose_spec.choose
  apply fullFuture_of_b_connected_segments hX s t seg (fun j => ht.trans (p.bounds j.isLt.le).1) hlt hle
  · exact fun j k hjk => p.mono (show j.val+1 ≤ k.val from hjk) k.isLt.le
  · intro j
    obtain ⟨_,_,hc⟩ := p.edge j.val j.isLt
    exact hc

end Family.Chain

namespace VarWordRep
variable {b L r X w R D k : ℕ} {ξ : ℝ} {W : OrderedWord b L}
  {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime] {V : VarWordRep P W}

local notation "Cheap" => endPiece b w R D k ξ

def PaddedRank (V : VarWordRep P W) (X w R D k : ℕ) (ξ : ℝ) (a c : ℕ) : Prop :=
  ∃ d, V.FullRank (k+1) a d ∧ Nonempty (Chain W.ConnectedInterval b d c) ∧
    Piece (chunks (endPiece b w R D k ξ) (b+2)) X W a c

lemma PaddedRank.cost {a c : ℕ} (h : V.PaddedRank X w R D k ξ a c) :
    Piece (chunks Cheap (b+2)) X W a c := by
  obtain ⟨_,_,_,h⟩ := h
  exact h

namespace RankData
variable (hV : RankData V X w R D k ξ)
include hV

lemma take_left_group {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    Piece (chunks Cheap (b+2)) X W a c ∨ ∃ d ≤ c, V.PaddedRank X w R D k ξ a d := by
  rcases hV.take_left_rank ha hc with h | ⟨d,hd,hf,hpc⟩
  · exact Or.inl (h.of_chunk.chunks_le (by omega))
  · let G := fun a c => W.ConnectedInterval a c ∧ Piece Cheap X W a c
    have hcost (a c) (h : G a c) := h.2.of_chunk
    have hnext (a c) (ha : a ≤ c) (hc : c ≤ L) :
        Piece (chunks Cheap 1) X W a c ∨ ∃ d ≤ c, G a d :=
      (hV.take_left_conn ha hc).imp Piece.of_chunk id
    rcases peel_left hcost hnext b hd hc with h | ⟨e,he,⟨q⟩⟩
    · exact Or.inl ((hpc.of_chunk.chunks_append h).chunks_le (by simp; omega))
    · have hpad := q.to_chunks (he.trans hc) hcost
      have hh := (hpc.of_chunk.chunks_append hpad).chunks_le (by simp; omega : 1 + 1*b ≤ b+2)
      exact Or.inr ⟨e,he,d,hf,⟨q.map (fun _ _ h => h.1)⟩,hh⟩

lemma take_right_group {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    Piece (chunks Cheap (b+2)) X W a c ∨ ∃ d, a ≤ d ∧ V.PaddedRank X w R D k ξ d c := by
  let G := fun a c => W.ConnectedInterval a c ∧ Piece Cheap X W a c
  have hcost (a c) (h : G a c) := h.2.of_chunk
  have hnext (a c) (ha : a ≤ c) (hc : c ≤ L) :
      Piece (chunks Cheap 1) X W a c ∨ ∃ d, a ≤ d ∧ G d c :=
    (hV.take_right_conn ha hc).imp Piece.of_chunk id
  rcases peel_right hcost hnext b ha hc with h | ⟨d,hd,⟨q⟩⟩
  · exact Or.inl (h.chunks_le (by simp))
  · have hdL := (q.bounds (Nat.zero_le b)).2.trans hc
    rw [q.first] at hdL
    have hpad := q.to_chunks hc hcost
    rcases hV.take_right_rank hd hdL with h | ⟨e,he,hf,hpc⟩
    · exact Or.inl ((h.of_chunk.chunks_append hpad).chunks_le (by simp; omega))
    · have hh := (hpc.of_chunk.chunks_append hpad).chunks_le (by simp; omega : 1 + 1*b ≤ b+2)
      exact Or.inr ⟨e,he,d,hf,⟨q.map (fun _ _ h => h.1)⟩,hh⟩

end RankData

structure MarkedEnds (V : VarWordRep P W) (X w R D k : ℕ) (ξ : ℝ) (J : ℕ) where
  leftEnd : ℕ
  rightStart : ℕ
  separated : leftEnd ≤ rightStart
  bound : rightStart ≤ L
  left : Chain (V.PaddedRank X w R D k ξ) J 0 leftEnd
  right : Chain (V.PaddedRank X w R D k ξ) J rightStart L

namespace RankData
variable (hV : RankData V X w R D k ξ)
include hV

theorem mark_ends (J : ℕ) :
    chunks Cheap ((b+2)*(J+(J+1))) X L W ∨ Nonempty (V.MarkedEnds X w R D k ξ J) := by
  let G := V.PaddedRank X w R D k ξ
  have hcost (a c) (h : G a c) := h.cost
  rcases peel_left hcost (fun _ _ => hV.take_left_group) J (Nat.zero_le L) le_rfl with h | ⟨d,hd,⟨p⟩⟩
  · exact Or.inl ((h.chunks_le (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))).full)
  · rcases peel_right hcost (fun _ _ => hV.take_right_group) J hd le_rfl with h | ⟨e,he,⟨q⟩⟩
    · have hp := p.to_chunks hd hcost
      have hh := (hp.chunks_append h).full
      simpa only [Nat.mul_add] using Or.inl hh
    · have hb := (q.bounds (Nat.zero_le J)).2
      rw [q.first] at hb
      exact Or.inr ⟨⟨d,e,he,hb,p,q⟩⟩

end RankData
end VarWordRep
end Research410.CP238
