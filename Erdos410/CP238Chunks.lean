module

public import Erdos410.CP238Partition
public import Erdos410.CP238Slices
public import Erdos410.CP238Split

@[expose] public section

/-!
# CP238 §8. Bounded concatenations and marked groups
-/

noncomputable section
namespace Research410.CP238.Family
open OrderedWord Filter
variable {b A L X : ℕ} {W : OrderedWord b L} {P Q : Family b}

lemma Piece.join {a c d : ℕ} (hp : Piece P X W a c) (hq : Piece Q X W c d) :
    Piece (joined P Q) X W a d := by
  obtain ⟨ha,hc,hl⟩ := hp
  obtain ⟨hcd,hd,hr⟩ := hq
  have had := ha.trans hcd
  refine ⟨had,hd,⟨c-a,by omega⟩,?_,?_⟩
  · exact (heq_property (P X) (by rfl)
      (W.slice_nested had hd (Nat.zero_le _) (by dsimp; omega) ha hc
        (by omega) (by dsimp; omega))).mpr hl
  · exact (heq_property (Q X) (by dsimp; omega)
      (W.slice_nested had hd (by dsimp; omega) le_rfl hcd hd
        (by dsimp; omega) (by omega))).mpr hr

lemma Piece.full (h : Piece P X W 0 L) : P X L W := by
  have hp := h.holds (Nat.zero_le _) le_rfl
  rwa [slice_full] at hp

def chunks (P : Family b) : ℕ → Family b
  | 0 => fun _ l _ => l = 0
  | k+1 => either (chunks P k) (joined (chunks P k) P)

lemma Few.chunks (hp : Few A P) (k : ℕ) : Few A (Family.chunks P k) := by
  induction k with
  | zero => exact (few_brief _ _).sub fun _ _ _ h => h.le.trans (Nat.zero_le 1)
  | succ k ih => exact ih.either (ih.joined hp)

lemma Piece.nil {a k : ℕ} (ha : a ≤ L) : Piece (chunks P k) X W a a := by
  induction k with
  | zero => exact ⟨le_rfl,ha,Nat.sub_self _⟩
  | succ k ih =>
    obtain ⟨haa,hL,h⟩ := ih
    exact ⟨haa,hL,Or.inl h⟩

lemma Piece.of_chunk {a c : ℕ} (h : Piece P X W a c) : Piece (chunks P 1) X W a c := by
  obtain ⟨ha,hc,hp⟩ := h
  have hnil : Piece (chunks P 0) X W a a := Piece.nil (ha.trans hc)
  obtain ⟨ha',hc',hj⟩ := hnil.join (show Piece P X W a c from ⟨ha,hc,hp⟩)
  exact ⟨ha',hc',Or.inr hj⟩

lemma Piece.chunks_le {a c m n : ℕ} (h : Piece (chunks P m) X W a c) (hn : m ≤ n) :
    Piece (chunks P n) X W a c := by
  induction hn with
  | refl => exact h
  | step _ ih =>
    obtain ⟨ha,hc,hp⟩ := ih
    exact ⟨ha,hc,Or.inl hp⟩

lemma Piece.split {a d : ℕ} (h : Piece (joined P Q) X W a d) :
    ∃ c, Piece P X W a c ∧ Piece Q X W c d := by
  obtain ⟨ha,hd,i,hp,hq⟩ := h
  let c := a+i.val
  have hi : i.val ≤ d-a := Nat.le_of_lt_succ i.isLt
  have hac : a ≤ c := Nat.le_add_right _ _
  have hcd : c ≤ d := by dsimp [c]; omega
  refine ⟨c,⟨hac,hcd.trans hd,?_⟩,⟨hcd,hd,?_⟩⟩
  · exact (heq_property (P X) (by dsimp [c]; omega)
      (W.slice_nested ha hd (Nat.zero_le _) hi hac (hcd.trans hd)
        (Nat.add_zero _) rfl)).mp hp
  · exact (heq_property (Q X) (by dsimp [c]; omega)
      (W.slice_nested ha hd hi le_rfl hcd hd rfl (by omega))).mp hq

lemma Piece.chunks_append {a c d m n : ℕ} (h₁ : Piece (chunks P m) X W a c)
    (h₂ : Piece (chunks P n) X W c d) : Piece (chunks P (m+n)) X W a d := by
  induction n generalizing d with
  | zero =>
    obtain ⟨hcd,_,h⟩ := h₂
    change d-c = 0 at h
    obtain rfl : d = c := by omega
    exact h₁
  | succ n ih =>
    obtain ⟨hc,hd,h | h⟩ := h₂
    · exact (ih ⟨hc,hd,h⟩).chunks_le (Nat.le_succ _)
    · obtain ⟨e,he,h'⟩ := Piece.split (X := X) (W := W) ⟨hc,hd,h⟩
      obtain ⟨ha,hd',h''⟩ := (ih he).join h'
      exact ⟨ha,hd',Or.inr h''⟩

namespace Partition
variable (p : Partition P X W)

lemma mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ p.n) : p.d i ≤ p.d j := by
  induction h with
  | refl => exact le_rfl
  | @step j h ih => exact (ih (by omega)).trans (p.inc j hj).le

lemma strict {i j : ℕ} (h : i < j) (hj : j ≤ p.n) : p.d i < p.d j :=
  (p.inc i (h.trans_le hj)).trans_le (p.mono h hj)

lemma bound {i : ℕ} (h : i ≤ p.n) : p.d i ≤ L :=
  (p.mono h le_rfl).trans_eq p.last

lemma chunk {i n k : ℕ} (h : i+n ≤ p.n) (hn : n ≤ k) :
    Piece (chunks P k) X W (p.d i) (p.d (i+n)) := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst n
    exact Piece.nil (p.bound h)
  | succ k ih =>
    by_cases hk : n ≤ k
    · obtain ⟨ha,hb,hc⟩ := ih h hk
      exact ⟨ha,hb,.inl hc⟩
    · have hn' : n = k+1 := by omega
      subst n
      obtain ⟨ha,hb,hc⟩ := (ih (n := k) (by omega) le_rfl).join (p.part (i+k) h)
      exact ⟨ha,hb,.inr hc⟩

lemma covered {k : ℕ} (h : p.n ≤ k) : chunks P k X L W := by
  have hp := p.chunk (i := 0) (n := p.n) (by omega) h
  rw [Nat.zero_add, p.start, p.last] at hp
  exact hp.full

lemma covered_of_cuts {J : ℕ} (one : ∀ l ≤ 1, ∀ Y : OrderedWord b l, P X l Y)
    (cuts : Finset (Fin L)) (hc : cuts.card ≤ J)
    (hgood : ∀ a c (ha : a ≤ c) (he : c ≤ L),
      (∀ t ∈ cuts, t.val < a ∨ c ≤ t.val) → P X (c-a) (W.slice a c ha he)) :
    chunks P (2*(J+1)) X L W := by
  obtain ⟨q⟩ := partition_exists W one
  apply q.covered
  by_contra! h
  have hi (i : Fin (J+1)) : 2*i.val+2 ≤ q.n := by omega
  obtain ⟨i, hgap⟩ := exists_uncut_block cuts hc
    (fun i => q.d (2*i.val)) (fun i => q.d (2*i.val+2))
    (fun i j hij => q.mono (by omega) (by have := hi j; omega))
  have ha := q.mono (show 2*i.val ≤ 2*i.val+2 by omega) (hi i)
  have hb := q.bound (hi i)
  apply q.pair _ (hi i)
  refine ⟨ha,hb,hgood _ _ ha hb ?_⟩
  intro t ht
  by_contra! hh
  exact hgap t hh.1 hh.2 ht

end Partition
end Research410.CP238.Family
