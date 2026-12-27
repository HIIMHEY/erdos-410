module

public import Erdos410.CP238Few

@[expose] public section

/-!
# CP238 §8. Greedy partitions with nonmergeable neighbours

Given any class admitting each single edge, greedily take the longest
permitted piece starting at the current date. Each union of consecutive
pieces of the partition then lies outside the class. This applies both
to the passage to curves and to the choice of blocks of full rank.
-/

noncomputable section
namespace Research410.CP238.Family
open OrderedWord
open scoped Classical
variable {b L X : ℕ} {W : OrderedWord b L} {P : Family b}

def Piece (P : Family b) (X : ℕ) (W : OrderedWord b L) (a c : ℕ) :=
  ∃ (ha : a ≤ c) (hc : c ≤ L), P X (c-a) (W.slice a c ha hc)

lemma Piece.holds {a c : ℕ} (hp : Piece P X W a c) (ha : a ≤ c) (hc : c ≤ L) :
    P X (c-a) (W.slice a c ha hc) := by
  obtain ⟨_,_,h⟩ := hp
  exact h

structure Partition (P : Family b) (X : ℕ) (W : OrderedWord b L) where
  n : ℕ
  d : ℕ → ℕ
  start : d 0 = 0
  last : d n = L
  inc : ∀ i < n, d i < d (i+1)
  part : ∀ i < n, Piece P X W (d i) (d (i+1))
  pair : ∀ i, i+2 ≤ n → ¬ Piece P X W (d i) (d (i+2))

lemma partition_exists (W : OrderedWord b L)
    (one : ∀ l, l ≤ 1 → ∀ Y : OrderedWord b l, P X l Y) :
    Nonempty (Partition P X W) := by
  let ends := fun a => (Finset.range (L+1)).filter (fun c => Piece P X W a c)
  let next := fun a => (ends a).sup id
  have hbound (a) : next a ≤ L :=
    Finset.sup_le fun _ hc => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
  have hmax (a c) (h : Piece P X W a c) : c ≤ next a := by
    obtain ⟨ha,hc,hp⟩ := h
    exact Finset.le_sup (f := id) (show c ∈ ends a from Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc), ha,hc,hp⟩)
  have hed (a) (ha : a < L) : Piece P X W a (a+1) :=
    ⟨Nat.le_succ a, ha, one _ (by omega) _⟩
  have hpart (a) (ha : a < L) : Piece P X W a (next a) := by
    have hne : (ends a).Nonempty := ⟨a+1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hed _ ha⟩⟩
    obtain ⟨c,hc,he⟩ := Finset.exists_mem_eq_sup (ends a) hne id
    exact (show next a = c from he).symm ▸ (Finset.mem_filter.mp hc).2
  let d := fun i : ℕ => next^[i] 0
  have hs (i) : d (i+1) = next (d i) := Function.iterate_succ_apply' next i 0
  have he : ∃ i, d i = L := by
    by_contra! hn
    have hg (i : ℕ) : i ≤ d i ∧ d i ≤ L := by
      induction i with
      | zero => exact ⟨le_rfl, Nat.zero_le L⟩
      | succ i ih =>
        have hi := lt_of_le_of_ne ih.2 (hn i)
        rw [hs]
        exact ⟨(Nat.succ_le_succ ih.1).trans (hmax _ _ (hed _ hi)), hbound _⟩
    have := hg (L+1)
    omega
  let n := Nat.find he
  have hlt (i) (hi : i < n) : d i < L := by
    refine lt_of_le_of_ne ?_ (Nat.find_min he hi)
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => rw [hs]; exact hbound _
  have hinc (i) (hi : i < n) : d i < d (i+1) := by
    rw [hs]
    exact hmax _ _ (hed _ (hlt _ hi))
  refine ⟨⟨n,d,rfl,Nat.find_spec he,hinc,?_,?_⟩⟩
  · intro i hi
    rw [hs]
    exact hpart _ (hlt _ hi)
  · intro i hi h
    have hu := hmax _ _ h
    rw [← hs] at hu
    exact (hinc (i+1) hi).not_ge hu

end Research410.CP238.Family
