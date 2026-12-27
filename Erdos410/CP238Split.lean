module

public import Erdos410.CP238Few

@[expose] public section

/-!
# CP238 §8. Disconnected words

Choose one connected component and collect all the others in a second
part. Both meet every date and have smaller width. The two unlabelled
parts determine the unlabelled full word without any ordering choices.
-/

noncomputable section
namespace Research410.CP238
open OrderedWord Filter
open scoped Classical

variable {b X L w : ℕ} {W V : OrderedWord b L}

/-- A cut across which all transfer entries vanish, with both sides
populated at each date. -/
structure Side (W : OrderedWord b L) where
  keep : ∀ t, Fin (W.w t) → Prop
  yes : ∀ t, ∃ i, keep t i
  no : ∀ t, ∃ i, ¬ keep t i
  stable : ∀ (t : Fin L) i j, 0 < W.m t i j → (keep t.castSucc i ↔ keep t.succ j)

lemma side_of_disconnected (h : ¬ W.IsConnected) : Nonempty (Side W) := by
  unfold OrderedWord.IsConnected at h
  push Not at h
  obtain ⟨u,v,huv⟩ := h
  refine ⟨⟨fun t i => W.ConnectedRel u ⟨t,i⟩, W.exists_connected_at_date u, ?_, ?_⟩⟩
  · intro t
    obtain ⟨i, hi⟩ := W.exists_connected_at_date v t
    exact ⟨i, fun he => huv (he.trans (W.connectedRel_symm hi))⟩
  · intro t i j hm
    exact ⟨fun h => h.tail (.inl ⟨t,i,j,rfl,rfl,hm⟩),
      fun h => h.tail (.inr ⟨t,i,j,rfl,rfl,hm⟩)⟩

namespace Side

def other (s : Side W) : Side W where
  keep t i := ¬ s.keep t i
  yes := s.no
  no t := by simpa using s.yes t
  stable t i j h := not_congr (s.stable t i j h)

variable (s : Side W)

def width (t : Fin (L+1)) := Fintype.card {i // s.keep t i}

def enum (t : Fin (L+1)) : Fin (s.width t) ≃ {i // s.keep t i} :=
  (Fintype.equivFin _).symm

def atSide (t : Fin (L+1)) (i : Fin (s.width t)) := (s.enum t i).val

def union (t : Fin (L+1)) :
    Fin (s.width t) ⊕ Fin (s.other.width t) ≃ Fin (W.w t) :=
  (Equiv.sumCongr (s.enum t) (s.other.enum t)).trans (Equiv.sumCompl (s.keep t))

lemma width_pos (t : Fin (L+1)) : 0 < s.width t := by
  obtain ⟨i,hi⟩ := s.yes t
  exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩

lemma width_lt (t : Fin (L+1)) : s.width t < W.w t := by
  have hc := Fintype.card_congr (s.union t)
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  have := s.other.width_pos t
  omega

lemma cross (t : Fin L) (i : Fin (s.width t.castSucc)) (j : Fin (s.other.width t.succ)) :
    W.m t (s.atSide _ i) (s.other.atSide _ j) = 0 := by
  by_contra! hn
  exact (s.other.enum _ j).property
    ((s.stable t _ _ (Nat.pos_of_ne_zero hn)).mp (s.enum _ i).property)

lemma cross' (t : Fin L) (i : Fin (s.other.width t.castSucc)) (j : Fin (s.width t.succ)) :
    W.m t (s.other.atSide _ i) (s.atSide _ j) = 0 := by
  by_contra! hn
  exact (s.other.enum _ i).property
    ((s.stable t _ _ (Nat.pos_of_ne_zero hn)).mpr (s.enum _ j).property)

lemma sum_sides (t : Fin (L+1)) (f : Fin (W.w t) → ℕ) :
    ∑ i, f i = (∑ i, f (s.atSide t i)) + ∑ i, f (s.other.atSide t i) := by
  rw [← Equiv.sum_comp (s.union t) f, Fintype.sum_sum_type]
  rfl

lemma prod_sides (t : Fin (L+1)) (f : Fin (W.w t) → ℕ) :
    ∏ i, f i = (∏ i, f (s.atSide t i)) * ∏ i, f (s.other.atSide t i) := by
  rw [← Equiv.prod_comp (s.union t) f, Fintype.prod_sum_type]
  rfl

def word : OrderedWord b L where
  w := s.width
  w_pos := s.width_pos
  w_le t := (s.width_lt t).le.trans (W.w_le t)
  e t i := W.e t (s.atSide t i)
  e_pos t i := W.e_pos t _
  e_sum_le t := by
    have h := W.e_sum_le t
    rw [s.sum_sides t] at h
    exact (Nat.le_add_right _ _).trans h
  e_even t i := W.e_even t _
  m t i j := W.m t (s.atSide _ i) (s.atSide _ j)
  row_nonempty t i := by
    obtain ⟨j,hj⟩ := W.row_nonempty t (s.atSide t.castSucc i)
    have hk := (s.stable t _ _ hj).mp (s.enum t.castSucc i).property
    refine ⟨(s.enum t.succ).symm ⟨j,hk⟩, ?_⟩
    simpa only [atSide, Equiv.apply_symm_apply] using hj
  col_sum t j := by
    have h := W.col_sum t (s.atSide _ j)
    rw [s.sum_sides t.castSucc] at h
    simpa only [s.cross', Finset.sum_const_zero, add_zero] using h

lemma word_width_lt : s.word.width < W.width := by
  have h := W.w_pos 0
  have := W.w_le_width 0
  suffices s.word.width ≤ W.width - 1 by omega
  refine Finset.sup_le fun t _ => ?_
  have := (s.width_lt t).trans_le (W.w_le_width t)
  change s.width t ≤ W.width - 1
  omega

def restrict (u : Realization X b L W) : Realization X b L s.word where
  P t i := u.P t (s.atSide t i)
  prime t _ := u.prime t _
  gt_X t _ := u.gt_X t _
  inj t := (u.inj t).comp (fun _ _ he => (s.enum t).injective (Subtype.ext he))
  cap t := by
    have h := u.cap t
    rw [s.prod_sides t] at h
    apply le_trans _ h
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ =>
      pow_pos (u.prime t (s.other.atSide t i)).pos _)
  eq_transfer t i := by
    have h := u.eq_transfer t (s.atSide _ i)
    rw [s.prod_sides t.succ] at h
    have hz : (∏ j, u.P t.succ (s.other.atSide t.succ j) ^
        W.m t (s.atSide t.castSucc i) (s.other.atSide t.succ j)) = 1 :=
      Finset.prod_eq_one fun j _ => by rw [s.cross t i j, pow_zero]
    rw [hz, mul_one] at h
    exact h

lemma restrict_subset (u : Realization X b L W) :
    (s.restrict u).primeSet ⊆ u.primeSet := by
  intro p hp
  obtain ⟨t,i,rfl⟩ := ((s.restrict u).mem_primeSet_iff p).mp hp
  exact (u.mem_primeSet_iff _).mpr ⟨t,s.atSide t i,rfl⟩

lemma rich {ξ : ℝ} (h : Rich X ξ W) : Rich X ξ s.word := by
  obtain ⟨I,hI,U,hc,hd⟩ := h
  exact ⟨I,hI,fun i => s.restrict (U i), hc, fun i j hij =>
    (hd i j hij).mono (s.restrict_subset _) (s.restrict_subset _)⟩

lemma key_of_parts (z : Side V) (h : s.word.key = z.word.key)
    (h' : s.other.word.key = z.other.word.key) : W.key = V.key := by
  obtain ⟨f⟩ := OrderedWord.key_eq.mp h
  obtain ⟨g⟩ := OrderedWord.key_eq.mp h'
  let left : ∀ t, Fin (s.width t) ≃ Fin (z.width t) := f.perm
  let right : ∀ t, Fin (s.other.width t) ≃ Fin (z.other.width t) := g.perm
  let p := fun t => (s.union t).symm.trans
    ((Equiv.sumCongr (left t) (right t)).trans (z.union t))
  have hl (t) (i : Fin (s.width t)) :
      p t (s.atSide t i) = z.atSide t (left t i) := by
    change p t (s.union t (.inl i)) = _
    dsimp only [p, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    rfl
  have hr (t) (i : Fin (s.other.width t)) :
      p t (s.other.atSide t i) = z.other.atSide t (right t i) := by
    change p t (s.union t (.inr i)) = _
    dsimp only [p, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    rfl
  have sides (t) (i : Fin (W.w t)) :
      (∃ j, i = s.atSide t j) ∨ ∃ j, i = s.other.atSide t j := by
    obtain ⟨j,rfl⟩ := (s.union t).surjective i
    cases j with
    | inl a => exact .inl ⟨a,rfl⟩
    | inr a => exact .inr ⟨a,rfl⟩
  refine OrderedWord.key_eq.mpr ⟨⟨p, ?_, ?_⟩⟩
  · intro t i
    rcases sides t i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [hl]; exact f.e_eq t j
    · rw [hr]; exact g.e_eq t j
  · intro t i j
    rcases sides t.castSucc i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases sides t.succ j with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [hl, hl]; exact f.m_eq t i j
    · rw [hl, hr, z.cross, s.cross]
    · rw [hr, hl, z.cross', s.cross']
    · rw [hr, hr]; exact g.m_eq t i j

end Side
namespace Family

def widthClass (b w : ℕ) (ξ : ℝ) : Family b := fun X _ W =>
  W.width ≤ w ∧ Rich X ξ W

def broken (b w : ℕ) (ξ : ℝ) : Family b := fun X L W =>
  widthClass b w ξ X L W ∧ ¬ W.IsConnected

lemma few_broken {A : ℕ} {ξ : ℝ} (ih : Few A (widthClass b w ξ)) :
    Few A (broken b (w+1) ξ) := by
  apply Few.of_bound (Subpower.mul ih ih)
  refine Eventually.of_forall fun X L hL => ?_
  let p := widthClass b w ξ X L
  let sides (W : OrderedWord b L) (h : ¬ W.IsConnected) := Classical.choice (side_of_disconnected h)
  let code := fun W : OrderedWord b L => if h : ¬ W.IsConnected then
    ((sides W h).word.key, (sides W h).other.word.key) else (W.key,W.key)
  refine le_trans (keys_le_by_code (keys p ×ˢ keys p) code ?_ ?_) ?_
  · intro W hW
    have hd := hW.2
    have hsmall (s : Side W) : s.word.key ∈ keys p := by
      have hw := hW.1.1
      have := s.word_width_lt
      exact key_mem (P := p) ⟨by omega, s.rich hW.1.2⟩
    unfold code
    rw [dif_pos hd]
    exact Finset.mem_product.mpr ⟨hsmall _, hsmall _⟩
  · intro W V hW hV he
    unfold code at he
    rw [dif_pos hW.2, dif_pos hV.2] at he
    exact (sides W hW.2).key_of_parts (sides V hV.2) (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rw [Finset.card_product]
    exact Nat.mul_le_mul (keys_le (widthClass b w ξ) hL) (keys_le (widthClass b w ξ) hL)

end Family

end Research410.CP238
