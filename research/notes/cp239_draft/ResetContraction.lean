import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Audit239

/-! Standalone proof of the L2 reset-contraction theorem of TWO_SAMPLES.md (W6 §4)
and JET_STOP.md (Z2 Part C). No prior cp238/cp239 proof modules are imported. -/

private noncomputable def avgBlock {s : ℕ} (f : Fin s → ℕ) (v : Fin s → ℝ) (i : Fin s) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j => f j = f i), v j) /
    ((Finset.univ.filter (fun j => f j = f i)).card : ℝ)

private noncomputable def step {s L : ℕ} (blk : Fin L → Fin s → ℕ) (mark : Fin L → Finset (Fin s))
    (v : Fin s → ℝ) (k : Fin L) (i : Fin s) : ℝ :=
  if i ∈ mark k then 0 else avgBlock (blk k) v i

private lemma sum_const_mul {α : Type*} [DecidableEq α] (C : Finset α) (c : ℝ) (f : α → ℝ) :
    ∑ i ∈ C, c * f i = c * ∑ i ∈ C, f i := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, mul_add]

private lemma finset_exists_min (S : Finset ℝ) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ z ∈ S, m ≤ z := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hle⟩ := ih hs
      by_cases ham : a ≤ m
      · refine ⟨a, Finset.mem_insert_self a s, fun z hz => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · exact le_rfl
        · exact ham.trans (hle z hzs)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun z hz => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · linarith
        · exact hle z hzs
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun z hz => (Finset.mem_singleton.mp hz) ▸ le_rfl⟩

private lemma finset_exists_max (S : Finset ℝ) (hS : S.Nonempty) :
    ∃ M ∈ S, ∀ z ∈ S, z ≤ M := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨M, hM, hle⟩ := ih hs
      by_cases hMa : M ≤ a
      · refine ⟨a, Finset.mem_insert_self a s, fun z hz => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · exact le_rfl
        · exact (hle z hzs).trans hMa
      · refine ⟨M, Finset.mem_insert_of_mem hM, fun z hz => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · linarith
        · exact hle z hzs
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun z hz => (Finset.mem_singleton.mp hz) ▸ le_rfl⟩

private lemma block_pythagoras {s : ℕ} (C : Finset (Fin s)) (hC : C.Nonempty) (v : Fin s → ℝ) :
    ∑ i ∈ C, (v i) ^ 2 =
      ∑ _i ∈ C, ((∑ j ∈ C, v j) / (C.card : ℝ)) ^ 2 +
      ∑ i ∈ C, (v i - (∑ j ∈ C, v j) / (C.card : ℝ)) ^ 2 := by
  set μ : ℝ := (∑ j ∈ C, v j) / (C.card : ℝ)
  have hcard : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hC).ne'
  have hsum : ∑ i ∈ C, v i = (C.card : ℝ) * μ := by
    simp only [μ]
    exact (mul_div_cancel₀ _ hcard).symm
  have hcross : ∑ i ∈ C, (v i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum, sub_self]
  have hpoint : ∀ i ∈ C, (v i) ^ 2 = μ ^ 2 + (v i - μ) ^ 2 + (2 * μ) * (v i - μ) := by
    intro i _
    nlinarith
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_const_mul, hcross, mul_zero, add_zero]

private lemma avgBlock_pythagoras {s : ℕ} (f : Fin s → ℕ) (v : Fin s → ℝ) :
    ∑ i : Fin s, (v i) ^ 2 =
      ∑ i : Fin s, (avgBlock f v i) ^ 2 +
      ∑ i : Fin s, (v i - avgBlock f v i) ^ 2 := by
  rw [← Finset.sum_add_distrib]
  have hfib1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image f)
    (g := f) (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i))
    (f := fun i => (v i) ^ 2)
  have hfib2 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image f)
    (g := f) (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i))
    (f := fun i => (avgBlock f v i) ^ 2 + (v i - avgBlock f v i) ^ 2)
  rw [← hfib1, ← hfib2]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hc
  have hC : (Finset.univ.filter (fun j => f j = f i0)).Nonempty :=
    ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, rfl⟩⟩
  rw [Finset.sum_add_distrib]
  have havg : ∀ i ∈ Finset.univ.filter (fun j => f j = f i0),
      avgBlock f v i = (∑ j ∈ Finset.univ.filter (fun j => f j = f i0), v j) /
        ((Finset.univ.filter (fun j => f j = f i0)).card : ℝ) := by
    intro i hi
    have hfi : f i = f i0 := (Finset.mem_filter.mp hi).2
    simp only [avgBlock, hfi]
  have hS1 : ∑ i ∈ Finset.univ.filter (fun j => f j = f i0), (avgBlock f v i) ^ 2 =
      ∑ _i ∈ Finset.univ.filter (fun j => f j = f i0),
        ((∑ j ∈ Finset.univ.filter (fun j => f j = f i0), v j) /
          ((Finset.univ.filter (fun j => f j = f i0)).card : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [havg i hi]
  have hS2 : ∑ i ∈ Finset.univ.filter (fun j => f j = f i0), (v i - avgBlock f v i) ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun j => f j = f i0),
        (v i - (∑ j ∈ Finset.univ.filter (fun j => f j = f i0), v j) /
          ((Finset.univ.filter (fun j => f j = f i0)).card : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [havg i hi]
  rw [hS1, hS2]
  exact block_pythagoras _ hC v

private lemma avgBlock_norm_sq_le {s : ℕ} (f : Fin s → ℕ) (v : Fin s → ℝ) :
    ∑ i : Fin s, (avgBlock f v i) ^ 2 ≤ ∑ i : Fin s, (v i) ^ 2 := by
  have h := avgBlock_pythagoras f v
  have hnn : 0 ≤ ∑ i : Fin s, (v i - avgBlock f v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private lemma avgBlock_norm_sq_drop {s : ℕ} (f : Fin s → ℕ) (v : Fin s → ℝ)
    {a b : ℝ} (hab : a < b) {i1 i2 : Fin s} (hblk : f i1 = f i2)
    (h1 : v i1 ≤ a) (h2 : b ≤ v i2) :
    ∑ i : Fin s, (avgBlock f v i) ^ 2 ≤ (∑ i : Fin s, (v i) ^ 2) - (b - a) ^ 2 / 2 := by
  have hne : i1 ≠ i2 := by
    intro heq; subst heq; linarith
  have hμ : avgBlock f v i1 = avgBlock f v i2 := by
    simp only [avgBlock, hblk]
  have hpair : (b - a) ^ 2 / 2 ≤
      (v i1 - avgBlock f v i1) ^ 2 + (v i2 - avgBlock f v i2) ^ 2 := by
    rw [hμ]
    have hdiff : b - a ≤ v i2 - v i1 := by linarith
    have hsq1 : (b - a) ^ 2 ≤ (v i2 - v i1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hdiff 2
    nlinarith [sq_nonneg (v i1 + v i2 - 2 * avgBlock f v i2)]
  have hsub : ({i1, i2} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
  have hpair_sum : ∑ i ∈ ({i1, i2} : Finset (Fin s)), (v i - avgBlock f v i) ^ 2 =
      (v i1 - avgBlock f v i1) ^ 2 + (v i2 - avgBlock f v i2) ^ 2 :=
    Finset.sum_pair hne
  have hsum_le : (v i1 - avgBlock f v i1) ^ 2 + (v i2 - avgBlock f v i2) ^ 2 ≤
      ∑ i : Fin s, (v i - avgBlock f v i) ^ 2 := by
    rw [← hpair_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hpy := avgBlock_pythagoras f v
  linarith

private lemma reset_norm_sq_le {s : ℕ} (M : Finset (Fin s)) (w : Fin s → ℝ) :
    ∑ i : Fin s, (if i ∈ M then (0 : ℝ) else w i) ^ 2 ≤ ∑ i : Fin s, (w i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · simp [sq_nonneg]
  · exact le_rfl

private lemma reset_norm_sq_drop {s : ℕ} (M : Finset (Fin s)) (w : Fin s → ℝ)
    {i0 : Fin s} (hi0 : i0 ∈ M) :
    ∑ i : Fin s, (if i ∈ M then (0 : ℝ) else w i) ^ 2 ≤
      (∑ i : Fin s, (w i) ^ 2) - (w i0) ^ 2 := by
  have h1 := Finset.add_sum_erase Finset.univ (fun i => (if i ∈ M then (0 : ℝ) else w i) ^ 2)
    (Finset.mem_univ i0)
  have h2 := Finset.add_sum_erase Finset.univ (fun i => (w i) ^ 2) (Finset.mem_univ i0)
  have hrest : ∑ i ∈ Finset.univ.erase i0, (if i ∈ M then (0 : ℝ) else w i) ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i0, (w i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · simp [sq_nonneg]
    · exact le_rfl
  rw [if_pos hi0, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at h1
  linarith

private lemma step_norm_sq_le {s L : ℕ} (blk : Fin L → Fin s → ℕ)
    (mark : Fin L → Finset (Fin s)) (v : Fin s → ℝ) (k : Fin L) :
    ∑ i : Fin s, (step blk mark v k i) ^ 2 ≤ ∑ i : Fin s, (v i) ^ 2 :=
  (reset_norm_sq_le (mark k) (avgBlock (blk k) v)).trans (avgBlock_norm_sq_le (blk k) v)

private lemma foldl_norm_sq_le {s L : ℕ} (blk : Fin L → Fin s → ℕ)
    (mark : Fin L → Finset (Fin s)) (ks : List (Fin L)) (v : Fin s → ℝ) :
    ∑ i : Fin s, (ks.foldl (step blk mark) v i) ^ 2 ≤ ∑ i : Fin s, (v i) ^ 2 := by
  induction ks generalizing v with
  | nil => exact le_rfl
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact (ih (step blk mark v k)).trans (step_norm_sq_le blk mark v k)

private lemma avgBlock_le_of_all_le {s : ℕ} (f : Fin s → ℕ) (v : Fin s → ℝ)
    {a : ℝ} (i : Fin s) (hall : ∀ j : Fin s, f j = f i → v j ≤ a) :
    avgBlock f v i ≤ a := by
  unfold avgBlock
  set C := Finset.univ.filter (fun j => f j = f i)
  have hpos : (0 : ℝ) < (C.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
  rw [div_le_iff₀ hpos]
  calc ∑ j ∈ C, v j ≤ ∑ _j ∈ C, a :=
        Finset.sum_le_sum fun j hj => hall j (Finset.mem_filter.mp hj).2
    _ = a * (C.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma le_avgBlock_of_all_le {s : ℕ} (f : Fin s → ℕ) (v : Fin s → ℝ)
    {b : ℝ} (i : Fin s) (hall : ∀ j : Fin s, f j = f i → b ≤ v j) :
    b ≤ avgBlock f v i := by
  unfold avgBlock
  set C := Finset.univ.filter (fun j => f j = f i)
  have hpos : (0 : ℝ) < (C.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
  rw [le_div_iff₀ hpos]
  calc b * (C.card : ℝ) = ∑ _j ∈ C, b := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ C, v j :=
        Finset.sum_le_sum fun j hj => hall j (Finset.mem_filter.mp hj).2

private lemma step_drop_or_preserve {s L : ℕ} (blk : Fin L → Fin s → ℕ)
    (mark : Fin L → Finset (Fin s)) (k : Fin L) (v : Fin s → ℝ)
    {a b : ℝ} (hab : a < b) (h0 : 0 ≤ a ∨ b ≤ 0) (hv : ∀ i : Fin s, v i ≤ a ∨ b ≤ v i) :
    (∑ i : Fin s, (step blk mark v k i) ^ 2 ≤ (∑ i : Fin s, (v i) ^ 2) - (b - a) ^ 2 / 2) ∨
    ((∀ i1 i2 : Fin s, blk k i1 = blk k i2 → (v i1 ≤ a ↔ v i2 ≤ a)) ∧
      (∀ i ∈ mark k, (v i ≤ a ↔ 0 ≤ a)) ∧
      (∀ i : Fin s, (step blk mark v k i ≤ a ↔ v i ≤ a) ∧
        (b ≤ step blk mark v k i ↔ b ≤ v i))) := by
  by_cases hmix : ∃ i1 i2 : Fin s, blk k i1 = blk k i2 ∧ v i1 ≤ a ∧ b ≤ v i2
  · left
    obtain ⟨i1, i2, hblk, h1, h2⟩ := hmix
    exact (reset_norm_sq_le (mark k) (avgBlock (blk k) v)).trans
      (avgBlock_norm_sq_drop (blk k) v hab hblk h1 h2)
  · have hsame : ∀ i1 i2 : Fin s, blk k i1 = blk k i2 → (v i1 ≤ a ↔ v i2 ≤ a) := by
      intro i1 i2 hblk
      constructor
      · intro h1
        rcases hv i2 with h2 | h2
        · exact h2
        · exfalso; exact hmix ⟨i1, i2, hblk, h1, h2⟩
      · intro h2
        rcases hv i1 with h1 | h1
        · exact h1
        · exfalso; exact hmix ⟨i2, i1, hblk.symm, h2, h1⟩
    have havg_side : ∀ i : Fin s,
        (avgBlock (blk k) v i ≤ a ↔ v i ≤ a) ∧ (b ≤ avgBlock (blk k) v i ↔ b ≤ v i) := by
      intro i
      rcases hv i with hvi | hvi
      · have hw : avgBlock (blk k) v i ≤ a :=
          avgBlock_le_of_all_le (blk k) v i fun j hji => (hsame i j hji.symm).mp hvi
        exact ⟨⟨fun _ => hvi, fun _ => hw⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
      · have hw : b ≤ avgBlock (blk k) v i :=
          le_avgBlock_of_all_le (blk k) v i fun j hji => by
            rcases hv j with hvj | hvj
            · exfalso; exact hmix ⟨j, i, hji, hvj, hvi⟩
            · exact hvj
        exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => hvi, fun _ => hw⟩⟩
    by_cases hreset : ∃ i0 ∈ mark k, ¬ (v i0 ≤ a ↔ 0 ≤ a)
    · left
      obtain ⟨i0, hi0, hdiff⟩ := hreset
      have hsq : (b - a) ^ 2 / 2 ≤ (avgBlock (blk k) v i0) ^ 2 := by
        rcases h0 with h0a | hb0
        · have hn : ¬ v i0 ≤ a := fun h => hdiff ⟨fun _ => h0a, fun _ => h⟩
          have hbi : b ≤ v i0 := (hv i0).resolve_left hn
          have hbw : b ≤ avgBlock (blk k) v i0 := (havg_side i0).2.mpr hbi
          nlinarith
        · have hn0 : ¬ 0 ≤ a := by linarith
          have hvi : v i0 ≤ a := by
            by_contra hnv
            exact hdiff ⟨fun h => (hnv h).elim, fun h => (hn0 h).elim⟩
          have hwa : avgBlock (blk k) v i0 ≤ a := (havg_side i0).1.mpr hvi
          nlinarith
      have hd1 := reset_norm_sq_drop (mark k) (avgBlock (blk k) v) hi0
      have hd2 := avgBlock_norm_sq_le (blk k) v
      change ∑ i : Fin s, (if i ∈ mark k then (0 : ℝ) else avgBlock (blk k) v i) ^ 2 ≤ _
      linarith
    · right
      have hmark_same : ∀ i ∈ mark k, (v i ≤ a ↔ 0 ≤ a) := by
        intro i hi
        by_contra hne
        exact hreset ⟨i, hi, hne⟩
      refine ⟨hsame, hmark_same, fun i => ?_⟩
      unfold step
      split_ifs with hi
      · have h0i := hmark_same i hi
        constructor
        · exact h0i.symm
        · constructor
          · intro hb0
            have hn0 : ¬ 0 ≤ a := by linarith
            have hnv : ¬ v i ≤ a := fun h => hn0 (h0i.mp h)
            exact (hv i).resolve_left hnv
          · intro hbi
            have hnv : ¬ v i ≤ a := by linarith
            have hn0 : ¬ 0 ≤ a := fun h => hnv (h0i.mpr h)
            exact h0.resolve_left hn0
      · exact havg_side i

private lemma foldl_drop_or_preserve {s L : ℕ} (blk : Fin L → Fin s → ℕ)
    (mark : Fin L → Finset (Fin s)) (ks : List (Fin L)) (v : Fin s → ℝ)
    {a b : ℝ} (hab : a < b) (h0 : 0 ≤ a ∨ b ≤ 0) (hv : ∀ i : Fin s, v i ≤ a ∨ b ≤ v i) :
    (∑ i : Fin s, (ks.foldl (step blk mark) v i) ^ 2 ≤
        (∑ i : Fin s, (v i) ^ 2) - (b - a) ^ 2 / 2) ∨
    ((∀ k ∈ ks, ∀ i1 i2 : Fin s, blk k i1 = blk k i2 → (v i1 ≤ a ↔ v i2 ≤ a)) ∧
      (∀ k ∈ ks, ∀ i ∈ mark k, (v i ≤ a ↔ 0 ≤ a))) := by
  induction ks generalizing v with
  | nil =>
    right
    simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rcases step_drop_or_preserve blk mark k v hab h0 hv with hdrop | ⟨hsame, hmk, hpres⟩
    · left
      exact (foldl_norm_sq_le blk mark rest (step blk mark v k)).trans hdrop
    · have hv' : ∀ i : Fin s, step blk mark v k i ≤ a ∨ b ≤ step blk mark v k i := by
        intro i
        rcases hv i with h | h
        · exact Or.inl ((hpres i).1.mpr h)
        · exact Or.inr ((hpres i).2.mpr h)
      rcases ih (step blk mark v k) hv' with hdrop | ⟨hsame_r, hmk_r⟩
      · left
        have hstep := step_norm_sq_le blk mark v k
        linarith
      · right
        constructor
        · intro k' hk' i1 i2 hblk
          rcases List.mem_cons.mp hk' with rfl | hk_rest
          · exact hsame i1 i2 hblk
          · rw [← (hpres i1).1, ← (hpres i2).1]
            exact hsame_r k' hk_rest i1 i2 hblk
        · intro k' hk' i hi
          rcases List.mem_cons.mp hk' with rfl | hk_rest
          · exact hmk i hi
          · rw [← (hpres i).1]
            exact hmk_r k' hk_rest i hi

private lemma exists_large_gap :
    ∀ k : ℕ, 1 ≤ k → ∀ (S : Finset ℝ) (m M : ℝ),
      m ∈ S → M ∈ S → m < M → S.card ≤ k + 1 →
      ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (M - m) / (k : ℝ) ≤ b - a ∧
        ∀ z ∈ S, z ≤ a ∨ b ≤ z := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ S m M hm hM hmM hcard
    let Mid := S.filter (fun z => m < z ∧ z < M)
    by_cases hMid : Mid.Nonempty
    · obtain ⟨w, hw_mem_Mid, hw_min⟩ := finset_exists_min Mid hMid
      have hw_mem : w ∈ S := (Finset.mem_filter.mp hw_mem_Mid).1
      have hmw : m < w := (Finset.mem_filter.mp hw_mem_Mid).2.1
      have hwM : w < M := (Finset.mem_filter.mp hw_mem_Mid).2.2
      have hno_between : ∀ z ∈ S, z ≤ m ∨ w ≤ z := by
        intro z hz
        by_contra h
        push Not at h
        have hzMid : z ∈ Mid := Finset.mem_filter.mpr ⟨hz, h.1, h.2.trans hwM⟩
        have hwz : w ≤ z := hw_min z hzMid
        linarith
      by_cases hgap : (M - m) / ((k + 1 : ℕ) : ℝ) ≤ w - m
      · exact ⟨m, hm, w, hw_mem, hmw, hgap, hno_between⟩
      · push Not at hgap
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          subst hk_eq
          have hsub : ({m, w, M} : Finset ℝ) ⊆ S := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have h3 : ({m, w, M} : Finset ℝ).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hwM.ne]
            · simp [hmw.ne, hmM.ne]
          have hle := Finset.card_le_card hsub
          omega
        let S' := S.filter (fun z => w ≤ z)
        have hm_not : m ∉ S' := by
          simp only [S', Finset.mem_filter, not_and, not_le]
          intro _; exact hmw
        have hS'_sub : S' ⊆ S.erase m := by
          intro z hz
          exact Finset.mem_erase.mpr ⟨fun h => hm_not (h ▸ hz), (Finset.mem_filter.mp hz).1⟩
        have hS'_card : S'.card ≤ k + 1 := by
          have h1 := Finset.card_le_card hS'_sub
          rw [Finset.card_erase_of_mem hm] at h1
          omega
        have hw' : w ∈ S' := Finset.mem_filter.mpr ⟨hw_mem, le_rfl⟩
        have hM' : M ∈ S' := Finset.mem_filter.mpr ⟨hM, hwM.le⟩
        obtain ⟨a, ha', b, hb', hab, hgap', hall'⟩ := ih hk1 S' w M hw' hM' hwM hS'_card
        have haS : a ∈ S := (Finset.mem_filter.mp ha').1
        have hwa : w ≤ a := (Finset.mem_filter.mp ha').2
        have hbS : b ∈ S := (Finset.mem_filter.mp hb').1
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hdiv_le : (M - m) / ((k + 1 : ℕ) : ℝ) ≤ (M - w) / (k : ℝ) := by
          rw [lt_div_iff₀ hk1pos] at hgap
          rw [div_le_div_iff₀ hk1pos hkpos]
          push_cast at hgap ⊢
          nlinarith
        refine ⟨a, haS, b, hbS, hab, hdiv_le.trans hgap', fun z hz => ?_⟩
        rcases hno_between z hz with hzm | hwz
        · exact Or.inl (hzm.trans (hmw.le.trans hwa))
        · exact hall' z (Finset.mem_filter.mpr ⟨hz, hwz⟩)
    · have hall : ∀ z ∈ S, z ≤ m ∨ M ≤ z := by
        intro z hz
        by_contra h
        push Not at h
        exact hMid ⟨z, Finset.mem_filter.mpr ⟨hz, h.1, h.2⟩⟩
      have hdiv : (M - m) / ((k + 1 : ℕ) : ℝ) ≤ M - m := by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        exact div_le_self (by linarith) hk1
      exact ⟨m, hm, M, hM, hmM, hdiv, hall⟩

/-- Independent frozen statement for the L2 reset-contraction theorem of
TWO_SAMPLES.md (W6 §4) and JET_STOP.md (Z2 Part C). Uses only standard
Lean/Mathlib primitives and no custom definitions. -/
theorem resetContraction (s L : ℕ) (hs : 1 ≤ s)
    (blk : Fin L → Fin s → ℕ)
    (mark : Fin L → Finset (Fin s))
    (hconn : ∀ i j : Fin s,
      Relation.ReflTransGen (fun a b : Fin s => ∃ k : Fin L, blk k a = blk k b) i j)
    (hmark : ∃ k : Fin L, ∃ i : Fin s, i ∈ mark k)
    (x : Fin s → ℝ) :
    ∑ i : Fin s,
      ((List.finRange L).foldl
        (fun (v : Fin s → ℝ) (k : Fin L) (i : Fin s) =>
          if i ∈ mark k then 0
          else (∑ j ∈ Finset.univ.filter (fun j => blk k j = blk k i), v j) /
            ((Finset.univ.filter (fun j => blk k j = blk k i)).card : ℝ))
        x i) ^ 2 ≤
    (1 - 1 / (2 * (s : ℝ) ^ 3)) * ∑ i : Fin s, (x i) ^ 2 := by
  change ∑ i : Fin s, ((List.finRange L).foldl (step blk mark) x i) ^ 2 ≤ _
  by_cases hzero : ∀ i : Fin s, x i = 0
  · have hx0 : ∑ i : Fin s, (x i) ^ 2 = 0 := by
      simp [hzero]
    have hle := foldl_norm_sq_le blk mark (List.finRange L) x
    rw [hx0, mul_zero]
    exact hle.trans_eq hx0
  · push Not at hzero
    obtain ⟨i_nz, hi_nz⟩ := hzero
    let S : Finset ℝ := insert (0 : ℝ) (Finset.univ.image x)
    have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
    have hxS : ∀ i : Fin s, x i ∈ S := fun i =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ i))
    have hSne : S.Nonempty := ⟨0, h0S⟩
    obtain ⟨m, hmS, hm_le⟩ := finset_exists_min S hSne
    obtain ⟨M, hMS, hle_M⟩ := finset_exists_max S hSne
    have hm0 : m ≤ 0 := hm_le 0 h0S
    have h0M : 0 ≤ M := hle_M 0 h0S
    have hmM : m < M := by
      have hle : m ≤ M := hm_le M hMS
      by_contra hge
      have heq : m = M := le_antisymm hle (not_lt.mp hge)
      have h1 := hm_le (x i_nz) (hxS i_nz)
      have h2 := hle_M (x i_nz) (hxS i_nz)
      exact hi_nz (by linarith)
    have hScard : S.card ≤ s + 1 := by
      calc S.card ≤ (Finset.univ.image x).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin s)).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ = s + 1 := by simp
    obtain ⟨a, haS, b, hbS, hab, hgap, hall⟩ := exists_large_gap s hs S m M hmS hMS hmM hScard
    have h0_side : 0 ≤ a ∨ b ≤ 0 := hall 0 h0S
    have hx_side : ∀ i : Fin s, x i ≤ a ∨ b ≤ x i := fun i => hall (x i) (hxS i)
    rcases foldl_drop_or_preserve blk mark (List.finRange L) x hab h0_side hx_side with
      hdrop | ⟨hsame, hmk⟩
    · have hnorm_le : ∑ i : Fin s, (x i) ^ 2 ≤ (s : ℝ) * (M - m) ^ 2 := by
        calc ∑ i : Fin s, (x i) ^ 2
            ≤ ∑ _i : Fin s, (M - m) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hmi := hm_le (x i) (hxS i)
              have hiM := hle_M (x i) (hxS i)
              nlinarith
          _ = (s : ℝ) * (M - m) ^ 2 := by simp
      have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hgap_sq : (M - m) ^ 2 / (2 * (s : ℝ) ^ 2) ≤ (b - a) ^ 2 / 2 := by
        have h1 : 0 ≤ (M - m) / (s : ℝ) := div_nonneg (by linarith) hspos.le
        have h2 : ((M - m) / (s : ℝ)) ^ 2 ≤ (b - a) ^ 2 :=
          pow_le_pow_left₀ h1 hgap 2
        rw [div_pow] at h2
        have h3 : (M - m) ^ 2 / (s : ℝ) ^ 2 / 2 = (M - m) ^ 2 / (2 * (s : ℝ) ^ 2) := by
          rw [div_div, mul_comm]
        linarith
      have hfrac : (1 / (2 * (s : ℝ) ^ 3)) * ∑ i : Fin s, (x i) ^ 2 ≤ (b - a) ^ 2 / 2 := by
        have h1 : (1 / (2 * (s : ℝ) ^ 3)) * ∑ i : Fin s, (x i) ^ 2 ≤
            (1 / (2 * (s : ℝ) ^ 3)) * ((s : ℝ) * (M - m) ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
        have h2 : (1 / (2 * (s : ℝ) ^ 3)) * ((s : ℝ) * (M - m) ^ 2) =
            (M - m) ^ 2 / (2 * (s : ℝ) ^ 2) := by
          have hd3 : (2 * (s : ℝ) ^ 3) ≠ 0 := by positivity
          have hd2 : (2 * (s : ℝ) ^ 2) ≠ 0 := by positivity
          apply mul_right_cancel₀ hd3
          calc (1 / (2 * (s : ℝ) ^ 3)) * ((s : ℝ) * (M - m) ^ 2) * (2 * (s : ℝ) ^ 3)
              = (1 / (2 * (s : ℝ) ^ 3) * (2 * (s : ℝ) ^ 3)) * ((s : ℝ) * (M - m) ^ 2) := by
                nlinarith
            _ = (s : ℝ) * (M - m) ^ 2 := by rw [div_mul_cancel₀ _ hd3, one_mul]
            _ = (M - m) ^ 2 / (2 * (s : ℝ) ^ 2) * (2 * (s : ℝ) ^ 2) * (s : ℝ) := by
                rw [div_mul_cancel₀ _ hd2]; nlinarith
            _ = (M - m) ^ 2 / (2 * (s : ℝ) ^ 2) * (2 * (s : ℝ) ^ 3) := by
                have hp : (2 * (s : ℝ) ^ 2) * (s : ℝ) = 2 * (s : ℝ) ^ 3 := by
                  rw [pow_succ]; nlinarith
                rw [mul_assoc, hp]
        linarith
      linarith
    · exfalso
      have hconn_same : ∀ i j : Fin s, x i ≤ a ↔ x j ≤ a := by
        intro i j
        have hrel := hconn i j
        induction hrel with
        | refl => exact Iff.rfl
        | tail _ hstep ih =>
          obtain ⟨k, hblk⟩ := hstep
          exact ih.trans (hsame k (List.mem_finRange k) _ _ hblk)
      obtain ⟨k0, i0, hi0⟩ := hmark
      have hi0_zero : x i0 ≤ a ↔ 0 ≤ a := hmk k0 (List.mem_finRange k0) i0 hi0
      have hall_same : ∀ z ∈ S, z ≤ a ↔ 0 ≤ a := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hmem
        · exact Iff.rfl
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
          exact (hconn_same i i0).trans hi0_zero
      have h1 : 0 ≤ a := (hall_same a haS).mp le_rfl
      have h2 : b ≤ a := (hall_same b hbS).mpr h1
      linarith

end Audit239
