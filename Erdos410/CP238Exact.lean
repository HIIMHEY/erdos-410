module

public import Erdos410.CP238Variety

@[expose] public section

/-!
# Simultaneous pole control

The filtration is taken on the space of polynomials itself, pulling all
valuation conditions back from the function field. This avoids picking
representatives in the quotient. Its rank bounds every exceptional step
at once, even though each step may have a different witnessing pole.
-/

noncomputable section
namespace Research410.CP238

open MvPolynomial

variable {r b L D : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
  {W : OrderedWord b L}

structure VarWordRep (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime]
    (W : OrderedWord b L) where
  poly : ∀ t, Fin (W.w t) → MvPolynomial (Fin r) ℂ
  deg : ∀ t i, (poly t i).totalDegree ≤ 1
  trans : ∀ t i, Transcendental ℂ (onVar P (poly t i))
  row : ∀ (t : Fin L) i, U (W.e t.castSucc i) (onVar P (poly t.castSucc i)) =
    ∏ j, onVar P (poly t.succ j) ^ W.m t i j

namespace VarWordRep

variable (R : VarWordRep P W)

def f (t : Fin (L+1)) (i : Fin (W.w t)) := onVar P (R.poly t i)

def total (v : CurveVal (Func P)) (t : Fin (L+1)) :=
  ∑ i, W.e t i * v.poleOrder (R.f t i)

def ExactAt (t : Fin L) : Prop :=
  ∀ (v : CurveVal (Func P)) i, W.e t.castSucc i * v.poleOrder (R.f t.castSucc i) =
    ∑ j, W.m t i j * v.poleOrder (R.f t.succ j)

def Exact : Prop := ∀ t, R.ExactAt t

def slice (lo hi : ℕ) (h : lo ≤ hi) (he : hi ≤ L) : VarWordRep P (W.slice lo hi h he) where
  poly t := R.poly ⟨lo + t.val, by omega⟩
  deg t := R.deg ⟨lo + t.val, by omega⟩
  trans t := R.trans ⟨lo + t.val, by omega⟩
  row t := R.row ⟨lo + t.val, by omega⟩

lemma slice_exact {lo hi : ℕ} (h : lo ≤ hi) (he : hi ≤ L)
    (hgood : ∀ t : Fin L, lo ≤ t.val → t.val < hi → R.ExactAt t) :
    (R.slice lo hi h he).Exact :=
  fun t => hgood ⟨lo + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)

lemma total_succ (v : CurveVal (Func P)) (t : Fin L) :
    R.total v t.succ = ∑ i, ∑ j, W.m t i j * v.poleOrder (R.f t.succ j) := by
  rw [Finset.sum_comm]
  unfold total
  exact Finset.sum_congr rfl (fun j _ => by rw [← Finset.sum_mul, W.col_sum t j])

lemma row_le (v : CurveVal (Func P)) (t : Fin L) (i : Fin (W.w t.castSucc)) :
    W.e t.castSucc i * v.poleOrder (R.f t.castSucc i) ≤
    ∑ j, W.m t i j * v.poleOrder (R.f t.succ j) := by
  rw [← v.poleOrder_U (W.e_pos _ i)]
  unfold f
  rw [R.row t i]
  exact (v.poleOrder_prod_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => v.poleOrder_pow _ _)

lemma total_step (v : CurveVal (Func P)) (t : Fin L) :
    R.total v t.castSucc ≤ R.total v t.succ := by
  rw [R.total_succ]
  exact Finset.sum_le_sum (fun i _ => R.row_le v t i)

lemma total_eq (v : CurveVal (Func P)) (h : R.Exact) (t : Fin (L+1)) :
    R.total v t = R.total v 0 := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    rw [← ih, R.total_succ]
    exact Finset.sum_congr rfl fun i _ => (h t v i).symm

def filtration (t : Fin (L+1)) : Submodule ℂ (totalDegreeLeSubmodule r b) where
  carrier := {p | ∀ v : CurveVal (Func P), v.poleOrder (onVar P p.val) ≤ R.total v t}
  zero_mem' := fun v => by simp
  add_mem' {p q} hp hq v := by
    rw [Submodule.coe_add, map_add]
    exact (v.poleOrder_add_le _ _).trans (max_le (hp v) (hq v))
  smul_mem' c p hp v := by
    rw [Submodule.coe_smul_of_tower, map_smul, Algebra.smul_def]
    refine (v.poleOrder_mul_le _ _).trans ?_
    rw [v.poleOrder_algebraMap_C, zero_add]
    exact hp v

lemma filtration_mono : Monotone R.filtration := by
  apply Fin.monotone_iff_le_succ.mpr
  exact fun t _ hp v => (hp v).trans (R.total_step v t)

lemma witness (v : CurveVal (Func P)) (t : Fin (L+1)) :
    ∃ p ∈ R.filtration t, v.poleOrder (onVar P p.val) = R.total v t := by
  classical
  let s := Finset.univ.filter (fun i => 0 < v.poleOrder (R.f t i))
  let g (i : Fin (W.w t)) := R.poly t i ^ W.e t i
  let F (i : Fin (W.w t)) := R.f t i ^ W.e t i
  have hdeg : (∏ i ∈ s, g i).totalDegree ≤ b := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, W.e t i := Finset.sum_le_sum fun i _ => by
        exact (MvPolynomial.totalDegree_pow _ _).trans
          (by simpa using Nat.mul_le_mul_left (W.e t i) (R.deg t i))
      _ ≤ ∑ i, W.e t i := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
      _ ≤ b := W.e_sum_le t
  let p : totalDegreeLeSubmodule r b := ⟨_, hdeg⟩
  have hp : onVar P p.val = ∏ i ∈ s, F i := by
    simp only [p, g, F, f, map_prod, map_pow]
  refine ⟨p, fun u => ?_, ?_⟩
  · rw [hp]
    refine (u.poleOrder_prod_le _ _).trans ?_
    simp only [F, u.poleOrder_pow]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  · have h1 : ∀ i ∈ s, 1 ≤ v.val (F i) := by
      intro i hi
      dsimp only [F]
      rw [map_pow]
      exact one_le_pow₀ ((v.poleOrder_pos_iff _).mp (Finset.mem_filter.mp hi).2).le
    have heq : ∀ a : Finset (Fin (W.w t)), a ⊆ s →
        v.poleOrder (∏ i ∈ a, F i) = ∑ i ∈ a, v.poleOrder (F i) := by
      intro a
      induction a using Finset.induction_on with
      | empty => simp
      | @insert i a hi ih =>
        intro ha
        have has : a ⊆ s := (Finset.insert_subset_iff.mp ha).2
        rw [Finset.prod_insert hi, Finset.sum_insert hi,
          v.poleOrder_mul_of_ge_one (h1 _ (Finset.insert_subset_iff.mp ha).1) (by
            rw [map_prod]
            exact Finset.one_le_prod' (fun j hj => h1 _ (has hj))), ih has]
    rw [hp, heq s (Finset.Subset.refl _)]
    simp only [F, v.poleOrder_pow]
    refine Finset.sum_subset (Finset.subset_univ s) fun i hi hn => ?_
    have hz : v.poleOrder (R.f t i) = 0 := Nat.eq_zero_of_not_pos (fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩))
    rw [hz, mul_zero]

lemma strict_step (t : Fin L) (h : ¬ R.ExactAt t) :
    R.filtration t.castSucc < R.filtration t.succ := by
  unfold ExactAt at h
  push Not at h
  obtain ⟨v, i, hi⟩ := h
  have hlt : R.total v t.castSucc < R.total v t.succ := by
    rw [R.total_succ]
    exact Finset.sum_lt_sum (fun j _ => R.row_le v t j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (R.row_le v t i) hi⟩
  obtain ⟨p, hp, he⟩ := R.witness v t.succ
  exact lt_of_le_not_ge (R.filtration_mono (Fin.castSucc_le_succ t))
    fun hh => hlt.not_ge (he.symm.le.trans (hh hp v))

/-- All exceptions are covered by one set of bounded cardinality. -/
theorem simultaneous_exact_cuts :
    ∃ s : Finset (Fin L), s.card ≤ Nat.choose (r + b) b ∧
      ∀ t, t ∉ s → R.ExactAt t := by
  classical
  let s := Finset.univ.filter (fun t => ¬ R.ExactAt t)
  refine ⟨s, ?_, fun t ht => Classical.byContradiction fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  obtain ⟨hfinite, hr⟩ := finrank_totalDegreeLeSubmodule r b
  let n := fun t => Module.finrank ℂ (R.filtration t)
  have hmon : Monotone n := fun _ _ h => Submodule.finrank_mono (R.filtration_mono h)
  have hlt : ∀ t ∈ s, n t.castSucc < n t.succ := fun t ht =>
    Submodule.finrank_lt_finrank_of_lt (R.strict_step t (Finset.mem_filter.mp ht).2)
  have hlt' : ∀ i ∈ s, ∀ j : Fin L, i < j → n i.castSucc < n j.castSucc :=
    fun i hi _ hij => (hlt i hi).trans_le (hmon hij)
  have hc : s.card ≤ (Finset.range (Nat.choose (r + b) b)).card := by
    refine Finset.card_le_card_of_injOn (fun t => n t.castSucc) ?_ ?_
    · intro t ht
      exact Finset.mem_range.mpr ((hlt t ht).trans_le
        ((Submodule.finrank_le _).trans_eq hr))
    · intro i hi j hj he
      rcases lt_trichotomy i j with h | h | h
      · exact ((hlt' i hi j h).ne he).elim
      · exact h
      · exact ((hlt' j hj i h).ne he.symm).elim
  rwa [Finset.card_range] at hc


/-- Choose one valuation per last prime, summing the pole orders. -/
theorem exact_interval_weights (h : R.Exact) (hd : varDeg P ≤ D) :
    ∃ wt : ∀ t, Fin (W.w t) → ℕ, (∀ t i, 1 ≤ wt t i) ∧
      (∀ (t : Fin L) i, W.e t.castSucc i * wt t.castSucc i =
        ∑ j, W.m t i j * wt t.succ j) ∧
      ∑ i, W.e 0 i * wt 0 i ≤ b ^ 2 * D := by
  classical
  let T := Fin.last L
  have hex : ∀ j : Fin (W.w T), ∃ v : CurveVal (Func P),
      0 < v.poleOrder (R.f T j) ∧ ∀ t i, v.poleOrder (R.f t i) ≤ D := by
    intro j
    let g := fun _ : Fin 1 => R.poly T j
    have hi : AlgebraicIndependent ℂ (onVar P ∘ g) :=
      algebraicIndependent_unique_type_iff.mpr (R.trans T j)
    obtain ⟨v, hv, _, hv'⟩ := exists_pole_val_avoiding g (fun _ => R.deg T j) hi 0
    exact ⟨v, hv, fun t i => (hv' _ (R.deg t i)).trans hd⟩
  choose v hv hv' using hex
  let wt := fun t (i : Fin (W.w t)) => ∑ j, (v j).poleOrder (R.f t i)
  have he : ∀ (t : Fin L) i, W.e t.castSucc i * wt t.castSucc i =
      ∑ j, W.m t i j * wt t.succ j := by
    intro t i
    simp only [wt, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => h t (v j) i
  refine ⟨wt, ?_, he, ?_⟩
  · intro t
    induction t using Fin.reverseInduction with
    | last =>
      intro i
      exact (hv i).trans_le (Finset.single_le_sum (f := fun j => (v j).poleOrder (R.f T i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    | cast t ih =>
      intro i
      obtain ⟨j, hj⟩ := W.row_nonempty t i
      have hpos : 0 < W.e t.castSucc i * wt t.castSucc i := by
        rw [he]
        exact (Nat.mul_pos hj (ih j)).trans_le (Finset.single_le_sum
          (f := fun k => W.m t i k * wt t.succ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      exact Nat.pos_of_ne_zero fun hz => hpos.ne' (by rw [hz, mul_zero])
  · have hb : ∀ i, wt 0 i ≤ b * D := by
      intro i
      calc
        _ ≤ ∑ _ : Fin (W.w T), D := Finset.sum_le_sum fun j _ => hv' j _ _
        _ = W.w T * D := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (W.w_le _)
    calc
      _ ≤ ∑ i, W.e 0 i * (b * D) := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hb i)
      _ = (∑ i, W.e 0 i) * (b * D) := (Finset.sum_mul ..).symm
      _ ≤ b * (b * D) := Nat.mul_le_mul_right _ (W.e_sum_le _)
      _ = _ := by rw [sq, Nat.mul_assoc]


lemma exactness_descends_projection {s : ℕ} {Q : Ideal (MvPolynomial (Fin s) ℂ)}
    [Q.IsPrime] (R' : VarWordRep Q W) (ι : Func Q →ₐ[ℂ] Func P)
    (he : ∀ t i, ι (R'.f t i) = R.f t i) (h : R.Exact) : R'.Exact := by
  intro t v i
  obtain ⟨w, m, hm, _, hw⟩ := exists_curveVal_extend_scaled ι v (var_finitely_generated P)
  have h' := h t w i
  have hr : ∀ t i, w.poleOrder (R.f t i) = m * v.poleOrder (R'.f t i) := by
    intro t i
    rw [← he, hw]
  apply Nat.eq_of_mul_eq_mul_left hm
  rw [Finset.mul_sum, Nat.mul_left_comm]
  simp only [hr] at h'
  exact h'.trans (Finset.sum_congr rfl fun _ _ => Nat.mul_left_comm _ _ _)

def FullFuture (W : OrderedWord b L) (x : W.Vertex) : Prop :=
  ∀ j : Fin (W.w (Fin.last L)), W.Reaches x ⟨Fin.last L, j⟩

lemma pole_reaches (h : R.Exact) (v : CurveVal (Func P)) {x y : W.Vertex}
    (hxy : W.Reaches x y) (hy : 0 < v.poleOrder (R.f y.1 y.2)) :
    0 < v.poleOrder (R.f x.1 x.2) := by
  induction hxy with
  | refl => exact hy
  | @tail y z _ edge ih =>
    apply ih
    obtain ⟨t, i, j, rfl, rfl, hm⟩ := edge
    have hpos : 0 < W.e t.castSucc i * v.poleOrder (R.f t.castSucc i) := by
      rw [h t v i]
      exact (Nat.mul_pos hm hy).trans_le (Finset.single_le_sum
        (f := fun k => W.m t i k * v.poleOrder (R.f t.succ k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    exact Nat.pos_of_ne_zero fun hz => hpos.ne' (by rw [hz, mul_zero])

theorem exact_positive_total_forces_poles (h : R.Exact) (v : CurveVal (Func P))
    {t : Fin (L+1)} (ht : 0 < R.total v t) {x : W.Vertex} (hx : FullFuture W x) :
    0 < v.poleOrder (R.f x.1 x.2) := by
  rw [R.total_eq v h t, ← R.total_eq v h (Fin.last L)] at ht
  by_contra! h0
  apply ht.not_ge
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro j _
  have hn : ¬ 0 < v.poleOrder (R.f (Fin.last L) j) :=
    fun hj => h0.not_gt (R.pole_reaches h v (hx j) hj)
  rw [Nat.eq_zero_of_not_pos hn, mul_zero]

lemma no_independent_pair (h : R.Exact) (a : Fin 2 → W.Vertex)
    (ha : ∀ i, FullFuture W (a i)) :
    ¬ AlgebraicIndependent ℂ (fun i => R.f (a i).1 (a i).2) := by
  intro hi
  let g := fun i => R.poly (a i).1 (a i).2
  obtain ⟨v, hv, hu, _⟩ :=
    exists_pole_val_avoiding (P := P) g (fun i => R.deg _ _) hi 0
  have ht : 0 < R.total v (a 0).1 :=
    (Nat.mul_pos (W.e_pos _ (a 0).2) hv).trans_le (Finset.single_le_sum
      (f := fun j => W.e (a 0).1 j * v.poleOrder (R.f (a 0).1 j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hp := R.exact_positive_total_forces_poles h v ht (ha 1)
  exact ((v.poleOrder_pos_iff _).mp hp).ne' (hu 1 (by decide))

end VarWordRep
end Research410.CP238
