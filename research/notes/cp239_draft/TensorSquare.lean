import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Audit239

/-! Standalone proof of the column-stochastic tensor-square diagonal-loss inequality
of PAIR.md (P1) and its mixing contraction of MIXING.md (P2).
No prior cp238/cp239 proof modules are imported. -/

private lemma sum_const_mul {α : Type*} [DecidableEq α] (s : Finset α) (c : ℝ) (f : α → ℝ) :
    ∑ i ∈ s, c * f i = c * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, mul_add]

private lemma sum_mul_const {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) (c : ℝ) :
    ∑ i ∈ s, f i * c = (∑ i ∈ s, f i) * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_mul]

private lemma sum_sq_ge_sq_sum {n : ℕ} (w : Fin n → ℝ) :
    (∑ i : Fin n, w i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (w i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (w i - w j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (w i - w j) ^ 2 =
      2 * (n : ℝ) * (∑ i : Fin n, (w i) ^ 2) - 2 * (∑ i : Fin n, w i) ^ 2 := by
    have hpt : ∀ i j : Fin n, (w i - w j) ^ 2 = (w i) ^ 2 + (w j) ^ 2 - 2 * (w i * w j) := by
      intro i j; ring
    have h1 : ∑ i : Fin n, ∑ j : Fin n, (w i - w j) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ((w i) ^ 2 + (w j) ^ 2 - 2 * (w i * w j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
    rw [h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∑ i : Fin n, ∑ j : Fin n, 2 * (w i * w j) = 2 * (∑ i : Fin n, w i) ^ 2 := by
      calc ∑ i : Fin n, ∑ j : Fin n, 2 * (w i * w j)
          = ∑ i : Fin n, (2 * w i) * ∑ j : Fin n, w j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← sum_const_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin n, 2 * w i) * ∑ j : Fin n, w j := sum_mul_const _ _ _
        _ = 2 * (∑ i : Fin n, w i) ^ 2 := by
            rw [sum_const_mul]; ring
    rw [h2, sum_const_mul]
    ring
  linarith

private lemma diag_loss_bound {n m : ℕ}
    (A : Fin n → Fin m → ℝ)
    (hA_col : ∀ j : Fin m, ∑ i : Fin n, A i j = 1)
    (Bs : Fin n → Fin n → ℝ) (Bt : Fin m → Fin m → ℝ)
    (hBs_diag : ∀ i : Fin n, Bs i i = 0)
    (hle : ∀ i1 i2 : Fin n,
      Bs i1 i2 ≤ ∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i2 k) :
    ∑ i1 : Fin n, ∑ i2 : Fin n, Bs i1 i2 ≤
      ∑ j : Fin m, ∑ k : Fin m, Bt j k * (1 - ∑ i : Fin n, A i j * A i k) := by
  have hstep : ∀ i1 : Fin n,
      ∑ i2 : Fin n, Bs i1 i2 ≤
        (∑ i2 : Fin n, ∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i2 k) -
        (∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i1 k) := by
    intro i1
    have h1 := Finset.add_sum_erase Finset.univ (fun i2 => Bs i1 i2) (Finset.mem_univ i1)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun i2 => ∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i2 k) (Finset.mem_univ i1)
    have hrest : ∑ i2 ∈ Finset.univ.erase i1, Bs i1 i2 ≤
        ∑ i2 ∈ Finset.univ.erase i1, ∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i2 k :=
      Finset.sum_le_sum fun i2 _ => hle i1 i2
    rw [hBs_diag i1, zero_add] at h1
    linarith
  have htot : ∑ i1 : Fin n, ∑ i2 : Fin n, Bs i1 i2 ≤
      (∑ i1 : Fin n, ∑ i2 : Fin n, ∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i2 k) -
      (∑ i1 : Fin n, ∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i1 k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i1 _ => hstep i1
  have hfirst : (∑ i1 : Fin n, ∑ i2 : Fin n, ∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i2 k) =
      ∑ j : Fin m, ∑ k : Fin m, Bt j k := by
    calc ∑ i1 : Fin n, ∑ i2 : Fin n, ∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i2 k
        = ∑ i1 : Fin n, ∑ j : Fin m, ∑ i2 : Fin n, ∑ k : Fin m, A i1 j * Bt j k * A i2 k := by
          refine Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
      _ = ∑ j : Fin m, ∑ i1 : Fin n, ∑ i2 : Fin n, ∑ k : Fin m, A i1 j * Bt j k * A i2 k :=
          Finset.sum_comm
      _ = ∑ j : Fin m, ∑ i1 : Fin n, ∑ k : Fin m, ∑ i2 : Fin n, A i1 j * Bt j k * A i2 k := by
          refine Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin m, ∑ i1 : Fin n, ∑ i2 : Fin n, A i1 j * Bt j k * A i2 k := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin m, Bt j k := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hinner : ∀ i1 : Fin n,
              ∑ i2 : Fin n, A i1 j * Bt j k * A i2 k = A i1 j * Bt j k := by
            intro i1
            rw [sum_const_mul, hA_col k, mul_one]
          rw [Finset.sum_congr rfl fun i1 _ => hinner i1, sum_mul_const, hA_col j, one_mul]
  have hsecond : (∑ i1 : Fin n, ∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i1 k) =
      ∑ j : Fin m, ∑ k : Fin m, Bt j k * (∑ i : Fin n, A i j * A i k) := by
    calc ∑ i1 : Fin n, ∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i1 k
        = ∑ j : Fin m, ∑ i1 : Fin n, ∑ k : Fin m, A i1 j * Bt j k * A i1 k := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin m, ∑ i1 : Fin n, A i1 j * Bt j k * A i1 k := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin m, Bt j k * (∑ i : Fin n, A i j * A i k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← sum_const_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
  have hrhs : (∑ j : Fin m, ∑ k : Fin m, Bt j k) -
      (∑ j : Fin m, ∑ k : Fin m, Bt j k * (∑ i : Fin n, A i j * A i k)) =
      ∑ j : Fin m, ∑ k : Fin m, Bt j k * (1 - ∑ i : Fin n, A i j * A i k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- Independent frozen statement for the column-stochastic tensor-square diagonal-loss
inequality of PAIR.md (P1) and its mixing contraction of MIXING.md (P2).
Uses only standard Lean/Mathlib primitives and no custom definitions. -/
theorem tensorSquareContraction (n m : ℕ) (hn : 1 ≤ n)
    (A : Fin n → Fin m → ℝ)
    (hA_nonneg : ∀ i j, 0 ≤ A i j)
    (hA_col : ∀ j : Fin m, ∑ i : Fin n, A i j = 1)
    (Bs : Fin n → Fin n → ℝ) (Bt : Fin m → Fin m → ℝ)
    (hBs_diag : ∀ i : Fin n, Bs i i = 0)
    (hBt_nonneg : ∀ j k : Fin m, 0 ≤ Bt j k)
    (hle : ∀ i1 i2 : Fin n,
      Bs i1 i2 ≤ ∑ j : Fin m, ∑ k : Fin m, A i1 j * Bt j k * A i2 k) :
    (∑ i1 : Fin n, ∑ i2 : Fin n, Bs i1 i2 ≤
      ∑ j : Fin m, ∑ k : Fin m, Bt j k * (1 - ∑ i : Fin n, A i j * A i k)) ∧
    (∀ (w : Fin n → ℝ) (c : ℝ), 0 ≤ c → (∀ i, 0 ≤ w i) → (∑ i : Fin n, w i = 1) →
      (∀ i j, c * w i ≤ A i j) →
      ∑ i1 : Fin n, ∑ i2 : Fin n, Bs i1 i2 ≤
        (1 - c ^ 2 / (n : ℝ)) * ∑ j : Fin m, ∑ k : Fin m, Bt j k) := by
  have _ := hA_nonneg
  have hP := diag_loss_bound A hA_col Bs Bt hBs_diag hle
  refine ⟨hP, fun w c hc hw hsum hdom => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_sq : 1 / (n : ℝ) ≤ ∑ i : Fin n, (w i) ^ 2 := by
    have hcs := sum_sq_ge_sq_sum w
    rw [hsum, one_pow] at hcs
    rw [div_le_iff₀ hn_pos]
    linarith
  have hcol_inner : ∀ j k : Fin m, c ^ 2 / (n : ℝ) ≤ ∑ i : Fin n, A i j * A i k := by
    intro j k
    have h1 : ∑ i : Fin n, (c * w i) * (c * w i) ≤ ∑ i : Fin n, A i j * A i k := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul (hdom i j) (hdom i k) (mul_nonneg hc (hw i)) (hA_nonneg i j)
    have h2 : ∑ i : Fin n, (c * w i) * (c * w i) = c ^ 2 * ∑ i : Fin n, (w i) ^ 2 := by
      rw [← sum_const_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h3 : c ^ 2 * (1 / (n : ℝ)) ≤ c ^ 2 * ∑ i : Fin n, (w i) ^ 2 :=
      mul_le_mul_of_nonneg_left hw_sq (sq_nonneg c)
    have h4 : c ^ 2 * (1 / (n : ℝ)) = c ^ 2 / (n : ℝ) := by ring
    linarith
  have hsum_le : ∑ j : Fin m, ∑ k : Fin m, Bt j k * (1 - ∑ i : Fin n, A i j * A i k) ≤
      (1 - c ^ 2 / (n : ℝ)) * ∑ j : Fin m, ∑ k : Fin m, Bt j k := by
    rw [← sum_const_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sum_const_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hi := hcol_inner j k
    have hbt := hBt_nonneg j k
    nlinarith
  exact hP.trans hsum_le

end Audit239
