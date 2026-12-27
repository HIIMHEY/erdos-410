module

public import Mathlib
public import Erdos410.CP238Transfers

@[expose] public section

/-!
# CP238 §5: Block averaging contraction, primorial sieve, spacing lemma, and weighted length bound

Formalizes Section 5 of `SUPERPOLYNOMIAL.md`:
- Block-averaging matrices `avgMat` and backward products `avgProd` on `Fin s`.
- Variance contraction across connected strings of partitions and row-distance 1-norm bound
  `row_dist_contraction` (reused in §6 over `G = ℚ̄ˣ / μ_∞`).
- Uniform primorial sieve bound on primes in arbitrary real intervals.
- The `spacing_lemma` by induction on `s` using `F(Y) = ∑_{i < j} |Y_i - Y_j|`.
- The double induction on `(s, k)` with `D(s, k) = D(s, k-1) + D(s-1, k) + 2` and two contractions,
  giving the weighted rough-word length bound.
-/

namespace Research410.CP238

open scoped Matrix

/-! ### Part 1: Block Averaging Matrices and Contraction -/

section Averaging

/-- The block of slot `u` under block-labeling `blk : Fin s → ℕ`. -/
def slotBlock {s : ℕ} (blk : Fin s → ℕ) (u : Fin s) : Finset (Fin s) :=
  Finset.univ.filter fun v => blk v = blk u

lemma mem_slotBlock_self {s : ℕ} (blk : Fin s → ℕ) (u : Fin s) : u ∈ slotBlock blk u := by
  simp [slotBlock]

lemma slotBlock_pos {s : ℕ} (blk : Fin s → ℕ) (u : Fin s) : 0 < (slotBlock blk u).card :=
  Finset.card_pos.mpr ⟨u, mem_slotBlock_self blk u⟩

lemma slotBlock_eq_of_eq {s : ℕ} (blk : Fin s → ℕ) {u v : Fin s} (h : blk v = blk u) :
    slotBlock blk v = slotBlock blk u := by
  ext w; simp [slotBlock, h]

/-- Block-averaging matrix `B` associated to a partition `blk : Fin s → ℕ`. -/
noncomputable def avgMat {s : ℕ} (blk : Fin s → ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun u v => if blk v = blk u then 1 / ((slotBlock blk u).card : ℝ) else 0

lemma avgMat_nonneg {s : ℕ} (blk : Fin s → ℕ) (u v : Fin s) : 0 ≤ avgMat blk u v := by
  unfold avgMat
  simp only [Matrix.of_apply]
  split_ifs <;> positivity

lemma avgMat_symm {s : ℕ} (blk : Fin s → ℕ) (u v : Fin s) : avgMat blk u v = avgMat blk v u := by
  unfold avgMat
  simp only [Matrix.of_apply]
  by_cases h : blk v = blk u
  · rw [if_pos h, if_pos h.symm, slotBlock_eq_of_eq blk h]
  · have h' : blk u ≠ blk v := Ne.symm h
    rw [if_neg h, if_neg h']

lemma avgMat_row_sum {s : ℕ} (blk : Fin s → ℕ) (u : Fin s) : ∑ v : Fin s, avgMat blk u v = 1 := by
  unfold avgMat
  simp only [Matrix.of_apply]
  rw [← Finset.sum_filter]
  change ∑ _v ∈ slotBlock blk u, (1 / ((slotBlock blk u).card : ℝ)) = 1
  rw [Finset.sum_const, nsmul_eq_mul]
  have hpos : ((slotBlock blk u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (slotBlock_pos blk u).ne'
  field_simp [hpos]

lemma avgMat_col_sum {s : ℕ} (blk : Fin s → ℕ) (v : Fin s) : ∑ u : Fin s, avgMat blk u v = 1 := by
  simpa only [avgMat_symm blk] using avgMat_row_sum blk v

/-- Block average of a vector `x : Fin s → ℝ`. -/
noncomputable def blockAvg {s : ℕ} (blk : Fin s → ℕ) (x : Fin s → ℝ) : Fin s → ℝ :=
  avgMat blk *ᵥ x

lemma blockAvg_apply {s : ℕ} (blk : Fin s → ℕ) (x : Fin s → ℝ) (u : Fin s) :
    blockAvg blk x u = (∑ v ∈ slotBlock blk u, x v) / ((slotBlock blk u).card : ℝ) := by
  unfold blockAvg Matrix.mulVec dotProduct avgMat
  simp only [Matrix.of_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  change ∑ v ∈ slotBlock blk u, (1 / ((slotBlock blk u).card : ℝ)) * x v = _
  rw [← Finset.mul_sum, one_div, div_eq_inv_mul]

lemma blockAvg_eq_of_eq {s : ℕ} (blk : Fin s → ℕ) (x : Fin s → ℝ) {u v : Fin s}
    (h : blk u = blk v) : blockAvg blk x u = blockAvg blk x v := by
  rw [blockAvg_apply, blockAvg_apply, slotBlock_eq_of_eq blk h]

lemma sum_blockAvg {s : ℕ} (blk : Fin s → ℕ) (x : Fin s → ℝ) :
    ∑ u : Fin s, blockAvg blk x u = ∑ u : Fin s, x u := by
  unfold blockAvg Matrix.mulVec dotProduct
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul, avgMat_col_sum, one_mul]

lemma blockAvg_le_of_le {s : ℕ} (blk : Fin s → ℕ) (x : Fin s → ℝ) (u : Fin s) (M : ℝ)
    (h : ∀ v ∈ slotBlock blk u, x v ≤ M) : blockAvg blk x u ≤ M := by
  rw [blockAvg_apply]
  have hpos : (0 : ℝ) < ((slotBlock blk u).card : ℝ) := Nat.cast_pos.mpr (slotBlock_pos blk u)
  rw [div_le_iff₀ hpos]
  calc
    ∑ v ∈ slotBlock blk u, x v ≤ ∑ _v ∈ slotBlock blk u, M := Finset.sum_le_sum h
    _ = M * ((slotBlock blk u).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma le_blockAvg_of_le {s : ℕ} (blk : Fin s → ℕ) (x : Fin s → ℝ) (u : Fin s) (m : ℝ)
    (h : ∀ v ∈ slotBlock blk u, m ≤ x v) : m ≤ blockAvg blk x u := by
  rw [blockAvg_apply]
  have hpos : (0 : ℝ) < ((slotBlock blk u).card : ℝ) := Nat.cast_pos.mpr (slotBlock_pos blk u)
  rw [le_div_iff₀ hpos]
  calc
    m * ((slotBlock blk u).card : ℝ) = ∑ _v ∈ slotBlock blk u, m := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ slotBlock blk u, x v := Finset.sum_le_sum h

/-- Sum of squared deviations from the mean (`s * Var(x)`). -/
noncomputable def sumSqVar {s : ℕ} (x : Fin s → ℝ) : ℝ :=
  ∑ u : Fin s, (x u - (∑ v : Fin s, x v) / (s : ℝ)) ^ 2

lemma sumSqVar_nonneg {s : ℕ} (x : Fin s → ℝ) : 0 ≤ sumSqVar x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Pythagorean identity for block averaging:
`sumSqVar x = sumSqVar (blockAvg blk x) + ∑ u, (x u - blockAvg blk x u)^2`. -/
lemma sumSqVar_pythagoras {s : ℕ} (blk : Fin s → ℕ) (x : Fin s → ℝ) :
    sumSqVar x = sumSqVar (blockAvg blk x) + ∑ u : Fin s, (x u - blockAvg blk x u) ^ 2 := by
  unfold sumSqVar
  rw [sum_blockAvg]
  set μ : ℝ := (∑ v : Fin s, x v) / (s : ℝ)
  have hcross : ∑ u : Fin s, (blockAvg blk x u - μ) * (x u - blockAvg blk x u) = 0 := by
    have hinner : ∀ u : Fin s,
        (blockAvg blk x u - μ) * (x u - blockAvg blk x u) =
        ∑ v : Fin s, avgMat blk u v * ((blockAvg blk x u - μ) * (x u - blockAvg blk x u)) := by
      intro u
      rw [← Finset.sum_mul, avgMat_row_sum, one_mul]
    -- Group by block label `c ∈ Finset.univ.image blk`.
    rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := Finset.univ.image blk)
      (fun u _ => Finset.mem_image_of_mem blk (Finset.mem_univ u))]
    refine Finset.sum_eq_zero fun c hc => ?_
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hc
    have hfilt : Finset.univ.filter (fun u : Fin s => blk u = blk u₀) = slotBlock blk u₀ := rfl
    rw [hfilt]
    have hconst : ∀ u ∈ slotBlock blk u₀, blockAvg blk x u = blockAvg blk x u₀ := fun u hu =>
      blockAvg_eq_of_eq blk x (Finset.mem_filter.mp hu).2
    calc
      ∑ u ∈ slotBlock blk u₀, (blockAvg blk x u - μ) * (x u - blockAvg blk x u)
          = ∑ u ∈ slotBlock blk u₀, (blockAvg blk x u₀ - μ) * (x u - blockAvg blk x u₀) := by
            refine Finset.sum_congr rfl fun u hu => by rw [hconst u hu]
      _ = (blockAvg blk x u₀ - μ) * ∑ u ∈ slotBlock blk u₀, (x u - blockAvg blk x u₀) := by
            rw [← Finset.mul_sum]
      _ = 0 := by
            suffices ∑ u ∈ slotBlock blk u₀, (x u - blockAvg blk x u₀) = 0 by rw [this, mul_zero]
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, blockAvg_apply]
            have hpos : ((slotBlock blk u₀).card : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (slotBlock_pos blk u₀).ne'
            field_simp [hpos]
            ring
  have hexp : ∀ u : Fin s,
      (x u - μ) ^ 2 = (blockAvg blk x u - μ) ^ 2 + (x u - blockAvg blk x u) ^ 2 +
        2 * ((blockAvg blk x u - μ) * (x u - blockAvg blk x u)) := fun u => by ring
  calc
    ∑ u : Fin s, (x u - μ) ^ 2
        = ∑ u : Fin s, ((blockAvg blk x u - μ) ^ 2 + (x u - blockAvg blk x u) ^ 2 +
            2 * ((blockAvg blk x u - μ) * (x u - blockAvg blk x u))) :=
          Finset.sum_congr rfl fun u _ => hexp u
    _ = (∑ u : Fin s, (blockAvg blk x u - μ) ^ 2) + (∑ u : Fin s, (x u - blockAvg blk x u) ^ 2) +
          2 * ∑ u : Fin s, (blockAvg blk x u - μ) * (x u - blockAvg blk x u) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∑ u : Fin s, (blockAvg blk x u - μ) ^ 2) + (∑ u : Fin s, (x u - blockAvg blk x u) ^ 2) := by
          rw [hcross, mul_zero, add_zero]

lemma sumSqVar_blockAvg_le {s : ℕ} (blk : Fin s → ℕ) (x : Fin s → ℝ) :
    sumSqVar (blockAvg blk x) ≤ sumSqVar x := by
  rw [sumSqVar_pythagoras blk x]
  have h0 : 0 ≤ ∑ u : Fin s, (x u - blockAvg blk x u) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Backward product `B_0 * B_1 * ... * B_{n-1}` of block-averaging matrices. -/
noncomputable def avgProd {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) : Matrix (Fin s) (Fin s) ℝ :=
  (List.finRange n).foldr (fun t M => avgMat (blks t) * M) 1

lemma avgProd_zero {s : ℕ} (blks : Fin 0 → (Fin s → ℕ)) : avgProd blks = 1 := rfl

lemma avgProd_succ {s n : ℕ} (blks : Fin (n + 1) → (Fin s → ℕ)) :
    avgProd blks = avgMat (blks 0) * avgProd (fun t : Fin n => blks t.succ) := by
  unfold avgProd
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]

lemma avgProd_nonneg {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) (u v : Fin s) :
    0 ≤ avgProd blks u v := by
  induction n generalizing u v with
  | zero =>
    rw [avgProd_zero]
    by_cases h : u = v <;> simp [Matrix.one_apply, h]
  | succ n ih =>
    rw [avgProd_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (avgMat_nonneg _ _ _) (ih _ _ _)

lemma avgProd_row_sum {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) (u : Fin s) :
    ∑ v : Fin s, avgProd blks u v = 1 := by
  induction n generalizing u with
  | zero =>
    rw [avgProd_zero]
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [avgProd_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ k : Fin s, ∑ v : Fin s, avgMat (blks 0) u k * avgProd (fun t : Fin n => blks t.succ) k v
          = ∑ k : Fin s, avgMat (blks 0) u k * ∑ v : Fin s, avgProd (fun t : Fin n => blks t.succ) k v :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k : Fin s, avgMat (blks 0) u k := by
            refine Finset.sum_congr rfl fun k _ => by rw [ih _ k, mul_one]
      _ = 1 := avgMat_row_sum _ _

lemma avgProd_col_sum {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) (v : Fin s) :
    ∑ u : Fin s, avgProd blks u v = 1 := by
  induction n generalizing v with
  | zero =>
    rw [avgProd_zero]
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [avgProd_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ k : Fin s, ∑ u : Fin s, avgMat (blks 0) u k * avgProd (fun t : Fin n => blks t.succ) k v
          = ∑ k : Fin s, (∑ u : Fin s, avgMat (blks 0) u k) * avgProd (fun t : Fin n => blks t.succ) k v :=
            Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ k : Fin s, avgProd (fun t : Fin n => blks t.succ) k v := by
            refine Finset.sum_congr rfl fun k _ => by rw [avgMat_col_sum, one_mul]
      _ = 1 := ih _ v

lemma sumSqVar_avgProd_le {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) (x : Fin s → ℝ) :
    sumSqVar (avgProd blks *ᵥ x) ≤ sumSqVar x := by
  induction n with
  | zero => simp [avgProd_zero]
  | succ n ih =>
    rw [avgProd_succ, ← Matrix.mulVec_mulVec]
    exact le_trans (sumSqVar_blockAvg_le (blks 0) _) (ih _ )

/-- Backward suffix vector `y_t = B_t B_{t+1} ... B_{n-1} x` at date `t ≤ n`. -/
noncomputable def avgTail {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) (x : Fin s → ℝ)
    (t : Fin (n + 1)) : Fin s → ℝ :=
  avgProd (fun k : Fin (n - t.1) => blks ⟨t.1 + k.1, by omega⟩) *ᵥ x

lemma avgTail_last {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) (x : Fin s → ℝ) :
    avgTail blks x (Fin.last n) = x := by
  unfold avgTail
  have h0 : n - (Fin.last n).1 = 0 := by simp
  have : ∀ (m : ℕ) (hm : m = 0) (f : Fin m → (Fin s → ℕ)), avgProd f *ᵥ x = x := by
    intro m hm f; subst hm; simp [avgProd_zero]
  exact this _ h0 _

lemma avgTail_zero {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) (x : Fin s → ℝ) :
    avgTail blks x 0 = avgProd blks *ᵥ x := by
  unfold avgTail
  have h1 : ∀ (m : ℕ) (hm : m = n) (f : Fin m → (Fin s → ℕ)),
      (∀ k : Fin m, f k = blks ⟨k.1, by omega⟩) → avgProd f = avgProd blks := by
    intro m hm f hf
    subst hm
    congr 1; funext k; exact hf k
  exact congrArg (· *ᵥ x) (h1 (n - 0) (Nat.sub_zero n) _ fun k => by congr 1; ext; simp)

lemma avgTail_castSucc {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) (x : Fin s → ℝ) (t : Fin n) :
    avgTail blks x t.castSucc = blockAvg (blks t) (avgTail blks x t.succ) := by
  unfold avgTail blockAvg
  have hlen : n - t.castSucc.1 = (n - t.succ.1) + 1 := by simp; omega
  have hstep : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂ + 1) (f₁ : Fin m₁ → (Fin s → ℕ)) (f₂ : Fin m₂ → (Fin s → ℕ)),
      f₁ ⟨0, by omega⟩ = blks t →
      (∀ k : Fin m₂, f₁ ⟨k.1 + 1, by omega⟩ = f₂ k) →
      avgProd f₁ *ᵥ x = avgMat (blks t) *ᵥ (avgProd f₂ *ᵥ x) := by
    intro m₁ m₂ hm f₁ f₂ h0 hrest
    subst hm
    rw [avgProd_succ, ← Matrix.mulVec_mulVec]
    have h0' : f₁ 0 = blks t := h0
    have hrest' : (fun k : Fin m₂ => f₁ k.succ) = f₂ := funext hrest
    rw [h0', hrest']
  refine hstep (n - t.castSucc.1) (n - t.succ.1) hlen _ _ ?_ ?_
  · congr 1
  · intro k; congr 1; ext; dsimp; omega

lemma sumSqVar_avgTail_antitone {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) (x : Fin s → ℝ) :
    Monotone (fun t : Fin (n + 1) => sumSqVar (avgTail blks x t)) := by
  refine Fin.monotone_iff_le_succ.mpr fun t => ?_
  rw [avgTail_castSucc]
  exact sumSqVar_blockAvg_le _ _

/-- Two slots are adjacent under `blks` if they share a block at some step. -/
def SlotAdj {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) (u v : Fin s) : Prop :=
  ∃ t : Fin n, blks t u = blks t v

/-- A string of partitions is connected on slots if the union of its block cliques is connected. -/
def SlotsConnected {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) : Prop :=
  ∀ u v : Fin s, Relation.ReflTransGen (SlotAdj blks) u v

/-- **Variance contraction (§5 Averaging):**
For `s ≥ 2` and a connected string of partitions `blks`, the backward averaging product
contracts `sumSqVar` by at least `1 - 1 / (2 * s^3)`. -/
theorem variance_contraction {s n : ℕ} (hs : 2 ≤ s) (blks : Fin n → (Fin s → ℕ))
    (hconn : SlotsConnected blks) (x : Fin s → ℝ) :
    sumSqVar (avgProd blks *ᵥ x) ≤ (1 - 1 / (2 * (s : ℝ) ^ 3)) * sumSqVar x := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let x_max := Finset.univ.sup' hne x
  let x_min := Finset.univ.inf' hne x
  let R := x_max - x_min
  by_cases hR0 : R ≤ 0
  · have hconst : ∀ u v : Fin s, x u = x v := by
      intro u v
      have hu1 : x_min ≤ x u := Finset.inf'_le x (Finset.mem_univ u)
      have hu2 : x u ≤ x_max := Finset.le_sup' x (Finset.mem_univ u)
      have hv1 : x_min ≤ x v := Finset.inf'_le x (Finset.mem_univ v)
      have hv2 : x v ≤ x_max := Finset.le_sup' x (Finset.mem_univ v)
      linarith
    have hvar0 : sumSqVar x = 0 := by
      unfold sumSqVar
      refine Finset.sum_eq_zero fun u _ => ?_
      have hsum : ∑ v : Fin s, x v = (s : ℝ) * x u := by
        rw [Finset.sum_congr rfl (fun v _ => hconst v u), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, mul_div_cancel_left₀ _ hs_pos.ne', sub_self, sq, mul_zero]
    have hle := sumSqVar_avgProd_le blks x
    have hnn := sumSqVar_nonneg (avgProd blks *ᵥ x)
    rw [hvar0] at hle ⊢
    linarith
  · push Not at hR0
    -- Find a gap of size at least `R / (s - 1)` separating the values of `x`.
    let vals : Finset ℝ := Finset.univ.image x
    have hvals_ne : vals.Nonempty := hne.image x
    let sorted : List ℝ := vals.sort (· ≤ ·)
    have hsorted_len : sorted.length = vals.card := Finset.length_sort _
    have hvals_le : vals.card ≤ s := by
      simpa using (Finset.card_image_le (f := x) (s := (Finset.univ : Finset (Fin s))))
    have hvals_ge2 : 2 ≤ vals.card := by
      obtain ⟨u_min, _, hu_min⟩ := Finset.exists_mem_eq_inf' hne x
      obtain ⟨u_max, _, hu_max⟩ := Finset.exists_mem_eq_sup' hne x
      have hne_val : x u_min ≠ x u_max := by linarith
      have hsub : ({x u_min, x u_max} : Finset ℝ) ⊆ vals := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem x (Finset.mem_univ _)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne_val] at hcard
      exact hcard
    -- Locate a threshold `α` with gap `g ≥ R / (s - 1)` such that no `x u` lies in `(α, α + g)`.
    have hex_gap : ∃ α g : ℝ, R / ((s - 1 : ℕ) : ℝ) ≤ g ∧
        (∃ u, x u ≤ α) ∧ (∃ v, α + g ≤ x v) ∧ (∀ w, x w ≤ α ∨ α + g ≤ x w) := by
      let m := sorted.length - 1
      have hm_pos : 0 < m := by omega
      have hget_mono : ∀ i j (hi : i < sorted.length) (hj : j < sorted.length),
          i ≤ j → sorted[i] ≤ sorted[j] := fun i j hi hj hij =>
        (Finset.pairwise_sort vals (· ≤ ·)).rel_get_of_le hij
      have hfirst : sorted[0]'(by omega) = x_min := by
        apply le_antisymm
        · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' hne x
          have hmem : x_min ∈ sorted := (Finset.mem_sort _).mpr (by
            dsimp [x_min]; rw [hu]; exact Finset.mem_image_of_mem x (Finset.mem_univ u))
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
          rw [← hget]
          exact hget_mono 0 i (by omega) hi (Nat.zero_le i)
        · have hmem : sorted[0]'(by omega) ∈ vals := (Finset.mem_sort _).mp (List.getElem_mem _)
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
          rw [← hu]
          exact Finset.inf'_le x (Finset.mem_univ u)
      have hlast : sorted[m]'(by omega) = x_max := by
        apply le_antisymm
        · have hmem : sorted[m]'(by omega) ∈ vals := (Finset.mem_sort _).mp (List.getElem_mem _)
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
          rw [← hu]
          exact Finset.le_sup' x (Finset.mem_univ u)
        · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' hne x
          have hmem : x_max ∈ sorted := (Finset.mem_sort _).mpr (by
            dsimp [x_max]; rw [hu]; exact Finset.mem_image_of_mem x (Finset.mem_univ u))
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
          rw [← hget]
          exact hget_mono i m hi (by omega) (by omega)
      have htele : ∑ i : Fin m, (sorted[i.1 + 1]'(by omega) - sorted[i.1]'(by omega)) = R := by
        have h : ∀ k : ℕ, (hk : k ≤ m) →
            ∑ i ∈ Finset.range k,
              (if hi : i < m then sorted[i + 1]'(by omega) - sorted[i]'(by omega) else 0) =
              sorted[k]'(by omega) - sorted[0]'(by omega) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            rw [Finset.sum_range_succ, ih (by omega)]
            have hkm : k < m := by omega
            simp only [hkm, ↓reduceDIte]
            ring
        have hm_eq := h m le_rfl
        rw [hlast, hfirst] at hm_eq
        dsimp [R]
        rw [← hm_eq, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => by simp [i.2]
      -- By pigeonhole, some gap is ≥ R / m ≥ R / (s - 1).
      have hex_i : ∃ i : Fin m, R / (m : ℝ) ≤ sorted[i.1 + 1]'(by omega) - sorted[i.1]'(by omega) := by
        by_contra h
        push Not at h
        have hsum_lt : ∑ i : Fin m, (sorted[i.1 + 1]'(by omega) - sorted[i.1]'(by omega)) <
            ∑ _i : Fin m, (R / (m : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun i _ => h i)
        rw [htele, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        rw [mul_div_cancel₀ _ hm_ne] at hsum_lt
        exact lt_irrefl R hsum_lt
      obtain ⟨i, hi⟩ := hex_i
      let α := sorted[i.1]'(by omega)
      let g := sorted[i.1 + 1]'(by omega) - sorted[i.1]'(by omega)
      have hm_le : (m : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m ≤ s - 1)
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hg_ge : R / ((s - 1 : ℕ) : ℝ) ≤ g :=
        le_trans (div_le_div_of_nonneg_left hR0.le hm_rpos hm_le) hi
      have hα_mem : α ∈ vals := (Finset.mem_sort _).mp (List.getElem_mem _)
      have hβ_mem : α + g ∈ vals := by
        have : α + g = sorted[i.1 + 1]'(by omega) := by dsimp [α, g]; ring
        rw [this]
        exact (Finset.mem_sort _).mp (List.getElem_mem _)
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hα_mem
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hβ_mem
      refine ⟨α, g, hg_ge, ⟨u, hu.le⟩, ⟨v, hv.ge⟩, fun w => ?_⟩
      have hw_mem : x w ∈ sorted := (Finset.mem_sort _).mpr (Finset.mem_image_of_mem x (Finset.mem_univ w))
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hw_mem
      rw [← hget]
      by_cases hji : j ≤ i.1
      · left; exact hget_mono j i.1 hj (by omega) hji
      · right
        have : α + g = sorted[i.1 + 1]'(by omega) := by dsimp [α, g]; ring
        rw [this]
        exact hget_mono (i.1 + 1) j (by omega) hj (by omega)
    obtain ⟨α, g, hg_ge, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hsplit⟩ := hex_gap
    let A : Finset (Fin s) := Finset.univ.filter fun u => x u ≤ α
    let B : Finset (Fin s) := Finset.univ.filter fun u => α + g ≤ x u
    have hA_ne : A.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
    have hB_ne : B.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
    have hg_pos : 0 < g := lt_of_lt_of_le (div_pos hR0 (Nat.cast_pos.mpr (by omega))) hg_ge
    -- Find a step where some block crosses between `A` and `B`.
    let crossSet : Finset (Fin n) := Finset.univ.filter fun t =>
      ∃ u ∈ A, ∃ v ∈ B, blks t u = blks t v
    have hcross_ne : crossSet.Nonempty := by
      have hpath : Relation.ReflTransGen (SlotAdj blks) u₀ v₀ := hconn u₀ v₀
      have hex_edge : ∃ a c : Fin s, SlotAdj blks a c ∧ a ∈ A ∧ c ∉ A := by
        have hv₀_not : v₀ ∉ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; linarith
        suffices ∀ {y z : Fin s}, Relation.ReflTransGen (SlotAdj blks) y z → y ∈ A → z ∉ A →
            ∃ a c : Fin s, SlotAdj blks a c ∧ a ∈ A ∧ c ∉ A from
          this hpath (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩) hv₀_not
        intro y z hr hy hz
        induction hr with
        | refl => exact absurd hy hz
        | @tail w₁ w₂ _ hstep ih =>
          by_cases hw₁ : w₁ ∈ A
          · exact ⟨w₁, w₂, hstep, hw₁, hz⟩
          · exact ih hw₁
      obtain ⟨a, c, ⟨t, ht⟩, ha, hc⟩ := hex_edge
      have hcB : c ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hsplit c with h | h
        · exfalso; exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · exact h
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, c, hcB, ht⟩⟩
    -- Take the LAST crossing step `t_last`.
    let t_last : Fin n := crossSet.max' hcross_ne
    have ht_mem : t_last ∈ crossSet := Finset.max'_mem crossSet hcross_ne
    obtain ⟨u_c, hu_cA, v_c, hv_cB, hblk_eq⟩ := (Finset.mem_filter.mp ht_mem).2
    -- Prove by backward induction from `n` down to `t_last + 1` that `A` stays `≤ α` and `B` stays `≥ α + g`.
    have hstay : ∀ k : ℕ, (hk : t_last.1 + 1 + k ≤ n) →
        (∀ u ∈ A, avgTail blks x ⟨n - k, by omega⟩ u ≤ α) ∧
        (∀ v ∈ B, α + g ≤ avgTail blks x ⟨n - k, by omega⟩ v) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hfn : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
        rw [hfn, avgTail_last]
        exact ⟨fun u hu => (Finset.mem_filter.mp hu).2, fun v hv => (Finset.mem_filter.mp hv).2⟩
      | succ k ih =>
        intro hk
        obtain ⟨ihA, ihB⟩ := ih (by omega)
        let t : Fin n := ⟨n - (k + 1), by omega⟩
        have ht_gt : t_last < t := by
          rw [Fin.lt_def]; dsimp [t]; omega
        have ht_not : t ∉ crossSet := fun hm =>
          not_le_of_gt ht_gt (Finset.le_max' crossSet t hm)
        have hno_cross : ∀ u ∈ A, ∀ v ∈ B, blks t u ≠ blks t v := by
          intro u hu v hv heq
          exact ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, v, hv, heq⟩)
        have hsucc_eq : t.succ = ⟨n - k, by omega⟩ := by ext; simp [t]; omega
        have hcast_eq : t.castSucc = ⟨n - (k + 1), by omega⟩ := by ext; simp [t]
        rw [← hcast_eq, avgTail_castSucc, hsucc_eq]
        refine ⟨fun u hu => blockAvg_le_of_le (blks t) _ u α fun w hw => ?_,
                fun v hv => le_blockAvg_of_le (blks t) _ v (α + g) fun w hw => ?_⟩
        · have hwA : w ∈ A := by
            rcases hsplit w with h | h
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            · exfalso
              exact hno_cross u hu w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                (Finset.mem_filter.mp hw).2.symm
          exact ihA w hwA
        · have hwB : w ∈ B := by
            rcases hsplit w with h | h
            · exfalso
              exact hno_cross w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) v hv
                (Finset.mem_filter.mp hw).2
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          exact ihB w hwB
    have hstay_last := hstay (n - (t_last.1 + 1)) (by omega)
    have ht_succ_eq : (⟨n - (n - (t_last.1 + 1)), by omega⟩ : Fin (n + 1)) = t_last.succ := by
      ext; simp; omega
    rw [ht_succ_eq] at hstay_last
    -- At `t_last`, `u_c ∈ A` and `v_c ∈ B` are in the same block, losing at least `g^2 / 2` in `sumSqVar`.
    let y := avgTail blks x t_last.succ
    have hyu : y u_c ≤ α := hstay_last.1 u_c hu_cA
    have hyv : α + g ≤ y v_c := hstay_last.2 v_c hv_cB
    have huv_ne : u_c ≠ v_c := fun h => by subst h; linarith
    have havg_eq : blockAvg (blks t_last) y u_c = blockAvg (blks t_last) y v_c :=
      blockAvg_eq_of_eq (blks t_last) y hblk_eq
    have hloss : g ^ 2 / 2 ≤ ∑ u : Fin s, (y u - blockAvg (blks t_last) y u) ^ 2 := by
      have hpair : ({u_c, v_c} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun u => (y u - blockAvg (blks t_last) y u) ^ 2) hpair (fun _ _ _ => sq_nonneg _)
      rw [Finset.sum_pair huv_ne, ← havg_eq] at hsub
      have hsq : g ^ 2 / 2 ≤ (y u_c - blockAvg (blks t_last) y u_c) ^ 2 +
          (y v_c - blockAvg (blks t_last) y u_c) ^ 2 := by
        have hdiff : g ≤ y v_c - y u_c := by linarith
        have hid : (y v_c - y u_c) ^ 2 / 2 ≤
            (y u_c - blockAvg (blks t_last) y u_c) ^ 2 +
            (y v_c - blockAvg (blks t_last) y u_c) ^ 2 := by
          nlinarith [sq_nonneg ((y u_c + y v_c) / 2 - blockAvg (blks t_last) y u_c)]
        nlinarith
      exact le_trans hsq hsub
    -- Relate `sumSqVar x` to `R^2` and `g^2 / 2`.
    have hvar_le : sumSqVar x ≤ (s : ℝ) * R ^ 2 := by
      unfold sumSqVar
      have hμ_lo : x_min ≤ (∑ v : Fin s, x v) / (s : ℝ) := by
        rw [le_div_iff₀ hs_pos]
        calc
          x_min * (s : ℝ) = ∑ _v : Fin s, x_min := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v : Fin s, x v := Finset.sum_le_sum fun v _ => Finset.inf'_le x (Finset.mem_univ v)
      have hμ_hi : (∑ v : Fin s, x v) / (s : ℝ) ≤ x_max := by
        rw [div_le_iff₀ hs_pos]
        calc
          ∑ v : Fin s, x v ≤ ∑ _v : Fin s, x_max :=
            Finset.sum_le_sum fun v _ => Finset.le_sup' x (Finset.mem_univ v)
          _ = x_max * (s : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      calc
        ∑ u : Fin s, (x u - (∑ v : Fin s, x v) / (s : ℝ)) ^ 2
            ≤ ∑ _u : Fin s, R ^ 2 := by
              refine Finset.sum_le_sum fun u _ => ?_
              have h1 : x_min ≤ x u := Finset.inf'_le x (Finset.mem_univ u)
              have h2 : x u ≤ x_max := Finset.le_sup' x (Finset.mem_univ u)
              have hlo : -R ≤ x u - (∑ v : Fin s, x v) / (s : ℝ) := by dsimp [R]; linarith
              have hhi : x u - (∑ v : Fin s, x v) / (s : ℝ) ≤ R := by dsimp [R]; linarith
              nlinarith
        _ = (s : ℝ) * R ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hloss_var : sumSqVar x / (2 * (s : ℝ) ^ 3) ≤ g ^ 2 / 2 := by
      have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs1_le : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Nat.sub_le s 1)
      have hg2 : R ^ 2 / (s : ℝ) ^ 2 ≤ g ^ 2 := by
        have h1 : R / (s : ℝ) ≤ g := le_trans (div_le_div_of_nonneg_left hR0.le hs1_pos hs1_le) hg_ge
        have h2 : (R / (s : ℝ)) ^ 2 ≤ g ^ 2 := by nlinarith [div_nonneg hR0.le hs_pos.le]
        simpa [div_pow] using h2
      have hdiv : sumSqVar x / (2 * (s : ℝ) ^ 3) ≤ R ^ 2 / (2 * (s : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hvar_le]
      linarith [show R ^ 2 / (2 * (s : ℝ) ^ 2) = (R ^ 2 / (s : ℝ) ^ 2) / 2 by ring]
    -- Combine monotonicity of `sumSqVar (avgTail blks x t)` with the drop at `t_last`.
    have h0_le : sumSqVar (avgTail blks x 0) ≤ sumSqVar (avgTail blks x t_last.castSucc) :=
      sumSqVar_avgTail_antitone blks x (Fin.zero_le _)
    have hdrop : sumSqVar (avgTail blks x t_last.castSucc) + g ^ 2 / 2 ≤ sumSqVar y := by
      rw [avgTail_castSucc]
      have hpyth := sumSqVar_pythagoras (blks t_last) y
      linarith
    have hy_le : sumSqVar y ≤ sumSqVar x := by
      have h1 := sumSqVar_avgTail_antitone blks x (Fin.le_last t_last.succ)
      dsimp only at h1
      rwa [avgTail_last] at h1
    rw [← avgTail_zero]
    have hmul : (1 - 1 / (2 * (s : ℝ) ^ 3)) * sumSqVar x =
        sumSqVar x - sumSqVar x / (2 * (s : ℝ) ^ 3) := by ring
    linarith

/-- **Row-distance 1-norm contraction (§5 Averaging, reused in §6):**
If `blks` contains `M` step-disjoint connected substrings on `Fin s` (`s ≥ 2`),
then any two rows `u, v` of `Q = avgProd blks` satisfy
`∑ j, |Q u j - Q v j| ≤ 2 * s^2 * (sqrt (1 - 1 / (2 * s^3)))^M`. -/
theorem row_dist_contraction {s n M : ℕ} (hs : 2 ≤ s) (blks : Fin n → (Fin s → ℕ))
    (seg : Fin M → ℕ × ℕ)
    (hseg_le : ∀ k, (seg k).1 ≤ (seg k).2 ∧ (seg k).2 ≤ n)
    (hseg_disj : ∀ k₁ k₂ : Fin M, k₁ < k₂ → (seg k₁).2 ≤ (seg k₂).1)
    (hseg_conn : ∀ k, SlotsConnected (fun i : Fin ((seg k).2 - (seg k).1) =>
      blks ⟨(seg k).1 + i.1, by have := hseg_le k; omega⟩))
    (u v : Fin s) :
    ∑ j : Fin s, |avgProd blks u j - avgProd blks v j| ≤
      2 * (s : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (s : ℝ) ^ 3))) ^ M := by
  let ρ : ℝ := 1 - 1 / (2 * (s : ℝ) ^ 3)
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp [ρ]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    have hpow : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hs1
    have hden : (2 : ℝ) ≤ 2 * (s : ℝ) ^ 3 := by linarith
    have : 1 / (2 * (s : ℝ) ^ 3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  -- Step 1: Show `sumSqVar (avgProd blks *ᵥ x) ≤ ρ ^ M * sumSqVar x` for any `x`.
  have hvar_M : ∀ x : Fin s → ℝ, sumSqVar (avgProd blks *ᵥ x) ≤ ρ ^ M * sumSqVar x := by
    intro x
    -- Prove by induction on `k ≤ M` that `sumSqVar (avgTail blks x ⟨pos, _⟩)` drops by `ρ` across each segment.
    have hstep_seg : ∀ k : Fin M,
        sumSqVar (avgTail blks x ⟨(seg k).1, by have := hseg_le k; omega⟩) ≤
          ρ * sumSqVar (avgTail blks x ⟨(seg k).2, by have := hseg_le k; omega⟩) := by
      intro k
      let a := (seg k).1
      let c := (seg k).2
      have hac : a ≤ c := (hseg_le k).1
      have hcn : c ≤ n := (hseg_le k).2
      let sub : Fin (c - a) → (Fin s → ℕ) := fun i => blks ⟨a + i.1, by omega⟩
      have hsplit : avgTail blks x ⟨a, by omega⟩ = avgProd sub *ᵥ avgTail blks x ⟨c, by omega⟩ := by
        -- Induction on `d = c - a`.
        have hcomp : ∀ (d : ℕ) (hd : a + d ≤ n),
            avgTail blks x ⟨a, by omega⟩ =
              avgProd (fun i : Fin d => blks ⟨a + i.1, by omega⟩) *ᵥ avgTail blks x ⟨a + d, by omega⟩ := by
          intro d
          induction d with
          | zero => intro _; simp [avgProd_zero]
          | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            rw [h1]
            have hcast : (⟨a + d, by omega⟩ : Fin (n + 1)) = (⟨a + d, by omega⟩ : Fin n).castSucc := rfl
            have hsucc : (⟨a + d, by omega⟩ : Fin n).succ = ⟨a + (d + 1), by omega⟩ := by ext; simp; omega
            rw [hcast, avgTail_castSucc, hsucc, blockAvg, Matrix.mulVec_mulVec]
            congr 1
            -- Show `avgProd (first d) * avgMat (blks (a+d)) = avgProd (first d+1)`.
            clear h1 ih hcast hsucc
            have hmul_snoc : ∀ (m : ℕ) (f : Fin (m + 1) → (Fin s → ℕ)),
                avgProd (fun i : Fin m => f i.castSucc) * avgMat (f (Fin.last m)) = avgProd f := by
              intro m
              induction m with
              | zero =>
                intro f
                rw [avgProd_zero, avgProd_succ, avgProd_zero, one_mul, mul_one]
                rfl
              | succ m ihm =>
                intro f
                rw [avgProd_succ, avgProd_succ, Matrix.mul_assoc]
                congr 1
                exact ihm (fun i => f i.succ)
            exact hmul_snoc d (fun i => blks ⟨a + i.1, by omega⟩)
        have h2 := hcomp (c - a) (by omega)
        have hca : a + (c - a) = c := Nat.add_sub_cancel' hac
        simpa [sub, hca] using h2
      rw [hsplit]
      exact variance_contraction hs sub (hseg_conn k) _
    -- Chain the `M` segments from right to left.
    have hchain : ∀ m : ℕ, (hm : m ≤ M) →
        (∀ hpos : 0 < m, sumSqVar (avgTail blks x ⟨(seg ⟨M - m, by omega⟩).1,
          by have := hseg_le ⟨M - m, by omega⟩; omega⟩) ≤ ρ ^ m * sumSqVar x) := by
      intro m
      induction m with
      | zero => intro _ hpos; omega
      | succ m ih =>
        intro hm _
        let k : Fin M := ⟨M - (m + 1), by omega⟩
        have h1 := hstep_seg k
        by_cases hm0 : m = 0
        · subst hm0
          have hlast := sumSqVar_avgTail_antitone blks x (Fin.le_last ⟨(seg k).2, by have := hseg_le k; omega⟩)
          dsimp only at hlast
          rw [avgTail_last] at hlast
          calc
            sumSqVar (avgTail blks x ⟨(seg k).1, by have := hseg_le k; omega⟩)
                ≤ ρ * sumSqVar (avgTail blks x ⟨(seg k).2, by have := hseg_le k; omega⟩) := h1
            _ ≤ ρ * sumSqVar x := mul_le_mul_of_nonneg_left hlast hρ_nonneg
            _ = ρ ^ 1 * sumSqVar x := by simp
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          let k' : Fin M := ⟨M - m, by omega⟩
          have hkk' : k < k' := by rw [Fin.lt_def]; dsimp [k, k']; omega
          have hdisj := hseg_disj k k' hkk'
          have hmono := sumSqVar_avgTail_antitone blks x
            (show (⟨(seg k).2, by have := hseg_le k; omega⟩ : Fin (n + 1)) ≤
              ⟨(seg k').1, by have := hseg_le k'; omega⟩ from hdisj)
          have hih := ih (by omega) hm_pos
          calc
            sumSqVar (avgTail blks x ⟨(seg k).1, by have := hseg_le k; omega⟩)
                ≤ ρ * sumSqVar (avgTail blks x ⟨(seg k).2, by have := hseg_le k; omega⟩) := h1
            _ ≤ ρ * sumSqVar (avgTail blks x ⟨(seg k').1, by have := hseg_le k'; omega⟩) :=
                mul_le_mul_of_nonneg_left hmono hρ_nonneg
            _ ≤ ρ * (ρ ^ m * sumSqVar x) := mul_le_mul_of_nonneg_left hih hρ_nonneg
            _ = ρ ^ (m + 1) * sumSqVar x := by rw [pow_succ', mul_assoc]
    by_cases hM0 : M = 0
    · subst hM0; rw [pow_zero, one_mul]; exact sumSqVar_avgProd_le blks x
    · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
      have hres := hchain M le_rfl hM_pos
      have h0 : sumSqVar (avgTail blks x 0) ≤
          sumSqVar (avgTail blks x ⟨(seg ⟨M - M, by omega⟩).1,
            by have := hseg_le ⟨M - M, by omega⟩; omega⟩) :=
        sumSqVar_avgTail_antitone blks x (Fin.zero_le _)
      rw [← avgTail_zero]
      exact le_trans h0 hres
  -- Step 2: Apply `hvar_M` to each standard basis vector `e_j`!
  have hentry : ∀ j : Fin s, |avgProd blks u j - avgProd blks v j| ≤ 2 * (s : ℝ) * (Real.sqrt ρ) ^ M := by
    intro j
    let ej : Fin s → ℝ := fun k => if k = j then 1 else 0
    have hmul_j : ∀ w : Fin s, (avgProd blks *ᵥ ej) w = avgProd blks w j := by
      intro w
      simp [Matrix.mulVec, dotProduct, ej]
    have hvar_ej : sumSqVar ej ≤ (s : ℝ) := by
      unfold sumSqVar
      have hsum_ej : ∑ k : Fin s, ej k = 1 := by simp [ej]
      rw [hsum_ej]
      have h1 : ∀ k : Fin s, (ej k - 1 / (s : ℝ)) ^ 2 ≤ 1 := by
        intro k
        have hinv_lo : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hinv_hi : 1 / (s : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (by omega : 1 ≤ s)
        dsimp [ej]
        by_cases hkj : k = j
        · rw [if_pos hkj]; nlinarith
        · rw [if_neg hkj]; nlinarith
      calc
        ∑ k : Fin s, (ej k - 1 / (s : ℝ)) ^ 2 ≤ ∑ _k : Fin s, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => h1 k
        _ = (s : ℝ) := by simp
    have hvar_Q := hvar_M ej
    set y := avgProd blks *ᵥ ej
    set μ := (∑ k : Fin s, y k) / (s : ℝ)
    have hdiff_sq : (y u - y v) ^ 2 / 2 ≤ sumSqVar y := by
      by_cases huv : u = v
      · subst huv; simp [sumSqVar_nonneg]
      · have hpair : ({u, v} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (y k - μ) ^ 2) hpair
          (fun _ _ _ => sq_nonneg _)
        rw [Finset.sum_pair huv] at hsub
        have h2 : (y u - y v) ^ 2 / 2 ≤ (y u - μ) ^ 2 + (y v - μ) ^ 2 := by
          nlinarith [sq_nonneg ((y u + y v) / 2 - μ)]
        exact le_trans h2 hsub
    have hsq_bound : (y u - y v) ^ 2 ≤ (2 * (s : ℝ) * (Real.sqrt ρ) ^ M) ^ 2 := by
      have h1 : (y u - y v) ^ 2 ≤ 2 * (ρ ^ M * (s : ℝ)) := by
        have h2 := le_trans hvar_Q (mul_le_mul_of_nonneg_left hvar_ej (pow_nonneg hρ_nonneg M))
        linarith
      have hsqrt_pow : ((Real.sqrt ρ) ^ M) ^ 2 = ρ ^ M := by
        rw [← pow_mul, mul_comm M 2, pow_mul, Real.sq_sqrt hρ_nonneg]
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
      calc
        (y u - y v) ^ 2 ≤ 2 * (ρ ^ M * (s : ℝ)) := h1
        _ ≤ 4 * (s : ℝ) ^ 2 * ρ ^ M := by nlinarith [pow_nonneg hρ_nonneg M]
        _ = (2 * (s : ℝ) * (Real.sqrt ρ) ^ M) ^ 2 := by
            rw [mul_pow, mul_pow, hsqrt_pow]; ring
    have hpos_rhs : 0 ≤ 2 * (s : ℝ) * (Real.sqrt ρ) ^ M := by positivity
    rw [← hmul_j u, ← hmul_j v]
    have habs_sq : |y u - y v| ^ 2 ≤ (2 * (s : ℝ) * (Real.sqrt ρ) ^ M) ^ 2 := by
      rwa [sq_abs]
    nlinarith [abs_nonneg (y u - y v)]
  calc
    ∑ j : Fin s, |avgProd blks u j - avgProd blks v j|
        ≤ ∑ _j : Fin s, (2 * (s : ℝ) * (Real.sqrt ρ) ^ M) := Finset.sum_le_sum fun j _ => hentry j
    _ = (s : ℝ) * (2 * (s : ℝ) * (Real.sqrt ρ) ^ M) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 2 * (s : ℝ) ^ 2 * (Real.sqrt ρ) ^ M := by ring

end Averaging

/-! ### Part 2: Uniform Primorial Sieve (§5) -/

/-- Number of primes in `[a, b]` is at most `((b - a) / Q + 2) * totient Q + #{p ≤ z | p prime}`
for `Q = ∏_{p ≤ z} p`, yielding `≤ ε * V + C` uniformly over all real intervals `[U, U + V]`. -/
theorem primorial_sieve (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U V : ℝ), 0 ≤ V →
      (((Finset.Icc ⌊max U 0⌋₊ ⌈max (U + V) 0⌉₊).filter Nat.Prime).card : ℝ) ≤ ε * V + C := by
  -- Step 1: Choose `N` so that `∏_{p ≤ N} (1 - 1/p) ≤ ε / 2`.
  have hex_N : ∃ N : ℕ, 2 ≤ N ∧
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤ ε := by
    have htend := Real.tendsto_sum_range_one_div_nat_succ_atTop
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨N₀, hN₀⟩ := htend (1 / ε + 1)
    let N := max N₀ 2
    refine ⟨N, le_max_right _ _, ?_⟩
    let S := (Finset.Icc 1 N).filter Nat.Prime
    -- Every `1 ≤ k ≤ N` has all prime factors in `S` and all exponents ≤ N.
    have hprod_ge : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
      have hterm_le : ∀ p ∈ S,
          ∑ e ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ e ≤ (1 - 1 / (p : ℝ))⁻¹ := by
        intro p hp
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
        have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
        have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
        rw [geom_sum_eq hr1.ne, one_div]
        have hsub_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
        calc
          (((p : ℝ)⁻¹) ^ (N + 1) - 1) / ((p : ℝ)⁻¹ - 1)
              = (1 - ((p : ℝ)⁻¹) ^ (N + 1)) / (1 - (p : ℝ)⁻¹) := by
                rw [← neg_div_neg_eq, neg_sub, neg_sub]
          _ ≤ 1 / (1 - (p : ℝ)⁻¹) :=
                div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (N + 1)]) hsub_pos.le
          _ = (1 - (p : ℝ)⁻¹)⁻¹ := one_div _
      -- Expand `∏_{p ∈ S} ∑_{e ≤ N} p^{-e}` as a sum over functions `g ∈ S.pi` and inject `k ∈ [1, N]`.
      have hexpand : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          ∏ p ∈ S, ∑ e ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ e := by
        rw [Finset.prod_sum]
        let g (k : ℕ) : ∀ p ∈ S, ℕ := fun p _ => (k + 1).factorization p
        have hg_mem : ∀ k ∈ Finset.range N, g k ∈ S.pi (fun _ => Finset.range (N + 1)) := by
          intro k hk
          rw [Finset.mem_pi]
          intro p hp
          rw [Finset.mem_range]
          have hkn : k + 1 ≤ N := by have := Finset.mem_range.mp hk; omega
          have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
          have hpow : 2 ^ ((k + 1).factorization p) ≤ k + 1 :=
            le_trans (Nat.pow_le_pow_left hp_prime.two_le _)
              (Nat.le_of_dvd (Nat.succ_pos k) (Nat.ordProj_dvd (k + 1) p))
          have hlt : (k + 1).factorization p < 2 ^ ((k + 1).factorization p) := Nat.lt_two_pow_self
          dsimp [g]; omega
        have hg_val : ∀ k ∈ Finset.range N,
            ∏ p ∈ S.attach, ((p.1 : ℝ)⁻¹) ^ (g k p.1 p.2) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          intro k hk
          have hkn : k + 1 ≤ N := by have := Finset.mem_range.mp hk; omega
          have hsub : (k + 1).primeFactors ⊆ S := by
            intro p hp
            rw [Finset.mem_filter, Finset.mem_Icc]
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpd := Nat.dvd_of_mem_primeFactors hp
            exact ⟨⟨hpp.one_le, le_trans (Nat.le_of_dvd (Nat.succ_pos k) hpd) hkn⟩, hpp⟩
          have hprod_nat : ∏ p ∈ S, p ^ (k + 1).factorization p = k + 1 := by
            conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (Nat.add_one_ne_zero k), Finsupp.prod,
              Nat.support_factorization]
            refine (Finset.prod_subset hsub fun p _ hpn => ?_).symm
            have hz : (k + 1).factorization p = 0 := by
              rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hpn
            simp [hz]
          calc
            ∏ p ∈ S.attach, ((p.1 : ℝ)⁻¹) ^ (g k p.1 p.2)
                = ∏ p ∈ S, ((p : ℝ) ^ (k + 1).factorization p)⁻¹ := by
                  rw [← Finset.prod_attach S (fun p => ((p : ℝ) ^ (k + 1).factorization p)⁻¹)]
                  refine Finset.prod_congr rfl fun p _ => by rw [inv_pow]
            _ = (∏ p ∈ S, ((p : ℝ) ^ (k + 1).factorization p))⁻¹ :=
                  Finset.prod_inv_distrib (f := fun p : ℕ => (p : ℝ) ^ (k + 1).factorization p)
            _ = (((∏ p ∈ S, p ^ (k + 1).factorization p) : ℕ) : ℝ)⁻¹ := by
                  push_cast; rfl
            _ = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by rw [hprod_nat, one_div]
        have hg_inj : Set.InjOn g (Finset.range N) := by
          intro k₁ hk₁ k₂ hk₂ heq
          have h1 := hg_val k₁ hk₁
          have h2 := hg_val k₂ hk₂
          rw [heq] at h1
          have hdiv : (1 : ℝ) / ((k₁ + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k₂ + 1 : ℕ) : ℝ) := h1.symm.trans h2
          have hcast : ((k₁ + 1 : ℕ) : ℝ) = ((k₂ + 1 : ℕ) : ℝ) := by
            simpa [one_div] using congrArg Inv.inv hdiv
          have hnat : k₁ + 1 = k₂ + 1 := by exact_mod_cast hcast
          omega
        calc
          ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
              = ∑ k ∈ Finset.range N, ∏ p ∈ S.attach, ((p.1 : ℝ)⁻¹) ^ (g k p.1 p.2) :=
                Finset.sum_congr rfl fun k hk => (hg_val k hk).symm
          _ = ∑ f ∈ (Finset.range N).image g, ∏ p ∈ S.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2) :=
                (Finset.sum_image (f := fun f => ∏ p ∈ S.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2)) hg_inj).symm
          _ ≤ ∑ f ∈ S.pi (fun _ => Finset.range (N + 1)),
                ∏ p ∈ S.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
                intro f hf
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf
                exact hg_mem k hk
      exact le_trans hexpand (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hterm_le)
    have hprod_pos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
      refine Finset.prod_pos fun p hp => ?_
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
      have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hp1
      linarith
    have hsum_big : 1 / ε + 1 ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hN₀ N (le_max_left _ _)
    have hinv_big : ε⁻¹ ≤ (∏ p ∈ S, (1 - 1 / (p : ℝ)))⁻¹ := by
      rw [← Finset.prod_inv_distrib, ← one_div]
      linarith
    exact (inv_le_inv₀ hε hprod_pos).mp hinv_big
  obtain ⟨N, hN2, hprod_le⟩ := hex_N
  let S := (Finset.Icc 1 N).filter Nat.Prime
  let Q := ∏ p ∈ S, p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have htot_eq : (Nat.totient Q : ℝ) / (Q : ℝ) = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    have hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime p q := fun p hp q hq hpq =>
      (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq
    have htot_prod : Nat.totient Q = ∏ p ∈ S, (p - 1) := by
      unfold Q
      have hmul : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Nat.totient (∏ p ∈ T, p) = ∏ p ∈ T, (p - 1) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a T ha ih =>
          intro hT
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_p : a.Prime := hT a (Finset.mem_insert_self _ _)
          have hT_p : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
          have hcop_a : Nat.Coprime a (∏ p ∈ T, p) :=
            Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes ha_p (hT_p p hp)).mpr (fun heq => ha (heq ▸ hp))
          rw [Nat.totient_mul hcop_a, Nat.totient_prime ha_p, ih hT_p]
      exact hmul S (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [htot_prod]
    unfold Q
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_le
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    rw [Nat.cast_sub hp1, Nat.cast_one]
    field_simp [hp_ne]
  -- For any natural interval `[a, b]`, count primes by splitting into `∣ Q` and `Coprime · Q`.
  refine ⟨2 * (Q : ℝ) + (S.card : ℝ) + 2 * ε, by positivity, fun U V hV => ?_⟩
  let a := ⌊max U 0⌋₊
  let b := ⌈max (U + V) 0⌉₊
  let P_int := (Finset.Icc a b).filter Nat.Prime
  let P_div := P_int.filter fun p => p ∣ Q
  let P_cop := P_int.filter fun p => ¬ (p ∣ Q)
  have hsplit : P_int.card = P_div.card + P_cop.card :=
    (Finset.card_filter_add_card_filter_not (s := P_int) (p := fun p => p ∣ Q)).symm
  have hdiv_le : P_div.card ≤ S.card := by
    refine Finset.card_le_card fun p hp => ?_
    have hp1 := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp1.1).2
    obtain ⟨q, hqS, hpdq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp1.2
    have heq := (Nat.prime_dvd_prime_iff_eq hp_prime (Finset.mem_filter.mp hqS).2).mp hpdq
    rwa [heq]
  have hcop_le : P_cop.card ≤ ((b - a) / Q + 1) * Nat.totient Q := by
    let numBlocks := (b - a) / Q + 1
    have hsub : P_cop ⊆ (Finset.range numBlocks).biUnion fun k =>
        (Finset.Ico (a + k * Q) (a + (k + 1) * Q)).filter (Nat.Coprime Q) := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp_int := Finset.mem_filter.mp hp1.1
      have hp_ab := Finset.mem_Icc.mp hp_int.1
      have hp_prime : p.Prime := hp_int.2
      let k := (p - a) / Q
      have hk_lt : k < numBlocks := by
        dsimp [k, numBlocks]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · rw [Finset.mem_Ico]
        have hdm := Nat.div_add_mod (p - a) Q
        have hmod := Nat.mod_lt (p - a) hQ_pos
        dsimp [k]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((p - a) / Q) Q]; omega
      · exact (hp_prime.coprime_iff_not_dvd.mpr hp1.2).symm
    have hblock_card : ∀ k : ℕ,
        ((Finset.Ico (a + k * Q) (a + (k + 1) * Q)).filter (Nat.Coprime Q)).card = Nat.totient Q := by
      intro k
      let start := a + k * Q
      have hlen : a + (k + 1) * Q = start + Q := by dsimp [start]; ring
      rw [hlen]
      -- Biject `{x ∈ [start, start + Q) | Coprime Q x}` with `{r ∈ range Q | Coprime Q r}` via `x ↦ x % Q`.
      have htot_def : Nat.totient Q = ((Finset.range Q).filter (Nat.Coprime Q)).card := rfl
      rw [htot_def]
      refine Finset.card_bij (fun x _ => x % Q) ?_ ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hQ_pos), ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
        exact hx'.2
      · intro x₁ hx₁ x₂ hx₂ hmod
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁).1
        have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂).1
        have hd1 := Nat.div_add_mod x₁ Q
        have hd2 := Nat.div_add_mod x₂ Q
        by_contra hne
        have hdiff : Q ∣ (if x₁ ≤ x₂ then x₂ - x₁ else x₁ - x₂) := by
          split_ifs with hle
          · refine ⟨x₂ / Q - x₁ / Q, ?_⟩
            rw [Nat.mul_sub_left_distrib]; omega
          · refine ⟨x₁ / Q - x₂ / Q, ?_⟩
            rw [Nat.mul_sub_left_distrib]; omega
        have hpos_d : 0 < (if x₁ ≤ x₂ then x₂ - x₁ else x₁ - x₂) := by split_ifs <;> omega
        have hlt_d : (if x₁ ≤ x₂ then x₂ - x₁ else x₁ - x₂) < Q := by split_ifs <;> omega
        exact not_lt_of_ge (Nat.le_of_dvd hpos_d hdiff) hlt_d
      · intro r hr
        have hr' := Finset.mem_filter.mp hr
        have hr_lt : r < Q := Finset.mem_range.mp hr'.1
        let d := (r + Q - start % Q) % Q
        let x := start + d
        have hd_lt : d < Q := Nat.mod_lt _ hQ_pos
        have hx_mod : x % Q = r := by
          have hs_lt : start % Q < Q := Nat.mod_lt _ hQ_pos
          dsimp [x, d]
          rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod]
          have : start % Q + (r + Q - start % Q) = r + Q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, ?_⟩, hx_mod⟩
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hx_mod, Nat.gcd_comm]
        exact hr'.2
    calc
      P_cop.card ≤ ∑ k ∈ Finset.range numBlocks,
          ((Finset.Ico (a + k * Q) (a + (k + 1) * Q)).filter (Nat.Coprime Q)).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ = ∑ _k ∈ Finset.range numBlocks, Nat.totient Q :=
        Finset.sum_congr rfl fun k _ => hblock_card k
      _ = numBlocks * Nat.totient Q := by simp
  -- Bound `(b - a : ℝ) ≤ V + 2`.
  have hba_le : ((b - a : ℕ) : ℝ) ≤ V + 2 := by
    by_cases hab : a ≤ b
    · rw [Nat.cast_sub hab]
      have ha_ge : max U 0 - 1 < (a : ℝ) := by
        have h := Nat.lt_floor_add_one (max U 0)
        linarith
      have hb_le : (b : ℝ) < max (U + V) 0 + 1 := Nat.ceil_lt_add_one (le_max_right _ _)
      have hmax : max (U + V) 0 ≤ max U 0 + V :=
        max_le (add_le_add (le_max_left U 0) le_rfl) (by linarith [le_max_right U 0])
      linarith
    · have : b - a = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hab)
      rw [this, Nat.cast_zero]; linarith
  have hdiv_Q : (((b - a) / Q : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hQ_pos)]
    exact_mod_cast Nat.div_mul_le_self (b - a) Q
  have htot_le_Q : (Nat.totient Q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
  have hcop_real : (P_cop.card : ℝ) ≤ ε * (V + 2) + (Q : ℝ) := by
    have h1 : (P_cop.card : ℝ) ≤ (((b - a) / Q : ℕ) : ℝ) * (Nat.totient Q : ℝ) + (Nat.totient Q : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcop_le
      push_cast at this
      linarith
    have h2 : (((b - a) / Q : ℕ) : ℝ) * (Nat.totient Q : ℝ) ≤
        ((b - a : ℕ) : ℝ) * ((Nat.totient Q : ℝ) / (Q : ℝ)) := by
      have : ((b - a : ℕ) : ℝ) / (Q : ℝ) * (Nat.totient Q : ℝ) =
          ((b - a : ℕ) : ℝ) * ((Nat.totient Q : ℝ) / (Q : ℝ)) := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_right hdiv_Q (Nat.cast_nonneg _)
    have h3 : ((b - a : ℕ) : ℝ) * ((Nat.totient Q : ℝ) / (Q : ℝ)) ≤ ε * (V + 2) := by
      rw [htot_eq]
      have hprod_nn : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) :=
        Finset.prod_nonneg fun p hp => by
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
          have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1
          linarith
      calc
        ((b - a : ℕ) : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ))
            ≤ (V + 2) * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_right hba_le hprod_nn
        _ ≤ (V + 2) * ε := mul_le_mul_of_nonneg_left hprod_le (by linarith)
        _ = ε * (V + 2) := mul_comm _ _
    linarith
  have hP_eq : (P_int.card : ℝ) = (P_div.card : ℝ) + (P_cop.card : ℝ) := by exact_mod_cast hsplit
  have hdiv_real : (P_div.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hdiv_le
  linarith

/-! ### Part 3: Pairwise Spread Inequality (3) and the Spacing Lemma (§5) -/

/-- Twice the total pairwise spread `∑_{i, j} |y_i - y_j|`. -/
noncomputable def pairSpread2 {s : ℕ} (y : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, |y i - y j|

/-- Twice the within-block pairwise difference `∑_i ∑_{j ∈ block(i)} |y_i - y_j|`. -/
noncomputable def withinBlockDiff2 {s : ℕ} (blk : Fin s → ℕ) (y : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, ∑ j ∈ slotBlock blk i, |y i - y j|

/-- L1 norm of a vector in `Fin s → ℝ`. -/
noncomputable def l1Norm {s : ℕ} (v : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, |v i|

lemma withinBlockDiff2_nonneg {s : ℕ} (blk : Fin s → ℕ) (y : Fin s → ℝ) :
    0 ≤ withinBlockDiff2 blk y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1Norm_nonneg {s : ℕ} (v : Fin s → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Convexity of pairwise spread under block averaging:
`pairSpread2 (blockAvg blk y) + withinBlockDiff2 blk y ≤ pairSpread2 y`. -/
lemma pairSpread2_blockAvg_add_withinBlockDiff2_le {s : ℕ} (blk : Fin s → ℕ) (y : Fin s → ℝ) :
    pairSpread2 (blockAvg blk y) + withinBlockDiff2 blk y ≤ pairSpread2 y := by
  let imgs := Finset.univ.image blk
  let B (c : ℕ) : Finset (Fin s) := Finset.univ.filter fun u => blk u = c
  have hpart : ∀ (f : Fin s → Fin s → ℝ),
      ∑ i : Fin s, ∑ j : Fin s, f i j =
        ∑ c₁ ∈ imgs, ∑ c₂ ∈ imgs, ∑ i ∈ B c₁, ∑ j ∈ B c₂, f i j := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := imgs)
      (fun i _ => Finset.mem_image_of_mem blk (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ B c₁, ∑ j : Fin s, f i j = ∑ c₂ ∈ imgs, ∑ j ∈ B c₂, f i j := fun i _ =>
      (Finset.sum_fiberwise_of_maps_to (g := blk) (t := imgs)
        (fun j _ => Finset.mem_image_of_mem blk (Finset.mem_univ j)) (f := fun j => f i j)).symm
    rw [Finset.sum_comm]
    calc
      ∑ i ∈ B c₁, ∑ j : Fin s, f i j = ∑ i ∈ B c₁, ∑ c₂ ∈ imgs, ∑ j ∈ B c₂, f i j :=
        Finset.sum_congr rfl hinner
      _ = ∑ c₂ ∈ imgs, ∑ i ∈ B c₁, ∑ j ∈ B c₂, f i j := Finset.sum_comm
  have hwithin : withinBlockDiff2 blk y =
      ∑ c₁ ∈ imgs, ∑ c₂ ∈ imgs, if c₁ = c₂ then ∑ i ∈ B c₁, ∑ j ∈ B c₂, |y i - y j| else 0 := by
    unfold withinBlockDiff2
    rw [← Finset.sum_fiberwise_of_maps_to (g := blk) (t := imgs)
      (fun i _ => Finset.mem_image_of_mem blk (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
    rw [Finset.sum_ite_eq imgs c₁]
    simp only [hc₁, ↓reduceIte]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hbi : slotBlock blk i = B c₁ := by
      ext j; simp [slotBlock, B, (Finset.mem_filter.mp hi).2]
    rw [hbi]
  unfold pairSpread2
  rw [hpart (fun i j => |blockAvg blk y i - blockAvg blk y j|),
    hpart (fun i j => |y i - y j|), hwithin, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c₁ hc₁ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c₂ hc₂ => ?_
  by_cases hcc : c₁ = c₂
  · subst hcc
    simp only [↓reduceIte]
    have hzero : ∑ i ∈ B c₁, ∑ j ∈ B c₁, |blockAvg blk y i - blockAvg blk y j| = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have heq : blk i = blk j := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
      rw [blockAvg_eq_of_eq blk y heq, sub_self, abs_zero]
    rw [hzero, zero_add]
  · simp only [hcc, ↓reduceIte, add_zero]
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hc₁
    obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hc₂
    have hB1 : B c₁ = slotBlock blk i₀ := by ext u; simp [B, slotBlock, hi₀]
    have hB2 : B c₂ = slotBlock blk j₀ := by ext u; simp [B, slotBlock, hj₀]
    have hconst1 : ∀ i ∈ B c₁, blockAvg blk y i = blockAvg blk y i₀ := fun i hi =>
      blockAvg_eq_of_eq blk y ((Finset.mem_filter.mp hi).2.trans hi₀.symm)
    have hconst2 : ∀ j ∈ B c₂, blockAvg blk y j = blockAvg blk y j₀ := fun j hj =>
      blockAvg_eq_of_eq blk y ((Finset.mem_filter.mp hj).2.trans hj₀.symm)
    have hlhs : ∑ i ∈ B c₁, ∑ j ∈ B c₂, |blockAvg blk y i - blockAvg blk y j| =
        |∑ i ∈ B c₁, ∑ j ∈ B c₂, (y i - y j)| := by
      have h1 : ∑ i ∈ B c₁, ∑ j ∈ B c₂, |blockAvg blk y i - blockAvg blk y j| =
          ((B c₁).card : ℝ) * ((B c₂).card : ℝ) * |blockAvg blk y i₀ - blockAvg blk y j₀| := by
        calc
          ∑ i ∈ B c₁, ∑ j ∈ B c₂, |blockAvg blk y i - blockAvg blk y j|
              = ∑ _i ∈ B c₁, ∑ _j ∈ B c₂, |blockAvg blk y i₀ - blockAvg blk y j₀| := by
                refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
                rw [hconst1 i hi, hconst2 j hj]
          _ = ((B c₁).card : ℝ) * ((B c₂).card : ℝ) * |blockAvg blk y i₀ - blockAvg blk y j₀| := by
                simp [nsmul_eq_mul, mul_assoc]
      have h2 : ∑ i ∈ B c₁, ∑ j ∈ B c₂, (y i - y j) =
          ((B c₁).card : ℝ) * ((B c₂).card : ℝ) * (blockAvg blk y i₀ - blockAvg blk y j₀) := by
        rw [blockAvg_apply, blockAvg_apply, ← hB1, ← hB2]
        have hpos1 : ((B c₁).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hB1 ▸ slotBlock_pos blk i₀).ne'
        have hpos2 : ((B c₂).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hB2 ▸ slotBlock_pos blk j₀).ne'
        have hsum_sub : ∑ i ∈ B c₁, ∑ j ∈ B c₂, (y i - y j) =
            ((B c₂).card : ℝ) * (∑ i ∈ B c₁, y i) - ((B c₁).card : ℝ) * (∑ j ∈ B c₂, y j) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [← Finset.mul_sum]
        rw [hsum_sub]
        field_simp [hpos1, hpos2]
      rw [h1, h2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((B c₁).card : ℝ) * ((B c₂).card : ℝ))]
    rw [hlhs]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)

/-- **Telescoping within-block cost bound (Equation (3) of §5):**
If `Y_t = blockAvg (blks t) Y_{t+1} - u_t`, then
`∑_t withinBlockDiff2 (blks t) Y_{t+1} ≤ pairSpread2 Y_end - pairSpread2 Y_start + 2 * s * ∑_t l1Norm u_t`. -/
theorem sum_withinBlockDiff2_le {s N : ℕ} (blks : Fin N → (Fin s → ℕ))
    (Y : Fin (N + 1) → (Fin s → ℝ)) (u : Fin N → (Fin s → ℝ))
    (hrec : ∀ t : Fin N, Y t.castSucc = blockAvg (blks t) (Y t.succ) - u t) :
    ∑ t : Fin N, withinBlockDiff2 (blks t) (Y t.succ) ≤
      pairSpread2 (Y (Fin.last N)) - pairSpread2 (Y 0) + 2 * (s : ℝ) * ∑ t : Fin N, l1Norm (u t) := by
  have hstep : ∀ t : Fin N,
      withinBlockDiff2 (blks t) (Y t.succ) ≤
        pairSpread2 (Y t.succ) - pairSpread2 (Y t.castSucc) + 2 * (s : ℝ) * l1Norm (u t) := by
    intro t
    have hconv := pairSpread2_blockAvg_add_withinBlockDiff2_le (blks t) (Y t.succ)
    have hshift : pairSpread2 (Y t.castSucc) ≤
        pairSpread2 (blockAvg (blks t) (Y t.succ)) + 2 * (s : ℝ) * l1Norm (u t) := by
      have htri : ∀ i j : Fin s,
          |Y t.castSucc i - Y t.castSucc j| ≤
            |blockAvg (blks t) (Y t.succ) i - blockAvg (blks t) (Y t.succ) j| + |u t i| + |u t j| := by
        intro i j
        have heq : Y t.castSucc i - Y t.castSucc j =
            (blockAvg (blks t) (Y t.succ) i - blockAvg (blks t) (Y t.succ) j) - (u t i - u t j) := by
          have hi := congrFun (hrec t) i
          have hj := congrFun (hrec t) j
          simp only [Pi.sub_apply] at hi hj
          linarith
        rw [heq]
        calc
          |(blockAvg (blks t) (Y t.succ) i - blockAvg (blks t) (Y t.succ) j) - (u t i - u t j)|
              ≤ |blockAvg (blks t) (Y t.succ) i - blockAvg (blks t) (Y t.succ) j| + |u t i - u t j| := abs_sub _ _
          _ ≤ |blockAvg (blks t) (Y t.succ) i - blockAvg (blks t) (Y t.succ) j| + (|u t i| + |u t j|) :=
              add_le_add le_rfl (abs_sub _ _)
          _ = |blockAvg (blks t) (Y t.succ) i - blockAvg (blks t) (Y t.succ) j| + |u t i| + |u t j| := by ring
      calc
        pairSpread2 (Y t.castSucc)
            ≤ ∑ i : Fin s, ∑ j : Fin s,
                (|blockAvg (blks t) (Y t.succ) i - blockAvg (blks t) (Y t.succ) j| + |u t i| + |u t j|) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => htri i j
        _ = pairSpread2 (blockAvg (blks t) (Y t.succ)) + (s : ℝ) * l1Norm (u t) + (s : ℝ) * l1Norm (u t) := by
              unfold pairSpread2 l1Norm
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        _ = pairSpread2 (blockAvg (blks t) (Y t.succ)) + 2 * (s : ℝ) * l1Norm (u t) := by ring
    linarith
  have htele : ∑ t : Fin N, (pairSpread2 (Y t.succ) - pairSpread2 (Y t.castSucc)) =
      pairSpread2 (Y (Fin.last N)) - pairSpread2 (Y 0) := by
    have h : ∀ k : ℕ, (hk : k ≤ N) →
        ∑ t ∈ Finset.range k, (if h' : t < N then
            pairSpread2 (Y ⟨t + 1, by omega⟩) - pairSpread2 (Y ⟨t, by omega⟩) else 0) =
          pairSpread2 (Y ⟨k, by omega⟩) - pairSpread2 (Y 0) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ih (by omega)]
        have hkN : k < N := by omega
        simp only [hkN, ↓reduceDIte]
        ring
    have hN := h N le_rfl
    have heq : ∑ t : Fin N, (pairSpread2 (Y t.succ) - pairSpread2 (Y t.castSucc)) =
        ∑ t ∈ Finset.range N, (if h' : t < N then
            pairSpread2 (Y ⟨t + 1, by omega⟩) - pairSpread2 (Y ⟨t, by omega⟩) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => by simp only [t.2, ↓reduceDIte]; rfl
    rw [heq, hN]
    rfl
  calc
    ∑ t : Fin N, withinBlockDiff2 (blks t) (Y t.succ)
        ≤ ∑ t : Fin N, (pairSpread2 (Y t.succ) - pairSpread2 (Y t.castSucc) +
            2 * (s : ℝ) * l1Norm (u t)) := Finset.sum_le_sum fun t _ => hstep t
    _ = (∑ t : Fin N, (pairSpread2 (Y t.succ) - pairSpread2 (Y t.castSucc))) +
          2 * (s : ℝ) * ∑ t : Fin N, l1Norm (u t) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = pairSpread2 (Y (Fin.last N)) - pairSpread2 (Y 0) + 2 * (s : ℝ) * ∑ t : Fin N, l1Norm (u t) := by
          rw [htele]

/-- Mean of a vector in `Fin s → ℝ`. -/
noncomputable def vecMean {s : ℕ} (y : Fin s → ℝ) : ℝ :=
  (∑ i : Fin s, y i) / (s : ℝ)

/-- Diameter of a vector in `Fin s → ℝ` (`max - min`, or `0` if `s = 0`). -/
noncomputable def vecDiam {s : ℕ} (y : Fin s → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin s)).Nonempty then
    Finset.univ.sup' h y - Finset.univ.inf' h y
  else 0

lemma abs_sub_le_vecDiam {s : ℕ} (y : Fin s → ℝ) (i j : Fin s) :
    |y i - y j| ≤ vecDiam y := by
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [vecDiam, hne, ↓reduceDIte]
  have hi1 := Finset.inf'_le y (Finset.mem_univ i)
  have hi2 := Finset.le_sup' y (Finset.mem_univ i)
  have hj1 := Finset.inf'_le y (Finset.mem_univ j)
  have hj2 := Finset.le_sup' y (Finset.mem_univ j)
  rw [abs_le]
  constructor <;> linarith

lemma abs_sub_vecMean_le_vecDiam {s : ℕ} (y : Fin s → ℝ) (i : Fin s) :
    |y i - vecMean y| ≤ vecDiam y := by
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hmean_eq : y i - vecMean y = (∑ j : Fin s, (y i - y j)) / (s : ℝ) := by
    unfold vecMean
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hs_pos.ne']
  rw [hmean_eq, abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
  calc
    |∑ j : Fin s, (y i - y j)| ≤ ∑ j : Fin s, |y i - y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin s, vecDiam y := Finset.sum_le_sum fun j _ => abs_sub_le_vecDiam y i j
    _ = vecDiam y * (s : ℝ) := by simp [nsmul_eq_mul, mul_comm]

lemma vecDiam_le_of_forall_abs_sub {s : ℕ} (y : Fin s → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i j : Fin s, |y i - y j| ≤ D) : vecDiam y ≤ D := by
  by_cases hne : (Finset.univ : Finset (Fin s)).Nonempty
  · simp only [vecDiam, hne, ↓reduceDIte]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne y
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne y
    rw [hi, hj]
    exact le_trans (le_abs_self _) (h i j)
  · simp [vecDiam, hne, hD]

/-- Reachable slots within `d` steps of `SlotAdj blks` from `u₁`. -/
noncomputable def slotReach {s m : ℕ} (blks : Fin m → (Fin s → ℕ)) (u₁ : Fin s) : ℕ → Finset (Fin s)
  | 0 => {u₁}
  | d + 1 =>
    letI := Classical.decPred fun w : Fin s => ∃ v ∈ slotReach blks u₁ d, SlotAdj blks v w
    slotReach blks u₁ d ∪ Finset.univ.filter fun w => ∃ v ∈ slotReach blks u₁ d, SlotAdj blks v w

/-- Standalone diameter bound on a connected block-averaging interval:
if `Y_t = blockAvg (blks t) Y_{t+1} - u_t` on `Fin m` with `SlotsConnected blks`, then
`vecDiam (Y 0) ≤ 3 * s * ∑ t, (withinBlockDiff2 (blks t) (Y t.succ) + l1Norm (u t))`. -/
lemma connected_initial_vecDiam_le {s m : ℕ} (blks : Fin m → (Fin s → ℕ))
    (Y : Fin (m + 1) → (Fin s → ℝ)) (u : Fin m → (Fin s → ℝ))
    (hrec : ∀ t : Fin m, Y t.castSucc = blockAvg (blks t) (Y t.succ) - u t)
    (hconn : SlotsConnected blks) :
    vecDiam (Y 0) ≤ 3 * (s : ℝ) * ∑ t : Fin m, (withinBlockDiff2 (blks t) (Y t.succ) + l1Norm (u t)) := by
  classical
  let cost (t : Fin m) : ℝ := withinBlockDiff2 (blks t) (Y t.succ) + l1Norm (u t)
  have hcost_nn : ∀ t : Fin m, 0 ≤ cost t := fun t =>
    add_nonneg (withinBlockDiff2_nonneg _ _) (l1Norm_nonneg _)
  let totC : ℝ := ∑ t : Fin m, cost t
  have htot_nn : 0 ≤ totC := Finset.sum_nonneg fun _ _ => hcost_nn _
  have hslot_move : ∀ (t : Fin m) (i : Fin s), |Y t.castSucc i - Y t.succ i| ≤ cost t := by
    intro t i
    have hrec_i := congrFun (hrec t) i
    simp only [Pi.sub_apply] at hrec_i
    have havg_diff : |blockAvg (blks t) (Y t.succ) i - Y t.succ i| ≤
        withinBlockDiff2 (blks t) (Y t.succ) := by
      rw [blockAvg_apply]
      have hpos : (0 : ℝ) < ((slotBlock (blks t) i).card : ℝ) :=
        Nat.cast_pos.mpr (slotBlock_pos (blks t) i)
      have h1 : (∑ j ∈ slotBlock (blks t) i, Y t.succ j) / ((slotBlock (blks t) i).card : ℝ) -
          Y t.succ i =
          (∑ j ∈ slotBlock (blks t) i, (Y t.succ j - Y t.succ i)) / ((slotBlock (blks t) i).card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        field_simp [hpos.ne']
      rw [h1, abs_div, abs_of_pos hpos]
      have hcard1 : (1 : ℝ) ≤ ((slotBlock (blks t) i).card : ℝ) :=
        Nat.one_le_cast.mpr (slotBlock_pos (blks t) i)
      calc
        |∑ j ∈ slotBlock (blks t) i, (Y t.succ j - Y t.succ i)| / ((slotBlock (blks t) i).card : ℝ)
            ≤ |∑ j ∈ slotBlock (blks t) i, (Y t.succ j - Y t.succ i)| :=
              div_le_self (abs_nonneg _) hcard1
        _ ≤ ∑ j ∈ slotBlock (blks t) i, |Y t.succ j - Y t.succ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ slotBlock (blks t) i, |Y t.succ i - Y t.succ j| :=
              Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
        _ ≤ withinBlockDiff2 (blks t) (Y t.succ) :=
              Finset.single_le_sum (f := fun i' => ∑ j ∈ slotBlock (blks t) i', |Y t.succ i' - Y t.succ j|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hu_le : |u t i| ≤ l1Norm (u t) :=
      Finset.single_le_sum (f := fun i' => |u t i'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have heq : Y t.castSucc i - Y t.succ i = (blockAvg (blks t) (Y t.succ) i - Y t.succ i) - u t i := by
      linarith
    rw [heq]
    exact le_trans (abs_sub _ _) (add_le_add havg_diff hu_le)
  have hpull_exact : ∀ (k : ℕ) (hk : k ≤ m) (i : Fin s),
      |Y 0 i - Y ⟨k, by omega⟩ i| ≤
        ∑ j ∈ Finset.range k, if hj : j < m then cost ⟨j, hj⟩ else 0 := by
    intro k
    induction k with
    | zero => intro _ i; simp
    | succ k ih =>
      intro hk i
      rw [Finset.sum_range_succ]
      have hkm : k < m := by omega
      simp only [hkm, ↓reduceDIte]
      have htri := abs_add_le (Y 0 i - Y ⟨k, by omega⟩ i) (Y ⟨k, by omega⟩ i - Y ⟨k + 1, by omega⟩ i)
      rw [sub_add_sub_cancel] at htri
      have hstep_k := hslot_move ⟨k, hkm⟩ i
      exact le_trans htri (add_le_add (ih (by omega) i) hstep_k)
  have hpull_tot : ∀ (k : ℕ) (hk : k ≤ m) (i : Fin s), |Y 0 i - Y ⟨k, by omega⟩ i| ≤ totC := by
    intro k hk i
    refine le_trans (hpull_exact k hk i) ?_
    calc
      ∑ j ∈ Finset.range k, (if hj : j < m then cost ⟨j, hj⟩ else 0)
          ≤ ∑ j ∈ Finset.range m, (if hj : j < m then cost ⟨j, hj⟩ else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ => by
              split_ifs <;> [exact hcost_nn _; exact le_rfl]
      _ = totC := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => by simp only [j.2, ↓reduceDIte]
  have hadj_diff : ∀ u₁ u₂ : Fin s, SlotAdj blks u₁ u₂ → |Y 0 u₁ - Y 0 u₂| ≤ 3 * totC := by
    rintro u₁ u₂ ⟨k, hk⟩
    have h1 : |Y 0 u₁ - Y k.succ u₁| ≤ totC := hpull_tot (k.1 + 1) (by omega) u₁
    have h2 : |Y 0 u₂ - Y k.succ u₂| ≤ totC := hpull_tot (k.1 + 1) (by omega) u₂
    have h3 : |Y k.succ u₁ - Y k.succ u₂| ≤ totC := by
      have hu2_mem : u₂ ∈ slotBlock (blks k) u₁ := by simp [slotBlock, hk.symm]
      have hinner : |Y k.succ u₁ - Y k.succ u₂| ≤ withinBlockDiff2 (blks k) (Y k.succ) := by
        calc
          |Y k.succ u₁ - Y k.succ u₂|
              ≤ ∑ j ∈ slotBlock (blks k) u₁, |Y k.succ u₁ - Y k.succ j| :=
                Finset.single_le_sum (f := fun j => |Y k.succ u₁ - Y k.succ j|) (fun _ _ => abs_nonneg _) hu2_mem
          _ ≤ withinBlockDiff2 (blks k) (Y k.succ) :=
                Finset.single_le_sum (f := fun i' => ∑ j ∈ slotBlock (blks k) i', |Y k.succ i' - Y k.succ j|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u₁)
      have hle_cost : withinBlockDiff2 (blks k) (Y k.succ) ≤ cost k := by
        dsimp [cost]; linarith [l1Norm_nonneg (u k)]
      have hle_tot : cost k ≤ totC :=
        Finset.single_le_sum (f := cost) (fun _ _ => hcost_nn _) (Finset.mem_univ k)
      linarith
    have htri : |Y 0 u₁ - Y 0 u₂| ≤
        |Y 0 u₁ - Y k.succ u₁| + |Y k.succ u₁ - Y k.succ u₂| + |Y k.succ u₂ - Y 0 u₂| := by
      have hA := abs_add_le (Y 0 u₁ - Y k.succ u₁) (Y k.succ u₁ - Y 0 u₂)
      rw [sub_add_sub_cancel] at hA
      have hB := abs_add_le (Y k.succ u₁ - Y k.succ u₂) (Y k.succ u₂ - Y 0 u₂)
      rw [sub_add_sub_cancel] at hB
      linarith
    rw [abs_sub_comm (Y k.succ u₂)] at htri
    exact le_trans htri (by linarith)
  have hpath_le : ∀ u₁ u₂ : Fin s, |Y 0 u₁ - Y 0 u₂| ≤ (s : ℝ) * (3 * totC) := by
    intro u₁ u₂
    let R := slotReach blks u₁
    have hR_mono : ∀ d, R d ⊆ R (d + 1) := fun d => by
      dsimp [R, slotReach]; exact Finset.subset_union_left
    have hR_bound : ∀ d (v : Fin s), v ∈ R d → |Y 0 u₁ - Y 0 v| ≤ (d : ℝ) * (3 * totC) := by
      intro d
      induction d with
      | zero => intro v hv; simp only [R, slotReach, Finset.mem_singleton] at hv; subst hv; simp
      | succ d ihd =>
        intro v hv
        simp only [R, slotReach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with hprev | ⟨w, hw, hadj⟩
        · have := ihd v hprev; push_cast; nlinarith
        · have h1 := ihd w hw
          have h2 := hadj_diff w v hadj
          have htri := abs_add_le (Y 0 u₁ - Y 0 w) (Y 0 w - Y 0 v)
          rw [sub_add_sub_cancel] at htri
          push_cast; linarith
    have hR_all : u₂ ∈ R s := by
      have hex_fix : ∃ d ≤ s, R d = R (d + 1) := by
        by_contra hno
        push Not at hno
        have hgrow : ∀ d ≤ s + 1, d ≤ (R d).card := by
          intro d
          induction d with
          | zero => intro _; simp [R, slotReach]
          | succ d ihd =>
            intro hd
            have hss : R d ⊂ R (d + 1) :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hR_mono d, hno d (by omega)⟩
            have hlt := Finset.card_lt_card hss
            have := ihd (by omega); omega
        have hbig_card := hgrow (s + 1) le_rfl
        have hle_s : (R (s + 1)).card ≤ s := by simpa using Finset.card_le_univ (R (s + 1))
        omega
      obtain ⟨d, hds, hfix⟩ := hex_fix
      have hu2_d : u₂ ∈ R d := by
        have hpath := hconn u₁ u₂
        induction hpath with
        | refl =>
          clear hfix hds
          induction d with
          | zero => simp [R, slotReach]
          | succ d ihd => exact hR_mono d ihd
        | tail _ hadj ihp =>
          rw [hfix]
          simp only [R, slotReach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr ⟨_, ihp, hadj⟩
      have hmono_le : ∀ a b, a ≤ b → R a ⊆ R b := by
        intro a b hab
        induction hab with
        | refl => exact Finset.Subset.rfl
        | step _ ih => exact ih.trans (hR_mono _)
      exact hmono_le d s hds hu2_d
    exact hR_bound s u₂ hR_all
  refine vecDiam_le_of_forall_abs_sub _ (by positivity) fun u₁ u₂ => ?_
  calc
    |Y 0 u₁ - Y 0 u₂| ≤ (s : ℝ) * (3 * totC) := hpath_le u₁ u₂
    _ = 3 * (s : ℝ) * totC := by ring

/-- Helper for `spacing_lemma`: for fixed `s ≥ 1`, `c > 0`, `C ≥ 0`, `A ≥ 0`, `δ > 0`,
if `marks.card > K₁`, strictly fewer than `δ * marks.card` marks have `vecDiam (Y t.castSucc) ≤ A`. -/
private lemma spacing_low_diam_bound {s : ℕ} (hs : 1 ≤ s) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ K₁ : ℕ, ∀ (N : ℕ) (blks : Fin N → (Fin s → ℕ))
      (Y : Fin (N + 1) → (Fin s → ℝ)) (u : Fin N → (Fin s → ℝ))
      (P : ℝ) (marks : Finset (Fin N)) (slot : Fin N → Fin s) (prm : Fin N → ℕ),
      (∀ t : Fin N, Y t.castSucc = blockAvg (blks t) (Y t.succ) - u t) →
      (∀ t i, 0 ≤ u t i) →
      (∀ t ∈ marks, c ≤ u t (slot t) ∧ (prm t).Prime ∧ |Y t.castSucc (slot t) - ((prm t : ℝ) - P)| ≤ 1) →
      (∑ t : Fin N, (withinBlockDiff2 (blks t) (Y t.succ) + l1Norm (u t))) ≤ C * (marks.card : ℝ) →
      K₁ < marks.card →
      ((marks.filter fun t => vecDiam (Y t.castSucc) ≤ A).card : ℝ) < δ * (marks.card : ℝ) := by
      classical
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      let R_mult : ℝ := 1 + 2 * (s : ℝ) * (A + 1) / c
      have hR_pos : 0 < R_mult := by positivity
      let ε : ℝ := δ / (2 * R_mult * (C / (s : ℝ) + 1))
      have hε_pos : 0 < ε := by positivity
      obtain ⟨C_sieve, hC_sieve_nn, hsieve⟩ := primorial_sieve ε hε_pos
      let K₁ : ℕ := ⌈(2 * R_mult * (ε * (2 * (A + 1)) + C_sieve) + 1) / δ⌉₊ + 1
      refine ⟨K₁, fun N blks Y u P marks slot prm hrec hu_nn hmark hcost hKbig => ?_⟩
      -- Mean increases by `l1Norm (u t) / s` at each step, and by `≥ c / s` at each mark.
      have hmean_step : ∀ t : Fin N, vecMean (Y t.succ) - vecMean (Y t.castSucc) = l1Norm (u t) / (s : ℝ) := by
        intro t
        unfold vecMean l1Norm
        have hsum_eq : ∑ i : Fin s, Y t.castSucc i = (∑ i : Fin s, Y t.succ i) - ∑ i : Fin s, u t i := by
          calc
            ∑ i : Fin s, Y t.castSucc i
                = ∑ i : Fin s, (blockAvg (blks t) (Y t.succ) i - u t i) :=
                  Finset.sum_congr rfl fun i _ => congrFun (hrec t) i
            _ = (∑ i : Fin s, blockAvg (blks t) (Y t.succ) i) - ∑ i : Fin s, u t i :=
                  Finset.sum_sub_distrib _ _
            _ = (∑ i : Fin s, Y t.succ i) - ∑ i : Fin s, u t i := by rw [sum_blockAvg]
        have habs_u : ∑ i : Fin s, |u t i| = ∑ i : Fin s, u t i :=
          Finset.sum_congr rfl fun i _ => abs_of_nonneg (hu_nn t i)
        rw [hsum_eq, habs_u]
        ring
      have hmean_mono : Monotone (fun t : Fin (N + 1) => vecMean (Y t)) := by
        refine Fin.monotone_iff_le_succ.mpr fun t => ?_
        have h := hmean_step t
        have hnn : 0 ≤ l1Norm (u t) / (s : ℝ) := div_nonneg (l1Norm_nonneg _) hs_pos.le
        linarith
      have hmean_range : vecMean (Y (Fin.last N)) - vecMean (Y 0) ≤ (C / (s : ℝ)) * (marks.card : ℝ) := by
        have htele : vecMean (Y (Fin.last N)) - vecMean (Y 0) =
            (∑ t : Fin N, l1Norm (u t)) / (s : ℝ) := by
          have h : ∀ k : ℕ, (hk : k ≤ N) →
              vecMean (Y ⟨k, by omega⟩) - vecMean (Y 0) =
                (∑ t ∈ Finset.range k, if h' : t < N then l1Norm (u ⟨t, h'⟩) else 0) / (s : ℝ) := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              rw [Finset.sum_range_succ, add_div, ← ih (by omega)]
              have hlt : k < N := by omega
              simp only [hlt, ↓reduceDIte]
              have hs' := hmean_step ⟨k, hlt⟩
              change vecMean (Y ⟨k + 1, _⟩) - vecMean (Y 0) = _
              have : vecMean (Y ⟨k + 1, by omega⟩) - vecMean (Y ⟨k, by omega⟩) =
                  l1Norm (u ⟨k, hlt⟩) / (s : ℝ) := hs'
              linarith
          have hN := h N le_rfl
          have hsum_eq : ∑ t ∈ Finset.range N, (if h' : t < N then l1Norm (u ⟨t, h'⟩) else 0) =
              ∑ t : Fin N, l1Norm (u t) := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun t _ => by simp [t.2]
          rw [← hsum_eq]; exact hN
        rw [htele]
        have hsum_le : ∑ t : Fin N, l1Norm (u t) ≤ C * (marks.card : ℝ) := by
          calc
            ∑ t : Fin N, l1Norm (u t)
                ≤ ∑ t : Fin N, (withinBlockDiff2 (blks t) (Y t.succ) + l1Norm (u t)) :=
                  Finset.sum_le_sum fun t _ => by linarith [withinBlockDiff2_nonneg (blks t) (Y t.succ)]
            _ ≤ C * (marks.card : ℝ) := hcost
        calc
          (∑ t : Fin N, l1Norm (u t)) / (s : ℝ) ≤ (C * (marks.card : ℝ)) / (s : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hs_pos.le
          _ = (C / (s : ℝ)) * (marks.card : ℝ) := by ring
      -- Mean jump between any two marks `t₁ < t₂` is at least `c / s` per intervening mark!
      have hmark_step : ∀ t ∈ marks, c / (s : ℝ) ≤ vecMean (Y t.succ) - vecMean (Y t.castSucc) := by
        intro t ht
        rw [hmean_step t]
        have hl1 : c ≤ l1Norm (u t) := by
          calc
            c ≤ u t (slot t) := (hmark t ht).1
            _ = |u t (slot t)| := (abs_of_nonneg (hu_nn t (slot t))).symm
            _ ≤ l1Norm (u t) :=
              Finset.single_le_sum (f := fun i => |u t i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
        exact div_le_div_of_nonneg_right hl1 hs_pos.le
      -- Every mark `t ∈ low` maps `prm t` into `[U, U + V]` where `U = P + vecMean (Y 0) - (A + 1)`.
      let low := marks.filter fun t => vecDiam (Y t.castSucc) ≤ A
      let U_lo : ℝ := P + vecMean (Y 0) - (A + 1)
      let V_len : ℝ := (C / (s : ℝ)) * (marks.card : ℝ) + 2 * (A + 1)
      have hV_nn : 0 ≤ V_len := by positivity
      have hprm_in : ∀ t ∈ low, prm t ∈ (Finset.Icc ⌊max U_lo 0⌋₊ ⌈max (U_lo + V_len) 0⌉₊).filter Nat.Prime := by
        intro t ht
        have ht_m : t ∈ marks := (Finset.mem_filter.mp ht).1
        have ht_d : vecDiam (Y t.castSucc) ≤ A := (Finset.mem_filter.mp ht).2
        have hmt := hmark t ht_m
        have hmean_diff : |vecMean (Y t.castSucc) - ((prm t : ℝ) - P)| ≤ A + 1 := by
          have h1 := abs_sub_vecMean_le_vecDiam (Y t.castSucc) (slot t)
          have h2 : |Y t.castSucc (slot t) - ((prm t : ℝ) - P)| ≤ 1 := hmt.2.2
          have htri : |vecMean (Y t.castSucc) - ((prm t : ℝ) - P)| ≤
              |vecMean (Y t.castSucc) - Y t.castSucc (slot t)| + |Y t.castSucc (slot t) - ((prm t : ℝ) - P)| := by
            have := abs_add_le (vecMean (Y t.castSucc) - Y t.castSucc (slot t))
              (Y t.castSucc (slot t) - ((prm t : ℝ) - P))
            simpa [sub_add_sub_cancel] using this
          rw [abs_sub_comm] at h1
          linarith
        have hm0 : vecMean (Y 0) ≤ vecMean (Y t.castSucc) := hmean_mono (Fin.zero_le _)
        have hmN : vecMean (Y t.castSucc) ≤ vecMean (Y (Fin.last N)) := hmean_mono (Fin.le_last _)
        have hp_lo : U_lo ≤ (prm t : ℝ) := by
          have := (abs_le.mp hmean_diff).2
          dsimp [U_lo]; linarith
        have hp_hi : (prm t : ℝ) ≤ U_lo + V_len := by
          have := (abs_le.mp hmean_diff).1
          dsimp [U_lo, V_len]; linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hmt.2.1⟩
        · exact Nat.floor_le_of_le (max_le hp_lo (Nat.cast_nonneg _))
        · have : ((prm t : ℕ) : ℝ) ≤ max (U_lo + V_len) 0 := le_trans hp_hi (le_max_left _ _)
          exact_mod_cast le_trans this (Nat.le_ceil _)
      -- Each prime `q` occurs for at most `R_mult` marks in `low`!
      have hfiber_le : ∀ q : ℕ, ((low.filter fun t => prm t = q).card : ℝ) ≤ R_mult := by
        intro q
        let F := low.filter fun t => prm t = q
        by_cases hF : F.Nonempty
        · let t_min := F.min' hF
          let t_max := F.max' hF
          have hmin_mem : t_min ∈ F := Finset.min'_mem F hF
          have hmax_mem : t_max ∈ F := Finset.max'_mem F hF
          -- Mean gap from `t_min` to `t_max` is at least `(F.card - 1) * (c / s)`.
          have hgap_lo : ((F.card - 1 : ℕ) : ℝ) * (c / (s : ℝ)) ≤
              vecMean (Y t_max.castSucc) - vecMean (Y t_min.castSucc) := by
            let F' := F.erase t_max
            have hF'_card : F'.card = F.card - 1 := Finset.card_erase_of_mem hmax_mem
            have hsum_le : ∑ t ∈ F', (vecMean (Y t.succ) - vecMean (Y t.castSucc)) ≤
                vecMean (Y t_max.castSucc) - vecMean (Y t_min.castSucc) := by
              -- Sum over `t ∈ [t_min, t_max)`.
              let I := Finset.univ.filter fun t : Fin N => t_min.1 ≤ t.1 ∧ t.1 < t_max.1
              have hsub : F' ⊆ I := by
                intro t ht
                have htm := Finset.mem_of_mem_erase ht
                have hne : t ≠ t_max := Finset.ne_of_mem_erase ht
                have hle1 : t_min ≤ t := Finset.min'_le F t htm
                have hle2 : t ≤ t_max := Finset.le_max' F t htm
                have hlt2 : t < t_max := lt_of_le_of_ne hle2 hne
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle1, Fin.lt_def.mp hlt2⟩
              have hnn : ∀ t ∈ I, 0 ≤ vecMean (Y t.succ) - vecMean (Y t.castSucc) := fun t _ => by
                rw [hmean_step t]; exact div_nonneg (l1Norm_nonneg _) hs_pos.le
              have hI_sum : ∑ t ∈ I, (vecMean (Y t.succ) - vecMean (Y t.castSucc)) =
                  vecMean (Y t_max.castSucc) - vecMean (Y t_min.castSucc) := by
                have hmin_le_max : t_min.1 ≤ t_max.1 := Finset.min'_le F t_max hmax_mem
                have htele : ∀ d : ℕ, (hd : t_min.1 + d ≤ N) →
                    ∑ t ∈ Finset.univ.filter (fun t : Fin N => t_min.1 ≤ t.1 ∧ t.1 < t_min.1 + d),
                      (vecMean (Y t.succ) - vecMean (Y t.castSucc)) =
                    vecMean (Y ⟨t_min.1 + d, by omega⟩) - vecMean (Y t_min.castSucc) := by
                  intro d
                  induction d with
                  | zero =>
                    intro _
                    have hemp : Finset.univ.filter (fun t : Fin N => t_min.1 ≤ t.1 ∧ t.1 < t_min.1 + 0) = ∅ := by
                      ext t; simp
                    rw [hemp, Finset.sum_empty]
                    have : (⟨t_min.1 + 0, by omega⟩ : Fin (N + 1)) = t_min.castSucc := by ext; simp
                    rw [this, sub_self]
                  | succ d ih =>
                    intro hd
                    let t_new : Fin N := ⟨t_min.1 + d, by omega⟩
                    have hins : Finset.univ.filter (fun t : Fin N => t_min.1 ≤ t.1 ∧ t.1 < t_min.1 + (d + 1)) =
                        insert t_new (Finset.univ.filter (fun t : Fin N => t_min.1 ≤ t.1 ∧ t.1 < t_min.1 + d)) := by
                      ext t
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, t_new]
                      constructor
                      · rintro ⟨h1, h2⟩
                        by_cases hteq : t.1 = t_min.1 + d
                        · exact Or.inl (Fin.ext hteq)
                        · exact Or.inr ⟨h1, by omega⟩
                      · rintro (rfl | ⟨h1, h2⟩)
                        · dsimp [t_new]; omega
                        · omega
                    have hnot : t_new ∉ Finset.univ.filter (fun t : Fin N => t_min.1 ≤ t.1 ∧ t.1 < t_min.1 + d) := by
                      simp [t_new]
                    rw [hins, Finset.sum_insert hnot, ih (by omega)]
                    have h1 : t_new.castSucc = ⟨t_min.1 + d, by omega⟩ := Fin.ext (by simp [t_new])
                    have h2 : t_new.succ = ⟨t_min.1 + (d + 1), by omega⟩ :=
                      Fin.ext (by simp only [Fin.val_succ, t_new]; omega)
                    rw [h1, h2]; ring
                have hres := htele (t_max.1 - t_min.1) (by omega)
                have hadd : t_min.1 + (t_max.1 - t_min.1) = t_max.1 := Nat.add_sub_cancel' hmin_le_max
                have hI_eq : I = Finset.univ.filter (fun t : Fin N => t_min.1 ≤ t.1 ∧ t.1 < t_min.1 + (t_max.1 - t_min.1)) := by
                  ext t; simp [I, hadd]
                have hmax_eq : (⟨t_min.1 + (t_max.1 - t_min.1), by omega⟩ : Fin (N + 1)) = t_max.castSucc := by
                  ext; simp [hadd]
                rw [hI_eq, hres, hmax_eq]
              rw [← hI_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun t ht _ => hnn t ht
            calc
              ((F.card - 1 : ℕ) : ℝ) * (c / (s : ℝ))
                  = ∑ _t ∈ F', (c / (s : ℝ)) := by rw [Finset.sum_const, hF'_card, nsmul_eq_mul]
              _ ≤ ∑ t ∈ F', (vecMean (Y t.succ) - vecMean (Y t.castSucc)) :=
                  Finset.sum_le_sum fun t ht => hmark_step t (Finset.mem_filter.mp (Finset.mem_filter.mp
                    (Finset.mem_of_mem_erase ht)).1).1
              _ ≤ vecMean (Y t_max.castSucc) - vecMean (Y t_min.castSucc) := hsum_le
          -- Both `vecMean (Y t_min.castSucc)` and `vecMean (Y t_max.castSucc)` are within `A + 1` of `q - P`.
          have hdist : ∀ t ∈ F, |vecMean (Y t.castSucc) - ((q : ℝ) - P)| ≤ A + 1 := by
            intro t ht
            have hlow := (Finset.mem_filter.mp ht).1
            have hq : prm t = q := (Finset.mem_filter.mp ht).2
            have ht_m : t ∈ marks := (Finset.mem_filter.mp hlow).1
            have ht_d : vecDiam (Y t.castSucc) ≤ A := (Finset.mem_filter.mp hlow).2
            have h1 := abs_sub_vecMean_le_vecDiam (Y t.castSucc) (slot t)
            have h2 := (hmark t ht_m).2.2
            rw [hq] at h2
            have htri := abs_add_le (vecMean (Y t.castSucc) - Y t.castSucc (slot t))
              (Y t.castSucc (slot t) - ((q : ℝ) - P))
            rw [sub_add_sub_cancel] at htri
            rw [abs_sub_comm] at h1
            linarith
          have hgap_hi : vecMean (Y t_max.castSucc) - vecMean (Y t_min.castSucc) ≤ 2 * (A + 1) := by
            have h1 := (abs_le.mp (hdist t_max hmax_mem)).2
            have h2 := (abs_le.mp (hdist t_min hmin_mem)).1
            linarith
          have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr hF
          have hsub_cast : ((F.card - 1 : ℕ) : ℝ) = (F.card : ℝ) - 1 := by
            simpa using (Nat.cast_sub (R := ℝ) hF_pos)
          have hcs_pos : 0 < c / (s : ℝ) := div_pos hc hs_pos
          have hle1 : (F.card : ℝ) - 1 ≤ (2 * (A + 1)) / (c / (s : ℝ)) := by
            rw [le_div_iff₀ hcs_pos]
            linarith [hsub_cast ▸ hgap_lo]
          dsimp [R_mult]
          have heq_div : (2 * (A + 1)) / (c / (s : ℝ)) = 2 * (s : ℝ) * (A + 1) / c := by
            field_simp [hs_pos.ne', hc.ne']
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hF
          change (F.card : ℝ) ≤ R_mult
          rw [hF, Finset.card_empty, Nat.cast_zero]
          exact hR_pos.le
      -- Combine fiber bound with primorial sieve!
      let P_set := (Finset.Icc ⌊max U_lo 0⌋₊ ⌈max (U_lo + V_len) 0⌉₊).filter Nat.Prime
      have hlow_card : (low.card : ℝ) ≤ R_mult * (P_set.card : ℝ) := by
        have hsum_card : low.card = ∑ q ∈ P_set, (low.filter fun t => prm t = q).card :=
          Finset.card_eq_sum_card_fiberwise hprm_in
        rw [hsum_card, Nat.cast_sum]
        calc
          ∑ q ∈ P_set, ((low.filter fun t => prm t = q).card : ℝ)
              ≤ ∑ _q ∈ P_set, R_mult := Finset.sum_le_sum fun q _ => hfiber_le q
          _ = R_mult * (P_set.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsieve_bd := hsieve U_lo V_len hV_nn
      have hK_real : (2 * R_mult * (ε * (2 * (A + 1)) + C_sieve) + 1) / δ < (marks.card : ℝ) := by
        have h1 : (K₁ : ℝ) < (marks.card : ℝ) := by exact_mod_cast hKbig
        have h2 : (2 * R_mult * (ε * (2 * (A + 1)) + C_sieve) + 1) / δ ≤ (K₁ : ℝ) := by
          dsimp [K₁]
          have hceil := Nat.le_ceil ((2 * R_mult * (ε * (2 * (A + 1)) + C_sieve) + 1) / δ)
          push_cast; linarith
        linarith
      have hterm1 : R_mult * (ε * ((C / (s : ℝ)) * (marks.card : ℝ))) ≤ (δ / 2) * (marks.card : ℝ) := by
        have hC_lt : C / (s : ℝ) ≤ C / (s : ℝ) + 1 := by linarith
        have h1 : R_mult * ε * (C / (s : ℝ)) ≤ δ / 2 := by
          dsimp [ε]
          have hden_pos : 0 < 2 * R_mult * (C / (s : ℝ) + 1) := by positivity
          have : R_mult * (δ / (2 * R_mult * (C / (s : ℝ) + 1))) * (C / (s : ℝ)) =
              (δ / 2) * ((C / (s : ℝ)) / (C / (s : ℝ) + 1)) := by
            field_simp [hR_pos.ne', hden_pos.ne']
          rw [this]
          have hfrac : (C / (s : ℝ)) / (C / (s : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) marks.card]
      have hterm2 : R_mult * (ε * (2 * (A + 1)) + C_sieve) < (δ / 2) * (marks.card : ℝ) := by
        have hmul := (div_lt_iff₀ hδ).mp hK_real
        linarith
      calc
        (low.card : ℝ) ≤ R_mult * (P_set.card : ℝ) := hlow_card
        _ ≤ R_mult * (ε * V_len + C_sieve) := mul_le_mul_of_nonneg_left hsieve_bd hR_pos.le
        _ = R_mult * (ε * ((C / (s : ℝ)) * (marks.card : ℝ))) +
              R_mult * (ε * (2 * (A + 1)) + C_sieve) := by dsimp [V_len]; ring
        _ < (δ / 2) * (marks.card : ℝ) + (δ / 2) * (marks.card : ℝ) := add_lt_add_of_le_of_lt hterm1 hterm2
        _ = δ * (marks.card : ℝ) := by ring

/-- **Spacing lemma (§5):**
For fixed `s ≥ 1`, `c > 0`, `C ≥ 0`, if `Y_t = blockAvg (blks t) Y_{t+1} - u_t` with `u_t ≥ 0`
and total cost `∑ (withinBlockDiff2 + l1Norm u_t) ≤ C * marks.card`, where each marked date
has a slot with shift `≥ c` whose value is within `1` of `p - P` for some prime `p` and common
real `P`, then `marks.card` is bounded solely in terms of `s, c, C`. -/
theorem spacing_lemma :
    ∀ (s : ℕ), 1 ≤ s → ∀ (c C : ℝ), 0 < c → 0 ≤ C →
      ∃ K₀ : ℕ, ∀ (N : ℕ) (blks : Fin N → (Fin s → ℕ))
        (Y : Fin (N + 1) → (Fin s → ℝ)) (u : Fin N → (Fin s → ℝ))
        (P : ℝ) (marks : Finset (Fin N)) (slot : Fin N → Fin s) (prm : Fin N → ℕ),
        (∀ t : Fin N, Y t.castSucc = blockAvg (blks t) (Y t.succ) - u t) →
        (∀ t i, 0 ≤ u t i) →
        (∀ t ∈ marks, c ≤ u t (slot t) ∧ (prm t).Prime ∧ |Y t.castSucc (slot t) - ((prm t : ℝ) - P)| ≤ 1) →
        (∑ t : Fin N, (withinBlockDiff2 (blks t) (Y t.succ) + l1Norm (u t))) ≤ C * (marks.card : ℝ) →
        marks.card ≤ K₀ := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs c C hc hC
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Base case `s = 1`: every vector has diameter `0`!
    by_cases hs1 : s = 1
    · subst hs1
      obtain ⟨K₁, hK₁⟩ := spacing_low_diam_bound hs hc hC 0 1 le_rfl one_pos
      refine ⟨K₁, fun N blks Y u P marks slot prm hrec hu_nn hmark hcost => ?_⟩
      by_contra hbig
      push Not at hbig
      have hlt := hK₁ N blks Y u P marks slot prm hrec hu_nn hmark hcost hbig
      have hall : marks.filter (fun t => vecDiam (Y t.castSucc) ≤ 0) = marks := by
        ext t
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _
        exact vecDiam_le_of_forall_abs_sub _ le_rfl fun i j => by
          rw [Subsingleton.elim i j, sub_self, abs_zero]
      rw [hall, one_mul] at hlt
      exact lt_irrefl _ hlt
    · -- Inductive step `s ≥ 2`: pick `L` so `L / s` exceeds all smaller-slot bounds with `(c, 2 * s * C)`.
      have hsmaller : ∃ B_sub : ℕ, ∀ s' : ℕ, 1 ≤ s' → s' < s →
          ∀ (N : ℕ) (blks : Fin N → (Fin s' → ℕ))
            (Y : Fin (N + 1) → (Fin s' → ℝ)) (u : Fin N → (Fin s' → ℝ))
            (P : ℝ) (marks : Finset (Fin N)) (slot : Fin N → Fin s') (prm : Fin N → ℕ),
            (∀ t : Fin N, Y t.castSucc = blockAvg (blks t) (Y t.succ) - u t) →
            (∀ t i, 0 ≤ u t i) →
            (∀ t ∈ marks, c ≤ u t (slot t) ∧ (prm t).Prime ∧ |Y t.castSucc (slot t) - ((prm t : ℝ) - P)| ≤ 1) →
            (∑ t : Fin N, (withinBlockDiff2 (blks t) (Y t.succ) + l1Norm (u t))) ≤
              (2 * (s : ℝ) * C) * (marks.card : ℝ) →
            marks.card ≤ B_sub := by
        have hstep_b : ∀ s' : Fin s, ∃ K' : ℕ, 1 ≤ s'.1 →
            ∀ (N : ℕ) (blks : Fin N → (Fin s'.1 → ℕ))
              (Y : Fin (N + 1) → (Fin s'.1 → ℝ)) (u : Fin N → (Fin s'.1 → ℝ))
              (P : ℝ) (marks : Finset (Fin N)) (slot : Fin N → Fin s'.1) (prm : Fin N → ℕ),
              (∀ t : Fin N, Y t.castSucc = blockAvg (blks t) (Y t.succ) - u t) →
              (∀ t i, 0 ≤ u t i) →
              (∀ t ∈ marks, c ≤ u t (slot t) ∧ (prm t).Prime ∧ |Y t.castSucc (slot t) - ((prm t : ℝ) - P)| ≤ 1) →
              (∑ t : Fin N, (withinBlockDiff2 (blks t) (Y t.succ) + l1Norm (u t))) ≤
                (2 * (s : ℝ) * C) * (marks.card : ℝ) →
              marks.card ≤ K' := by
          intro s'
          by_cases h1 : 1 ≤ s'.1
          · obtain ⟨K', hK'⟩ := ih s'.1 s'.2 h1 c (2 * (s : ℝ) * C) hc (by positivity)
            exact ⟨K', fun _ => hK'⟩
          · exact ⟨0, fun h => absurd h h1⟩
        choose K_fn hK_fn using hstep_b
        refine ⟨Finset.univ.sup K_fn, fun s' hs'1 hs'lt => ?_⟩
        intro N blks Y u P marks slot prm h1 h2 h3 h4
        exact le_trans (hK_fn ⟨s', hs'lt⟩ hs'1 N blks Y u P marks slot prm h1 h2 h3 h4)
          (Finset.le_sup (f := K_fn) (Finset.mem_univ (⟨s', hs'lt⟩ : Fin s)))
      obtain ⟨B_sub, hB_sub⟩ := hsmaller
      let L : ℕ := s * (B_sub + 1)
      have hL_pos : 0 < L := Nat.mul_pos (by omega) (Nat.succ_pos _)
      let A : ℝ := 6 * (s : ℝ) * C * (L : ℝ)
      have hA_nn : 0 ≤ A := by positivity
      let δ : ℝ := 1 / (4 * (L : ℝ))
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨K₁, hK₁⟩ := spacing_low_diam_bound hs hc hC A δ hA_nn hδ_pos
      refine ⟨max K₁ (4 * L), fun N blks Y u P marks slot prm hrec hu_nn hmark hcost => ?_⟩
      by_contra hbig
      push Not at hbig
      have hK_gt_K1 : K₁ < marks.card := lt_of_le_of_lt (le_max_left _ _) hbig
      have hK_gt_4L : 4 * L < marks.card := lt_of_le_of_lt (le_max_right _ _) hbig
      have hlow_lt := hK₁ N blks Y u P marks slot prm hrec hu_nn hmark hcost hK_gt_K1
      -- Order the marks strictly as `m_0 < m_1 < ... < m_{K-1}` and group into `G = K / L` groups of size `L`.
      let emb : Fin marks.card ↪o Fin N := marks.orderEmbOfFin rfl
      let G : ℕ := marks.card / L
      have hGL : G * L ≤ marks.card := Nat.div_mul_le_self marks.card L
      have hidx_lt : ∀ (g : Fin G) (j : ℕ), j < L → g.1 * L + j < marks.card := by
        intro g j hj
        have h1 : (g.1 + 1) * L ≤ G * L := Nat.mul_le_mul_right L g.2
        have h2 : (g.1 + 1) * L = g.1 * L + L := Nat.succ_mul g.1 L
        omega
      let grpMarks (g : Fin G) : Finset (Fin N) :=
        Finset.univ.image fun j : Fin L => emb ⟨g.1 * L + j.1, hidx_lt g j.1 j.2⟩
      let grpFirst (g : Fin G) : Fin N := emb ⟨g.1 * L, by
        simpa using hidx_lt g 0 hL_pos⟩
      let grpLast (g : Fin G) : Fin N := emb ⟨g.1 * L + (L - 1), hidx_lt g (L - 1) (by omega)⟩
      let grpSteps (g : Fin G) : Finset (Fin N) :=
        Finset.univ.filter fun t : Fin N => (grpFirst g).1 ≤ t.1 ∧ t.1 ≤ (grpLast g).1
      -- Group step intervals are pairwise disjoint!
      have hgrp_disj : ∀ g₁ g₂ : Fin G, g₁ ≠ g₂ → Disjoint (grpSteps g₁) (grpSteps g₂) := by
        intro g₁ g₂ hne
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        have h1 := (Finset.mem_filter.mp ht₁).2
        have h2 := (Finset.mem_filter.mp ht₂).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep_lt : g₁.1 * L + (L - 1) < g₂.1 * L := by
            have hA : (g₁.1 + 1) * L ≤ g₂.1 * L := Nat.mul_le_mul_right L (Fin.lt_def.mp hlt)
            have hB : (g₁.1 + 1) * L = g₁.1 * L + L := Nat.succ_mul g₁.1 L
            omega
          have hidx : (⟨g₁.1 * L + (L - 1), hidx_lt g₁ (L - 1) (by omega)⟩ : Fin marks.card) <
              ⟨g₂.1 * L, by simpa using hidx_lt g₂ 0 hL_pos⟩ :=
            Fin.lt_def.mpr hstep_lt
          have := Fin.lt_def.mp (emb.strictMono hidx)
          dsimp [grpLast, grpFirst] at h1 h2; omega
        · have hstep_lt : g₂.1 * L + (L - 1) < g₁.1 * L := by
            have hA : (g₂.1 + 1) * L ≤ g₁.1 * L := Nat.mul_le_mul_right L (Fin.lt_def.mp hgt)
            have hB : (g₂.1 + 1) * L = g₂.1 * L + L := Nat.succ_mul g₂.1 L
            omega
          have hidx : (⟨g₂.1 * L + (L - 1), hidx_lt g₂ (L - 1) (by omega)⟩ : Fin marks.card) <
              ⟨g₁.1 * L, by simpa using hidx_lt g₁ 0 hL_pos⟩ :=
            Fin.lt_def.mpr hstep_lt
          have := Fin.lt_def.mp (emb.strictMono hidx)
          dsimp [grpLast, grpFirst] at h1 h2; omega
      let cost (t : Fin N) : ℝ := withinBlockDiff2 (blks t) (Y t.succ) + l1Norm (u t)
      have hcost_nn : ∀ t : Fin N, 0 ≤ cost t := fun t =>
        add_nonneg (withinBlockDiff2_nonneg _ _) (l1Norm_nonneg _)
      -- At least `G - K / (2 L)` groups have cost `≤ 2 * C * L`.
      let goodGroups : Finset (Fin G) :=
        Finset.univ.filter fun g : Fin G => ∑ t ∈ grpSteps g, cost t ≤ 2 * C * (L : ℝ)
      have hgood_card : δ * (marks.card : ℝ) ≤ (goodGroups.card : ℝ) := by
        let badGroups := Finset.univ.filter fun g : Fin G => ¬ (∑ t ∈ grpSteps g, cost t ≤ 2 * C * (L : ℝ))
        have hbad_le : (badGroups.card : ℝ) * (2 * C * (L : ℝ)) ≤ C * (marks.card : ℝ) := by
          have hsum_bad : ∑ g ∈ badGroups, ∑ t ∈ grpSteps g, cost t ≤ ∑ t : Fin N, cost t := by
            rw [← Finset.sum_biUnion]
            · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hcost_nn t
            · intro g₁ _ g₂ _ hne; exact hgrp_disj g₁ g₂ hne
          calc
            (badGroups.card : ℝ) * (2 * C * (L : ℝ))
                = ∑ _g ∈ badGroups, (2 * C * (L : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ g ∈ badGroups, ∑ t ∈ grpSteps g, cost t := by
                refine Finset.sum_le_sum fun g hg => ?_
                have := (Finset.mem_filter.mp hg).2; linarith
            _ ≤ ∑ t : Fin N, cost t := hsum_bad
            _ ≤ C * (marks.card : ℝ) := hcost
        have hsplit_g : goodGroups.card + badGroups.card = G := by
          have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G)))
            (p := fun g : Fin G => ∑ t ∈ grpSteps g, cost t ≤ 2 * C * (L : ℝ))
          rw [Finset.card_univ, Fintype.card_fin] at h
          exact h
        have hG_ge : (marks.card : ℝ) / (L : ℝ) - 1 ≤ (G : ℝ) := by
          have h1 : marks.card < (G + 1) * L := by
            dsimp [G]
            have hdm := Nat.div_add_mod marks.card L
            have hmod := Nat.mod_lt marks.card hL_pos
            rw [Nat.add_mul, Nat.one_mul]; linarith
          have h1r : (marks.card : ℝ) < ((G : ℝ) + 1) * (L : ℝ) := by exact_mod_cast h1
          have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
          have := (div_lt_iff₀ hLr).mpr h1r
          linarith
        by_cases hC0 : C = 0
        · have hbad0 : badGroups.card = 0 := by
            refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun g hg => ?_)
            have hgt : 0 < ∑ t ∈ grpSteps g, cost t := by
              have := (Finset.mem_filter.mp hg).2; rw [hC0] at this; linarith
            have hle : ∑ t ∈ grpSteps g, cost t ≤ 0 := by
              calc
                ∑ t ∈ grpSteps g, cost t ≤ ∑ t : Fin N, cost t :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hcost_nn t
                _ ≤ 0 := by rw [hC0, zero_mul] at hcost; exact hcost
            linarith
          have hgood_eq : (goodGroups.card : ℝ) = (G : ℝ) := by exact_mod_cast (by omega : goodGroups.card = G)
          rw [hgood_eq]
          dsimp [δ]
          have h4L : 4 * (L : ℝ) < (marks.card : ℝ) := by exact_mod_cast hK_gt_4L
          have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
          have hdiv1 : (1 : ℝ) < (marks.card : ℝ) / (4 * (L : ℝ)) := by
            rw [one_lt_div (by positivity)]; linarith
          have hdiv2 : (marks.card : ℝ) / (L : ℝ) = 4 * ((marks.card : ℝ) / (4 * (L : ℝ))) := by
            field_simp [hLr.ne']
          have h3 : (1 / (4 * (L : ℝ))) * (marks.card : ℝ) = (marks.card : ℝ) / (4 * (L : ℝ)) := by ring
          linarith
        · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
          have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
          have hbad_div : (badGroups.card : ℝ) ≤ (marks.card : ℝ) / (2 * (L : ℝ)) := by
            have h1 : (badGroups.card : ℝ) * (2 * C * (L : ℝ)) ≤
                ((marks.card : ℝ) / (2 * (L : ℝ))) * (2 * C * (L : ℝ)) := by
              have : ((marks.card : ℝ) / (2 * (L : ℝ))) * (2 * C * (L : ℝ)) = C * (marks.card : ℝ) := by
                field_simp [hLr.ne']
              rw [this]; exact hbad_le
            exact le_of_mul_le_mul_right h1 (by positivity)
          have hsplit_r : (goodGroups.card : ℝ) + (badGroups.card : ℝ) = (G : ℝ) := by
            exact_mod_cast hsplit_g
          have h4L : 4 * (L : ℝ) < (marks.card : ℝ) := by exact_mod_cast hK_gt_4L
          have h1 : (1 : ℝ) ≤ (marks.card : ℝ) / (4 * (L : ℝ)) := by
            rw [one_le_div (by positivity)]; linarith
          have h2 : (marks.card : ℝ) / (L : ℝ) - (marks.card : ℝ) / (2 * (L : ℝ)) =
              2 * ((marks.card : ℝ) / (4 * (L : ℝ))) := by
            field_simp [hLr.ne']; ring
          dsimp [δ]
          have h3 : (1 / (4 * (L : ℝ))) * (marks.card : ℝ) = (marks.card : ℝ) / (4 * (L : ℝ)) := by ring
          linarith
      -- Every good group is connected on slots (else restrict to a component contradicting `hB_sub`),
      -- and hence its first mark has diameter `≤ A`!
      have hgood_low : ∀ g ∈ goodGroups, vecDiam (Y (grpFirst g).castSucc) ≤ A := by
        intro g hg
        have hg_cost : ∑ t ∈ grpSteps g, cost t ≤ 2 * C * (L : ℝ) := (Finset.mem_filter.mp hg).2
        let a := (grpFirst g).1
        let b_end := (grpLast g).1
        have hab : a ≤ b_end := by
          have hidx : (⟨g.1 * L, by simpa using hidx_lt g 0 hL_pos⟩ : Fin marks.card) ≤
              ⟨g.1 * L + (L - 1), hidx_lt g (L - 1) (by omega)⟩ := by
            simp [Fin.le_def]
          exact emb.monotone hidx
        let m_len : ℕ := b_end - a + 1
        let subBlks : Fin m_len → (Fin s → ℕ) := fun k => blks ⟨a + k.1, by omega⟩
        -- Step 1: Prove `SlotsConnected subBlks`.
        have hconn : SlotsConnected subBlks := by
          by_contra hdisc
          -- Partition `Fin s` into connected components of `SlotAdj subBlks`.
          let comp (u : Fin s) : Finset (Fin s) :=
            Finset.univ.filter fun v => Relation.ReflTransGen (SlotAdj subBlks) u v
          have hcomp_lt : ∀ u : Fin s, (comp u).card < s := by
            intro u
            by_contra hge
            push Not at hge
            have hcard_eq : (comp u).card = Fintype.card (Fin s) := by
              rw [Fintype.card_fin]
              exact le_antisymm (by simpa using Finset.card_le_univ (comp u)) hge
            have huniv : comp u = Finset.univ := Finset.eq_univ_of_card (comp u) hcard_eq
            apply hdisc
            intro x y
            have hx : Relation.ReflTransGen (SlotAdj subBlks) u x := by
              have hxm : x ∈ comp u := by rw [huniv]; exact Finset.mem_univ x
              exact (Finset.mem_filter.mp hxm).2
            have hy : Relation.ReflTransGen (SlotAdj subBlks) u y := by
              have hym : y ∈ comp u := by rw [huniv]; exact Finset.mem_univ y
              exact (Finset.mem_filter.mp hym).2
            have hsymm : ∀ {p q : Fin s}, Relation.ReflTransGen (SlotAdj subBlks) p q →
                Relation.ReflTransGen (SlotAdj subBlks) q p := by
              intro p q hr
              induction hr with
              | refl => exact .refl
              | tail _ hs' ih' => exact .trans (.single (by rcases hs' with ⟨t, ht⟩; exact ⟨t, ht.symm⟩)) ih'
            exact (hsymm hx).trans hy
          -- By pigeonhole over `u : Fin s`, some `u₀` has `comp u₀` containing `slot t` for `≥ L / s = B_sub + 1` marks of `grpMarks g`.
          have hgrpM_card : (grpMarks g).card = L := by
            rw [Finset.card_image_of_injective]
            · simp
            · intro j₁ j₂ heq
              have := emb.injective heq
              have hval := congrArg Fin.val this
              simp at hval; ext; omega
          have hex_u₀ : ∃ u₀ : Fin s, B_sub + 1 ≤ ((grpMarks g).filter fun t => slot t ∈ comp u₀).card := by
            by_contra h
            push Not at h
            have hsum_lt : ∑ u : Fin s, ((grpMarks g).filter fun t => slot t = u).card < s * (B_sub + 1) := by
              calc
                ∑ u : Fin s, ((grpMarks g).filter fun t => slot t = u).card
                    ≤ ∑ u : Fin s, ((grpMarks g).filter fun t => slot t ∈ comp u).card := by
                      refine Finset.sum_le_sum fun u _ => Finset.card_le_card fun t ht => ?_
                      have ht' := Finset.mem_filter.mp ht
                      refine Finset.mem_filter.mpr ⟨ht'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                      rw [ht'.2]
                _ < ∑ _u : Fin s, (B_sub + 1) :=
                      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun u _ => h u)
                _ = s * (B_sub + 1) := by simp
            have hsum_eq : ∑ u : Fin s, ((grpMarks g).filter fun t => slot t = u).card = (grpMarks g).card :=
              (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
            rw [hsum_eq, hgrpM_card] at hsum_lt
            dsimp [L] at hsum_lt; omega
          obtain ⟨u₀, hu₀⟩ := hex_u₀
          let Uset := comp u₀
          let s' := Uset.card
          have hs'1 : 1 ≤ s' := Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
          have hs'lt : s' < s := hcomp_lt u₀
          let eU : Fin s' ≃ Uset := (Fintype.equivFinOfCardEq (Fintype.card_coe Uset)).symm
          -- Restrict `blks`, `Y`, `u` to the subinterval `[a, b_end]` and component `Uset`!
          let blks' : Fin m_len → (Fin s' → ℕ) := fun k i => subBlks k (eU i).1
          let Y' : Fin (m_len + 1) → (Fin s' → ℝ) := fun k i => Y ⟨a + k.1, by omega⟩ (eU i).1
          let u' : Fin m_len → (Fin s' → ℝ) := fun k i => u ⟨a + k.1, by omega⟩ (eU i).1
          let marks' : Finset (Fin m_len) :=
            Finset.univ.filter fun k => (⟨a + k.1, by omega⟩ : Fin N) ∈ (grpMarks g).filter fun t => slot t ∈ Uset
          have hU_closed : ∀ (k : Fin m_len) (i : Fin s'),
              slotBlock (subBlks k) (eU i).1 = (slotBlock (blks' k) i).map ⟨fun j => (eU j).1,
                fun j₁ j₂ h => eU.injective (Subtype.ext h)⟩ := by
            intro k i
            ext v
            simp only [slotBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              blks']
            constructor
            · intro hblk
              have hvU : v ∈ Uset := by
                have hiU := (Finset.mem_filter.mp (eU i).2).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiU.tail ⟨k, hblk.symm⟩⟩
              exact ⟨eU.symm ⟨v, hvU⟩, by rw [Equiv.apply_symm_apply]; exact hblk,
                by change (eU (eU.symm ⟨v, hvU⟩)).1 = v; rw [Equiv.apply_symm_apply]⟩
            · rintro ⟨j, hj, rfl⟩; exact hj
          have hrec' : ∀ k : Fin m_len, Y' k.castSucc = blockAvg (blks' k) (Y' k.succ) - u' k := by
            intro k
            funext i
            simp only [Pi.sub_apply, Y', u']
            have horig := congrFun (hrec ⟨a + k.1, by omega⟩) (eU i).1
            simp only [Pi.sub_apply] at horig
            have hcast : (⟨a + k.1, by omega⟩ : Fin N).castSucc = ⟨a + k.castSucc.1, by omega⟩ := rfl
            have hsucc : (⟨a + k.1, by omega⟩ : Fin N).succ = ⟨a + k.succ.1, by omega⟩ := by ext; simp; omega
            rw [← hcast, horig, hsucc]
            congr 1
            rw [blockAvg_apply, blockAvg_apply]
            have hmap := hU_closed k i
            change (∑ v ∈ slotBlock (subBlks k) (eU i).1, Y ⟨a + k.succ.1, _⟩ v) /
              ((slotBlock (subBlks k) (eU i).1).card : ℝ) = _
            rw [hmap, Finset.card_map, Finset.sum_map]
            rfl
          -- Bound `marks'.card ≥ B_sub + 1`.
          have hmarks'_card : B_sub + 1 ≤ marks'.card := by
            have hbij : marks'.card = ((grpMarks g).filter fun t => slot t ∈ Uset).card := by
              refine Finset.card_bij (fun k _ => (⟨a + k.1, by omega⟩ : Fin N)) ?_ ?_ ?_
              · intro k hk; exact (Finset.mem_filter.mp hk).2
              · intro k₁ _ k₂ _ heq; ext; have := congrArg Fin.val heq; simp at this; omega
              · intro t ht
                have htg : t ∈ grpMarks g := (Finset.mem_filter.mp ht).1
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp htg
                have hlo : a ≤ (emb ⟨g.1 * L + j.1, hidx_lt g j.1 j.2⟩).1 :=
                  emb.monotone (show (⟨g.1 * L, by simpa using hidx_lt g 0 hL_pos⟩ : Fin marks.card) ≤
                    ⟨g.1 * L + j.1, hidx_lt g j.1 j.2⟩ by simp [Fin.le_def])
                have hhi : (emb ⟨g.1 * L + j.1, hidx_lt g j.1 j.2⟩).1 ≤ b_end :=
                  emb.monotone (show (⟨g.1 * L + j.1, hidx_lt g j.1 j.2⟩ : Fin marks.card) ≤
                    ⟨g.1 * L + (L - 1), hidx_lt g (L - 1) (by omega)⟩ by
                    simp [Fin.le_def]; omega)
                refine ⟨⟨(emb ⟨g.1 * L + j.1, hidx_lt g j.1 j.2⟩).1 - a, by omega⟩, ?_, by ext; simp; omega⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have heq_t : (⟨a + ((emb ⟨g.1 * L + j.1, hidx_lt g j.1 j.2⟩).1 - a), by omega⟩ : Fin N) =
                    emb ⟨g.1 * L + j.1, hidx_lt g j.1 j.2⟩ := by ext; simp; omega
                rwa [heq_t]
            dsimp [Uset] at hbij
            omega
          -- Define `slot'` and `prm'` on `Fin m_len`.
          let slot' (k : Fin m_len) : Fin s' :=
            if hk : slot ⟨a + k.1, by omega⟩ ∈ Uset then eU.symm ⟨slot ⟨a + k.1, by omega⟩, hk⟩
            else ⟨0, by omega⟩
          let prm' (k : Fin m_len) : ℕ := prm ⟨a + k.1, by omega⟩
          have hmark' : ∀ k ∈ marks', c ≤ u' k (slot' k) ∧ (prm' k).Prime ∧
              |Y' k.castSucc (slot' k) - ((prm' k : ℝ) - P)| ≤ 1 := by
            intro k hk
            have hk_mem := Finset.mem_filter.mp (Finset.mem_filter.mp hk).2
            have htm : (⟨a + k.1, by omega⟩ : Fin N) ∈ marks := by
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk_mem.1
              rw [← hj]
              exact Finset.orderEmbOfFin_mem marks rfl _
            have hsu : slot ⟨a + k.1, by omega⟩ ∈ Uset := hk_mem.2
            have hslot_eq : (eU (slot' k)).1 = slot ⟨a + k.1, by omega⟩ := by simp [slot', hsu]
            have hm := hmark ⟨a + k.1, by omega⟩ htm
            refine ⟨?_, hm.2.1, ?_⟩
            · dsimp [u']; rw [hslot_eq]; exact hm.1
            · dsimp [Y', prm']; rw [hslot_eq]; exact hm.2.2
          -- Bound the restricted cost by `2 * C * L ≤ (2 * s * C) * marks'.card`.
          have hcost' : ∑ k : Fin m_len, (withinBlockDiff2 (blks' k) (Y' k.succ) + l1Norm (u' k)) ≤
              (2 * (s : ℝ) * C) * (marks'.card : ℝ) := by
            have hstep_le : ∀ k : Fin m_len,
                withinBlockDiff2 (blks' k) (Y' k.succ) + l1Norm (u' k) ≤ cost ⟨a + k.1, by omega⟩ := by
              intro k
              have hsucc : (⟨a + k.1, by omega⟩ : Fin N).succ = ⟨a + k.succ.1, by omega⟩ :=
                Fin.ext (by simp [Nat.add_assoc])
              have hw_le : withinBlockDiff2 (blks' k) (Y' k.succ) ≤
                  withinBlockDiff2 (subBlks k) (Y ⟨a + k.succ.1, by omega⟩) := by
                unfold withinBlockDiff2
                have hinner : ∀ i : Fin s',
                    ∑ j ∈ slotBlock (blks' k) i, |Y' k.succ i - Y' k.succ j| =
                    ∑ v ∈ slotBlock (subBlks k) (eU i).1,
                      |Y ⟨a + k.succ.1, by omega⟩ (eU i).1 - Y ⟨a + k.succ.1, by omega⟩ v| := by
                  intro i
                  rw [hU_closed k i, Finset.sum_map]; rfl
                rw [Finset.sum_congr rfl fun i _ => hinner i]
                let f_emb : Fin s' ↪ Fin s := ⟨fun i => (eU i).1, fun i₁ i₂ h => eU.injective (Subtype.ext h)⟩
                have hmap_sum : ∑ i : Fin s',
                    ∑ v ∈ slotBlock (subBlks k) (eU i).1,
                      |Y ⟨a + k.succ.1, by omega⟩ (eU i).1 - Y ⟨a + k.succ.1, by omega⟩ v| =
                    ∑ u ∈ Finset.univ.map f_emb,
                      ∑ v ∈ slotBlock (subBlks k) u,
                        |Y ⟨a + k.succ.1, by omega⟩ u - Y ⟨a + k.succ.1, by omega⟩ v| := by
                  rw [Finset.sum_map]; rfl
                rw [hmap_sum]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => abs_nonneg _
              have hl1_le : l1Norm (u' k) ≤ l1Norm (u ⟨a + k.1, by omega⟩) := by
                unfold l1Norm
                let f_emb : Fin s' ↪ Fin s := ⟨fun i => (eU i).1, fun i₁ i₂ h => eU.injective (Subtype.ext h)⟩
                have : ∑ i : Fin s', |u' k i| = ∑ v ∈ Finset.univ.map f_emb, |u ⟨a + k.1, by omega⟩ v| := by
                  rw [Finset.sum_map]; rfl
                rw [this]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
              change withinBlockDiff2 (blks' k) (Y' k.succ) + l1Norm (u' k) ≤
                withinBlockDiff2 (blks ⟨a + k.1, by omega⟩) (Y (⟨a + k.1, by omega⟩ : Fin N).succ) +
                l1Norm (u ⟨a + k.1, by omega⟩)
              rw [hsucc]
              exact add_le_add hw_le hl1_le
            have hsum_grp : ∑ k : Fin m_len, cost ⟨a + k.1, by omega⟩ = ∑ t ∈ grpSteps g, cost t := by
              refine Finset.sum_bij (fun k _ => (⟨a + k.1, by omega⟩ : Fin N)) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro k _
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by dsimp [m_len]; omega⟩
              · intro k₁ _ k₂ _ heq; ext; have := congrArg Fin.val heq; simp at this; omega
              · intro t ht
                have ht' := (Finset.mem_filter.mp ht).2
                exact ⟨⟨t.1 - a, by dsimp [m_len]; omega⟩, Finset.mem_univ _, by ext; simp; omega⟩
            have hL_le : (L : ℝ) ≤ (s : ℝ) * (marks'.card : ℝ) := by
              have : L ≤ s * marks'.card := by dsimp [L]; exact Nat.mul_le_mul_left s hmarks'_card
              exact_mod_cast this
            calc
              ∑ k : Fin m_len, (withinBlockDiff2 (blks' k) (Y' k.succ) + l1Norm (u' k))
                  ≤ ∑ k : Fin m_len, cost ⟨a + k.1, by omega⟩ := Finset.sum_le_sum fun k _ => hstep_le k
              _ = ∑ t ∈ grpSteps g, cost t := hsum_grp
              _ ≤ 2 * C * (L : ℝ) := hg_cost
              _ ≤ 2 * C * ((s : ℝ) * (marks'.card : ℝ)) := mul_le_mul_of_nonneg_left hL_le (by positivity)
              _ = (2 * (s : ℝ) * C) * (marks'.card : ℝ) := by ring
          have hcontra := hB_sub s' hs'1 hs'lt m_len blks' Y' u' P marks' slot' prm' hrec'
            (fun k i => hu_nn _ _) hmark' hcost'
          omega
        -- Step 2: Since `subBlks` is connected, apply `connected_initial_vecDiam_le` to the slice `[a, b_end]`!
        let subY : Fin (m_len + 1) → (Fin s → ℝ) := fun k => Y ⟨a + k.1, by omega⟩
        let subU : Fin m_len → (Fin s → ℝ) := fun k => u ⟨a + k.1, by omega⟩
        have hsubRec : ∀ k : Fin m_len, subY k.castSucc = blockAvg (subBlks k) (subY k.succ) - subU k := by
          intro k
          have h := hrec ⟨a + k.1, by omega⟩
          have hcast : (⟨a + k.1, by omega⟩ : Fin N).castSucc = ⟨a + k.castSucc.1, by omega⟩ := rfl
          have hsucc : (⟨a + k.1, by omega⟩ : Fin N).succ = ⟨a + k.succ.1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          simpa [subY, subU, subBlks, hcast, hsucc] using h
        have hdiam := connected_initial_vecDiam_le subBlks subY subU hsubRec hconn
        have hsubY0 : subY 0 = Y (grpFirst g).castSucc := by
          dsimp [subY]; congr 1
        have hsum_eq : ∑ k : Fin m_len, (withinBlockDiff2 (subBlks k) (subY k.succ) + l1Norm (subU k)) =
            ∑ t ∈ grpSteps g, cost t := by
          refine Finset.sum_bij (fun k _ => (⟨a + k.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
          · intro k _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by dsimp [m_len]; omega⟩
          · intro k₁ _ k₂ _ heq; ext; have := congrArg Fin.val heq; simp at this; omega
          · intro t ht
            have ht' := (Finset.mem_filter.mp ht).2
            exact ⟨⟨t.1 - a, by dsimp [m_len]; omega⟩, Finset.mem_univ _, by ext; simp; omega⟩
          · intro k _
            have hsucc : (⟨a + (k.1 + 1), by omega⟩ : Fin (N + 1)) = ⟨a + k.1 + 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            dsimp [cost, subBlks, subY, subU]
            rw [hsucc]
        rw [hsubY0, hsum_eq] at hdiam
        calc
          vecDiam (Y (grpFirst g).castSucc)
              ≤ 3 * (s : ℝ) * ∑ t ∈ grpSteps g, cost t := hdiam
          _ ≤ 3 * (s : ℝ) * (2 * C * (L : ℝ)) := mul_le_mul_of_nonneg_left hg_cost (by positivity)
          _ = A := by dsimp [A]; ring
      -- The `goodGroups.card` distinct first marks all belong to `marks.filter (vecDiam ≤ A)`, contradicting `hlow_lt`!
      have hfirst_inj : Function.Injective grpFirst := by
        intro g₁ g₂ heq
        have h1 := congrArg Fin.val (emb.injective heq)
        simp at h1
        exact Fin.ext (h1.resolve_right hL_pos.ne')
      have hsub : goodGroups.image grpFirst ⊆ marks.filter fun t => vecDiam (Y t.castSucc) ≤ A := by
        intro t ht
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem marks rfl _, hgood_low g hg⟩
      have hcard_le : (goodGroups.card : ℝ) ≤ ((marks.filter fun t => vecDiam (Y t.castSucc) ≤ A).card : ℝ) := by
        have hnat : goodGroups.card ≤ (marks.filter fun t => vecDiam (Y t.castSucc) ≤ A).card := by
          rw [← Finset.card_image_of_injective goodGroups hfirst_inj]
          exact Finset.card_le_card hsub
        exact_mod_cast hnat
      linarith

end Research410.CP238
