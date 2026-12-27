module

public import Mathlib
public import Erdos410.CP238Transfers
public import Erdos410.CP238Spacing

@[expose] public section

/-!
# CP238 §5 (Part 2): Two-contraction double induction and weighted length bound

Formalizes the Application of Section 5 of `SUPERPOLYNOMIAL.md`:
- `SlotData`: generalized slot recurrence allowing arbitrary final vector in `[0, b log X]^s`,
  closing under slicing, component restriction, and weight-set narrowing.
- `Realization.toSlotData`: constructs `SlotData` from any rough realization admitting positive
  integer weights (2) with total `s ≤ S`.
- `weighted_slot_length_bound`: double induction on `(s, |Wset|)` with exponent
  `Dexp (s+1) (k+1) = Dexp (s+1) k + Dexp s (k+1) + 2` and two contractions, proving
  every rough word admitting (2) with total `≤ S` has length `< ⌈(log X)^(Dexp S S)⌉₊`
  for all sufficiently large `X`.
-/

namespace Research410.CP238

open scoped Matrix

/-- Double-induction exponent `D(s, k)` of §5. -/
def Dexp : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | s + 1, k + 1 => Dexp (s + 1) k + Dexp s (k + 1) + 2

lemma Dexp_mono_left {s₁ s₂ k : ℕ} (h : s₁ ≤ s₂) : Dexp s₁ k ≤ Dexp s₂ k := by
  induction k generalizing s₁ s₂ with
  | zero => cases s₁ <;> cases s₂ <;> simp [Dexp]
  | succ k ihk =>
    induction h with
    | refl => exact le_rfl
    | @step m hm ihm =>
      have hstep : Dexp m (k + 1) ≤ Dexp (m + 1) (k + 1) := by
        cases m with
        | zero => simp [Dexp]
        | succ m' =>
          simp only [Dexp]
          have := ihk (Nat.le_succ (m' + 1))
          omega
      exact le_trans ihm hstep

lemma Dexp_mono_right {s k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : Dexp s k₁ ≤ Dexp s k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ihm =>
    have hstep : Dexp s m ≤ Dexp s (m + 1) := by
      cases s with
      | zero => simp [Dexp]
      | succ s' =>
        cases m with
        | zero => simp [Dexp]
        | succ m' => simp only [Dexp]; omega
    exact le_trans ihm hstep

/-- Elementary analytic bounds on `log (U e p / p^e)` for `1 ≤ e`, `2 ≤ p`. -/
lemma log_U_div_pow_bounds {e p : ℕ} (he : 1 ≤ e) (hp : 4 ≤ p) :
    (1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ 2 ≤
      Real.log ((U e p : ℝ) / (p : ℝ) ^ e) ∧
    Real.log ((U e p : ℝ) / (p : ℝ) ^ e) ≤
      (1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
  -- Expand `(U e p : ℝ) / (p : ℝ)^e = 1 + t`, where `t = ∑_{j=1}^e p^{-j}`.
  have hU_cast : (U e p : ℝ) = ∑ k ∈ Finset.range (e + 1), (p : ℝ) ^ k := by
    unfold U; rfl
  have hdiv_eq : (U e p : ℝ) / (p : ℝ) ^ e = 1 + ∑ j ∈ Finset.Icc 1 e, ((p : ℝ)⁻¹) ^ j := by
    rw [hU_cast, Finset.sum_div]
    rw [Finset.sum_range_succ, div_self (pow_ne_zero e hp_pos.ne'), add_comm]
    congr 1
    refine Finset.sum_bij (fun k _ => e - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨e - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [inv_pow]
      have hpow : (p : ℝ) ^ e = (p : ℝ) ^ k * (p : ℝ) ^ (e - k) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero k hp_pos.ne'), one_div]
  set t : ℝ := ∑ j ∈ Finset.Icc 1 e, ((p : ℝ)⁻¹) ^ j
  have ht_lo : (p : ℝ)⁻¹ ≤ t := by
    have h1 : 1 ∈ Finset.Icc 1 e := Finset.mem_Icc.mpr ⟨le_rfl, he⟩
    have := Finset.single_le_sum (f := fun j => ((p : ℝ)⁻¹) ^ j) (fun _ _ => by positivity) h1
    simpa only [pow_one] using this
  have ht_hi : t ≤ (p : ℝ)⁻¹ + 2 / (p : ℝ) ^ 2 := by
    -- `t = (p⁻¹ - p^{-(e+1)}) / (1 - p⁻¹) ≤ p⁻¹ / (1 - p⁻¹) = p⁻¹ + 1 / (p * (p - 1)) ≤ p⁻¹ + 2 / p^2`.
    have hgeom : t = ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹) ^ (e + 1)) / (1 - (p : ℝ)⁻¹) := by
      have hsub : t = (∑ j ∈ Finset.range (e + 1), ((p : ℝ)⁻¹) ^ j) - 1 := by
        dsimp [t]
        rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
        · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
      set r : ℝ := (p : ℝ)⁻¹
      have hne : r ≠ 1 := (inv_lt_one_of_one_lt₀ hp1).ne
      rw [hsub, geom_sum_eq hne]
      have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hne
      have h2 : 1 - r ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp [h1, h2]
      ring
    have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith
    have h1 : t ≤ (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) := by
      rw [hgeom]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr hp_pos.le) (e + 1)]) hden_pos.le
    have h2 : (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) = (p : ℝ)⁻¹ + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp_pos.ne', hden_pos.ne', hp_sub]
      ring
    have h3 : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    linarith
  have ht_le_half : t ≤ 1 / 2 := by
    have h1 : (p : ℝ)⁻¹ ≤ 1 / 4 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp4
    have h2 : 2 / (p : ℝ) ^ 2 ≤ 2 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr hp_pos) ht_lo
  rw [hdiv_eq]
  constructor
  · -- `log (1 + t) ≥ t - t^2` (in fact `≥ t / (1 + t) ≥ t - t^2` from `1 - (1+t)⁻¹ ≤ log(1+t)`!)
    have hlog_ge : t / (1 + t) ≤ Real.log (1 + t) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + t)
      have h2 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [(by linarith : 1 + t ≠ 0)]; ring
      rwa [h2] at h1
    have hge1 : t - t ^ 2 ≤ t / (1 + t) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + t)]
      nlinarith
    have hge2 : (1 : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ 2 ≤ t - t ^ 2 := by
      -- Since `t ∈ [1/p, 1/2]` and `x ↦ x - x^2` is increasing on `[0, 1/2]`:
      have h1p : (1 : ℝ) / (p : ℝ) = (p : ℝ)⁻¹ := one_div _
      have h1p2 : (1 : ℝ) / (p : ℝ) ^ 2 = ((p : ℝ)⁻¹) ^ 2 := by rw [inv_pow, one_div]
      rw [h1p, h1p2]
      nlinarith [ht_lo, ht_le_half]
    linarith
  · -- `log (1 + t) ≤ t ≤ 1/p + 2/p^2`.
    have hlog_le : Real.log (1 + t) ≤ t := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
      linarith
    rw [one_div]
    linarith

lemma log_U_div_pow_pos_le {e p X : ℕ} (he : 1 ≤ e) (hX : 4 ≤ X) (hp : X < p) :
    0 < Real.log ((U e p : ℝ) / (p : ℝ) ^ e) ∧
    Real.log ((U e p : ℝ) / (p : ℝ) ^ e) ≤ 2 / (X : ℝ) := by
  have hb := log_U_div_pow_bounds he (by omega : 4 ≤ p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXp : (X : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.le
  have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 ≤ p)
  constructor
  · have hpos_diff : (0 : ℝ) < 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 := by
      rw [sub_pos, div_lt_div_iff₀ (by positivity) hp_pos]; nlinarith
    linarith [hb.1, hpos_diff]
  · have h1 : 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ≤ 2 / (p : ℝ) := by
      have : 2 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hp_pos]; nlinarith
      have hsum : 1 / (p : ℝ) + 1 / (p : ℝ) = 2 / (p : ℝ) := by ring
      linarith
    have h2 : 2 / (p : ℝ) ≤ 2 / (X : ℝ) := div_le_div_of_nonneg_left (by norm_num) hX_pos hXp
    linarith [hb.2]

/-- Generalized weighted slot recurrence data for §5 induction. -/
structure SlotData (X b S s : ℕ) (Wset : Finset ℕ) (N : ℕ) where
  blks : Fin N → (Fin s → ℕ)
  w : Fin N → Fin s → ℕ
  e : Fin N → Fin s → ℕ
  p : Fin N → Fin s → ℕ
  w_mem : ∀ t u, w t u ∈ Wset
  w_pos : ∀ t u, 1 ≤ w t u
  w_le : ∀ t u, w t u ≤ S
  e_pos : ∀ t u, 1 ≤ e t u
  e_le : ∀ t u, e t u ≤ S
  p_prime : ∀ t u, (p t u).Prime
  p_gt : ∀ t u, X < p t u
  p_le : ∀ t u, p t u ≤ X ^ b
  x : Fin (N + 1) → Fin s → ℝ
  x_last_nn : ∀ u, 0 ≤ x (Fin.last N) u
  x_last_le : ∀ u, x (Fin.last N) u ≤ (b : ℝ) * Real.log (X : ℝ)
  x_src : ∀ (t : Fin N) u, x t.castSucc u = Real.log (p t u : ℝ) / (w t u : ℝ)
  x_step : ∀ (t : Fin N) u,
    x t.castSucc u = blockAvg (blks t) (x t.succ) u -
      Real.log ((U (e t u) (p t u) : ℝ) / (p t u : ℝ) ^ (e t u)) / ((e t u * w t u : ℕ) : ℝ)

namespace SlotData

variable {X b S s N : ℕ} {Wset : Finset ℕ}

lemma x_bounds (D : SlotData X b S s Wset N) (_hX : 2 ≤ X) (t : Fin (N + 1)) (u : Fin s) :
    0 ≤ D.x t u ∧ D.x t u ≤ (b : ℝ) * Real.log (X : ℝ) := by
  by_cases ht : t.1 < N
  · let t' : Fin N := ⟨t.1, ht⟩
    have hcast : t'.castSucc = t := by ext; rfl
    rw [← hcast, D.x_src t' u]
    have hp_gt : (1 : ℝ) < (D.p t' u : ℝ) := by exact_mod_cast (D.p_prime t' u).one_lt
    have hw_pos : (0 : ℝ) < (D.w t' u : ℝ) := Nat.cast_pos.mpr (D.w_pos t' u)
    have hw1 : (1 : ℝ) ≤ (D.w t' u : ℝ) := by exact_mod_cast D.w_pos t' u
    have hlog_nn : 0 ≤ Real.log (D.p t' u : ℝ) := Real.log_nonneg hp_gt.le
    constructor
    · exact div_nonneg hlog_nn hw_pos.le
    · calc
        Real.log (D.p t' u : ℝ) / (D.w t' u : ℝ) ≤ Real.log (D.p t' u : ℝ) :=
          div_le_self hlog_nn hw1
        _ ≤ Real.log ((X : ℝ) ^ b) := by
          refine Real.log_le_log (by positivity) ?_
          exact_mod_cast D.p_le t' u
        _ = (b : ℝ) * Real.log (X : ℝ) := Real.log_pow _ _
  · have hlast : t = Fin.last N := by ext; simp; omega
    rw [hlast]
    exact ⟨D.x_last_nn u, D.x_last_le u⟩

/-- Slice `SlotData` to the subinterval `[t₁, t₂]`. -/
def slice (D : SlotData X b S s Wset N) (hX : 2 ≤ X) (t₁ t₂ : ℕ) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ N) :
    SlotData X b S s Wset (t₂ - t₁) where
  blks k := D.blks ⟨t₁ + k.1, by omega⟩
  w k := D.w ⟨t₁ + k.1, by omega⟩
  e k := D.e ⟨t₁ + k.1, by omega⟩
  p k := D.p ⟨t₁ + k.1, by omega⟩
  w_mem k := D.w_mem _
  w_pos k := D.w_pos _
  w_le k := D.w_le _
  e_pos k := D.e_pos _
  e_le k := D.e_le _
  p_prime k := D.p_prime _
  p_gt k := D.p_gt _
  p_le k := D.p_le _
  x k := D.x ⟨t₁ + k.1, by omega⟩
  x_last_nn u := (D.x_bounds hX ⟨t₁ + (t₂ - t₁), by omega⟩ u).1
  x_last_le u := (D.x_bounds hX ⟨t₁ + (t₂ - t₁), by omega⟩ u).2
  x_src k u := D.x_src ⟨t₁ + k.1, by omega⟩ u
  x_step k u := by
    have h := D.x_step ⟨t₁ + k.1, by omega⟩ u
    have hsucc : (⟨t₁ + k.1, by omega⟩ : Fin N).succ = ⟨t₁ + k.succ.1, by omega⟩ := by
      ext; simp; omega
    simpa [hsucc] using h

/-- Restrict `SlotData` to a block-closed subset of slots `Uset ⊆ Fin s`. -/
noncomputable def restrict (D : SlotData X b S s Wset N) (Uset : Finset (Fin s))
    (hclosed : ∀ (t : Fin N) (u : Fin s), u ∈ Uset → ∀ v : Fin s, D.blks t v = D.blks t u → v ∈ Uset) :
    SlotData X b S Uset.card Wset N := by
  let eU : Fin Uset.card ≃ Uset := (Fintype.equivFinOfCardEq (Fintype.card_coe Uset)).symm
  refine
    { blks := fun t i => D.blks t (eU i).1
      w := fun t i => D.w t (eU i).1
      e := fun t i => D.e t (eU i).1
      p := fun t i => D.p t (eU i).1
      w_mem := fun t i => D.w_mem t _
      w_pos := fun t i => D.w_pos t _
      w_le := fun t i => D.w_le t _
      e_pos := fun t i => D.e_pos t _
      e_le := fun t i => D.e_le t _
      p_prime := fun t i => D.p_prime t _
      p_gt := fun t i => D.p_gt t _
      p_le := fun t i => D.p_le t _
      x := fun t i => D.x t (eU i).1
      x_last_nn := fun i => D.x_last_nn _
      x_last_le := fun i => D.x_last_le _
      x_src := fun t i => D.x_src t _
      x_step := fun t i => ?_ }
  have hblk_eq : slotBlock (D.blks t) (eU i).1 =
      (slotBlock (fun j : Fin Uset.card => D.blks t (eU j).1) i).map
        ⟨fun j => (eU j).1, fun j₁ j₂ h => eU.injective (Subtype.ext h)⟩ := by
    ext v
    simp only [slotBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hv
      have hvU : v ∈ Uset := hclosed t (eU i).1 (eU i).2 v hv
      exact ⟨eU.symm ⟨v, hvU⟩, by rw [Equiv.apply_symm_apply]; exact hv,
        by change (eU (eU.symm ⟨v, hvU⟩)).1 = v; rw [Equiv.apply_symm_apply]⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  have havg : blockAvg (fun j : Fin Uset.card => D.blks t (eU j).1) (fun j => D.x t.succ (eU j).1) i =
      blockAvg (D.blks t) (D.x t.succ) (eU i).1 := by
    rw [blockAvg_apply, blockAvg_apply, hblk_eq, Finset.card_map, Finset.sum_map]
    rfl
  rw [havg]
  exact D.x_step t (eU i).1

/-- Narrow the allowed weight set `Wset` when all weights lie in `Wset'`. -/
def narrowWset (D : SlotData X b S s Wset N) (Wset' : Finset ℕ) (h : ∀ t u, D.w t u ∈ Wset') :
    SlotData X b S s Wset' N :=
  { D with w_mem := h }

/-- Shift vector `d t u = log(U(e, p) / p^e) / (e * w)` of `SlotData`. -/
noncomputable def shift (D : SlotData X b S s Wset N) (t : Fin N) (u : Fin s) : ℝ :=
  Real.log ((U (D.e t u) (D.p t u) : ℝ) / (D.p t u : ℝ) ^ (D.e t u)) / ((D.e t u * D.w t u : ℕ) : ℝ)

lemma shift_pos_le (D : SlotData X b S s Wset N) (hX : 4 ≤ X) (t : Fin N) (u : Fin s) :
    0 < D.shift t u ∧ D.shift t u ≤ 2 / (X : ℝ) := by
  have hb := log_U_div_pow_pos_le (D.e_pos t u) hX (D.p_gt t u)
  have hew_pos : (0 : ℝ) < ((D.e t u * D.w t u : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (D.e_pos t u) (D.w_pos t u))
  have hew1 : (1 : ℝ) ≤ ((D.e t u * D.w t u : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.mul_pos (D.e_pos t u) (D.w_pos t u))
  constructor
  · exact div_pos hb.1 hew_pos
  · exact le_trans (div_le_self hb.1.le hew1) hb.2

/-- Exact telescoping expansion `x_{t₁} = Q_{t₁, t₂} x_{t₂} - ∑_{τ ∈ [t₁, t₂)} Q_{t₁, τ} d_τ`. -/
lemma expand_recurrence {s' N' : ℕ} (blks : Fin N' → (Fin s' → ℕ))
    (x : Fin (N' + 1) → Fin s' → ℝ) (d : Fin N' → Fin s' → ℝ)
    (hstep : ∀ t : Fin N', x t.castSucc = blockAvg (blks t) (x t.succ) - d t)
    (t₁ t₂ : ℕ) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ N') :
    let Q (a c : ℕ) (hac : a ≤ c) (hc : c ≤ N') : Matrix (Fin s') (Fin s') ℝ :=
      avgProd (fun k : Fin (c - a) => blks ⟨a + k.1, by omega⟩)
    x ⟨t₁, by omega⟩ = Q t₁ t₂ h₁₂ h₂ *ᵥ x ⟨t₂, by omega⟩ -
      ∑ k : Fin (t₂ - t₁), Q t₁ (t₁ + k.1) (by omega) (by omega) *ᵥ d ⟨t₁ + k.1, by omega⟩ := by
  intro Q
  -- Induct on `len = t₂ - t₁` (generalizing `t₁`).
  have hgen : ∀ (len : ℕ) (a : ℕ) (ha : a + len ≤ N'),
      x ⟨a, by omega⟩ = Q a (a + len) (by omega) ha *ᵥ x ⟨a + len, by omega⟩ -
        ∑ k : Fin len, Q a (a + k.1) (by omega) (by omega) *ᵥ d ⟨a + k.1, by omega⟩ := by
    intro len
    induction len with
    | zero =>
      intro a ha
      have hQ0 : Q a a (le_refl a) ha = 1 := by
        dsimp [Q]
        have htriv : ∀ (m : ℕ) (hm : m = 0) (f : Fin m → Fin s' → ℕ), avgProd f = 1 := by
          intro m hm f; subst hm; rfl
        exact htriv _ (Nat.sub_self a) _
      simp [hQ0]
    | succ len ih =>
      intro a ha
      have h0 := hstep ⟨a, by omega⟩
      have h1 := ih (a + 1) (by omega)
      have hsucc : (⟨a, by omega⟩ : Fin N').succ = ⟨a + 1, by omega⟩ := by ext; simp
      have hcast : (⟨a, by omega⟩ : Fin N').castSucc = ⟨a, by omega⟩ := rfl
      rw [hcast, hsucc] at h0
      rw [h0, h1]
      -- Use linearity of `blockAvg (blks ⟨a, _⟩)` (`avgMat *ᵥ`).
      have hQ_step : ∀ (c : ℕ) (hc : a + 1 ≤ c) (hcN : c ≤ N'),
          avgMat (blks ⟨a, by omega⟩) * Q (a + 1) c hc hcN = Q a c (by omega) hcN := by
        intro c hc hcN
        dsimp [Q]
        have hlen : c - a = (c - (a + 1)) + 1 := by omega
        have haux : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂ + 1) (f₁ : Fin m₁ → Fin s' → ℕ) (f₂ : Fin m₂ → Fin s' → ℕ),
            f₁ ⟨0, by omega⟩ = blks ⟨a, by omega⟩ →
            (∀ k : Fin m₂, f₁ ⟨k.1 + 1, by omega⟩ = f₂ k) →
            avgMat (blks ⟨a, by omega⟩) * avgProd f₂ = avgProd f₁ := by
          intro m₁ m₂ hm f₁ f₂ hfirst hrest
          subst hm
          rw [avgProd_succ]
          have hf0 : f₁ 0 = blks ⟨a, by omega⟩ := hfirst
          have hfr : (fun k : Fin m₂ => f₁ k.succ) = f₂ := funext hrest
          rw [hf0, hfr]
        refine haux (c - a) (c - (a + 1)) hlen _ _ ?_ ?_
        · congr 1
        · intro k; congr 1; ext; dsimp; omega
      have hQ0 : Q a (a + 0) (by omega) (by omega) = 1 := by
        dsimp [Q]
        have htriv : ∀ (m : ℕ) (hm : m = 0) (f : Fin m → Fin s' → ℕ), avgProd f = 1 := by
          intro m hm f; subst hm; rfl
        exact htriv _ (by omega) _
      unfold blockAvg
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ_step (a + 1 + len) (by omega) (by omega)]
      have hmul_sum : avgMat (blks ⟨a, by omega⟩) *ᵥ
          (∑ k : Fin len, Q (a + 1) (a + 1 + k.1) (by omega) (by omega) *ᵥ d ⟨a + 1 + k.1, by omega⟩) =
          ∑ k : Fin len, Q a (a + k.succ.1) (by omega) (by omega) *ᵥ d ⟨a + k.succ.1, by omega⟩ := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mulVec_mulVec, hQ_step (a + 1 + k.1) (by omega) (by omega)]
        have hidx : a + 1 + k.1 = a + k.succ.1 := by simp; omega
        have hQeq : ∀ (c₁ c₂ : ℕ) (hc : c₁ = c₂) {h1 : a ≤ c₁} {h2 : c₁ ≤ N'} {h3 : a ≤ c₂} {h4 : c₂ ≤ N'},
            Q a c₁ h1 h2 = Q a c₂ h3 h4 := by intro c₁ c₂ hc _ _ _ _; subst hc; rfl
        have hQ_k : Q a (a + 1 + k.1) (by omega) (by omega) = Q a (a + k.succ.1) (by omega) (by omega) :=
          @hQeq _ _ hidx (by omega) (by omega) (by omega) (by omega)
        rw [hQ_k]
        congr 2; ext; exact hidx
      rw [hmul_sum]
      have hsum_succ : ∑ k : Fin (len + 1), Q a (a + k.1) (by omega) (by omega) *ᵥ d ⟨a + k.1, by omega⟩ =
          d ⟨a, by omega⟩ +
          ∑ k : Fin len, Q a (a + k.succ.1) (by omega) (by omega) *ᵥ d ⟨a + k.succ.1, by omega⟩ := by
        rw [Fin.sum_univ_succ]
        congr 1
        have hQ0' : Q a (a + (0 : Fin (len + 1)).1) (by omega) (by omega) = 1 := hQ0
        rw [hQ0', Matrix.one_mulVec]
        exact congrArg d (Fin.ext (by simp))
      have ha_eq : a + 1 + len = a + (len + 1) := by omega
      have hQend : Q a (a + 1 + len) (by omega) (by omega) = Q a (a + (len + 1)) (by omega) ha := by
        have hQeq : ∀ (c₁ c₂ : ℕ) (hc : c₁ = c₂) {h1 : a ≤ c₁} {h2 : c₁ ≤ N'} {h3 : a ≤ c₂} {h4 : c₂ ≤ N'},
            Q a c₁ h1 h2 = Q a c₂ h3 h4 := by intro c₁ c₂ hc _ _ _ _; subst hc; rfl
        exact @hQeq _ _ ha_eq (by omega) (by omega) (by omega) ha
      have hxend : x ⟨a + 1 + len, by omega⟩ = x ⟨a + (len + 1), by omega⟩ := by congr 1; ext; omega
      rw [hQend, hxend, hsum_succ]
      ext i; simp; ring
  have hres := hgen (t₂ - t₁) t₁ (by omega)
  have hadd : t₁ + (t₂ - t₁) = t₂ := Nat.add_sub_cancel' h₁₂
  have hQeq : ∀ (c₁ c₂ : ℕ) (hc : c₁ = c₂) {h1 : t₁ ≤ c₁} {h2 : c₁ ≤ N'} {h3 : t₁ ≤ c₂} {h4 : c₂ ≤ N'},
      Q t₁ c₁ h1 h2 = Q t₁ c₂ h3 h4 := by intro c₁ c₂ hc _ _ _ _; subst hc; rfl
  have hQ_end : Q t₁ (t₁ + (t₂ - t₁)) (by omega) (by omega) = Q t₁ t₂ h₁₂ h₂ :=
    @hQeq _ _ hadd (by omega) (by omega) h₁₂ h₂
  rw [hQ_end] at hres
  have hx2 : x ⟨t₁ + (t₂ - t₁), by omega⟩ = x ⟨t₂, by omega⟩ := by congr 1; ext; exact hadd
  rw [hx2] at hres
  exact hres

/-- Diameter contraction of `avgProd blks *ᵥ v` for `v ∈ [0, M]^s` across `M_seg` connected segments. -/
lemma diam_avgProd_le {s n M_seg : ℕ} (hs : 1 ≤ s) (blks : Fin n → (Fin s → ℕ))
    (seg : Fin M_seg → ℕ × ℕ)
    (hseg_le : ∀ k, (seg k).1 ≤ (seg k).2 ∧ (seg k).2 ≤ n)
    (hseg_disj : ∀ k₁ k₂ : Fin M_seg, k₁ < k₂ → (seg k₁).2 ≤ (seg k₂).1)
    (hseg_conn : ∀ k, SlotsConnected (fun i : Fin ((seg k).2 - (seg k).1) =>
      blks ⟨(seg k).1 + i.1, by have := hseg_le k; omega⟩))
    (v : Fin s → ℝ) (M : ℝ) (hv : ∀ u, 0 ≤ v u ∧ v u ≤ M) :
    vecDiam (avgProd blks *ᵥ v) ≤
      2 * (s : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (max s 2 : ℝ) ^ 3))) ^ M_seg * M := by
  have hM_nn : 0 ≤ M := by
    have h0 := hv ⟨0, by omega⟩; linarith
  by_cases hs1 : s = 1
  · subst hs1
    refine vecDiam_le_of_forall_abs_sub _ (by positivity) fun u₁ u₂ => ?_
    rw [Subsingleton.elim u₁ u₂, sub_self, abs_zero]
    positivity
  · have hs2 : 2 ≤ s := by omega
    have hmax : max (s : ℝ) 2 = (s : ℝ) := max_eq_left (by exact_mod_cast hs2)
    rw [hmax]
    refine vecDiam_le_of_forall_abs_sub _ (by positivity) fun u₁ u₂ => ?_
    have hdiff : (avgProd blks *ᵥ v) u₁ - (avgProd blks *ᵥ v) u₂ =
        ∑ j : Fin s, (avgProd blks u₁ j - avgProd blks u₂ j) * v j := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul]
    rw [hdiff]
    calc
      |∑ j : Fin s, (avgProd blks u₁ j - avgProd blks u₂ j) * v j|
          ≤ ∑ j : Fin s, |(avgProd blks u₁ j - avgProd blks u₂ j) * v j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin s, |avgProd blks u₁ j - avgProd blks u₂ j| * |v j| :=
            Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin s, |avgProd blks u₁ j - avgProd blks u₂ j| * M := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [abs_of_nonneg (hv j).1]; exact (hv j).2
      _ = (∑ j : Fin s, |avgProd blks u₁ j - avgProd blks u₂ j|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (s : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (s : ℝ) ^ 3))) ^ M_seg) * M :=
            mul_le_mul_of_nonneg_right (row_dist_contraction hs2 blks seg hseg_le hseg_disj hseg_conn u₁ u₂) hM_nn

end SlotData

/-- Asymptotic cutoff helper for the §5 double induction: produces `X₀` such that all 7
asymptotic inequalities hold for all `X ≥ X₀`. -/
private lemma weighted_step_asymptotics (b S s k X_w X_s K_sp : ℕ)
    (hb : 2 ≤ b) (hS : 1 ≤ S) :
    let θ : ℝ := Real.sqrt (1 - 1 / (2 * (max s 2 : ℝ) ^ 3))
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let H := Real.log (X : ℝ)
      let N₀ := Nat.ceil (H ^ (Dexp s k))
      max (max X_w X_s) 100 ≤ X ∧
      10 ≤ H ∧
      (K_sp : ℝ) + 10 ≤ H ^ 2 / 30 ∧
      2 * (S : ℝ) ^ 2 * θ ^ (Nat.floor (H ^ 2 / 30)) * ((b : ℝ) * H) ≤ (X : ℝ) ^ (-(b + 2 : ℤ)) ∧
      (N₀ : ℝ) * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ)) ≤ 1 / (8 * (S : ℝ) ^ 2) ∧
      (40 * (S : ℝ) * (N₀ : ℝ) + 4) / (X : ℝ) ≤ 1 / (8 * (S : ℝ)) ∧
      (100 * (S : ℝ) ^ 3 * ((N₀ : ℝ) + 1) ^ 2) / (X : ℝ) ≤ 1 / 8 := by
  intro θ
  have hθ_pos : 0 < θ := by
    refine Real.sqrt_pos.mpr ?_
    have h2 : (2 : ℝ) ≤ max (s : ℝ) 2 := le_max_right (s : ℝ) 2
    have hpow : (8 : ℝ) ≤ (max (s : ℝ) 2) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (max (s : ℝ) 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    have hden : (16 : ℝ) ≤ 2 * (max (s : ℝ) 2) ^ 3 := by linarith
    have : 1 / (2 * (max (s : ℝ) 2) ^ 3) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hden
    linarith
  have hθ_lt1 : θ < 1 := by
    have h1 : 1 - 1 / (2 * (max (s : ℝ) 2) ^ 3) < 1 := by
      have : (0 : ℝ) < 1 / (2 * (max (s : ℝ) 2) ^ 3) := by positivity
      linarith
    exact (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact h1)
  have hH_atTop : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ X : ℕ in Filter.atTop, max (max X_w X_s) 100 ≤ X :=
    Filter.eventually_ge_atTop _
  have h2 : ∀ᶠ X : ℕ in Filter.atTop, 10 ≤ Real.log (X : ℝ) :=
    hH_atTop.eventually (Filter.eventually_ge_atTop 10)
  have h3 : ∀ᶠ X : ℕ in Filter.atTop, (K_sp : ℝ) + 10 ≤ (Real.log (X : ℝ)) ^ 2 / 30 := by
    have : Filter.Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ 2 / 30) Filter.atTop Filter.atTop :=
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hH_atTop).atTop_div_const (by norm_num)
    exact this.eventually (Filter.eventually_ge_atTop _)
  have h4 : ∀ᶠ X : ℕ in Filter.atTop,
      2 * (S : ℝ) ^ 2 * θ ^ (Nat.floor ((Real.log (X : ℝ)) ^ 2 / 30)) *
        ((b : ℝ) * Real.log (X : ℝ)) ≤ (X : ℝ) ^ (-(b + 2 : ℤ)) := by
    let c_log := -Real.log θ
    have hc_log_pos : 0 < c_log := neg_pos.mpr (Real.log_neg hθ_pos hθ_lt1)
    have hbig : ∀ᶠ X : ℕ in Filter.atTop,
        ((b + 3 : ℕ) : ℝ) * Real.log (X : ℝ) + Real.log (2 * (S : ℝ) ^ 2 * (b : ℝ)) + 2 * c_log ≤
          c_log * ((Real.log (X : ℝ)) ^ 2 / 30) := by
      have hlin : Filter.Tendsto (fun H : ℝ =>
          c_log * (H ^ 2 / 30) - (((b + 3 : ℕ) : ℝ) * H + Real.log (2 * (S : ℝ) ^ 2 * (b : ℝ)) + 2 * c_log))
          Filter.atTop Filter.atTop := by
        have hquad : ∀ H : ℝ,
            c_log * (H ^ 2 / 30) - (((b + 3 : ℕ) : ℝ) * H + Real.log (2 * (S : ℝ) ^ 2 * (b : ℝ)) + 2 * c_log) =
            H * (c_log / 30 * H - ((b + 3 : ℕ) : ℝ)) - (Real.log (2 * (S : ℝ) ^ 2 * (b : ℝ)) + 2 * c_log) := by
          intro H; ring
        simp_rw [hquad]
        refine Filter.Tendsto.atTop_add ?_ tendsto_const_nhds
        exact Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id
          (((Filter.tendsto_id.const_mul_atTop (by positivity : 0 < c_log / 30))).atTop_add tendsto_const_nhds)
      exact (hlin.comp hH_atTop).eventually (Filter.eventually_ge_atTop 0) |>.mono fun X hX => by
        dsimp only [Function.comp_apply] at hX; linarith
    filter_upwards [h1, h2, hbig] with X hX1 hX2 hXbig
    set H := Real.log (X : ℝ)
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hfloor : H ^ 2 / 30 - 1 ≤ (Nat.floor (H ^ 2 / 30) : ℝ) := by
      have := Nat.lt_floor_add_one (H ^ 2 / 30); linarith
    have hθ_pow : θ ^ (Nat.floor (H ^ 2 / 30)) = Real.exp (-c_log * (Nat.floor (H ^ 2 / 30) : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ_pos]
      congr 1; dsimp [c_log]; ring
    have hX_zpow : (X : ℝ) ^ (-(b + 2 : ℤ)) = Real.exp (-((b + 2 : ℕ) : ℝ) * H) := by
      have hcast : (-(b + 2 : ℤ)) = -((b + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hX_pos.le,
        Real.rpow_def_of_pos hX_pos]
      congr 1; ring
    have hH_le_exp : H ≤ Real.exp H := le_trans (by linarith) (Real.add_one_le_exp H)
    have hLHS_le : 2 * (S : ℝ) ^ 2 * θ ^ (Nat.floor (H ^ 2 / 30)) * ((b : ℝ) * H) ≤
        Real.exp (Real.log (2 * (S : ℝ) ^ 2 * (b : ℝ)) + H - c_log * (Nat.floor (H ^ 2 / 30) : ℝ)) := by
      have hconst_pos : 0 < 2 * (S : ℝ) ^ 2 * (b : ℝ) := by positivity
      rw [hθ_pow, Real.exp_sub, Real.exp_add, Real.exp_log hconst_pos]
      have heq : 2 * (S : ℝ) ^ 2 * Real.exp (-c_log * (Nat.floor (H ^ 2 / 30) : ℝ)) * ((b : ℝ) * H) =
          (2 * (S : ℝ) ^ 2 * (b : ℝ)) * H * (Real.exp (c_log * (Nat.floor (H ^ 2 / 30) : ℝ)))⁻¹ := by
        rw [neg_mul, Real.exp_neg]; ring
      rw [heq, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hH_le_exp hconst_pos.le
    refine le_trans hLHS_le ?_
    rw [hX_zpow]
    refine Real.exp_le_exp.mpr ?_
    have hcast : ((b + 3 : ℕ) : ℝ) = ((b + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    nlinarith
  have hpolylog_zero : ∀ (D_p : ℕ) (α : ℝ), 0 < α →
      Filter.Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ D_p / (X : ℝ) ^ α) Filter.atTop (nhds 0) := by
    intro D_p α hα
    by_cases hD : D_p = 0
    · subst hD
      simp only [pow_zero]
      have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-α)) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop hα
      refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      have hXp : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [Function.comp_apply]
      rw [Real.rpow_neg hXp.le, one_div]
    · have hβ : 0 < α / (D_p : ℝ) := div_pos hα (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD))
      have h1 := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero
      have hpow : Filter.Tendsto (fun x : ℝ => (Real.log x / x ^ (α / (D_p : ℝ))) ^ D_p)
          Filter.atTop (nhds 0) := by
        simpa [zero_pow hD] using h1.pow D_p
      refine (hpow.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      have hXp : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast ((X : ℝ) ^ (α / (D_p : ℝ))) D_p,
        ← Real.rpow_mul hXp.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hD)]
  have h5 : ∀ᶠ X : ℕ in Filter.atTop,
      (Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)) : ℝ) * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ)) ≤
        1 / (8 * (S : ℝ) ^ 2) := by
    have ht := hpolylog_zero (Dexp s k) (1 / (S : ℝ)) (by positivity)
    have hbound := ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (32 * (S : ℝ) ^ 2) by positivity))
    filter_upwards [h1, h2, hbound] with X hX1 hX2 hXbd
    have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hH1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (Dexp s k) := one_le_pow₀ (by linarith)
    have hceil : (Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)) : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ (Dexp s k) := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (Dexp s k))
      linarith
    have hhalf : ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ)) ≤ 2 * ((X : ℝ) ^ (1 / (S : ℝ)))⁻¹ := by
      rw [neg_div, Real.rpow_neg (by positivity), Real.div_rpow hXp.le (by norm_num),
        inv_div, div_eq_mul_inv]
      have h2pow : (2 : ℝ) ^ (1 / (S : ℝ)) ≤ 2 := by
        have hle1 : (1 : ℝ) / (S : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr hS)]; exact_mod_cast hS
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle1
      exact mul_le_mul_of_nonneg_right h2pow (by positivity)
    calc
      (Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)) : ℝ) * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ))
          ≤ (2 * (Real.log (X : ℝ)) ^ (Dexp s k)) * (2 * ((X : ℝ) ^ (1 / (S : ℝ)))⁻¹) :=
            mul_le_mul hceil hhalf (by positivity) (by positivity)
      _ = 4 * ((Real.log (X : ℝ)) ^ (Dexp s k) / (X : ℝ) ^ (1 / (S : ℝ))) := by ring
      _ ≤ 4 * (1 / (32 * (S : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left (le_of_lt hXbd) (by norm_num)
      _ = 1 / (8 * (S : ℝ) ^ 2) := by ring
  have h6 : ∀ᶠ X : ℕ in Filter.atTop,
      (40 * (S : ℝ) * (Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)) : ℝ) + 4) / (X : ℝ) ≤
        1 / (8 * (S : ℝ)) := by
    have ht := hpolylog_zero (Dexp s k) 1 one_pos
    have hbound := ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (1000 * (S : ℝ) ^ 2) by positivity))
    filter_upwards [h1, h2, hbound] with X hX1 hX2 hXbd
    have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hH1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (Dexp s k) := one_le_pow₀ (by linarith)
    have hceil : (Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)) : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ (Dexp s k) := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (Dexp s k))
      linarith
    have hXbd' : (Real.log (X : ℝ)) ^ (Dexp s k) / (X : ℝ) < 1 / (1000 * (S : ℝ) ^ 2) := by
      simpa using hXbd
    have h100 : (40 * (S : ℝ) * (Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)) : ℝ) + 4) / (X : ℝ) ≤
        100 * (S : ℝ) * ((Real.log (X : ℝ)) ^ (Dexp s k) / (X : ℝ)) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hXp.le
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      nlinarith
    calc
      _ ≤ 100 * (S : ℝ) * (1 / (1000 * (S : ℝ) ^ 2)) :=
          le_trans h100 (mul_le_mul_of_nonneg_left hXbd'.le (by positivity))
      _ ≤ 1 / (8 * (S : ℝ)) := by
          have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
          have : 100 * (S : ℝ) * (1 / (1000 * (S : ℝ) ^ 2)) = 1 / (10 * (S : ℝ)) := by
            field_simp [hS_pos.ne']; ring
          rw [this]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h7 : ∀ᶠ X : ℕ in Filter.atTop,
      (100 * (S : ℝ) ^ 3 * ((Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)) : ℝ) + 1) ^ 2) / (X : ℝ) ≤ 1 / 8 := by
    have ht := hpolylog_zero (2 * Dexp s k) 1 one_pos
    have hbound := ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (10000 * (S : ℝ) ^ 3) by positivity))
    filter_upwards [h1, h2, hbound] with X hX1 hX2 hXbd
    have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hH1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (Dexp s k) := one_le_pow₀ (by linarith)
    have hceil : (Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)) : ℝ) + 1 ≤ 3 * (Real.log (X : ℝ)) ^ (Dexp s k) := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (Dexp s k))
      linarith
    have hsq : ((Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)) : ℝ) + 1) ^ 2 ≤
        9 * (Real.log (X : ℝ)) ^ (2 * Dexp s k) := by
      rw [mul_comm 2, pow_mul]
      nlinarith [hceil]
    have hXbd' : (Real.log (X : ℝ)) ^ (2 * Dexp s k) / (X : ℝ) < 1 / (10000 * (S : ℝ) ^ 3) := by
      simpa using hXbd
    calc
      (100 * (S : ℝ) ^ 3 * ((Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)) : ℝ) + 1) ^ 2) / (X : ℝ)
          ≤ 900 * (S : ℝ) ^ 3 * ((Real.log (X : ℝ)) ^ (2 * Dexp s k) / (X : ℝ)) := by
            rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hXp.le
            nlinarith [show (0 : ℝ) ≤ (S : ℝ) ^ 3 by positivity]
      _ ≤ 900 * (S : ℝ) ^ 3 * (1 / (10000 * (S : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left hXbd'.le (by positivity)
      _ = 9 / 100 := by
            have hS3 : (S : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))
            field_simp [hS3]; ring
      _ ≤ 1 / 8 := by norm_num
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and h7))))))
  exact ⟨X₀, fun X hX => by
    rcases hX₀ X hX with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩⟩

/-- Helper 1a for §5 first contraction: splits the marked dates into thirds `(T₁, T₂)` and
proves the multi-segment averaging contraction bound. -/
private lemma weighted_first_thirds {X b S s k m_min N₀ L_w L_s K_sp : ℕ}
    {Wset : Finset ℕ}
    (hs1 : 1 ≤ s) (hsS : s ≤ S) (hk1 : 1 ≤ k)
    (_hX100 : 100 ≤ X)
    (hH10 : 10 ≤ Real.log (X : ℝ))
    (hH_Ksp : (K_sp : ℝ) + 10 ≤ (Real.log (X : ℝ)) ^ 2 / 30)
    (hContr : 2 * (S : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (max s 2 : ℝ) ^ 3))) ^ (Nat.floor ((Real.log (X : ℝ)) ^ 2 / 30)) *
      ((b : ℝ) * Real.log (X : ℝ)) ≤ (X : ℝ) ^ (-(b + 2 : ℤ)))
    (hN0_def : N₀ = Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)))
    (hLw_def : L_w = Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s (k - 1))))
    (hLs_def : L_s = Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp (s - 1) k)))
    (D : SlotData X b S s Wset N₀)
    (hno_run : ∀ a : ℕ, (ha : a + L_w ≤ N₀) →
      ∃ t ∈ (Finset.univ.filter fun t : Fin N₀ => ∃ u : Fin s, D.w t u = m_min), a ≤ t.1 ∧ t.1 < a + L_w)
    (hall_conn : ∀ a : ℕ, (ha : a + L_s ≤ N₀) →
      SlotsConnected (fun j : Fin L_s => D.blks ⟨a + j.1, by omega⟩)) :
    let marks : Finset (Fin N₀) := Finset.univ.filter fun t => ∃ u : Fin s, D.w t u = m_min
    let K := marks.card
    let K₁ := K / 3
    let M_seg := Nat.floor ((Real.log (X : ℝ)) ^ 2 / 30)
    ∃ (T₁ T₂ : ℕ),
      30 ≤ K ∧ K_sp < K₁ ∧
      T₁ + M_seg * L_s ≤ T₂ ∧ T₂ + M_seg * L_s ≤ N₀ ∧
      K₁ ≤ (marks.filter fun t : Fin N₀ => t.1 < T₁).card ∧
      (∀ (t_a t_b : ℕ) (_h_len : t_a + M_seg * L_s ≤ t_b) (h_b : t_b ≤ N₀)
        (v : Fin s → ℝ), (∀ u, 0 ≤ v u ∧ v u ≤ (b : ℝ) * Real.log (X : ℝ)) →
        vecDiam (avgProd (fun j : Fin (t_b - t_a) => D.blks ⟨t_a + j.1, by omega⟩) *ᵥ v) ≤
          (X : ℝ) ^ (-(b + 2 : ℤ))) := by
  classical
  intro marks K K₁ M_seg
  set H : ℝ := Real.log (X : ℝ)
  have hL_w_pos : 1 ≤ L_w := by rw [hLw_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hL_s_pos : 1 ≤ L_s := by rw [hLs_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  let θ : ℝ := Real.sqrt (1 - 1 / (2 * (max s 2 : ℝ) ^ 3))
  have hK_lo_nat : N₀ / L_w ≤ K := by
    let q := N₀ / L_w
    have hex : ∀ j : Fin q, ∃ t ∈ marks, j.1 * L_w ≤ t.1 ∧ t.1 < j.1 * L_w + L_w := fun j =>
      hno_run (j.1 * L_w) (by
        have h1 : q * L_w ≤ N₀ := Nat.div_mul_le_self N₀ L_w
        have h2 : (j.1 + 1) * L_w ≤ q * L_w := Nat.mul_le_mul_right L_w j.2
        have h3 : (j.1 + 1) * L_w = j.1 * L_w + L_w := Nat.succ_mul j.1 L_w
        omega)
    choose f hf_mem hf_lo hf_hi using hex
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hA : (j₁.1 + 1) * L_w ≤ j₂.1 * L_w := Nat.mul_le_mul_right L_w (Fin.lt_def.mp hlt)
        have hB : (j₁.1 + 1) * L_w = j₁.1 * L_w + L_w := Nat.succ_mul j₁.1 L_w
        have h1 := hf_hi j₁; have h2 := hf_lo j₂; rw [heq] at h1; omega
      · have hA : (j₂.1 + 1) * L_w ≤ j₁.1 * L_w := Nat.mul_le_mul_right L_w (Fin.lt_def.mp hgt)
        have hB : (j₂.1 + 1) * L_w = j₂.1 * L_w + L_w := Nat.succ_mul j₂.1 L_w
        have h1 := hf_hi j₂; have h2 := hf_lo j₁; rw [heq] at h2; omega
    calc
      q = (Finset.univ : Finset (Fin q)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ marks.card := Finset.card_le_card fun t ht => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; exact hf_mem j
  have hDexp_eq : Dexp s k = Dexp s (k - 1) + Dexp (s - 1) k + 2 := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [Dexp]
  have hK_ge_Ls6 : (H ^ 2 / 6) * (L_s : ℝ) ≤ (K : ℝ) := by
    have hLw_le : (L_w : ℝ) ≤ 1.1 * H ^ (Dexp s (k - 1)) := by
      rw [hLw_def]
      have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ H ^ (Dexp s (k - 1)))
      by_cases hd0 : Dexp s (k - 1) = 0
      · rw [hd0, pow_zero, Nat.ceil_one]; norm_num
      · have h10 : (10 : ℝ) ≤ H ^ (Dexp s (k - 1)) := by
          calc
            (10 : ℝ) ≤ H := hH10
            _ = H ^ 1 := (pow_one H).symm
            _ ≤ H ^ (Dexp s (k - 1)) := pow_le_pow_right₀ (by linarith) (Nat.pos_of_ne_zero hd0)
        linarith
    have hLs_le : (L_s : ℝ) ≤ 1.1 * H ^ (Dexp (s - 1) k) := by
      rw [hLs_def]
      have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ H ^ (Dexp (s - 1) k))
      by_cases hd0 : Dexp (s - 1) k = 0
      · rw [hd0, pow_zero, Nat.ceil_one]; norm_num
      · have h10 : (10 : ℝ) ≤ H ^ (Dexp (s - 1) k) := by
          calc
            (10 : ℝ) ≤ H := hH10
            _ = H ^ 1 := (pow_one H).symm
            _ ≤ H ^ (Dexp (s - 1) k) := pow_le_pow_right₀ (by linarith) (Nat.pos_of_ne_zero hd0)
        linarith
    have hN0_ge : H ^ (Dexp s k) ≤ (N₀ : ℝ) := by rw [hN0_def]; exact Nat.le_ceil _
    have hpow_split : H ^ (Dexp s k) = H ^ (Dexp s (k - 1)) * H ^ (Dexp (s - 1) k) * H ^ 2 := by
      rw [hDexp_eq, pow_add, pow_add]
    have hdiv_ge : (N₀ : ℝ) / (L_w : ℝ) - 1 ≤ (K : ℝ) := by
      have h1 : N₀ < (N₀ / L_w + 1) * L_w := by
        have hdm := Nat.div_add_mod N₀ L_w
        have hmod := Nat.mod_lt N₀ hL_w_pos
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N₀ / L_w) L_w]; omega
      have h1r : (N₀ : ℝ) < (((N₀ / L_w : ℕ) : ℝ) + 1) * (L_w : ℝ) := by
        have := (Nat.cast_lt (α := ℝ)).mpr h1; push_cast at this; linarith
      have hK_r : ((N₀ / L_w : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_lo_nat
      have hLw_pos : (0 : ℝ) < (L_w : ℝ) := Nat.cast_pos.mpr hL_w_pos
      have := (div_lt_iff₀ hLw_pos).mpr h1r
      linarith
    have hNdiv : H ^ (Dexp (s - 1) k) * H ^ 2 / 1.1 ≤ (N₀ : ℝ) / (L_w : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hL_w_pos)]
      have hprod : H ^ (Dexp (s - 1) k) * H ^ 2 * (L_w : ℝ) ≤ 1.1 * H ^ (Dexp s k) := by
        rw [hpow_split]
        have hnn : 0 ≤ H ^ (Dexp (s - 1) k) * H ^ 2 := by positivity
        nlinarith [hLw_le]
      linarith
    have hH2_100 : (100 : ℝ) ≤ H ^ 2 := by nlinarith
    have hHp_ge1 : (1 : ℝ) ≤ H ^ (Dexp (s - 1) k) := one_le_pow₀ (by linarith)
    have hProd_100 : (100 : ℝ) ≤ H ^ (Dexp (s - 1) k) * H ^ 2 := by nlinarith
    have hNdiv' : (10 / 11 : ℝ) * (H ^ (Dexp (s - 1) k) * H ^ 2) ≤ (N₀ : ℝ) / (L_w : ℝ) := by
      convert hNdiv using 1; norm_num; ring
    have hK_ge_half : (1 / 2 : ℝ) * (H ^ (Dexp (s - 1) k) * H ^ 2) ≤ (K : ℝ) := by linarith only [hdiv_ge, hNdiv', hProd_100]
    have hH2Ls : (H ^ 2 / 6) * (L_s : ℝ) ≤ (1 / 2 : ℝ) * (H ^ (Dexp (s - 1) k) * H ^ 2) := by
      have h1 : (H ^ 2 / 6) * (L_s : ℝ) ≤ (H ^ 2 / 6) * (1.1 * H ^ (Dexp (s - 1) k)) :=
        mul_le_mul_of_nonneg_left hLs_le (by positivity)
      have h2 : (H ^ 2 / 6) * (1.1 * H ^ (Dexp (s - 1) k)) = (11 / 60 : ℝ) * (H ^ (Dexp (s - 1) k) * H ^ 2) := by
        norm_num; ring
      linarith only [h1, h2, hProd_100]
    linarith only [hK_ge_half, hH2Ls]
  have hK_ge_30 : 30 ≤ K := by
    have h1 : (1 : ℝ) ≤ (L_s : ℝ) := by exact_mod_cast hL_s_pos
    have h4 : (10 : ℝ) ≤ H ^ 2 / 30 := by linarith [Nat.cast_nonneg (α := ℝ) K_sp]
    have h5 : (50 : ℝ) ≤ (K : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (30 : ℝ) ≤ (K : ℝ))
  have hK₁_ge_M : M_seg * L_s + 2 ≤ K₁ := by
    have h1 : (M_seg : ℝ) ≤ H ^ 2 / 30 := Nat.floor_le (by positivity)
    have h2 : (3 : ℝ) * (K₁ : ℝ) + 3 > (K : ℝ) := by
      have : K < 3 * (K / 3) + 3 := by omega
      exact_mod_cast this
    have hLs1 : (1 : ℝ) ≤ (L_s : ℝ) := by exact_mod_cast hL_s_pos
    have hH2_300 : (300 : ℝ) ≤ H ^ 2 := by linarith [Nat.cast_nonneg (α := ℝ) K_sp]
    have h3 : ((M_seg * L_s + 2 : ℕ) : ℝ) ≤ (K₁ : ℝ) := by
      push_cast; nlinarith [hK_ge_Ls6]
    exact_mod_cast h3
  have hK₁_gt_Ksp : K_sp < K₁ := by
    have h1 : (K_sp : ℝ) + 10 ≤ H ^ 2 / 30 := hH_Ksp
    have h2 : (1 : ℝ) ≤ (L_s : ℝ) := by exact_mod_cast hL_s_pos
    have h3 : (3 : ℝ) * (K₁ : ℝ) + 3 > (K : ℝ) := by
      have : K < 3 * (K / 3) + 3 := by omega
      exact_mod_cast this
    have : (K_sp : ℝ) < (K₁ : ℝ) := by nlinarith [hK_ge_Ls6]
    exact_mod_cast this
  have hK₁_pos : 1 ≤ K₁ := by omega
  let embM : Fin K ↪o Fin N₀ := marks.orderEmbOfFin rfl
  let T₁ : ℕ := (embM ⟨K₁ - 1, by omega⟩).1 + 1
  let T₂ : ℕ := (embM ⟨2 * K₁ - 1, by omega⟩).1 + 1
  have hdiff_emb : ∀ (i j : Fin K), i.1 ≤ j.1 → j.1 - i.1 ≤ (embM j).1 - (embM i).1 := by
    intro i j hij
    have h : ∀ d : ℕ, (hd : i.1 + d < K) → d ≤ (embM ⟨i.1 + d, hd⟩).1 - (embM i).1 := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hlt : embM ⟨i.1 + d, by omega⟩ < embM ⟨i.1 + (d + 1), hd⟩ :=
          embM.strictMono (by rw [Fin.lt_def]; simp)
        have hltv := Fin.lt_def.mp hlt
        have hmono : (embM i).1 ≤ (embM ⟨i.1 + d, by omega⟩).1 :=
          embM.monotone (by simp [Fin.le_def])
        omega
    have hr := h (j.1 - i.1) (by omega)
    have heq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin K) = j := by ext; simp; omega
    rwa [heq] at hr
  have hT1_lt_T2 : T₁ + M_seg * L_s ≤ T₂ := by
    have h1 := hdiff_emb ⟨K₁ - 1, by omega⟩ ⟨2 * K₁ - 1, by omega⟩ (by simp; omega)
    dsimp only at h1
    dsimp [T₁, T₂]; omega
  have hT2_le_N0 : T₂ + M_seg * L_s ≤ N₀ := by
    have h1 := hdiff_emb ⟨2 * K₁ - 1, by omega⟩ ⟨K - 1, by omega⟩ (by simp; omega)
    dsimp only at h1
    have hltN : (embM ⟨K - 1, by omega⟩).1 < N₀ := (embM ⟨K - 1, by omega⟩).2
    dsimp [T₂]; omega
  have hmarks₁_card : K₁ ≤ (marks.filter fun t : Fin N₀ => t.1 < T₁).card := by
    let f_emb : Fin K₁ ↪ Fin N₀ :=
      ⟨fun j => embM ⟨j.1, by omega⟩,
       fun j₁ j₂ heq => by
        have hinj := embM.injective heq
        exact Fin.ext (by simpa using congrArg Fin.val hinj)⟩
    have hsub : Finset.univ.map f_emb ⊆ marks.filter fun t : Fin N₀ => t.1 < T₁ := by
      intro t ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem marks rfl _, ?_⟩
      have hle : embM ⟨j.1, by omega⟩ ≤ embM ⟨K₁ - 1, by omega⟩ :=
        embM.monotone (by simp [Fin.le_def]; omega)
      have := Fin.le_def.mp hle
      change (embM ⟨j.1, by omega⟩).1 < T₁
      dsimp [T₁]; omega
    calc
      K₁ = (Finset.univ : Finset (Fin K₁)).card := by simp
      _ = (Finset.univ.map f_emb).card := (Finset.card_map _).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcontract : ∀ (t_a t_b : ℕ) (h_len : t_a + M_seg * L_s ≤ t_b) (h_b : t_b ≤ N₀)
      (v : Fin s → ℝ), (∀ u, 0 ≤ v u ∧ v u ≤ (b : ℝ) * H) →
      vecDiam (avgProd (fun j : Fin (t_b - t_a) => D.blks ⟨t_a + j.1, by omega⟩) *ᵥ v) ≤
        (X : ℝ) ^ (-(b + 2 : ℤ)) := by
    intro t_a t_b h_len h_b v hv
    let sub := fun j : Fin (t_b - t_a) => D.blks ⟨t_a + j.1, by omega⟩
    let seg (r : Fin M_seg) : ℕ × ℕ := (r.1 * L_s, (r.1 + 1) * L_s)
    have hseg_end : ∀ r : Fin M_seg, (r.1 + 1) * L_s ≤ t_b - t_a := fun r => by
      have h1 : (r.1 + 1) * L_s ≤ M_seg * L_s := Nat.mul_le_mul_right L_s r.2
      omega
    have hdiam := SlotData.diam_avgProd_le hs1 sub seg
      (fun r => ⟨Nat.mul_le_mul_right L_s (Nat.le_succ r.1), hseg_end r⟩)
      (fun r₁ r₂ hlt => Nat.mul_le_mul_right L_s (Fin.lt_def.mp hlt))
      (fun r => by
        have hconn_r := hall_conn (t_a + r.1 * L_s) (by
          have h1 := hseg_end r
          have h2 : (r.1 + 1) * L_s = r.1 * L_s + L_s := Nat.succ_mul r.1 L_s
          omega)
        have hlen_r : (r.1 + 1) * L_s - r.1 * L_s = L_s := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
        intro u₁ u₂
        have hrel := hconn_r u₁ u₂
        induction hrel with
        | refl => exact .refl
        | tail _ hadj ih =>
          refine ih.tail ?_
          rcases hadj with ⟨j, hj⟩
          have hj2 : j.1 < L_s := j.2
          refine ⟨⟨j.1, by dsimp [seg]; omega⟩, ?_⟩
          have hcongr : (⟨t_a + (r.1 * L_s + j.1), by have := hseg_end r; have hmul := Nat.succ_mul r.1 L_s; omega⟩ : Fin N₀) =
              ⟨t_a + r.1 * L_s + j.1, by have := hseg_end r; have hmul := Nat.succ_mul r.1 L_s; omega⟩ := by
            ext; dsimp; omega
          dsimp only [sub, seg]
          rw [hcongr]
          exact hj)
      v ((b : ℝ) * H) hv
    have hs_le_S : (s : ℝ) ^ 2 ≤ (S : ℝ) ^ 2 := by
      have hs_r : (s : ℝ) ≤ (S : ℝ) := by exact_mod_cast hsS
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      nlinarith only [hs_r, hs0]
    have h1 : 2 * (s : ℝ) ^ 2 * θ ^ M_seg * ((b : ℝ) * H) ≤
        2 * (S : ℝ) ^ 2 * θ ^ M_seg * ((b : ℝ) * H) := by
      have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
      have hbH0 : 0 ≤ (b : ℝ) * H := by positivity
      refine mul_le_mul_of_nonneg_right ?_ hbH0
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hθ0 M_seg)
      linarith only [hs_le_S]
    have hContr' : 2 * (S : ℝ) ^ 2 * θ ^ M_seg * ((b : ℝ) * H) ≤ (X : ℝ) ^ (-(b + 2 : ℤ)) := hContr
    exact le_trans hdiam (le_trans h1 hContr')
  exact ⟨T₁, T₂, hK_ge_30, hK₁_gt_Ksp, hT1_lt_T2, hT2_le_N0, hmarks₁_card, hcontract⟩

private lemma weighted_first_contraction {X b S s k m_min N₀ L_w L_s K_sp : ℕ}
    {Wset : Finset ℕ}
    (hS : 1 ≤ S) (hs1 : 1 ≤ s) (hsS : s ≤ S) (hk1 : 1 ≤ k)
    (hm_pos : 1 ≤ m_min) (hm_le_S : m_min ≤ S) (hm_le_all : ∀ w ∈ Wset, m_min ≤ w)
    (hX100 : 100 ≤ X)
    (hH10 : 10 ≤ Real.log (X : ℝ))
    (hH_Ksp : (K_sp : ℝ) + 10 ≤ (Real.log (X : ℝ)) ^ 2 / 30)
    (hContr : 2 * (S : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (max s 2 : ℝ) ^ 3))) ^ (Nat.floor ((Real.log (X : ℝ)) ^ 2 / 30)) *
      ((b : ℝ) * Real.log (X : ℝ)) ≤ (X : ℝ) ^ (-(b + 2 : ℤ)))
    (hFirstErr : (40 * (S : ℝ) * (N₀ : ℝ) + 4) / (X : ℝ) ≤ 1 / (8 * (S : ℝ)))
    (hN0_def : N₀ = Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s k)))
    (hLw_def : L_w = Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s (k - 1))))
    (hLs_def : L_s = Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp (s - 1) k)))
    (D : SlotData X b S s Wset N₀)
    (hno_run : ∀ a : ℕ, (ha : a + L_w ≤ N₀) →
      ∃ t ∈ (Finset.univ.filter fun t : Fin N₀ => ∃ u : Fin s, D.w t u = m_min), a ≤ t.1 ∧ t.1 < a + L_w)
    (hall_conn : ∀ a : ℕ, (ha : a + L_s ≤ N₀) →
      SlotsConnected (fun j : Fin L_s => D.blks ⟨a + j.1, by omega⟩)) :
    let marks : Finset (Fin N₀) := Finset.univ.filter fun t => ∃ u : Fin s, D.w t u = m_min
    let K := marks.card
    let K₁ := K / 3
    let M_seg := Nat.floor ((Real.log (X : ℝ)) ^ 2 / 30)
    let a_mean := vecMean (D.x 0)
    let P_val := Real.exp ((m_min : ℝ) * a_mean)
    ∃ (T₁ T₂ : ℕ),
      30 ≤ K ∧ K_sp < K₁ ∧
      T₁ + M_seg * L_s ≤ T₂ ∧ T₂ + M_seg * L_s ≤ N₀ ∧
      K₁ ≤ (marks.filter fun t : Fin N₀ => t.1 < T₁).card ∧
      P_val ≤ (X : ℝ) ^ b ∧ (X : ℝ) / 2 ≤ P_val ∧
      (∀ (t : Fin (N₀ + 1)), t.1 ≤ T₂ → ∀ u : Fin s, |D.x t u - a_mean| ≤ (4 * (N₀ : ℝ) + 1) / (X : ℝ)) ∧
      (∀ (t_a t_b : ℕ) (_h_len : t_a + M_seg * L_s ≤ t_b) (h_b : t_b ≤ N₀)
        (v : Fin s → ℝ), (∀ u, 0 ≤ v u ∧ v u ≤ (b : ℝ) * Real.log (X : ℝ)) →
        vecDiam (avgProd (fun j : Fin (t_b - t_a) => D.blks ⟨t_a + j.1, by omega⟩) *ᵥ v) ≤
          (X : ℝ) ^ (-(b + 2 : ℤ))) := by
  classical
  intro marks K K₁ M_seg a_mean P_val
  set H : ℝ := Real.log (X : ℝ)
  have hX_ge4 : 4 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨T₁, T₂, hK_ge_30, hK₁_gt_Ksp, hT1_lt_T2, hT2_le_N0, hmarks₁_card, hcontract⟩ :=
    weighted_first_thirds hs1 hsS hk1 hX100 hH10 hH_Ksp hContr hN0_def hLw_def hLs_def D hno_run hall_conn
  have hP_le_Xb : P_val ≤ (X : ℝ) ^ b := by
    have hm_pos_r : (0 : ℝ) < (m_min : ℝ) := Nat.cast_pos.mpr hm_pos
    have ha_le : a_mean ≤ (b : ℝ) * H / (m_min : ℝ) := by
      unfold a_mean vecMean
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hs_pos]
      calc
        ∑ u : Fin s, D.x 0 u ≤ ∑ _u : Fin s, ((b : ℝ) * H / (m_min : ℝ)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hN0_pos : 0 < N₀ := by rw [hN0_def]; exact Nat.ceil_pos.mpr (by positivity)
          have h0 : (0 : Fin (N₀ + 1)) = (⟨0, hN0_pos⟩ : Fin N₀).castSucc := rfl
          rw [h0, D.x_src ⟨0, hN0_pos⟩ u]
          have hlog_le : Real.log (D.p ⟨0, hN0_pos⟩ u : ℝ) ≤ (b : ℝ) * H := by
            calc
              Real.log (D.p ⟨0, hN0_pos⟩ u : ℝ) ≤ Real.log ((X : ℝ) ^ b) :=
                Real.log_le_log (Nat.cast_pos.mpr (D.p_prime _ _).pos) (by exact_mod_cast D.p_le _ _)
              _ = (b : ℝ) * H := Real.log_pow _ _
          have hw_ge : (m_min : ℝ) ≤ (D.w ⟨0, hN0_pos⟩ u : ℝ) := by
            exact_mod_cast hm_le_all _ (D.w_mem _ _)
          have hlog_nn : 0 ≤ Real.log (D.p ⟨0, hN0_pos⟩ u : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (D.p_prime _ _).one_lt.le)
          calc
            Real.log (D.p ⟨0, hN0_pos⟩ u : ℝ) / (D.w ⟨0, hN0_pos⟩ u : ℝ)
                ≤ Real.log (D.p ⟨0, hN0_pos⟩ u : ℝ) / (m_min : ℝ) :=
                  div_le_div_of_nonneg_left hlog_nn hm_pos_r hw_ge
            _ ≤ (b : ℝ) * H / (m_min : ℝ) := div_le_div_of_nonneg_right hlog_le hm_pos_r.le
        _ = (b : ℝ) * H / (m_min : ℝ) * (s : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hma : (m_min : ℝ) * a_mean ≤ (b : ℝ) * H := by
      have := mul_le_mul_of_nonneg_left ha_le hm_pos_r.le
      rwa [mul_div_cancel₀ _ hm_pos_r.ne'] at this
    calc
      P_val = Real.exp ((m_min : ℝ) * a_mean) := rfl
      _ ≤ Real.exp ((b : ℝ) * H) := Real.exp_le_exp.mpr hma
      _ = (X : ℝ) ^ b := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hx_close : ∀ (t : Fin (N₀ + 1)), t.1 ≤ T₂ → ∀ u : Fin s,
      |D.x t u - a_mean| ≤ (4 * (N₀ : ℝ) + 1) / (X : ℝ) := by
    intro t ht u
    have hexp := SlotData.expand_recurrence D.blks D.x D.shift (fun j => funext (D.x_step j))
      t.1 N₀ (by omega) le_rfl
    have ht_fin : (⟨t.1, by omega⟩ : Fin (N₀ + 1)) = t := by ext; rfl
    rw [ht_fin] at hexp
    set Q_end := avgProd (fun k : Fin (N₀ - t.1) => D.blks ⟨t.1 + k.1, by omega⟩)
    have hdiam_Q : vecDiam (Q_end *ᵥ D.x (Fin.last N₀)) ≤ (X : ℝ) ^ (-(b + 2 : ℤ)) :=
      hcontract t.1 N₀ (by omega) le_rfl (D.x (Fin.last N₀)) (fun v => ⟨D.x_last_nn v, D.x_last_le v⟩)
    have hshift_entry : ∀ v : Fin s,
        0 ≤ (∑ k : Fin (N₀ - t.1),
          avgProd (fun j : Fin (t.1 + k.1 - t.1) => D.blks ⟨t.1 + j.1, by omega⟩) *ᵥ D.shift ⟨t.1 + k.1, by omega⟩) v ∧
        (∑ k : Fin (N₀ - t.1),
          avgProd (fun j : Fin (t.1 + k.1 - t.1) => D.blks ⟨t.1 + j.1, by omega⟩) *ᵥ D.shift ⟨t.1 + k.1, by omega⟩) v ≤
          2 * (N₀ : ℝ) / (X : ℝ) := by
      intro v
      rw [Finset.sum_apply]
      have hterm : ∀ k : Fin (N₀ - t.1),
          0 ≤ (avgProd (fun j : Fin (t.1 + k.1 - t.1) => D.blks ⟨t.1 + j.1, by omega⟩) *ᵥ
            D.shift ⟨t.1 + k.1, by omega⟩) v ∧
          (avgProd (fun j : Fin (t.1 + k.1 - t.1) => D.blks ⟨t.1 + j.1, by omega⟩) *ᵥ
            D.shift ⟨t.1 + k.1, by omega⟩) v ≤ 2 / (X : ℝ) := by
        intro k
        simp only [Matrix.mulVec, dotProduct]
        constructor
        · exact Finset.sum_nonneg fun w _ => mul_nonneg (avgProd_nonneg _ _ _) (D.shift_pos_le hX_ge4 _ _).1.le
        · calc
            ∑ w : Fin s, avgProd _ v w * D.shift ⟨t.1 + k.1, by omega⟩ w
                ≤ ∑ w : Fin s, avgProd _ v w * (2 / (X : ℝ)) :=
                  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (D.shift_pos_le hX_ge4 _ _).2
                    (avgProd_nonneg _ _ _)
            _ = (∑ w : Fin s, avgProd _ v w) * (2 / (X : ℝ)) := (Finset.sum_mul _ _ _).symm
            _ = 2 / (X : ℝ) := by rw [avgProd_row_sum, one_mul]
      constructor
      · exact Finset.sum_nonneg fun k _ => (hterm k).1
      · calc
          _ ≤ ∑ _k : Fin (N₀ - t.1), (2 / (X : ℝ)) := Finset.sum_le_sum fun k _ => (hterm k).2
          _ = ((N₀ - t.1 : ℕ) : ℝ) * (2 / (X : ℝ)) := by simp [nsmul_eq_mul]
          _ ≤ (N₀ : ℝ) * (2 / (X : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N₀ t.1) (by positivity)
          _ = 2 * (N₀ : ℝ) / (X : ℝ) := by ring
    set S_sh : Fin s → ℝ := ∑ k : Fin (N₀ - t.1),
      avgProd (fun j : Fin (t.1 + k.1 - t.1) => D.blks ⟨t.1 + j.1, by omega⟩) *ᵥ D.shift ⟨t.1 + k.1, by omega⟩
    have hdiam_t : vecDiam (D.x t) ≤ (X : ℝ) ^ (-(b + 2 : ℤ)) + 2 * (N₀ : ℝ) / (X : ℝ) := by
      refine vecDiam_le_of_forall_abs_sub _ (by positivity) fun v₁ v₂ => ?_
      have h1 := congrFun hexp v₁
      have h2 := congrFun hexp v₂
      simp only [Pi.sub_apply] at h1 h2
      have hq := abs_sub_le_vecDiam (Q_end *ᵥ D.x (Fin.last N₀)) v₁ v₂
      have hs1' := hshift_entry v₁
      have hs2' := hshift_entry v₂
      change (D.x t) v₁ = (Q_end *ᵥ D.x (Fin.last N₀)) v₁ - S_sh v₁ at h1
      change (D.x t) v₂ = (Q_end *ᵥ D.x (Fin.last N₀)) v₂ - S_sh v₂ at h2
      change 0 ≤ S_sh v₁ ∧ S_sh v₁ ≤ 2 * (N₀ : ℝ) / (X : ℝ) at hs1'
      change 0 ≤ S_sh v₂ ∧ S_sh v₂ ≤ 2 * (N₀ : ℝ) / (X : ℝ) at hs2'
      rw [h1, h2]
      have htri : |(Q_end *ᵥ D.x (Fin.last N₀)) v₁ - S_sh v₁ - ((Q_end *ᵥ D.x (Fin.last N₀)) v₂ - S_sh v₂)| ≤
          |(Q_end *ᵥ D.x (Fin.last N₀)) v₁ - (Q_end *ᵥ D.x (Fin.last N₀)) v₂| + |S_sh v₂ - S_sh v₁| := by
        have heq : (Q_end *ᵥ D.x (Fin.last N₀)) v₁ - S_sh v₁ - ((Q_end *ᵥ D.x (Fin.last N₀)) v₂ - S_sh v₂) =
            ((Q_end *ᵥ D.x (Fin.last N₀)) v₁ - (Q_end *ᵥ D.x (Fin.last N₀)) v₂) + (S_sh v₂ - S_sh v₁) := by ring
        rw [heq]; exact abs_add_le _ _
      have hsdiff : |S_sh v₂ - S_sh v₁| ≤ 2 * (N₀ : ℝ) / (X : ℝ) := by
        rw [abs_le]; constructor <;> linarith only [hs1'.1, hs1'.2, hs2'.1, hs2'.2]
      linarith only [htri, hq, hdiam_Q, hsdiff]
    have hmean_drift : |vecMean (D.x t) - a_mean| ≤ 2 * (N₀ : ℝ) / (X : ℝ) := by
      have hstep_m : ∀ j : Fin N₀, 0 ≤ vecMean (D.x j.succ) - vecMean (D.x j.castSucc) ∧
          vecMean (D.x j.succ) - vecMean (D.x j.castSucc) ≤ 2 / (X : ℝ) := by
        intro j
        have hdiff : vecMean (D.x j.succ) - vecMean (D.x j.castSucc) = (∑ v : Fin s, D.shift j v) / (s : ℝ) := by
          unfold vecMean
          have hsum : ∑ v : Fin s, D.x j.castSucc v = (∑ v : Fin s, D.x j.succ v) - ∑ v : Fin s, D.shift j v := by
            calc
              ∑ v : Fin s, D.x j.castSucc v
                  = ∑ v : Fin s, (blockAvg (D.blks j) (D.x j.succ) v - D.shift j v) :=
                    Finset.sum_congr rfl fun v _ => D.x_step j v
              _ = (∑ v : Fin s, blockAvg (D.blks j) (D.x j.succ) v) - ∑ v : Fin s, D.shift j v :=
                    Finset.sum_sub_distrib _ _
              _ = (∑ v : Fin s, D.x j.succ v) - ∑ v : Fin s, D.shift j v := by rw [sum_blockAvg]
          rw [hsum]; ring
        rw [hdiff]
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        constructor
        · exact div_nonneg (Finset.sum_nonneg fun v _ => (D.shift_pos_le hX_ge4 j v).1.le) hs_pos.le
        · rw [div_le_iff₀ hs_pos]
          calc
            ∑ v : Fin s, D.shift j v ≤ ∑ _v : Fin s, (2 / (X : ℝ)) :=
              Finset.sum_le_sum fun v _ => (D.shift_pos_le hX_ge4 j v).2
            _ = 2 / (X : ℝ) * (s : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      have htele : ∀ r : ℕ, (hr : r ≤ N₀) →
          0 ≤ vecMean (D.x ⟨r, by omega⟩) - a_mean ∧
          vecMean (D.x ⟨r, by omega⟩) - a_mean ≤ (r : ℝ) * (2 / (X : ℝ)) := by
        intro r
        induction r with
        | zero => intro _; simp [a_mean]
        | succ r ihr =>
          intro hr
          obtain ⟨h1, h2⟩ := ihr (by omega)
          obtain ⟨hs1', hs2'⟩ := hstep_m ⟨r, by omega⟩
          have hcast : (⟨r, by omega⟩ : Fin N₀).castSucc = ⟨r, by omega⟩ := rfl
          have hsucc : (⟨r, by omega⟩ : Fin N₀).succ = ⟨r + 1, by omega⟩ := by ext; simp
          rw [hcast, hsucc] at hs1' hs2'
          push_cast
          constructor <;> linarith
      obtain ⟨h1, h2⟩ := htele t.1 (by omega)
      have ht_le : (t.1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : t.1 ≤ N₀)
      rw [abs_of_nonneg h1]
      calc
        vecMean (D.x t) - a_mean ≤ (t.1 : ℝ) * (2 / (X : ℝ)) := h2
        _ ≤ (N₀ : ℝ) * (2 / (X : ℝ)) := mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = 2 * (N₀ : ℝ) / (X : ℝ) := by ring
    have hX_inv : (X : ℝ) ^ (-(b + 2 : ℤ)) ≤ 1 / (X : ℝ) := by
      have hcast : (-(b + 2 : ℤ)) = -((b + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, zpow_neg, zpow_natCast, one_div]
      refine inv_anti₀ hX_pos ?_
      calc
        (X : ℝ) = (X : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (X : ℝ) ^ (b + 2) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
    have h1 := abs_sub_vecMean_le_vecDiam (D.x t) u
    have htri := abs_add_le (D.x t u - vecMean (D.x t)) (vecMean (D.x t) - a_mean)
    rw [sub_add_sub_cancel] at htri
    have hsum_eq : 1 / (X : ℝ) + 2 * (N₀ : ℝ) / (X : ℝ) + 2 * (N₀ : ℝ) / (X : ℝ) =
        (4 * (N₀ : ℝ) + 1) / (X : ℝ) := by ring
    linarith
  have hP_ge_halfX : (X : ℝ) / 2 ≤ P_val := by
    have hne : (marks.filter fun t : Fin N₀ => t.1 < T₁).Nonempty := by
      refine Finset.card_pos.mp ?_
      change 30 ≤ K at hK_ge_30
      change K / 3 ≤ (marks.filter fun t : Fin N₀ => t.1 < T₁).card at hmarks₁_card
      omega
    obtain ⟨t0, ht0_f⟩ := hne
    have ht0_mem : t0 ∈ marks := (Finset.mem_filter.mp ht0_f).1
    have ht0_lt1 : t0.1 < T₁ := (Finset.mem_filter.mp ht0_f).2
    obtain ⟨u0, hu0⟩ := (Finset.mem_filter.mp ht0_mem).2
    have ht0_le : t0.castSucc.1 ≤ T₂ := by simp; omega
    have hclose := hx_close t0.castSucc ht0_le u0
    rw [D.x_src t0 u0, hu0] at hclose
    have hm_pos_r : (0 : ℝ) < (m_min : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_le_Sr : (m_min : ℝ) ≤ (S : ℝ) := by exact_mod_cast hm_le_S
    have hlog_p : Real.log (D.p t0 u0 : ℝ) ≤ (m_min : ℝ) * a_mean + (m_min : ℝ) * ((4 * (N₀ : ℝ) + 1) / (X : ℝ)) := by
      have hhi := (abs_le.mp hclose).2
      have hmul := mul_le_mul_of_nonneg_left hhi hm_pos_r.le
      rw [mul_sub, mul_div_cancel₀ _ hm_pos_r.ne'] at hmul
      linarith
    have herr : (m_min : ℝ) * ((4 * (N₀ : ℝ) + 1) / (X : ℝ)) ≤ 1 / 2 := by
      have hN0_1 : (1 : ℝ) ≤ (N₀ : ℝ) := by
        have : 1 ≤ N₀ := by rw [hN0_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        exact_mod_cast this
      have h1 : (m_min : ℝ) * ((4 * (N₀ : ℝ) + 1) / (X : ℝ)) ≤ (40 * (S : ℝ) * (N₀ : ℝ) + 4) / (X : ℝ) := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hX_pos.le
        have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
        nlinarith only [hm_le_Sr, hN0_1, hS1]
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      have h2 : 1 / (8 * (S : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith only [h1, hFirstErr, h2]
    have hexp_le : (D.p t0 u0 : ℝ) ≤ P_val * Real.exp (1 / 2) := by
      have hp_pos : (0 : ℝ) < (D.p t0 u0 : ℝ) := Nat.cast_pos.mpr (D.p_prime _ _).pos
      rw [← Real.exp_log hp_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hlog_p, herr])
    have hXp : (X : ℝ) ≤ (D.p t0 u0 : ℝ) := by exact_mod_cast (D.p_gt t0 u0).le
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      nlinarith only [hsq, h1, hp]
    have hP_pos : 0 < P_val := Real.exp_pos _
    nlinarith only [hXp, hexp_le, hexp_half, hP_pos]
  exact ⟨T₁, T₂, hK_ge_30, hK₁_gt_Ksp, hT1_lt_T2, hT2_le_N0, hmarks₁_card,
    hP_le_Xb, hP_ge_halfX, hx_close, hcontract⟩

/-- Helper 1a for §5 second contraction: pointwise bounds on rescaled shifts `u_vec`. -/
private lemma weighted_second_shifts_pointwise {X b S s m_min N₀ T₂ : ℕ} {Wset : Finset ℕ}
    (hS : 1 ≤ S) (hm_pos : 1 ≤ m_min) (hm_le_S : m_min ≤ S)
    (hX100 : 100 ≤ X) (hN0_pos : 1 ≤ N₀)
    (hFirstErr : (40 * (S : ℝ) * (N₀ : ℝ) + 4) / (X : ℝ) ≤ 1 / (8 * (S : ℝ)))
    (D : SlotData X b S s Wset N₀)
    (hP_ge_halfX : (X : ℝ) / 2 ≤ Real.exp ((m_min : ℝ) * vecMean (D.x 0)))
    (hx_close : ∀ (t : Fin (N₀ + 1)), t.1 ≤ T₂ → ∀ u : Fin s,
      |D.x t u - vecMean (D.x 0)| ≤ (4 * (N₀ : ℝ) + 1) / (X : ℝ)) :
    let a_mean : ℝ := vecMean (D.x 0)
    let P_val : ℝ := Real.exp ((m_min : ℝ) * a_mean)
    let u_vec : Fin N₀ → Fin s → ℝ := fun t u => (m_min : ℝ) * P_val * D.shift t u
    (∀ t i, 0 ≤ u_vec t i) ∧
    (∀ (t : Fin N₀) (i : Fin s), t.1 < T₂ → D.w t i = m_min →
      1 / (2 * (S : ℝ)) ≤ u_vec t i ∧ u_vec t i ≤ 2) ∧
    (∀ (t : Fin N₀) (i : Fin s), t.1 < T₂ → m_min < D.w t i →
      u_vec t i ≤ 4 * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ))) := by
  classical
  intro a_mean P_val u_vec
  let c_sp : ℝ := 1 / (2 * (S : ℝ))
  have hX_ge4 : 4 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : 0 < P_val := Real.exp_pos _
  have hu_nn : ∀ t i, 0 ≤ u_vec t i := fun t i =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP_pos.le) (D.shift_pos_le hX_ge4 t i).1.le
  have hu_weight_m : ∀ (t : Fin N₀) (i : Fin s), t.1 < T₂ → D.w t i = m_min →
      c_sp ≤ u_vec t i ∧ u_vec t i ≤ 2 := by
    intro t i ht hw
    have hclose := hx_close t.castSucc (by simp; omega) i
    rw [D.x_src t i, hw] at hclose
    have hm_pos_r : (0 : ℝ) < (m_min : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_le_Sr : (m_min : ℝ) ≤ (S : ℝ) := by exact_mod_cast hm_le_S
    have hN0_1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN0_pos
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have herr : (m_min : ℝ) * ((4 * (N₀ : ℝ) + 1) / (X : ℝ)) ≤ 1 / (8 * (S : ℝ)) := by
      have h1 : (m_min : ℝ) * ((4 * (N₀ : ℝ) + 1) / (X : ℝ)) ≤ (40 * (S : ℝ) * (N₀ : ℝ) + 4) / (X : ℝ) := by
        rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hX_pos.le
        nlinarith only [hm_le_Sr, hN0_1, hS1]
      linarith only [h1, hFirstErr]
    have hdiff_log : |Real.log (D.p t i : ℝ) - (m_min : ℝ) * a_mean| ≤ 1 / (8 * (S : ℝ)) := by
      have h1 : Real.log (D.p t i : ℝ) - (m_min : ℝ) * a_mean =
          (m_min : ℝ) * (Real.log (D.p t i : ℝ) / (m_min : ℝ) - a_mean) := by
        field_simp [hm_pos_r.ne']
      rw [h1, abs_mul, abs_of_pos hm_pos_r]
      exact le_trans (mul_le_mul_of_nonneg_left hclose hm_pos_r.le) herr
    have hp_pos : (0 : ℝ) < (D.p t i : ℝ) := Nat.cast_pos.mpr (D.p_prime _ _).pos
    have h18 : 1 / (8 * (S : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hratio_lo : (3 : ℝ) / 4 ≤ P_val / (D.p t i : ℝ) := by
      have hlog_hi : Real.log (D.p t i : ℝ) - (m_min : ℝ) * a_mean ≤ 1 / 8 :=
        le_trans (abs_le.mp hdiff_log).2 h18
      have hexp_ge : Real.exp (-(1 / 8 : ℝ)) ≤ P_val / (D.p t i : ℝ) := by
        dsimp [P_val]
        rw [← Real.exp_log hp_pos, ← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by linarith)
      have he1 : (3 : ℝ) / 4 ≤ Real.exp (-(1 / 8 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 8 : ℝ)); linarith
      linarith
    have hratio_hi : P_val / (D.p t i : ℝ) ≤ (5 : ℝ) / 4 := by
      have hlog_lo : -(1 / 8 : ℝ) ≤ Real.log (D.p t i : ℝ) - (m_min : ℝ) * a_mean :=
        le_trans (by linarith) (abs_le.mp hdiff_log).1
      have hexp_le : P_val / (D.p t i : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
        dsimp [P_val]
        rw [← Real.exp_log hp_pos, ← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by linarith)
      have he2 : Real.exp (1 / 8 : ℝ) ≤ (5 : ℝ) / 4 := by
        have h1 := Real.add_one_le_exp (-(1 / 8 : ℝ))
        have h2 : (Real.exp (1 / 8 : ℝ))⁻¹ = Real.exp (-(1 / 8 : ℝ)) := (Real.exp_neg _).symm
        have h3 : (7 : ℝ) / 8 ≤ (Real.exp (1 / 8 : ℝ))⁻¹ := by linarith
        have h4 := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 8) h3
        rw [inv_inv] at h4; norm_num at h4; linarith
      linarith
    have hlogU := log_U_div_pow_bounds (p := D.p t i) (D.e_pos t i) (by have := D.p_gt t i; omega)
    have hu_eq : u_vec t i = (P_val / (D.e t i : ℝ)) * Real.log ((U (D.e t i) (D.p t i) : ℝ) / (D.p t i : ℝ) ^ (D.e t i)) := by
      dsimp [u_vec, SlotData.shift]; rw [hw, Nat.cast_mul]
      have hm_ne : (m_min : ℝ) ≠ 0 := hm_pos_r.ne'
      have he_ne : (D.e t i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := D.e_pos t i; omega)
      field_simp [hm_ne, he_ne]
    rw [hu_eq]
    have he_pos : (0 : ℝ) < (D.e t i : ℝ) := Nat.cast_pos.mpr (D.e_pos t i)
    have he1 : (1 : ℝ) ≤ (D.e t i : ℝ) := by exact_mod_cast D.e_pos t i
    have heS : (D.e t i : ℝ) ≤ (S : ℝ) := by exact_mod_cast D.e_le t i
    have hp100 : (100 : ℝ) ≤ (D.p t i : ℝ) := by exact_mod_cast (by have := D.p_gt t i; omega : 100 ≤ D.p t i)
    constructor
    · have hlow_log : (99 / 100 : ℝ) / (D.p t i : ℝ) ≤
          Real.log ((U (D.e t i) (D.p t i) : ℝ) / (D.p t i : ℝ) ^ (D.e t i)) := by
        have hsq : 1 / (D.p t i : ℝ) ^ 2 ≤ (1 / 100 : ℝ) / (D.p t i : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hp_pos]; nlinarith
        have hsub : 1 / (D.p t i : ℝ) - (1 / 100 : ℝ) / (D.p t i : ℝ) = (99 / 100 : ℝ) / (D.p t i : ℝ) := by ring
        linarith [hlogU.1]
      have h1 : (P_val / (D.e t i : ℝ)) * ((99 / 100 : ℝ) / (D.p t i : ℝ)) =
          (99 / 100 : ℝ) * (P_val / (D.p t i : ℝ)) / (D.e t i : ℝ) := by ring
      have h2 : c_sp ≤ (99 / 100 : ℝ) * (3 / 4 : ℝ) / (S : ℝ) := by
        dsimp [c_sp]; rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hS)]; nlinarith
      have h3 : (99 / 100 : ℝ) * (3 / 4 : ℝ) / (S : ℝ) ≤
          (99 / 100 : ℝ) * (P_val / (D.p t i : ℝ)) / (D.e t i : ℝ) := by
        calc
          (99 / 100 : ℝ) * (3 / 4 : ℝ) / (S : ℝ)
              ≤ (99 / 100 : ℝ) * (3 / 4 : ℝ) / (D.e t i : ℝ) :=
                div_le_div_of_nonneg_left (by norm_num) he_pos heS
          _ ≤ (99 / 100 : ℝ) * (P_val / (D.p t i : ℝ)) / (D.e t i : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) he_pos.le
      have h4 := mul_le_mul_of_nonneg_left hlow_log (div_nonneg hP_pos.le he_pos.le)
      linarith
    · have hhi_log : Real.log ((U (D.e t i) (D.p t i) : ℝ) / (D.p t i : ℝ) ^ (D.e t i)) ≤
          (102 / 100 : ℝ) / (D.p t i : ℝ) := by
        have hsq : 2 / (D.p t i : ℝ) ^ 2 ≤ (2 / 100 : ℝ) / (D.p t i : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hp_pos]; nlinarith
        have hadd : 1 / (D.p t i : ℝ) + (2 / 100 : ℝ) / (D.p t i : ℝ) = (102 / 100 : ℝ) / (D.p t i : ℝ) := by ring
        linarith [hlogU.2]
      have h1 : (P_val / (D.e t i : ℝ)) * ((102 / 100 : ℝ) / (D.p t i : ℝ)) =
          (102 / 100 : ℝ) * (P_val / (D.p t i : ℝ)) / (D.e t i : ℝ) := by ring
      have h2 : (102 / 100 : ℝ) * (P_val / (D.p t i : ℝ)) / (D.e t i : ℝ) ≤
          (102 / 100 : ℝ) * (5 / 4 : ℝ) :=
        le_trans (div_le_self (by positivity) he1) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left hhi_log (div_nonneg hP_pos.le he_pos.le)
      linarith
  have hu_heavy : ∀ (t : Fin N₀) (i : Fin s), t.1 < T₂ → m_min < D.w t i →
      u_vec t i ≤ 4 * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ)) := by
    intro t i ht hgt
    have hclose := hx_close t.castSucc (by simp; omega) i
    rw [D.x_src t i] at hclose
    have hw_pos : (0 : ℝ) < (D.w t i : ℝ) := Nat.cast_pos.mpr (D.w_pos t i)
    have hw_le_S : (D.w t i : ℝ) ≤ (S : ℝ) := by exact_mod_cast D.w_le t i
    have hm_pos_r : (0 : ℝ) < (m_min : ℝ) := Nat.cast_pos.mpr hm_pos
    have hN0_1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN0_pos
    have hwm : (1 : ℝ) + 1 / (S : ℝ) ≤ (D.w t i : ℝ) / (m_min : ℝ) := by
      have h1 : (m_min : ℝ) + 1 ≤ (D.w t i : ℝ) := by exact_mod_cast hgt
      have hmS : (m_min : ℝ) ≤ (S : ℝ) := by exact_mod_cast hm_le_S
      rw [le_div_iff₀ hm_pos_r]
      have : 1 / (S : ℝ) * (m_min : ℝ) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (Nat.cast_pos.mpr hS)]; exact hmS
      linarith only [h1, this]
    have hlog_lo : (D.w t i : ℝ) * a_mean - 1 / 2 ≤ Real.log (D.p t i : ℝ) := by
      have hlo := (abs_le.mp hclose).1
      have hmul := mul_le_mul_of_nonneg_left hlo hw_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hw_pos.ne'] at hmul
      have herr : (D.w t i : ℝ) * ((4 * (N₀ : ℝ) + 1) / (X : ℝ)) ≤ 1 / 2 := by
        have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
        have h1 : (D.w t i : ℝ) * ((4 * (N₀ : ℝ) + 1) / (X : ℝ)) ≤ (40 * (S : ℝ) * (N₀ : ℝ) + 4) / (X : ℝ) := by
          rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hX_pos.le
          nlinarith only [hw_le_S, hN0_1, hS1]
        have h2 : 1 / (8 * (S : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hS1])
        linarith only [h1, hFirstErr, h2]
      linarith only [hmul, herr]
    have hma_pos : 0 < (m_min : ℝ) * a_mean := by
      have hX100r : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
      have hP_ge : (X : ℝ) / 2 ≤ P_val := hP_ge_halfX
      have h1 : (1 : ℝ) < P_val := by linarith only [hX100r, hP_ge]
      simpa [P_val] using Real.log_pos h1
    have hwa_ge : (1 + 1 / (S : ℝ)) * ((m_min : ℝ) * a_mean) ≤ (D.w t i : ℝ) * a_mean := by
      have h := mul_le_mul_of_nonneg_right hwm hm_pos_r.le
      rw [div_mul_cancel₀ _ hm_pos_r.ne'] at h
      have ha_pos : 0 < a_mean := pos_of_mul_pos_right hma_pos hm_pos_r.le
      calc
        (1 + 1 / (S : ℝ)) * ((m_min : ℝ) * a_mean)
            = ((1 + 1 / (S : ℝ)) * (m_min : ℝ)) * a_mean := by ring
        _ ≤ (D.w t i : ℝ) * a_mean := mul_le_mul_of_nonneg_right h ha_pos.le
    have hp_pos : (0 : ℝ) < (D.p t i : ℝ) := Nat.cast_pos.mpr (D.p_prime _ _).pos
    have hp_ge : P_val * ((X : ℝ) / 2) ^ ((1 : ℝ) / (S : ℝ)) / 2 ≤ (D.p t i : ℝ) := by
      have hP_rpow : P_val ^ ((1 : ℝ) / (S : ℝ)) = Real.exp ((1 / (S : ℝ)) * ((m_min : ℝ) * a_mean)) := by
        dsimp [P_val]; rw [← Real.exp_mul, mul_comm]
      have hX2_le_P : ((X : ℝ) / 2) ^ ((1 : ℝ) / (S : ℝ)) ≤ P_val ^ ((1 : ℝ) / (S : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hP_ge_halfX (by positivity)
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h1 : P_val * P_val ^ ((1 : ℝ) / (S : ℝ)) / Real.exp (1 / 2 : ℝ) ≤ (D.p t i : ℝ) := by
        rw [← Real.exp_log hp_pos, hP_rpow]
        dsimp [P_val]
        rw [← Real.exp_add, ← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        P_val * ((X : ℝ) / 2) ^ ((1 : ℝ) / (S : ℝ)) / 2
            ≤ P_val * P_val ^ ((1 : ℝ) / (S : ℝ)) / 2 := by
              refine div_le_div_of_nonneg_right ?_ (by norm_num)
              exact mul_le_mul_of_nonneg_left hX2_le_P hP_pos.le
        _ ≤ P_val * P_val ^ ((1 : ℝ) / (S : ℝ)) / Real.exp (1 / 2 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hexp_half
        _ ≤ (D.p t i : ℝ) := h1
    have hlogU := (log_U_div_pow_bounds (p := D.p t i) (D.e_pos t i) (by have := D.p_gt t i; omega)).2
    have hp4 : (4 : ℝ) ≤ (D.p t i : ℝ) := by exact_mod_cast (by have := D.p_gt t i; omega : 4 ≤ D.p t i)
    have hlogU2 : Real.log ((U (D.e t i) (D.p t i) : ℝ) / (D.p t i : ℝ) ^ (D.e t i)) ≤ 2 / (D.p t i : ℝ) := by
      have hsq : 2 / (D.p t i : ℝ) ^ 2 ≤ 1 / (D.p t i : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos]
        nlinarith only [hp4, hp_pos]
      have hsum : 1 / (D.p t i : ℝ) + 1 / (D.p t i : ℝ) = 2 / (D.p t i : ℝ) := by ring
      linarith only [hlogU, hsq, hsum]
    have hmw_le1 : (m_min : ℝ) / ((D.e t i * D.w t i : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (Nat.mul_pos (D.e_pos _ _) (D.w_pos _ _)))]
      have hmn : m_min ≤ D.e t i * D.w t i :=
        le_trans (by omega : m_min ≤ D.w t i) (Nat.le_mul_of_pos_left _ (D.e_pos t i))
      exact_mod_cast hmn
    calc
      u_vec t i = ((m_min : ℝ) / ((D.e t i * D.w t i : ℕ) : ℝ)) *
          (P_val * Real.log ((U (D.e t i) (D.p t i) : ℝ) / (D.p t i : ℝ) ^ (D.e t i))) := by
        dsimp [u_vec, SlotData.shift]; ring
      _ ≤ 1 * (P_val * (2 / (D.p t i : ℝ))) :=
          mul_le_mul hmw_le1 (mul_le_mul_of_nonneg_left hlogU2 hP_pos.le)
            (mul_nonneg hP_pos.le (log_U_div_pow_pos_le (D.e_pos t i) hX_ge4 (D.p_gt t i)).1.le) zero_le_one
      _ = 2 * (P_val / (D.p t i : ℝ)) := by ring
      _ ≤ 2 * (2 / ((X : ℝ) / 2) ^ ((1 : ℝ) / (S : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_div_iff₀ hp_pos (by positivity)]
          linarith
      _ = 4 * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ)) := by
          rw [neg_div, Real.rpow_neg (by positivity)]; ring
  exact ⟨hu_nn, hu_weight_m, hu_heavy⟩

/-- Helper 1b for §5 second contraction: total `ℓ¹` sum bound on rescaled shifts `u_vec` before `T₂`. -/
private lemma weighted_second_shifts {X b S s m_min N₀ T₂ : ℕ} {Wset : Finset ℕ}
    (hS : 1 ≤ S) (hsS : s ≤ S) (hm_pos : 1 ≤ m_min) (hm_le_S : m_min ≤ S)
    (hm_le_all : ∀ w ∈ Wset, m_min ≤ w)
    (hX100 : 100 ≤ X) (hN0_pos : 1 ≤ N₀)
    (hHeavy : (N₀ : ℝ) * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ)) ≤ 1 / (8 * (S : ℝ) ^ 2))
    (hFirstErr : (40 * (S : ℝ) * (N₀ : ℝ) + 4) / (X : ℝ) ≤ 1 / (8 * (S : ℝ)))
    (D : SlotData X b S s Wset N₀)
    (hK_ge_30 : 30 ≤ (Finset.univ.filter fun t : Fin N₀ => ∃ u : Fin s, D.w t u = m_min).card)
    (hP_ge_halfX : (X : ℝ) / 2 ≤ Real.exp ((m_min : ℝ) * vecMean (D.x 0)))
    (hx_close : ∀ (t : Fin (N₀ + 1)), t.1 ≤ T₂ → ∀ u : Fin s,
      |D.x t u - vecMean (D.x 0)| ≤ (4 * (N₀ : ℝ) + 1) / (X : ℝ)) :
    let marks : Finset (Fin N₀) := Finset.univ.filter fun t => ∃ u : Fin s, D.w t u = m_min
    let a_mean : ℝ := vecMean (D.x 0)
    let P_val : ℝ := Real.exp ((m_min : ℝ) * a_mean)
    let u_vec : Fin N₀ → Fin s → ℝ := fun t u => (m_min : ℝ) * P_val * D.shift t u
    (∀ t i, 0 ≤ u_vec t i) ∧
    (∀ (t : Fin N₀) (i : Fin s), t.1 < T₂ → D.w t i = m_min →
      1 / (2 * (S : ℝ)) ≤ u_vec t i ∧ u_vec t i ≤ 2) ∧
    (∑ t ∈ Finset.univ.filter (fun t : Fin N₀ => t.1 < T₂), l1Norm (u_vec t) ≤
      (2 * (S : ℝ) + 1) * (marks.card : ℝ)) := by
  classical
  intro marks a_mean P_val u_vec
  let K : ℕ := marks.card
  obtain ⟨hu_nn, hu_weight_m, hu_heavy⟩ :=
    weighted_second_shifts_pointwise hS hm_pos hm_le_S hX100 hN0_pos hFirstErr D hP_ge_halfX hx_close
  refine ⟨hu_nn, hu_weight_m, ?_⟩
  let A_set := Finset.univ.filter fun t : Fin N₀ => t.1 < T₂
  let A_m := A_set.filter fun t => t ∈ marks
  let A_u := A_set.filter fun t => t ∉ marks
  have hsplit_sum : ∑ t ∈ A_set, l1Norm (u_vec t) =
      (∑ t ∈ A_m, l1Norm (u_vec t)) + ∑ t ∈ A_u, l1Norm (u_vec t) :=
    (Finset.sum_filter_add_sum_filter_not A_set (fun t => t ∈ marks) (fun t => l1Norm (u_vec t))).symm
  have hm_term : ∀ t ∈ A_m, l1Norm (u_vec t) ≤ 2 * (S : ℝ) := by
    intro t ht
    have ht2 : t.1 < T₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    unfold l1Norm
    calc
      ∑ i : Fin s, |u_vec t i| = ∑ i : Fin s, u_vec t i :=
        Finset.sum_congr rfl fun i _ => abs_of_nonneg (hu_nn t i)
      _ ≤ ∑ _i : Fin s, (2 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hge : m_min ≤ D.w t i := hm_le_all _ (D.w_mem t i)
        by_cases heq : D.w t i = m_min
        · exact (hu_weight_m t i ht2 heq).2
        · have h1 := hu_heavy t i ht2 (by omega)
          have h2 : ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ)) ≤ 1 / 2 := by
            have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN0_pos
            have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
            have : 1 / (8 * (S : ℝ) ^ 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
            nlinarith [hHeavy]
          linarith
      _ = (s : ℝ) * 2 := by simp [nsmul_eq_mul]
      _ ≤ 2 * (S : ℝ) := by
        have hs_le : (s : ℝ) ≤ (S : ℝ) := by exact_mod_cast hsS
        linarith only [hs_le]
  have hu_term : ∀ t ∈ A_u, l1Norm (u_vec t) ≤ 4 * (S : ℝ) * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ)) := by
    intro t ht
    have ht2 : t.1 < T₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have hnot : t ∉ marks := (Finset.mem_filter.mp ht).2
    unfold l1Norm
    calc
      ∑ i : Fin s, |u_vec t i| = ∑ i : Fin s, u_vec t i :=
        Finset.sum_congr rfl fun i _ => abs_of_nonneg (hu_nn t i)
      _ ≤ ∑ _i : Fin s, (4 * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ))) := by
        refine Finset.sum_le_sum fun i _ => hu_heavy t i ht2 ?_
        have hge : m_min ≤ D.w t i := hm_le_all _ (D.w_mem t i)
        have hne : D.w t i ≠ m_min := fun heq => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, heq⟩)
        omega
      _ = (s : ℝ) * (4 * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ))) := by simp [nsmul_eq_mul]
      _ ≤ 4 * (S : ℝ) * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ)) := by
        have : (s : ℝ) ≤ (S : ℝ) := by exact_mod_cast hsS
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (X : ℝ) / 2) (-(1 : ℝ) / (S : ℝ))]
  have hAm_le : A_m.card ≤ K := Finset.card_le_card fun t ht => (Finset.mem_filter.mp ht).2
  have hAu_le : A_u.card ≤ N₀ := by simpa using Finset.card_le_univ A_u
  have hsum_m : ∑ t ∈ A_m, l1Norm (u_vec t) ≤ 2 * (S : ℝ) * (K : ℝ) := by
    calc
      ∑ t ∈ A_m, l1Norm (u_vec t) ≤ ∑ _t ∈ A_m, (2 * (S : ℝ)) := Finset.sum_le_sum hm_term
      _ = (A_m.card : ℝ) * (2 * (S : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (K : ℝ) * (2 * (S : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hAm_le) (by positivity)
      _ = 2 * (S : ℝ) * (K : ℝ) := by ring
  have hsum_u : ∑ t ∈ A_u, l1Norm (u_vec t) ≤ 1 := by
    calc
      ∑ t ∈ A_u, l1Norm (u_vec t)
          ≤ ∑ _t ∈ A_u, (4 * (S : ℝ) * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ))) := Finset.sum_le_sum hu_term
      _ = (A_u.card : ℝ) * (4 * (S : ℝ) * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ))) := by simp [nsmul_eq_mul]
      _ ≤ (N₀ : ℝ) * (4 * (S : ℝ) * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAu_le) (by positivity)
      _ = 4 * (S : ℝ) * ((N₀ : ℝ) * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ))) := by ring
      _ ≤ 4 * (S : ℝ) * (1 / (8 * (S : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hHeavy (by positivity)
      _ ≤ 1 := by
          have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
          rw [mul_one_div, div_le_one (by positivity)]; nlinarith
  have hK1_r : (1 : ℝ) ≤ (K : ℝ) := by
    change 30 ≤ K at hK_ge_30
    exact_mod_cast (by omega : 1 ≤ K)
  rw [hsplit_sum]; linarith

/-- Helper 2 for §5 second contraction: diameter and entrywise bounds on the rescaled vector `Y`
through date `T₁`. -/
private lemma weighted_second_Y_bound {X b S s m_min N₀ M_seg L_s T₁ T₂ : ℕ} {Wset : Finset ℕ}
    (hS : 1 ≤ S) (hs1 : 1 ≤ s) (hm_le_S : m_min ≤ S)
    (hX100 : 100 ≤ X) (hN0_pos : 1 ≤ N₀)
    (hFirstErr : (40 * (S : ℝ) * (N₀ : ℝ) + 4) / (X : ℝ) ≤ 1 / (8 * (S : ℝ)))
    (D : SlotData X b S s Wset N₀)
    (K : ℕ) (hK_ge_30 : 30 ≤ K)
    (hT1_lt_T2 : T₁ + M_seg * L_s ≤ T₂) (hT2_le_N0 : T₂ + M_seg * L_s ≤ N₀)
    (hP_le_Xb : Real.exp ((m_min : ℝ) * vecMean (D.x 0)) ≤ (X : ℝ) ^ b)
    (hcontract : ∀ (t_a t_b : ℕ) (_h_len : t_a + M_seg * L_s ≤ t_b) (h_b : t_b ≤ N₀)
      (v : Fin s → ℝ), (∀ u, 0 ≤ v u ∧ v u ≤ (b : ℝ) * Real.log (X : ℝ)) →
      vecDiam (avgProd (fun j : Fin (t_b - t_a) => D.blks ⟨t_a + j.1, by omega⟩) *ᵥ v) ≤
        (X : ℝ) ^ (-(b + 2 : ℤ)))
    (hY_rec : ∀ t : Fin N₀,
      (fun u => (m_min : ℝ) * Real.exp ((m_min : ℝ) * vecMean (D.x 0)) * (D.x t.castSucc u - vecMean (D.x 0))) =
      blockAvg (D.blks t) (fun u => (m_min : ℝ) * Real.exp ((m_min : ℝ) * vecMean (D.x 0)) * (D.x t.succ u - vecMean (D.x 0))) -
      (fun u => (m_min : ℝ) * Real.exp ((m_min : ℝ) * vecMean (D.x 0)) * D.shift t u))
    (hu_nn : ∀ t i, 0 ≤ (m_min : ℝ) * Real.exp ((m_min : ℝ) * vecMean (D.x 0)) * D.shift t i)
    (hu_sum_le : ∑ t ∈ Finset.univ.filter (fun t : Fin N₀ => t.1 < T₂),
      l1Norm (fun u => (m_min : ℝ) * Real.exp ((m_min : ℝ) * vecMean (D.x 0)) * D.shift t u) ≤
      (2 * (S : ℝ) + 1) * (K : ℝ)) :
    let a_mean : ℝ := vecMean (D.x 0)
    let P_val : ℝ := Real.exp ((m_min : ℝ) * a_mean)
    let Y : Fin (N₀ + 1) → Fin s → ℝ := fun t u => (m_min : ℝ) * P_val * (D.x t u - a_mean)
    ∀ t : Fin (N₀ + 1), t.1 ≤ T₁ →
      vecDiam (Y t) ≤ (2 * (S : ℝ) + 2) * (K : ℝ) ∧
      ∀ u : Fin s, |Y t u| ≤ (4 * (S : ℝ) + 4) * (K : ℝ) := by
  classical
  intro a_mean P_val Y t ht
  let u_vec : Fin N₀ → Fin s → ℝ := fun t u => (m_min : ℝ) * P_val * D.shift t u
  have hX_ge2 : 2 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : 0 < P_val := Real.exp_pos _
  have hexp := SlotData.expand_recurrence D.blks Y u_vec hY_rec t.1 T₂ (by omega) (by omega)
  have ht_fin : (⟨t.1, by omega⟩ : Fin (N₀ + 1)) = t := by ext; rfl
  rw [ht_fin] at hexp
  set Q₂ := avgProd (fun k : Fin (T₂ - t.1) => D.blks ⟨t.1 + k.1, by omega⟩)
  have hdiam_Q2 : vecDiam (Q₂ *ᵥ Y ⟨T₂, by omega⟩) ≤ 1 := by
    have hQx := hcontract t.1 T₂ (by omega) (by omega) (D.x ⟨T₂, by omega⟩)
      (fun v => D.x_bounds hX_ge2 ⟨T₂, by omega⟩ v)
    have hlin : ∀ v : Fin s, (Q₂ *ᵥ Y ⟨T₂, by omega⟩) v =
        (m_min : ℝ) * P_val * ((Q₂ *ᵥ D.x ⟨T₂, by omega⟩) v - a_mean) := by
      intro v
      simp only [Matrix.mulVec, dotProduct, Y]
      calc
        ∑ w : Fin s, Q₂ v w * ((m_min : ℝ) * P_val * (D.x ⟨T₂, by omega⟩ w - a_mean))
            = ∑ w : Fin s, ((m_min : ℝ) * P_val) * (Q₂ v w * D.x ⟨T₂, by omega⟩ w - Q₂ v w * a_mean) :=
              Finset.sum_congr rfl fun w _ => by ring
        _ = (m_min : ℝ) * P_val * ((∑ w : Fin s, Q₂ v w * D.x ⟨T₂, by omega⟩ w) - (∑ w : Fin s, Q₂ v w) * a_mean) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = (m_min : ℝ) * P_val * ((∑ w : Fin s, Q₂ v w * D.x ⟨T₂, by omega⟩ w) - a_mean) := by
              rw [avgProd_row_sum, one_mul]
    refine vecDiam_le_of_forall_abs_sub _ zero_le_one fun v₁ v₂ => ?_
    rw [hlin v₁, hlin v₂]
    have hsub : (m_min : ℝ) * P_val * ((Q₂ *ᵥ D.x ⟨T₂, by omega⟩) v₁ - a_mean) -
        (m_min : ℝ) * P_val * ((Q₂ *ᵥ D.x ⟨T₂, by omega⟩) v₂ - a_mean) =
        (m_min : ℝ) * P_val * ((Q₂ *ᵥ D.x ⟨T₂, by omega⟩) v₁ - (Q₂ *ᵥ D.x ⟨T₂, by omega⟩) v₂) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hP_pos.le)]
    have h1 := abs_sub_le_vecDiam (Q₂ *ᵥ D.x ⟨T₂, by omega⟩) v₁ v₂
    have hmS : (m_min : ℝ) ≤ (S : ℝ) := by exact_mod_cast hm_le_S
    have hS_le_X : (S : ℝ) ≤ (X : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN0_pos
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      have hmul := (div_le_iff₀ hX_pos).mp hFirstErr
      have : 1 / (8 * (S : ℝ)) * (X : ℝ) ≤ (X : ℝ) := by
        have : 1 / (8 * (S : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith
      nlinarith
    have hX2_inv : (X : ℝ) ^ b * (X : ℝ) ^ (-(b + 2 : ℤ)) = 1 / (X : ℝ) ^ 2 := by
      have hcast : (-(b + 2 : ℤ)) = -((b + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, zpow_neg, zpow_natCast, pow_add]
      field_simp [hX_pos.ne']
    calc
      (m_min : ℝ) * P_val * |(Q₂ *ᵥ D.x ⟨T₂, by omega⟩) v₁ - (Q₂ *ᵥ D.x ⟨T₂, by omega⟩) v₂|
          ≤ (S : ℝ) * (X : ℝ) ^ b * (X : ℝ) ^ (-(b + 2 : ℤ)) :=
            mul_le_mul (mul_le_mul hmS hP_le_Xb hP_pos.le (Nat.cast_nonneg _))
              (le_trans h1 hQx) (abs_nonneg _) (by positivity)
      _ = (S : ℝ) / (X : ℝ) ^ 2 := by rw [mul_assoc, hX2_inv]; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (by omega : 1 ≤ X)]
  have hsum_u_entry : ∀ v : Fin s,
      0 ≤ (∑ k : Fin (T₂ - t.1),
        avgProd (fun j : Fin (t.1 + k.1 - t.1) => D.blks ⟨t.1 + j.1, by omega⟩) *ᵥ u_vec ⟨t.1 + k.1, by omega⟩) v ∧
      (∑ k : Fin (T₂ - t.1),
        avgProd (fun j : Fin (t.1 + k.1 - t.1) => D.blks ⟨t.1 + j.1, by omega⟩) *ᵥ u_vec ⟨t.1 + k.1, by omega⟩) v ≤
        (2 * (S : ℝ) + 1) * (K : ℝ) := by
    intro v
    rw [Finset.sum_apply]
    have hterm : ∀ k : Fin (T₂ - t.1),
        0 ≤ (avgProd (fun j : Fin (t.1 + k.1 - t.1) => D.blks ⟨t.1 + j.1, by omega⟩) *ᵥ
          u_vec ⟨t.1 + k.1, by omega⟩) v ∧
        (avgProd (fun j : Fin (t.1 + k.1 - t.1) => D.blks ⟨t.1 + j.1, by omega⟩) *ᵥ
          u_vec ⟨t.1 + k.1, by omega⟩) v ≤ l1Norm (u_vec ⟨t.1 + k.1, by omega⟩) := by
      intro k
      simp only [Matrix.mulVec, dotProduct]
      constructor
      · exact Finset.sum_nonneg fun w _ => mul_nonneg (avgProd_nonneg _ _ _) (hu_nn _ _)
      · calc
          ∑ w : Fin s, avgProd _ v w * u_vec ⟨t.1 + k.1, by omega⟩ w
              ≤ ∑ w : Fin s, avgProd _ v w * l1Norm (u_vec ⟨t.1 + k.1, by omega⟩) := by
                refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (avgProd_nonneg _ _ _)
                calc
                  u_vec _ w = |u_vec _ w| := (abs_of_nonneg (hu_nn _ _)).symm
                  _ ≤ l1Norm (u_vec _) := Finset.single_le_sum (f := fun z => |u_vec _ z|)
                    (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
          _ = (∑ w : Fin s, avgProd _ v w) * l1Norm (u_vec ⟨t.1 + k.1, by omega⟩) :=
              (Finset.sum_mul _ _ _).symm
          _ = l1Norm (u_vec ⟨t.1 + k.1, by omega⟩) := by rw [avgProd_row_sum, one_mul]
    constructor
    · exact Finset.sum_nonneg fun k _ => (hterm k).1
    · calc
        _ ≤ ∑ k : Fin (T₂ - t.1), l1Norm (u_vec ⟨t.1 + k.1, by omega⟩) :=
          Finset.sum_le_sum fun k _ => (hterm k).2
        _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ : Fin N₀ => τ.1 < T₂), l1Norm (u_vec τ) := by
          let f_emb : Fin (T₂ - t.1) ↪ Fin N₀ :=
            ⟨fun k => ⟨t.1 + k.1, by omega⟩, fun k₁ k₂ heq => by ext; have := congrArg Fin.val heq; simp at this; omega⟩
          have hmap : ∑ k : Fin (T₂ - t.1), l1Norm (u_vec ⟨t.1 + k.1, by omega⟩) =
              ∑ τ ∈ Finset.univ.map f_emb, l1Norm (u_vec τ) := by
            rw [Finset.sum_map]; rfl
          rw [hmap]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => l1Norm_nonneg _)
          intro τ hτ
          obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hτ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change t.1 + k.1 < T₂; omega⟩
        _ ≤ (2 * (S : ℝ) + 1) * (K : ℝ) := hu_sum_le
  set S_u : Fin s → ℝ := ∑ k : Fin (T₂ - t.1),
    avgProd (fun j : Fin (t.1 + k.1 - t.1) => D.blks ⟨t.1 + j.1, by omega⟩) *ᵥ u_vec ⟨t.1 + k.1, by omega⟩
  have hdiam_Y : vecDiam (Y t) ≤ (2 * (S : ℝ) + 2) * (K : ℝ) := by
    refine vecDiam_le_of_forall_abs_sub _ (by positivity) fun v₁ v₂ => ?_
    have h1 := congrFun hexp v₁
    have h2 := congrFun hexp v₂
    simp only [Pi.sub_apply] at h1 h2
    change (Y t) v₁ = (Q₂ *ᵥ Y ⟨T₂, by omega⟩) v₁ - S_u v₁ at h1
    change (Y t) v₂ = (Q₂ *ᵥ Y ⟨T₂, by omega⟩) v₂ - S_u v₂ at h2
    rw [h1, h2]
    have htri : |(Q₂ *ᵥ Y ⟨T₂, by omega⟩) v₁ - S_u v₁ - ((Q₂ *ᵥ Y ⟨T₂, by omega⟩) v₂ - S_u v₂)| ≤
        |(Q₂ *ᵥ Y ⟨T₂, by omega⟩) v₁ - (Q₂ *ᵥ Y ⟨T₂, by omega⟩) v₂| + |S_u v₂ - S_u v₁| := by
      have heq : (Q₂ *ᵥ Y ⟨T₂, by omega⟩) v₁ - S_u v₁ - ((Q₂ *ᵥ Y ⟨T₂, by omega⟩) v₂ - S_u v₂) =
          ((Q₂ *ᵥ Y ⟨T₂, by omega⟩) v₁ - (Q₂ *ᵥ Y ⟨T₂, by omega⟩) v₂) + (S_u v₂ - S_u v₁) := by ring
      rw [heq]; exact abs_add_le _ _
    have hq := le_trans (abs_sub_le_vecDiam _ v₁ v₂) hdiam_Q2
    have hs1' : 0 ≤ S_u v₁ ∧ S_u v₁ ≤ (2 * (S : ℝ) + 1) * (K : ℝ) := hsum_u_entry v₁
    have hs2' : 0 ≤ S_u v₂ ∧ S_u v₂ ≤ (2 * (S : ℝ) + 1) * (K : ℝ) := hsum_u_entry v₂
    have hsdiff : |S_u v₂ - S_u v₁| ≤ (2 * (S : ℝ) + 1) * (K : ℝ) := by
      rw [abs_le]; constructor <;> linarith only [hs1'.1, hs1'.2, hs2'.1, hs2'.2]
    have hK1_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    linarith only [htri, hq, hsdiff, hK1_r]
  have hmean_Y : |vecMean (Y t)| ≤ (2 * (S : ℝ) + 1) * (K : ℝ) := by
    have hmean0 : vecMean (Y 0) = 0 := by
      dsimp only [Y, a_mean]
      unfold vecMean
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hs_ne]; ring
    have hstep_m : ∀ j : Fin N₀, vecMean (Y j.succ) - vecMean (Y j.castSucc) = l1Norm (u_vec j) / (s : ℝ) := by
      intro j
      unfold vecMean l1Norm
      have hsum : ∑ i : Fin s, Y j.castSucc i = (∑ i : Fin s, Y j.succ i) - ∑ i : Fin s, u_vec j i := by
        calc
          ∑ i : Fin s, Y j.castSucc i
              = ∑ i : Fin s, (blockAvg (D.blks j) (Y j.succ) i - u_vec j i) :=
                Finset.sum_congr rfl fun i _ => congrFun (hY_rec j) i
          _ = (∑ i : Fin s, blockAvg (D.blks j) (Y j.succ) i) - ∑ i : Fin s, u_vec j i :=
                Finset.sum_sub_distrib _ _
          _ = (∑ i : Fin s, Y j.succ i) - ∑ i : Fin s, u_vec j i := by rw [sum_blockAvg]
      have habs : ∑ i : Fin s, |u_vec j i| = ∑ i : Fin s, u_vec j i :=
        Finset.sum_congr rfl fun i _ => abs_of_nonneg (hu_nn j i)
      rw [hsum, habs]; ring
    have htele : ∀ r : ℕ, (hr : r ≤ T₂) →
        vecMean (Y ⟨r, by omega⟩) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin N₀ => j.1 < r), l1Norm (u_vec j)) / (s : ℝ) := by
      intro r
      induction r with
      | zero =>
        intro _
        have hemp : Finset.univ.filter (fun j : Fin N₀ => j.1 < 0) = ∅ := by ext j; simp
        rw [hemp, Finset.sum_empty, zero_div]; exact hmean0
      | succ r ihr =>
        intro hr
        let jr : Fin N₀ := ⟨r, by omega⟩
        have hins : Finset.univ.filter (fun j : Fin N₀ => j.1 < r + 1) =
            insert jr (Finset.univ.filter (fun j : Fin N₀ => j.1 < r)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            by_cases heq : j.1 = r
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr (by omega)
          · rintro (rfl | hj)
            · dsimp [jr]; omega
            · omega
        have hnot : jr ∉ Finset.univ.filter (fun j : Fin N₀ => j.1 < r) := by simp [jr]
        rw [hins, Finset.sum_insert hnot, add_div, ← ihr (by omega)]
        have hs' := hstep_m jr
        have hcast : jr.castSucc = ⟨r, by omega⟩ := rfl
        have hsucc : jr.succ = ⟨r + 1, by omega⟩ := by ext; simp [jr]
        rw [hcast, hsucc] at hs'; linarith
    have hm_eq := htele t.1 (by omega)
    have hnn : 0 ≤ vecMean (Y t) := by
      change 0 ≤ vecMean (Y ⟨t.1, by omega⟩); rw [hm_eq]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => l1Norm_nonneg _) (Nat.cast_nonneg _)
    rw [abs_of_nonneg hnn]
    change vecMean (Y ⟨t.1, by omega⟩) ≤ _
    rw [hm_eq]
    have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    calc
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N₀ => j.1 < t.1), l1Norm (u_vec j) :=
          div_le_self (Finset.sum_nonneg fun _ _ => l1Norm_nonneg _) hs1_r
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N₀ => j.1 < T₂), l1Norm (u_vec j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (by omega)⟩)
            (fun _ _ _ => l1Norm_nonneg _)
      _ ≤ (2 * (S : ℝ) + 1) * (K : ℝ) := hu_sum_le
  refine ⟨hdiam_Y, fun u => ?_⟩
  have h1 := abs_sub_vecMean_le_vecDiam (Y t) u
  have htri := abs_add_le (Y t u - vecMean (Y t)) (vecMean (Y t))
  rw [sub_add_cancel] at htri
  linarith

private lemma exp_linear_approx {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - (1 + x)| ≤ 2 * x ^ 2 := by
  have hb2 := Real.exp_bound (x := x) (n := 2) (by linarith) (by omega)
  simp [Finset.sum_range_succ, Nat.factorial] at hb2
  norm_num at hb2
  nlinarith [sq_nonneg x]

/-- Second-contraction and spacing-lemma contradiction of §5. -/
private lemma weighted_second_contraction {X b S s m_min N₀ M_seg L_s T₁ T₂ K_sp : ℕ}
    {Wset : Finset ℕ}
    (hS : 1 ≤ S) (hs1 : 1 ≤ s) (hsS : s ≤ S)
    (hm_pos : 1 ≤ m_min) (hm_le_S : m_min ≤ S) (hm_le_all : ∀ w ∈ Wset, m_min ≤ w)
    (hX100 : 100 ≤ X) (hN0_pos : 1 ≤ N₀)
    (hHeavy : (N₀ : ℝ) * ((X : ℝ) / 2) ^ (-(1 : ℝ) / (S : ℝ)) ≤ 1 / (8 * (S : ℝ) ^ 2))
    (hFirstErr : (40 * (S : ℝ) * (N₀ : ℝ) + 4) / (X : ℝ) ≤ 1 / (8 * (S : ℝ)))
    (hK2P : (100 * (S : ℝ) ^ 3 * ((N₀ : ℝ) + 1) ^ 2) / (X : ℝ) ≤ 1 / 8)
    (D : SlotData X b S s Wset N₀)
    (hK_sp : ∀ (N : ℕ) (blks : Fin N → (Fin s → ℕ))
      (Y : Fin (N + 1) → (Fin s → ℝ)) (u : Fin N → (Fin s → ℝ))
      (P : ℝ) (marks : Finset (Fin N)) (slot : Fin N → Fin s) (prm : Fin N → ℕ),
      (∀ t : Fin N, Y t.castSucc = blockAvg (blks t) (Y t.succ) - u t) →
      (∀ t i, 0 ≤ u t i) →
      (∀ t ∈ marks, (1 / (2 * (S : ℝ))) ≤ u t (slot t) ∧ (prm t).Prime ∧ |Y t.castSucc (slot t) - ((prm t : ℝ) - P)| ≤ 1) →
      (∑ t : Fin N, (withinBlockDiff2 (blks t) (Y t.succ) + l1Norm (u t))) ≤ (60 * ((S : ℝ) ^ 3 + 1)) * (marks.card : ℝ) →
      marks.card ≤ K_sp)
    (hK_ge_30 : 30 ≤ (Finset.univ.filter fun t : Fin N₀ => ∃ u : Fin s, D.w t u = m_min).card)
    (hK₁_gt_Ksp : K_sp < (Finset.univ.filter fun t : Fin N₀ => ∃ u : Fin s, D.w t u = m_min).card / 3)
    (hT1_lt_T2 : T₁ + M_seg * L_s ≤ T₂) (hT2_le_N0 : T₂ + M_seg * L_s ≤ N₀)
    (hmarks₁_card : (Finset.univ.filter fun t : Fin N₀ => ∃ u : Fin s, D.w t u = m_min).card / 3 ≤
      ((Finset.univ.filter fun t : Fin N₀ => ∃ u : Fin s, D.w t u = m_min).filter fun t : Fin N₀ => t.1 < T₁).card)
    (hP_le_Xb : Real.exp ((m_min : ℝ) * vecMean (D.x 0)) ≤ (X : ℝ) ^ b)
    (hP_ge_halfX : (X : ℝ) / 2 ≤ Real.exp ((m_min : ℝ) * vecMean (D.x 0)))
    (hx_close : ∀ (t : Fin (N₀ + 1)), t.1 ≤ T₂ → ∀ u : Fin s,
      |D.x t u - vecMean (D.x 0)| ≤ (4 * (N₀ : ℝ) + 1) / (X : ℝ))
    (hcontract : ∀ (t_a t_b : ℕ) (_h_len : t_a + M_seg * L_s ≤ t_b) (h_b : t_b ≤ N₀)
      (v : Fin s → ℝ), (∀ u, 0 ≤ v u ∧ v u ≤ (b : ℝ) * Real.log (X : ℝ)) →
      vecDiam (avgProd (fun j : Fin (t_b - t_a) => D.blks ⟨t_a + j.1, by omega⟩) *ᵥ v) ≤
        (X : ℝ) ^ (-(b + 2 : ℤ))) : False := by
  classical
  let marks : Finset (Fin N₀) := Finset.univ.filter fun t => ∃ u : Fin s, D.w t u = m_min
  let K : ℕ := marks.card
  let K₁ : ℕ := K / 3
  change 30 ≤ K at hK_ge_30
  change K_sp < K₁ at hK₁_gt_Ksp
  let c_sp : ℝ := 1 / (2 * (S : ℝ))
  let C_sp : ℝ := 60 * ((S : ℝ) ^ 3 + 1)
  let a_mean : ℝ := vecMean (D.x 0)
  let P_val : ℝ := Real.exp ((m_min : ℝ) * a_mean)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : 0 < P_val := Real.exp_pos _
  let Y : Fin (N₀ + 1) → Fin s → ℝ := fun t u => (m_min : ℝ) * P_val * (D.x t u - a_mean)
  let u_vec : Fin N₀ → Fin s → ℝ := fun t u => (m_min : ℝ) * P_val * D.shift t u
  have hY_rec : ∀ t : Fin N₀, Y t.castSucc = blockAvg (D.blks t) (Y t.succ) - u_vec t := by
    intro t
    funext i
    simp only [Pi.sub_apply, Y, u_vec, SlotData.shift]
    rw [D.x_step t i]
    have havg_lin : blockAvg (D.blks t) (fun j => (m_min : ℝ) * P_val * (D.x t.succ j - a_mean)) i =
        (m_min : ℝ) * P_val * (blockAvg (D.blks t) (D.x t.succ) i - a_mean) := by
      rw [blockAvg_apply, blockAvg_apply]
      have hcard : ((slotBlock (D.blks t) i).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (slotBlock_pos _ _).ne'
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard]
    rw [havg_lin]; ring
  obtain ⟨hu_nn, hu_weight_m, hu_sum_le⟩ :=
    weighted_second_shifts hS hsS hm_pos hm_le_S hm_le_all hX100 hN0_pos hHeavy hFirstErr D
      hK_ge_30 hP_ge_halfX hx_close
  have hY_bound :=
    weighted_second_Y_bound hS hs1 hm_le_S hX100 hN0_pos hFirstErr D K hK_ge_30
      hT1_lt_T2 hT2_le_N0 hP_le_Xb hcontract hY_rec hu_nn hu_sum_le
  let blks₁ : Fin T₁ → (Fin s → ℕ) := fun j => D.blks ⟨j.1, by omega⟩
  let Y₁ : Fin (T₁ + 1) → (Fin s → ℝ) := fun j => Y ⟨j.1, by omega⟩
  let u₁ : Fin T₁ → (Fin s → ℝ) := fun j => u_vec ⟨j.1, by omega⟩
  let marks₁ : Finset (Fin T₁) := Finset.univ.filter fun j => (⟨j.1, by omega⟩ : Fin N₀) ∈ marks
  have hmarks₁_card' : K₁ ≤ marks₁.card := by
    have hcard_eq : marks₁.card = (marks.filter fun t : Fin N₀ => t.1 < T₁).card := by
      refine Finset.card_bij (fun j _ => (⟨j.1, by omega⟩ : Fin N₀)) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro t ht
        have ht1 := (Finset.mem_filter.mp ht).1
        have ht2 := (Finset.mem_filter.mp ht).2
        exact ⟨⟨t.1, ht2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert ht1⟩, by ext; rfl⟩
    rw [hcard_eq]
    exact hmarks₁_card
  have hex_slot : ∀ j : Fin T₁, ∃ i : Fin s, j ∈ marks₁ → D.w ⟨j.1, by omega⟩ i = m_min := by
    intro j
    by_cases hj : j ∈ marks₁
    · obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h hj⟩
  choose slot₁ hslot₁ using hex_slot
  let prm₁ : Fin T₁ → ℕ := fun j => D.p ⟨j.1, by omega⟩ (slot₁ j)
  have hY₁_rec : ∀ j : Fin T₁, Y₁ j.castSucc = blockAvg (blks₁ j) (Y₁ j.succ) - u₁ j := fun j =>
    hY_rec ⟨j.1, by omega⟩
  have hmark₁ : ∀ j ∈ marks₁, c_sp ≤ u₁ j (slot₁ j) ∧ (prm₁ j).Prime ∧
      |Y₁ j.castSucc (slot₁ j) - ((prm₁ j : ℝ) - P_val)| ≤ 1 := by
    intro j hj
    have hw : D.w ⟨j.1, by omega⟩ (slot₁ j) = m_min := hslot₁ j hj
    have hlt2 : j.1 < T₂ := by omega
    refine ⟨(hu_weight_m ⟨j.1, by omega⟩ (slot₁ j) hlt2 hw).1, D.p_prime _ _, ?_⟩
    have hp_eq : (prm₁ j : ℝ) = P_val * Real.exp (Y₁ j.castSucc (slot₁ j) / P_val) := by
      have hp_pos : (0 : ℝ) < (prm₁ j : ℝ) := Nat.cast_pos.mpr (D.p_prime _ _).pos
      have hm_ne : (m_min : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hP_ne : P_val ≠ 0 := hP_pos.ne'
      have hlog : Real.log (prm₁ j : ℝ) = (m_min : ℝ) * a_mean + Y₁ j.castSucc (slot₁ j) / P_val := by
        dsimp [Y₁, Y, prm₁]
        have hx := D.x_src ⟨j.1, by omega⟩ (slot₁ j)
        change Real.log (D.p ⟨j.1, by omega⟩ (slot₁ j) : ℝ) =
          (m_min : ℝ) * a_mean + (m_min : ℝ) * P_val * (D.x (⟨j.1, by omega⟩ : Fin N₀).castSucc (slot₁ j) - a_mean) / P_val
        rw [hx, hw]; field_simp [hm_ne, hP_ne]; ring
      rw [← Real.exp_log hp_pos, hlog, Real.exp_add]
    set y := Y₁ j.castSucc (slot₁ j)
    have hy_abs : |y| ≤ (4 * (S : ℝ) + 4) * (K : ℝ) :=
      (hY_bound ⟨j.1, by omega⟩ (by dsimp; omega)).2 (slot₁ j)
    have hK_le_N0 : (K : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by simpa using Finset.card_le_univ marks)
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hN0_nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg _
    have hP_ge : (X : ℝ) / 2 ≤ P_val := hP_ge_halfX
    have hy2_P : y ^ 2 / P_val ≤ 1 / 2 := by
      have hy2 : y ^ 2 ≤ 64 * (S : ℝ) ^ 2 * ((N₀ : ℝ) + 1) ^ 2 := by
        have habs : |y| ≤ 8 * (S : ℝ) * ((N₀ : ℝ) + 1) := by nlinarith only [hy_abs, hK_le_N0, hS1, hN0_nn]
        have hsq_abs : |y| ^ 2 ≤ (8 * (S : ℝ) * ((N₀ : ℝ) + 1)) ^ 2 := by
          have ha0 := abs_nonneg y
          nlinarith only [habs, ha0]
        rw [sq_abs] at hsq_abs
        have hsq_eq : (8 * (S : ℝ) * ((N₀ : ℝ) + 1)) ^ 2 = 64 * (S : ℝ) ^ 2 * ((N₀ : ℝ) + 1) ^ 2 := by ring
        linarith only [hsq_abs, hsq_eq]
      have hdiv : y ^ 2 / P_val ≤ 2 * y ^ 2 / (X : ℝ) := by
        rw [div_le_div_iff₀ hP_pos hX_pos]; nlinarith only [hP_ge, sq_nonneg y]
      have h1 : 2 * y ^ 2 / (X : ℝ) ≤
          (100 * (S : ℝ) ^ 3 * ((N₀ : ℝ) + 1) ^ 2) / (X : ℝ) * 2 := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hX_pos.le
        have hS2_le_S3 : (S : ℝ) ^ 2 ≤ (S : ℝ) ^ 3 := by
          have : (S : ℝ) ^ 2 * 1 ≤ (S : ℝ) ^ 2 * (S : ℝ) := mul_le_mul_of_nonneg_left hS1 (sq_nonneg _)
          linarith only [this]
        have hN2_nn : 0 ≤ ((N₀ : ℝ) + 1) ^ 2 := sq_nonneg _
        nlinarith only [hy2, hS2_le_S3, hN2_nn]
      linarith only [hdiv, h1, hK2P]
    have hy_P_le : |y / P_val| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hP_pos]
      have h1 : |y| / P_val ≤ 2 * |y| / (X : ℝ) := by
        rw [div_le_div_iff₀ hP_pos hX_pos]; nlinarith only [hP_ge, abs_nonneg y]
      have h2 : 2 * |y| / (X : ℝ) ≤ (40 * (S : ℝ) * (N₀ : ℝ) + 4) / (X : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hX_pos.le
        nlinarith only [hy_abs, hK_le_N0, hS1, hN0_nn]
      have h3 : 1 / (8 * (S : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hS1])
      linarith only [h1, h2, hFirstErr, h3]
    have hexp_err2 : |Real.exp (y / P_val) - (1 + y / P_val)| ≤ 2 * (y / P_val) ^ 2 :=
      exp_linear_approx hy_P_le
    have hdiff_eq : y - ((prm₁ j : ℝ) - P_val) = -P_val * (Real.exp (y / P_val) - (1 + y / P_val)) := by
      rw [hp_eq]
      have hP_ne : P_val ≠ 0 := hP_pos.ne'
      field_simp [hP_ne]; ring
    rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos hP_pos]
    calc
      P_val * |Real.exp (y / P_val) - (1 + y / P_val)|
          ≤ P_val * (2 * (y / P_val) ^ 2) := mul_le_mul_of_nonneg_left hexp_err2 hP_pos.le
      _ = 2 * (y ^ 2 / P_val) := by
          have hP_ne : P_val ≠ 0 := hP_pos.ne'
          field_simp [hP_ne]
      _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hy2_P (by norm_num)
      _ = 1 := by norm_num
  have hcost₁ : ∑ j : Fin T₁, (withinBlockDiff2 (blks₁ j) (Y₁ j.succ) + l1Norm (u₁ j)) ≤
      C_sp * (marks₁.card : ℝ) := by
    have h3 := sum_withinBlockDiff2_le blks₁ Y₁ u₁ hY₁_rec
    have hu₁_sum : ∑ j : Fin T₁, l1Norm (u₁ j) ≤ (2 * (S : ℝ) + 1) * (K : ℝ) := by
      let f_emb : Fin T₁ ↪ Fin N₀ :=
        ⟨fun j => ⟨j.1, by omega⟩, fun j₁ j₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have : ∑ j : Fin T₁, l1Norm (u₁ j) = ∑ τ ∈ Finset.univ.map f_emb, l1Norm (u_vec τ) := by
        rw [Finset.sum_map]; rfl
      rw [this]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => l1Norm_nonneg _)) hu_sum_le
      intro τ hτ
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hτ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j.1 < T₂; omega⟩
    have hspread_end : pairSpread2 (Y₁ (Fin.last T₁)) ≤ (S : ℝ) ^ 2 * ((2 * (S : ℝ) + 2) * (K : ℝ)) := by
      have hdiam := (hY_bound ⟨T₁, by omega⟩ le_rfl).1
      unfold pairSpread2
      calc
        ∑ i : Fin s, ∑ j : Fin s, |Y₁ (Fin.last T₁) i - Y₁ (Fin.last T₁) j|
            ≤ ∑ _i : Fin s, ∑ _j : Fin s, ((2 * (S : ℝ) + 2) * (K : ℝ)) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                le_trans (abs_sub_le_vecDiam _ i j) hdiam
        _ = (s : ℝ) ^ 2 * ((2 * (S : ℝ) + 2) * (K : ℝ)) := by simp [nsmul_eq_mul, sq, mul_assoc]
        _ ≤ (S : ℝ) ^ 2 * ((2 * (S : ℝ) + 2) * (K : ℝ)) := by
              have hs_r : (s : ℝ) ≤ (S : ℝ) := by exact_mod_cast hsS
              have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
              have hs2 : (s : ℝ) ^ 2 ≤ (S : ℝ) ^ 2 := by nlinarith only [hs_r, hs0]
              exact mul_le_mul_of_nonneg_right hs2 (by positivity)
    have hspread0_nn : 0 ≤ pairSpread2 (Y₁ 0) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hK_le_4m : (K : ℝ) ≤ 4 * (marks₁.card : ℝ) := by
      have h1 : K ≤ 4 * K₁ := by dsimp [K₁]; omega
      have h2 : K ≤ 4 * marks₁.card := le_trans h1 (Nat.mul_le_mul_left 4 hmarks₁_card')
      exact_mod_cast h2
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hsS_r : (s : ℝ) ≤ (S : ℝ) := by exact_mod_cast hsS
    rw [Finset.sum_add_distrib]
    calc
      (∑ j : Fin T₁, withinBlockDiff2 (blks₁ j) (Y₁ j.succ)) + ∑ j : Fin T₁, l1Norm (u₁ j)
          ≤ pairSpread2 (Y₁ (Fin.last T₁)) + (2 * (s : ℝ) + 1) * ∑ j : Fin T₁, l1Norm (u₁ j) := by linarith
      _ ≤ (S : ℝ) ^ 2 * ((2 * (S : ℝ) + 2) * (K : ℝ)) +
            (2 * (S : ℝ) + 1) * ((2 * (S : ℝ) + 1) * (K : ℝ)) := by
            have h1 : 0 ≤ ∑ j : Fin T₁, l1Norm (u₁ j) := Finset.sum_nonneg fun _ _ => l1Norm_nonneg _
            nlinarith
      _ = (2 * (S : ℝ) ^ 3 + 6 * (S : ℝ) ^ 2 + 4 * (S : ℝ) + 1) * (K : ℝ) := by ring
      _ ≤ (15 * ((S : ℝ) ^ 3 + 1)) * (4 * (marks₁.card : ℝ)) := by
            have hpoly : 2 * (S : ℝ) ^ 3 + 6 * (S : ℝ) ^ 2 + 4 * (S : ℝ) + 1 ≤ 15 * ((S : ℝ) ^ 3 + 1) := by
              nlinarith [sq_nonneg ((S : ℝ) - 1)]
            exact mul_le_mul hpoly hK_le_4m (Nat.cast_nonneg _) (by positivity)
      _ = C_sp * (marks₁.card : ℝ) := by dsimp [C_sp]; ring
  have hcontra := hK_sp T₁ blks₁ Y₁ u₁ P_val marks₁ slot₁ prm₁ hY₁_rec (fun j i => hu_nn _ _) hmark₁ hcost₁
  omega

/-- **Main length bound of §5 (`weighted_slot_length_bound`):**
For fixed `b ≥ 2`, `S ≥ 1`, `1 ≤ s ≤ S`, and `Wset ⊆ {1, ..., S}`, there exists `X₀` such that
for all `X ≥ X₀` and `N ≥ ⌈(log X)^(Dexp s Wset.card)⌉₊`, no `SlotData X b S s Wset N` exists. -/
theorem weighted_slot_length_bound (b S : ℕ) (hb : 2 ≤ b) (hS : 1 ≤ S) :
    ∀ (m : ℕ) (s : ℕ) (Wset : Finset ℕ),
      s + Wset.card = m → 1 ≤ s → s ≤ S → Wset ⊆ Finset.Icc 1 S →
      ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ N ≥ Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp s Wset.card)),
        IsEmpty (SlotData X b S s Wset N) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s Wset hsum hs1 hsS hWsub
    by_cases hW0 : Wset = ∅
    · subst hW0
      refine ⟨4, fun X hX N hN => ⟨fun D => ?_⟩⟩
      have hN1 : 1 ≤ N := by
        have hD0 : Dexp s 0 = 0 := by cases s <;> simp [Dexp]
        simp only [Finset.card_empty, hD0, pow_zero, Nat.ceil_one] at hN; exact hN
      exact Finset.notMem_empty _ (D.w_mem ⟨0, by omega⟩ ⟨0, by omega⟩)
    · have hWne : Wset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW0
      let k := Wset.card
      have hk1 : 1 ≤ k := Finset.card_pos.mpr hWne
      let m_min := Wset.min' hWne
      have hm_mem : m_min ∈ Wset := Finset.min'_mem Wset hWne
      have hm_le_all : ∀ w ∈ Wset, m_min ≤ w := fun w hw => Finset.min'_le Wset w hw
      have hm_pos : 1 ≤ m_min := (Finset.mem_Icc.mp (hWsub hm_mem)).1
      have hm_le_S : m_min ≤ S := (Finset.mem_Icc.mp (hWsub hm_mem)).2
      let Wset' := Wset.erase m_min
      have hW'_card : Wset'.card = k - 1 := Finset.card_erase_of_mem hm_mem
      obtain ⟨X_w, hX_w⟩ := ih (s + (k - 1)) (by omega) s Wset' (by omega) hs1 hsS
        ((Finset.erase_subset _ _).trans hWsub)
      have hex_Xs : ∃ X_s : ℕ, ∀ s' : ℕ, 1 ≤ s' → s' < s →
          ∀ X ≥ X_s, ∀ N' ≥ Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp (s - 1) k)),
            IsEmpty (SlotData X b S s' Wset N') := by
        have hper : ∀ s' : Fin s, ∃ X' : ℕ, 1 ≤ s'.1 →
            ∀ X ≥ X', ∀ N' ≥ Nat.ceil ((Real.log (X : ℝ)) ^ (Dexp (s - 1) k)),
              IsEmpty (SlotData X b S s'.1 Wset N') := by
          intro s'
          by_cases h1 : 1 ≤ s'.1
          · obtain ⟨X', hX'⟩ := ih (s'.1 + k) (by omega) s'.1 Wset rfl h1 (by omega) hWsub
            refine ⟨max X' 3, fun _ X hX N' hN' => hX' X (le_trans (le_max_left _ _) hX) N' ?_⟩
            have hH1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
              have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hX
              have hexp : Real.exp 1 ≤ (X : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) h3
              simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
            exact le_trans (Nat.ceil_mono (pow_le_pow_right₀ hH1 (Dexp_mono_left (by omega)))) hN'
          · exact ⟨0, fun h => absurd h h1⟩
        choose Xfn hXfn using hper
        refine ⟨Finset.univ.sup Xfn, fun s' hs'1 hs'lt X hX N' hN' =>
          hXfn ⟨s', hs'lt⟩ hs'1 X (le_trans (Finset.le_sup (f := Xfn) (Finset.mem_univ (⟨s', hs'lt⟩ : Fin s))) hX) N' hN'⟩
      obtain ⟨X_s, hX_s⟩ := hex_Xs
      obtain ⟨K_sp, hK_sp⟩ := spacing_lemma s hs1 (1 / (2 * (S : ℝ))) (60 * ((S : ℝ) ^ 3 + 1))
        (by positivity) (by positivity)
      obtain ⟨X₀, hX₀⟩ := weighted_step_asymptotics b S s k X_w X_s K_sp hb hS
      refine ⟨X₀, fun X hX N hN => ⟨fun D_orig => ?_⟩⟩
      rcases hX₀ X hX with ⟨hX_min, hH10, hH_Ksp, hContr, hHeavy, hFirstErr, hK2P⟩
      have hX_ge_w : X_w ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_min
      have hX_ge_s : X_s ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_min
      have hX100 : 100 ≤ X := le_trans (le_max_right _ _) hX_min
      have hX_ge2 : 2 ≤ X := by omega
      set H : ℝ := Real.log (X : ℝ)
      let N₀ : ℕ := Nat.ceil (H ^ (Dexp s k))
      have hN0_pos : 1 ≤ N₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      let D : SlotData X b S s Wset N₀ := by
        have hlen : N₀ - 0 = N₀ := Nat.sub_zero N₀
        exact hlen ▸ D_orig.slice hX_ge2 0 N₀ (Nat.zero_le N₀) hN
      let L_w : ℕ := Nat.ceil (H ^ (Dexp s (k - 1)))
      let L_s : ℕ := Nat.ceil (H ^ (Dexp (s - 1) k))
      have hno_run : ∀ a : ℕ, (ha : a + L_w ≤ N₀) →
          ∃ t ∈ (Finset.univ.filter fun t : Fin N₀ => ∃ u : Fin s, D.w t u = m_min),
            a ≤ t.1 ∧ t.1 < a + L_w := by
        intro a ha
        by_contra hnone
        push Not at hnone
        let Dsub := D.slice hX_ge2 a (a + L_w) (by omega) ha
        have hmem' : ∀ (j : Fin (a + L_w - a)) (u : Fin s), Dsub.w j u ∈ Wset' := by
          intro j u
          refine Finset.mem_erase.mpr ⟨?_, Dsub.w_mem j u⟩
          intro heq
          have hj_lt : a + j.1 < a + L_w := by have := j.2; omega
          have ht_mark : (⟨a + j.1, by omega⟩ : Fin N₀) ∈
              Finset.univ.filter (fun t : Fin N₀ => ∃ u : Fin s, D.w t u = m_min) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, heq⟩
          have hge := hnone ⟨a + j.1, by omega⟩ ht_mark (Nat.le_add_right a j.1)
          dsimp at hge; omega
        have hD' : SlotData X b S s Wset' (a + L_w - a) := Dsub.narrowWset Wset' hmem'
        have hemp := hX_w X hX_ge_w (a + L_w - a) (by
          rw [Nat.add_sub_cancel_left, hW'_card])
        exact hemp.false hD'
      have hall_conn : ∀ a : ℕ, (ha : a + L_s ≤ N₀) →
          SlotsConnected (fun j : Fin L_s => D.blks ⟨a + j.1, by omega⟩) := by
        intro a ha
        by_cases hs_one : s = 1
        · subst hs_one; intro u v; rw [Subsingleton.elim u v]
        · by_contra hdisc
          let subBlks : Fin L_s → (Fin s → ℕ) := fun j => D.blks ⟨a + j.1, by omega⟩
          have hex_comp : ∃ u₀ : Fin s,
              1 ≤ (Finset.univ.filter fun v : Fin s => Relation.ReflTransGen (SlotAdj subBlks) u₀ v).card ∧
              (Finset.univ.filter fun v : Fin s => Relation.ReflTransGen (SlotAdj subBlks) u₀ v).card < s := by
            by_contra h
            push Not at h
            apply hdisc
            intro u v
            let U := Finset.univ.filter fun w : Fin s => Relation.ReflTransGen (SlotAdj subBlks) u w
            have hU1 : 1 ≤ U.card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
            have hUge : s ≤ U.card := h u hU1
            have hUeq : U = Finset.univ := Finset.eq_univ_of_card U (le_antisymm
              (by simpa using Finset.card_le_univ U) (by simpa using hUge))
            have hvU : v ∈ U := by rw [hUeq]; exact Finset.mem_univ v
            exact (Finset.mem_filter.mp hvU).2
          obtain ⟨u₀, hU1, hUlt⟩ := hex_comp
          let Uset := Finset.univ.filter fun v : Fin s => Relation.ReflTransGen (SlotAdj subBlks) u₀ v
          let Dsub := D.slice hX_ge2 a (a + L_s) (by omega) ha
          have hclosed : ∀ (j : Fin (a + L_s - a)) (u : Fin s), u ∈ Uset →
              ∀ v : Fin s, Dsub.blks j v = Dsub.blks j u → v ∈ Uset := by
            intro j u hu v hbv
            have hu' := (Finset.mem_filter.mp (show u ∈ Finset.univ.filter
              (fun v : Fin s => Relation.ReflTransGen (SlotAdj subBlks) u₀ v) from hu)).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.tail ⟨⟨j.1, by have := j.2; omega⟩, ?_⟩⟩
            exact hbv.symm
          have hD_res := Dsub.restrict Uset hclosed
          have hemp := hX_s Uset.card hU1 hUlt X hX_ge_s (a + L_s - a) (by rw [Nat.add_sub_cancel_left])
          exact hemp.false hD_res
      obtain ⟨T₁, T₂, hK_ge_30, hK₁_gt_Ksp, hT1_lt_T2, hT2_le_N0, hmarks₁_card,
          hP_le_Xb, hP_ge_halfX, hx_close, hcontract⟩ :=
        weighted_first_contraction hS hs1 hsS hk1 hm_pos hm_le_S hm_le_all hX100 hH10 hH_Ksp hContr
          hFirstErr rfl rfl rfl D hno_run hall_conn
      exact weighted_second_contraction hS hs1 hsS hm_pos hm_le_S hm_le_all hX100 hN0_pos hHeavy
        hFirstErr hK2P D hK_sp hK_ge_30 hK₁_gt_Ksp hT1_lt_T2 hT2_le_N0 hmarks₁_card
        hP_le_Xb hP_ge_halfX hx_close hcontract

/-- Subdivide a finite set `S` into pairwise disjoint subsets of prescribed sizes summing to `S.card`. -/
lemma finset_subdivide {α : Type*} [DecidableEq α] (S : Finset α) {k : ℕ} (sz : Fin k → ℕ)
    (hsum : ∑ j : Fin k, sz j = S.card) :
    ∃ parts : Fin k → Finset α,
      (∀ j, (parts j).card = sz j) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (parts j₁) (parts j₂)) ∧
      Finset.univ.biUnion parts = S := by
  classical
  induction k generalizing S with
  | zero =>
    simp at hsum
    exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, by simpa using Finset.card_eq_zero.mp hsum.symm |>.symm⟩
  | succ k ih =>
    rw [Fin.sum_univ_succ] at hsum
    have hle : sz 0 ≤ S.card := by omega
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hle
    let S' := S \ A
    have hS'_card : S'.card = S.card - sz 0 := by rw [Finset.card_sdiff_of_subset hAS, hAcard]
    obtain ⟨parts', hcard', hdisj', hunion'⟩ := ih S' (fun j => sz j.succ) (by omega)
    refine ⟨Fin.cons A parts', ?_, ?_, ?_⟩
    · intro j; refine Fin.cases hAcard hcard' j
    · intro j₁ j₂
      refine Fin.cases ?_ (fun j₁' => ?_) j₁ <;> refine Fin.cases ?_ (fun j₂' => ?_) j₂ <;> intro hne
      · exact absurd rfl hne
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [Finset.disjoint_left]
        intro x hxA hxP
        have hxS' : x ∈ S' := hunion' ▸ Finset.mem_biUnion.mpr ⟨j₂', Finset.mem_univ _, hxP⟩
        exact (Finset.mem_sdiff.mp hxS').2 hxA
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [Finset.disjoint_left]
        intro x hxP hxA
        have hxS' : x ∈ S' := hunion' ▸ Finset.mem_biUnion.mpr ⟨j₁', Finset.mem_univ _, hxP⟩
        exact (Finset.mem_sdiff.mp hxS').2 hxA
      · simp only [Fin.cons_succ]
        exact hdisj' j₁' j₂' fun h => hne (congrArg Fin.succ h)
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
      constructor
      · rintro (hxA | ⟨j, hxP⟩)
        · exact hAS hxA
        · have hxS' : x ∈ S' := hunion' ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxP⟩
          exact (Finset.mem_sdiff.mp hxS').1
      · intro hxS
        by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxA⟩
          rw [← hunion', Finset.mem_biUnion] at hxS'
          obtain ⟨j, _, hj⟩ := hxS'
          exact Or.inr ⟨j, hj⟩

/-- **Weighted realization to `SlotData` (§5):**
Any realized rough word `s` admitting positive integer weights `wt` satisfying (2)
with total `s_tot = ∑ i, e 0 i * wt 0 i ≤ S` yields a `SlotData X b S s_tot (Finset.Icc 1 S) L`. -/
noncomputable def Realization.toSlotData {X b L S : ℕ} {W : OrderedWord b L}
    (_hX : 2 ≤ X) (s : Realization X b L W)
    (wt : ∀ t : Fin (L + 1), Fin (W.w t) → ℕ)
    (hwt_pos : ∀ t i, 1 ≤ wt t i)
    (hwt_eq : ∀ (t : Fin L) i, W.e t.castSucc i * wt t.castSucc i = ∑ j, W.m t i j * wt t.succ j)
    (hS_bound : ∑ i : Fin (W.w 0), W.e 0 i * wt 0 i ≤ S) :
    SlotData X b S (∑ i : Fin (W.w 0), W.e 0 i * wt 0 i) (Finset.Icc 1 S) L := by
  classical
  let s_tot := ∑ i : Fin (W.w 0), W.e 0 i * wt 0 i
  -- Total `∑ i, e t i * wt t i = s_tot` is constant across all dates `t`.
  have hsum_const : ∀ t : Fin (L + 1), ∑ i : Fin (W.w t), W.e t i * wt t i = s_tot := by
    intro t
    induction t using Fin.induction with
    | zero => rfl
    | succ t ih =>
      rw [← ih]
      calc
        ∑ j : Fin (W.w t.succ), W.e t.succ j * wt t.succ j
            = ∑ j : Fin (W.w t.succ), (∑ i : Fin (W.w t.castSucc), W.m t i j) * wt t.succ j := by
              refine Finset.sum_congr rfl fun j _ => by rw [W.col_sum t j]
        _ = ∑ j : Fin (W.w t.succ), ∑ i : Fin (W.w t.castSucc), W.m t i j * wt t.succ j := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
        _ = ∑ i : Fin (W.w t.castSucc), ∑ j : Fin (W.w t.succ), W.m t i j * wt t.succ j := Finset.sum_comm
        _ = ∑ i : Fin (W.w t.castSucc), W.e t.castSucc i * wt t.castSucc i := by
              refine Finset.sum_congr rfl fun i _ => (hwt_eq t i).symm
  -- Build coherent partitions `part t : Fin (W.w t) → Finset (Fin s_tot)` by forward recursion!
  let PartStruct (t : Fin (L + 1)) :=
    { part : Fin (W.w t) → Finset (Fin s_tot) //
      (∀ i, (part i).card = W.e t i * wt t i) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (part i₁) (part i₂)) ∧
      Finset.univ.biUnion part = Finset.univ }
  have hex_init : Nonempty (PartStruct 0) := by
    obtain ⟨p0, h1, h2, h3⟩ := finset_subdivide (Finset.univ : Finset (Fin s_tot))
      (fun i => W.e 0 i * wt 0 i) (by simp [s_tot])
    exact ⟨⟨p0, h1, h2, h3⟩⟩
  have hex_step : ∀ (t : Fin L) (P : PartStruct t.castSucc),
      ∃ Q : PartStruct t.succ, ∀ i j, (P.1 i ∩ Q.1 j).card = W.m t i j * wt t.succ j := by
    intro t P
    have hsub_i : ∀ i : Fin (W.w t.castSucc),
        ∃ sub : Fin (W.w t.succ) → Finset (Fin s_tot),
          (∀ j, (sub j).card = W.m t i j * wt t.succ j) ∧
          (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (sub j₁) (sub j₂)) ∧
          Finset.univ.biUnion sub = P.1 i := fun i =>
      finset_subdivide (P.1 i) (fun j => W.m t i j * wt t.succ j) (by rw [P.2.1 i, hwt_eq t i])
    choose sub hsub_card hsub_disj hsub_union using hsub_i
    let Qpart : Fin (W.w t.succ) → Finset (Fin s_tot) := fun j => Finset.univ.biUnion fun i => sub i j
    have hsub_disj_i : ∀ j (i₁ i₂ : Fin (W.w t.castSucc)), i₁ ≠ i₂ → Disjoint (sub i₁ j) (sub i₂ j) := by
      intro j i₁ i₂ hne
      refine Disjoint.mono ?_ ?_ (P.2.2.1 i₁ i₂ hne)
      · rw [← hsub_union i₁]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ j)
      · rw [← hsub_union i₂]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ j)
    have hQ_card : ∀ j, (Qpart j).card = W.e t.succ j * wt t.succ j := by
      intro j
      dsimp [Qpart]
      rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne => hsub_disj_i j i₁ i₂ hne)]
      calc
        ∑ i, (sub i j).card = ∑ i, W.m t i j * wt t.succ j := Finset.sum_congr rfl fun i _ => hsub_card i j
        _ = (∑ i, W.m t i j) * wt t.succ j := (Finset.sum_mul _ _ _).symm
        _ = W.e t.succ j * wt t.succ j := by rw [W.col_sum t j]
    have hQ_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Qpart j₁) (Qpart j₂) := by
      intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨i₁, _, h₁⟩ := Finset.mem_biUnion.mp hu₁
      obtain ⟨i₂, _, h₂⟩ := Finset.mem_biUnion.mp hu₂
      have hi12 : i₁ = i₂ := by
        by_contra hne_i
        have hm1 : u ∈ P.1 i₁ := hsub_union i₁ ▸ Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, h₁⟩
        have hm2 : u ∈ P.1 i₂ := hsub_union i₂ ▸ Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, h₂⟩
        exact Finset.disjoint_left.mp (P.2.2.1 i₁ i₂ hne_i) hm1 hm2
      subst hi12
      exact Finset.disjoint_left.mp (hsub_disj i₁ j₁ j₂ hne) h₁ h₂
    have hQ_union : Finset.univ.biUnion Qpart = Finset.univ := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, Qpart]
      have huP : u ∈ Finset.univ.biUnion P.1 := by rw [P.2.2.2]; exact Finset.mem_univ u
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp huP
      rw [← hsub_union i, Finset.mem_biUnion] at hi
      obtain ⟨j, _, hj⟩ := hi
      exact ⟨j, i, hj⟩
    refine ⟨⟨Qpart, hQ_card, hQ_disj, hQ_union⟩, fun i j => ?_⟩
    have hinter : P.1 i ∩ Qpart j = sub i j := by
      ext u
      simp only [Finset.mem_inter, Qpart, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨huP, i', hu'⟩
        have hii' : i = i' := by
          by_contra hne
          have huP' : u ∈ P.1 i' := by rw [← hsub_union i']; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu'⟩
          exact Finset.disjoint_left.mp (P.2.2.1 i i' hne) huP huP'
        rwa [hii']
      · intro hu
        exact ⟨by rw [← hsub_union i]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩, i, hu⟩
    rw [hinter, hsub_card i j]
  -- Chain `hex_init` and `hex_step` across `t : Fin (L + 1)`!
  let nextFn (t : Fin L) (P : PartStruct t.castSucc) : PartStruct t.succ :=
    Classical.choose (hex_step t P)
  have hnext_spec (t : Fin L) (P : PartStruct t.castSucc) :
      ∀ i j, (P.1 i ∩ (nextFn t P).1 j).card = W.m t i j * wt t.succ j :=
    Classical.choose_spec (hex_step t P)
  let go : (k : ℕ) → (hk : k ≤ L) → PartStruct ⟨k, by omega⟩ :=
    Nat.rec (motive := fun k => (hk : k ≤ L) → PartStruct ⟨k, by omega⟩)
      (fun _ => Classical.choice hex_init)
      (fun k ih hk => nextFn ⟨k, by omega⟩ (ih (by omega)))
  let P : ∀ t : Fin (L + 1), PartStruct t := fun t => go t.1 (by omega)
  have hP_inter : ∀ (t : Fin L) i j,
      ((P t.castSucc).1 i ∩ (P t.succ).1 j).card = W.m t i j * wt t.succ j := fun t i j =>
    hnext_spec t (go t.1 (by omega)) i j
  -- For each date `t` and slot `u`, there is a unique prime index `idx t u : Fin (W.w t)` with `u ∈ (P t).1 (idx t u)`.
  have hex_idx : ∀ (t : Fin (L + 1)) (u : Fin s_tot), ∃ i : Fin (W.w t), u ∈ (P t).1 i := by
    intro t u
    have hu : u ∈ Finset.univ.biUnion (P t).1 := by rw [(P t).2.2.2]; exact Finset.mem_univ u
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    exact ⟨i, hi⟩
  choose idx hidx using hex_idx
  have hidx_eq : ∀ (t : Fin (L + 1)) (u : Fin s_tot) (i : Fin (W.w t)), u ∈ (P t).1 i ↔ idx t u = i := by
    intro t u i
    constructor
    · intro hi
      by_contra hne
      exact Finset.disjoint_left.mp ((P t).2.2.1 (idx t u) i hne) (hidx t u) hi
    · rintro rfl; exact hidx t u
  have hew_le_S : ∀ t i, W.e t i * wt t i ≤ S := fun t i =>
    le_trans (Finset.single_le_sum (f := fun i' => W.e t i' * wt t i') (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (by rw [hsum_const t]; exact hS_bound)
  refine
    { blks := fun t u => (idx t.castSucc u).1
      w := fun t u => wt t.castSucc (idx t.castSucc u)
      e := fun t u => W.e t.castSucc (idx t.castSucc u)
      p := fun t u => s.P t.castSucc (idx t.castSucc u)
      w_mem := fun t u => Finset.mem_Icc.mpr ⟨hwt_pos _ _, le_trans
        (Nat.le_mul_of_pos_left _ (W.e_pos _ _)) (hew_le_S _ _)⟩
      w_pos := fun t u => hwt_pos _ _
      w_le := fun t u => le_trans (Nat.le_mul_of_pos_left _ (W.e_pos _ _)) (hew_le_S _ _)
      e_pos := fun t u => W.e_pos _ _
      e_le := fun t u => le_trans (Nat.le_mul_of_pos_right _ (hwt_pos _ _)) (hew_le_S _ _)
      p_prime := fun t u => s.prime _ _
      p_gt := fun t u => s.gt_X _ _
      p_le := fun t u => by
        have h1 : s.P t.castSucc (idx t.castSucc u) ≤ s.term t.castSucc :=
          le_trans (Nat.le_self_pow (W.e_pos _ _).ne' _)
            (Finset.single_le_prod' (fun j _ => Nat.one_le_pow _ _ (s.prime _ j).pos) (Finset.mem_univ _))
        exact le_trans h1 (s.cap t.castSucc)
      x := fun t u => Real.log (s.P t (idx t u) : ℝ) / (wt t (idx t u) : ℝ)
      x_last_nn := fun u => div_nonneg (Real.log_nonneg (by exact_mod_cast (s.prime _ _).one_lt.le))
        (Nat.cast_nonneg _)
      x_last_le := fun u => by
        have hp_le : s.P (Fin.last L) (idx (Fin.last L) u) ≤ X ^ b := by
          have h1 : s.P (Fin.last L) (idx (Fin.last L) u) ≤ s.term (Fin.last L) :=
            le_trans (Nat.le_self_pow (W.e_pos _ _).ne' _)
              (Finset.single_le_prod' (fun j _ => Nat.one_le_pow _ _ (s.prime _ j).pos) (Finset.mem_univ _))
          exact le_trans h1 (s.cap _)
        have hlog_nn : 0 ≤ Real.log (s.P (Fin.last L) (idx (Fin.last L) u) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (s.prime _ _).one_lt.le)
        calc
          Real.log (s.P (Fin.last L) (idx (Fin.last L) u) : ℝ) / (wt (Fin.last L) (idx (Fin.last L) u) : ℝ)
              ≤ Real.log (s.P (Fin.last L) (idx (Fin.last L) u) : ℝ) :=
                div_le_self hlog_nn (by exact_mod_cast hwt_pos _ _)
          _ ≤ Real.log ((X : ℝ) ^ b) := Real.log_le_log (Nat.cast_pos.mpr (s.prime _ _).pos) (by exact_mod_cast hp_le)
          _ = (b : ℝ) * Real.log (X : ℝ) := Real.log_pow _ _
      x_src := fun _ _ => rfl
      x_step := fun t u => ?_ }
  -- Verify `x_t u = blockAvg (blks t) x_{t+1} u - log(U(e, p) / p^e) / (e * w)`!
  set i := idx t.castSucc u
  have hslot_eq : slotBlock (fun v : Fin s_tot => (idx t.castSucc v).1) u = (P t.castSucc).1 i := by
    ext v
    simp only [slotBlock, Finset.mem_filter, Finset.mem_univ, true_and, hidx_eq, Fin.ext_iff, i]
  rw [blockAvg_apply, hslot_eq, (P t.castSucc).2.1 i]
  -- Split the sum over `(P t.castSucc).1 i` by `j = idx t.succ v`!
  have hsum_v : ∑ v ∈ (P t.castSucc).1 i, Real.log (s.P t.succ (idx t.succ v) : ℝ) / (wt t.succ (idx t.succ v) : ℝ) =
      ∑ j : Fin (W.w t.succ), (W.m t i j : ℝ) * Real.log (s.P t.succ j : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx t.succ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfilt : ((P t.castSucc).1 i).filter (fun v => idx t.succ v = j) = (P t.castSucc).1 i ∩ (P t.succ).1 j := by
      ext v; simp [hidx_eq]
    rw [hfilt]
    have hconst : ∀ v ∈ (P t.castSucc).1 i ∩ (P t.succ).1 j,
        Real.log (s.P t.succ (idx t.succ v) : ℝ) / (wt t.succ (idx t.succ v) : ℝ) =
        Real.log (s.P t.succ j : ℝ) / (wt t.succ j : ℝ) := fun v hv => by
      have hj : idx t.succ v = j := (hidx_eq t.succ v j).mp (Finset.mem_inter.mp hv).2
      rw [hj]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hP_inter t i j]
    have hw_ne : (wt t.succ j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hwt_pos t.succ j; omega)
    push_cast; field_simp [hw_ne]
  rw [hsum_v]
  -- Now use `s.eq_transfer t i : U (W.e t.castSucc i) (s.P t.castSucc i) = ∏ j, s.P t.succ j ^ W.m t i j`!
  have hU_cast_eq : ((U (W.e t.castSucc i) (s.P t.castSucc i) : ℕ) : ℝ) =
      U (W.e t.castSucc i) (s.P t.castSucc i : ℝ) := by
    unfold U; push_cast; rfl
  have hlog_eq : Real.log (U (W.e t.castSucc i) (s.P t.castSucc i : ℝ)) =
      ∑ j : Fin (W.w t.succ), (W.m t i j : ℝ) * Real.log (s.P t.succ j : ℝ) := by
    have hnat := s.eq_transfer t i
    have hreal : U (W.e t.castSucc i) (s.P t.castSucc i : ℝ) =
        ∏ j : Fin (W.w t.succ), (s.P t.succ j : ℝ) ^ W.m t i j := by
      rw [← hU_cast_eq]
      exact_mod_cast hnat
    rw [hreal, Real.log_prod (fun j _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (s.prime _ _).ne_zero))]
    refine Finset.sum_congr rfl fun j _ => Real.log_pow _ _
  rw [← hlog_eq]
  have hp_pos : (0 : ℝ) < (s.P t.castSucc i : ℝ) := Nat.cast_pos.mpr (s.prime _ _).pos
  have hU_pos : (0 : ℝ) < U (W.e t.castSucc i) (s.P t.castSucc i : ℝ) := by
    rw [← hU_cast_eq]; exact Nat.cast_pos.mpr (U_pos_nat _ _)
  rw [Real.log_div hU_pos.ne' (pow_ne_zero _ hp_pos.ne'), Real.log_pow]
  have he_ne : (W.e t.castSucc i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := W.e_pos t.castSucc i; omega)
  have hw_ne : (wt t.castSucc i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hwt_pos t.castSucc i; omega)
  push_cast
  field_simp [he_ne, hw_ne]
  ring

end Research410.CP238
