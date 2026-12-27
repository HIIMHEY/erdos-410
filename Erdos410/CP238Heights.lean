module

public import Mathlib
public import Erdos410.CP238Transfers
public import Erdos410.CP238Spacing
public import Erdos410.CP238WeightedLen
public import Erdos410.CP238CurveDef

@[expose] public section

/-!
# CP238 §6: Heights of Leading Coefficients and Curve Map Counting

Formalizes Section 6 of `SUPERPOLYNOMIAL.md`:
- Part 1: Absolute logarithmic Weil height `algLogHeight` on algebraic complex numbers via
  primitive integer minimal polynomials and Mahler measure, linked to `NumberField.Height.logHeight₁`
  for the triangle inequality and rational homogeneity on `AlgHeightGroup = ℚ̄ˣ / μ_∞`.
- Part 2: Formal Laurent series expansion `laurentExpand` at a `CurveVal` with residue field `ℂ`,
  reparametrization via `PowerSeries.substInvOfIsUnit` and recursive `d`-th roots so `f = z^(-d)`.
- Part 3: Arithmetic of leading coefficients (`leadingCoeff_deg_height_bound`): bidegree `≤ (D, D)`
  minimal relation, integer minors kernel vector, and degree/height bounds.
- Part 4: Backward slot assignment, changing-step count `O_s((1 + log H)^s)` using
  `CP238Spacing.row_dist_contraction`, and subpower cardinality bound on `J`.
- Part 5: Telescoping `A_+ / (A_- ∘ φ) = 1 + J z + O(z²)`, jet determination `(v', c, h)`,
  affine automorphism rigidity, and the main theorem `curve_map_count_bound`.
-/

open scoped Polynomial Multiplicative Matrix

namespace Research410.CP238

/-! ### Part 1: Absolute Logarithmic Weil Height and `AlgHeightGroup` -/

section WeilHeight

/-- Primitive integer minimal polynomial with positive leading coefficient for an algebraic
complex number `α` (and `1` if `α` is transcendental). -/
noncomputable def primMinPoly (α : ℂ) : ℤ[X] := by
  classical
  exact if IsAlgebraic ℚ α then
    let q := (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)).primPart
    if 0 < q.leadingCoeff then q else -q
  else 1

lemma primMinPoly_isPrimitive {α : ℂ} (h : IsAlgebraic ℚ α) :
    (primMinPoly α).IsPrimitive := by
  classical
  simp only [primMinPoly, h, ↓reduceIte]
  set q := (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)).primPart
  have hq : q.IsPrimitive := Polynomial.isPrimitive_primPart _
  split_ifs
  · exact hq
  · intro r hr
    exact hq r (dvd_neg.mp hr)

lemma primMinPoly_ne_zero {α : ℂ} (h : IsAlgebraic ℚ α) : primMinPoly α ≠ 0 :=
  (primMinPoly_isPrimitive h).ne_zero

lemma primMinPoly_leadingCoeff_pos {α : ℂ} (h : IsAlgebraic ℚ α) :
    0 < (primMinPoly α).leadingCoeff := by
  classical
  simp only [primMinPoly, h, ↓reduceIte]
  set q := (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)).primPart
  have hq_ne : q ≠ 0 := (Polynomial.isPrimitive_primPart _).ne_zero
  have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  split_ifs with hpos
  · exact hpos
  · rw [Polynomial.leadingCoeff_neg]
    omega

private lemma integerNormalization_minpoly_map_rat (α : ℂ) :
    ∃ a : ℤ, a ≠ 0 ∧
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)).map
        (Int.castRingHom ℚ) = Polynomial.C (a : ℚ) * minpoly ℚ α := by
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ α)
  have hc_ne : c ≠ 0 := nonZeroDivisors.ne_zero hc_mem
  refine ⟨c, hc_ne, ?_⟩
  change (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)).map
      (algebraMap ℤ ℚ) = _
  rw [hc_eq]
  ext n
  simp

lemma primMinPoly_map_rat {α : ℂ} (h : IsAlgebraic ℚ α) :
    (primMinPoly α).map (Int.castRingHom ℚ) =
      Polynomial.C ((primMinPoly α).leadingCoeff : ℚ) * minpoly ℚ α := by
  classical
  obtain ⟨a, ha_ne, ha_eq⟩ := integerNormalization_minpoly_map_rat α
  set r := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)
  set q := r.primPart
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, Polynomial.map_zero] at ha_eq
    have hm_ne : minpoly ℚ α ≠ 0 := minpoly.ne_zero h.isIntegral
    have hC_ne : Polynomial.C (a : ℚ) ≠ 0 := by
      simp [ha_ne]
    exact mul_ne_zero hC_ne hm_ne ha_eq.symm
  have hcont_ne : r.content ≠ 0 := by
    intro hc0
    exact hr_ne (by rw [r.eq_C_content_mul_primPart, hc0, map_zero, zero_mul])
  have hr_split := congrArg (Polynomial.map (Int.castRingHom ℚ)) r.eq_C_content_mul_primPart
  rw [Polynomial.map_mul, Polynomial.map_C, ha_eq] at hr_split
  simp only [Int.coe_castRingHom] at hr_split
  have hq_map : q.map (Int.castRingHom ℚ) = Polynomial.C ((a : ℚ) / (r.content : ℚ)) * minpoly ℚ α := by
    have hrc_ne : (r.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcont_ne
    have hCinv : Polynomial.C (r.content : ℚ)⁻¹ * Polynomial.C (r.content : ℚ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hrc_ne, map_one]
    calc
      q.map (Int.castRingHom ℚ)
          = Polynomial.C (r.content : ℚ)⁻¹ *
              (Polynomial.C (r.content : ℚ) * q.map (Int.castRingHom ℚ)) := by
            rw [← mul_assoc, hCinv, one_mul]
      _ = Polynomial.C (r.content : ℚ)⁻¹ * (Polynomial.C (a : ℚ) * minpoly ℚ α) := by
            rw [← hr_split]
      _ = Polynomial.C ((a : ℚ) / (r.content : ℚ)) * minpoly ℚ α := by
            rw [← mul_assoc, ← map_mul, div_eq_inv_mul]
  have hp_map : ∃ c : ℚ, c ≠ 0 ∧ (primMinPoly α).map (Int.castRingHom ℚ) = Polynomial.C c * minpoly ℚ α := by
    simp only [primMinPoly, h, ↓reduceIte]
    have hq_c_ne : (a : ℚ) / (r.content : ℚ) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr ha_ne) (Int.cast_ne_zero.mpr hcont_ne)
    split_ifs
    · exact ⟨_, hq_c_ne, hq_map⟩
    · refine ⟨-((a : ℚ) / (r.content : ℚ)), neg_ne_zero.mpr hq_c_ne, ?_⟩
      rw [Polynomial.map_neg, hq_map, map_neg, neg_mul]
  obtain ⟨c, hc_ne, hpc⟩ := hp_map
  have hlc : ((primMinPoly α).leadingCoeff : ℚ) = c := by
    have h1 := congrArg Polynomial.leadingCoeff hpc
    rw [Polynomial.leadingCoeff_map_of_injective (Int.castRingHom ℚ).injective_int,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (minpoly.monic h.isIntegral).leadingCoeff, mul_one] at h1
    exact h1
  rw [hlc]
  exact hpc

lemma primMinPoly_natDegree {α : ℂ} (h : IsAlgebraic ℚ α) :
    (primMinPoly α).natDegree = (minpoly ℚ α).natDegree := by
  have hmap := primMinPoly_map_rat h
  have h1 := congrArg Polynomial.natDegree hmap
  rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int] at h1
  have hlc_ne : ((primMinPoly α).leadingCoeff : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (primMinPoly_leadingCoeff_pos h).ne'
  rw [Polynomial.natDegree_C_mul hlc_ne] at h1
  exact h1

lemma primMinPoly_natDegree_pos {α : ℂ} (h : IsAlgebraic ℚ α) :
    0 < (primMinPoly α).natDegree := by
  rw [primMinPoly_natDegree h]
  exact minpoly.natDegree_pos h.isIntegral

lemma primMinPoly_aeval {α : ℂ} (h : IsAlgebraic ℚ α) :
    Polynomial.aeval α (primMinPoly α) = 0 := by
  have hmap := primMinPoly_map_rat h
  have hcomp : Polynomial.aeval α (primMinPoly α) =
      Polynomial.aeval α ((primMinPoly α).map (Int.castRingHom ℚ)) := by
    change Polynomial.aeval α (primMinPoly α) =
      Polynomial.aeval α ((primMinPoly α).map (algebraMap ℤ ℚ))
    rw [Polynomial.aeval_map_algebraMap]
  rw [hcomp, hmap, map_mul, minpoly.aeval, mul_zero]

lemma primMinPoly_irreducible {α : ℂ} (h : IsAlgebraic ℚ α) :
    Irreducible (primMinPoly α) := by
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (primMinPoly_isPrimitive h),
    primMinPoly_map_rat h]
  have hlc_ne : ((primMinPoly α).leadingCoeff : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (primMinPoly_leadingCoeff_pos h).ne'
  exact (Associated.irreducible_iff (associated_unit_mul_left _ _
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc_ne)))).mpr
    (minpoly.irreducible h.isIntegral)

lemma primMinPoly_dvd_of_aeval_eq_zero {α : ℂ} (h : IsAlgebraic ℚ α) {Q : ℤ[X]}
    (hQ : Polynomial.aeval α Q = 0) : primMinPoly α ∣ Q := by
  rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (primMinPoly_isPrimitive h),
    primMinPoly_map_rat h]
  have hQ_rat : Polynomial.aeval α (Q.map (Int.castRingHom ℚ)) = 0 := by
    change Polynomial.aeval α (Q.map (algebraMap ℤ ℚ)) = 0
    rwa [Polynomial.aeval_map_algebraMap]
  have hdvd : minpoly ℚ α ∣ Q.map (Int.castRingHom ℚ) := minpoly.dvd ℚ α hQ_rat
  have hlc_ne : ((primMinPoly α).leadingCoeff : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (primMinPoly_leadingCoeff_pos h).ne'
  obtain ⟨R, hR⟩ := hdvd
  refine ⟨Polynomial.C ((primMinPoly α).leadingCoeff : ℚ)⁻¹ * R, ?_⟩
  rw [hR]
  calc
    minpoly ℚ α * R
        = (Polynomial.C ((primMinPoly α).leadingCoeff : ℚ) *
            Polynomial.C ((primMinPoly α).leadingCoeff : ℚ)⁻¹) * (minpoly ℚ α * R) := by
          rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul]
    _ = Polynomial.C ((primMinPoly α).leadingCoeff : ℚ) * minpoly ℚ α *
          (Polynomial.C ((primMinPoly α).leadingCoeff : ℚ)⁻¹ * R) := by ring

/-- Absolute logarithmic Weil height of an algebraic complex number, defined via the
Mahler measure of its primitive integer minimal polynomial. -/
noncomputable def algLogHeight (α : ℂ) : ℝ := by
  classical
  exact if IsAlgebraic ℚ α then
    ((primMinPoly α).map (Int.castRingHom ℂ)).logMahlerMeasure / ((primMinPoly α).natDegree : ℝ)
  else 0

lemma algLogHeight_nonneg (α : ℂ) : 0 ≤ algLogHeight α := by
  classical
  unfold algLogHeight
  split_ifs with h
  · rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    have h1 : 1 ≤ ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure :=
      Polynomial.one_le_mahlerMeasure_of_ne_zero (primMinPoly_ne_zero h)
    exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)
  · exact le_rfl

lemma algLogHeight_le_of_intPoly {α : ℂ} {Q : ℤ[X]} (hQ : Q ≠ 0)
    (hroot : Polynomial.aeval α Q = 0) :
    algLogHeight α ≤ Real.log (Q.sum fun _ a => (|a| : ℝ)) := by
  classical
  have hQ_rat_ne : Q.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr hQ
  have hQ_rat_root : Polynomial.aeval α (Q.map (Int.castRingHom ℚ)) = 0 := by
    change Polynomial.aeval α (Q.map (algebraMap ℤ ℚ)) = 0
    rwa [Polynomial.aeval_map_algebraMap]
  have halg : IsAlgebraic ℚ α := ⟨Q.map (Int.castRingHom ℚ), hQ_rat_ne, hQ_rat_root⟩
  simp only [algLogHeight, halg, ↓reduceIte, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  obtain ⟨R, hQR⟩ := primMinPoly_dvd_of_aeval_eq_zero halg hroot
  have hR_ne : R ≠ 0 := fun hR0 => hQ (by rw [hQR, hR0, mul_zero])
  have hM_p_ge : 1 ≤ ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero (primMinPoly_ne_zero halg)
  have hM_R_ge : 1 ≤ (R.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero hR_ne
  have hM_le : ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure ≤
      (Q.map (Int.castRingHom ℂ)).mahlerMeasure := by
    have hmul : (Q.map (Int.castRingHom ℂ)).mahlerMeasure =
        ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure *
          (R.map (Int.castRingHom ℂ)).mahlerMeasure := by
      rw [hQR, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]
    rw [hmul]
    exact le_mul_of_one_le_right (le_trans zero_le_one hM_p_ge) hM_R_ge
  have hsum_eq : ((Q.map (Int.castRingHom ℂ)).sum fun _ a => ‖a‖) =
      (Q.sum fun _ a => (|a| : ℝ)) := by
    rw [Polynomial.sum_def, Polynomial.sum_def,
      Polynomial.support_map_of_injective _ (Int.castRingHom ℂ).injective_int]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map]
    simp [Complex.norm_intCast]
  have hM_Q_le : (Q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ Q.sum fun _ a => (|a| : ℝ) := by
    rw [← hsum_eq]
    exact Polynomial.mahlerMeasure_le_sum_norm_coeff _
  have hdeg_ge : (1 : ℝ) ≤ ((primMinPoly α).natDegree : ℝ) := by
    exact_mod_cast primMinPoly_natDegree_pos halg
  have hlog_nn : 0 ≤ Real.log ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure :=
    Real.log_nonneg hM_p_ge
  calc
    Real.log ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure / ((primMinPoly α).natDegree : ℝ)
        ≤ Real.log ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure :=
          div_le_self hlog_nn hdeg_ge
    _ ≤ Real.log (Q.sum fun _ a => (|a| : ℝ)) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one hM_p_ge) (le_trans hM_le hM_Q_le)

lemma algLogHeight_eq_zero_iff_isRootOfUnity {α : ℂ} (hα0 : α ≠ 0) (halg : IsAlgebraic ℚ α) :
    algLogHeight α = 0 ↔ ∃ n : ℕ, 0 < n ∧ α ^ n = 1 := by
  classical
  simp only [algLogHeight, halg, ↓reduceIte, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  have hdeg_pos : (0 : ℝ) < ((primMinPoly α).natDegree : ℝ) :=
    Nat.cast_pos.mpr (primMinPoly_natDegree_pos halg)
  have hM_ge : 1 ≤ ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero (primMinPoly_ne_zero halg)
  constructor
  · intro h0
    have hlog0 : Real.log ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure = 0 := by
      exact (div_eq_zero_iff.mp h0).resolve_right hdeg_pos.ne'
    have hM1 : ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      have hpos : 0 < ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure :=
        lt_of_lt_of_le zero_lt_one hM_ge
      rw [← Real.exp_log hpos, hlog0, Real.exp_zero]
    have hmem : α ∈ (primMinPoly α).aroots ℂ := by
      rw [Polynomial.mem_aroots]
      exact ⟨primMinPoly_ne_zero halg, primMinPoly_aeval halg⟩
    exact Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hM1 hα0 hmem
  · rintro ⟨n, hn_pos, hpow⟩
    let Q : ℤ[X] := Polynomial.X ^ n - 1
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : ℤ[X] => p.coeff n) h0
      simp [Q, Polynomial.coeff_one, hn_pos.ne'] at h1
    have hQ_root : Polynomial.aeval α Q = 0 := by
      simp [Q, hpow]
    obtain ⟨R, hQR⟩ := primMinPoly_dvd_of_aeval_eq_zero halg hQ_root
    have hR_ne : R ≠ 0 := fun hR0 => hQ_ne (by rw [hQR, hR0, mul_zero])
    have hMQ : (Q.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
      have hQC : Q.map (Int.castRingHom ℂ) = Polynomial.X ^ n - 1 := by simp [Q]
      rw [hQC]
      have hmonic : (Polynomial.X ^ n - 1 : ℂ[X]).Monic := by
        simpa [sub_eq_add_neg] using Polynomial.monic_X_pow_sub_C (1 : ℂ) hn_pos.ne'
      rw [hmonic.leadingCoeff, norm_one, one_mul]
      refine Multiset.prod_eq_one fun r hr => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
      have hzne : (Polynomial.X ^ n - 1 : ℂ[X]) ≠ 0 := hmonic.ne_zero
      have hzeval : z ^ n = 1 := by
        have := (Polynomial.mem_roots hzne).mp hz
        simp [Polynomial.IsRoot] at this
        exact sub_eq_zero.mp this
      have hznorm : ‖z‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one hzeval hn_pos.ne'
      simp [hznorm]
    have hM_le : ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure ≤ 1 := by
      have hmul : (Q.map (Int.castRingHom ℂ)).mahlerMeasure =
          ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure *
            (R.map (Int.castRingHom ℂ)).mahlerMeasure := by
        rw [hQR, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]
      have hMR := Polynomial.one_le_mahlerMeasure_of_ne_zero hR_ne
      nlinarith [hMQ, hmul, hM_ge, hMR]
    have hM1 : ((primMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure = 1 := le_antisymm hM_le hM_ge
    rw [hM1, Real.log_one, zero_div]

/-- **Northcott gap:** For fixed degree bound `D`, every nonzero algebraic `α : ℂ` of degree `≤ D`
is either a root of unity or has `algLogHeight α ≥ c(D) > 0`. -/
theorem algLogHeight_pos_gap (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → (minpoly ℚ α).natDegree ≤ D →
      (∃ n : ℕ, 0 < n ∧ α ^ n = 1) ∨ c ≤ algLogHeight α := by
  classical
  let S : Set ℤ[X] := {p : ℤ[X] | p.natDegree ≤ D ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2}
  have hS_fin : S.Finite := Polynomial.finite_mahlerMeasure_le D 2
  let S_gt : Finset ℤ[X] := hS_fin.toFinset.filter fun p =>
    1 < (p.map (Int.castRingHom ℂ)).mahlerMeasure
  let D' : ℝ := (max D 1 : ℕ)
  have hD'_pos : (0 : ℝ) < D' := Nat.cast_pos.mpr (by omega)
  let c₁ : ℝ := Real.log 2 / D'
  have hc₁_pos : 0 < c₁ := div_pos (Real.log_pos one_lt_two) hD'_pos
  let c₂ : ℝ := if h : S_gt.Nonempty then
    S_gt.inf' h (fun p => (p.map (Int.castRingHom ℂ)).logMahlerMeasure / D') else 1
  have hc₂_pos : 0 < c₂ := by
    dsimp [c₂]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro p hp
      have hgt : 1 < (p.map (Int.castRingHom ℂ)).mahlerMeasure := (Finset.mem_filter.mp hp).2
      rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
      exact div_pos (Real.log_pos hgt) hD'_pos
    · exact zero_lt_one
  refine ⟨min c₁ c₂, lt_min hc₁_pos hc₂_pos, fun α hα0 halg hdeg => ?_⟩
  set p := primMinPoly α
  have hp_deg : p.natDegree ≤ D := by rw [primMinPoly_natDegree halg]; exact hdeg
  have hp_deg_pos : 0 < p.natDegree := primMinPoly_natDegree_pos halg
  have hp_deg_le_D' : (p.natDegree : ℝ) ≤ D' := by
    dsimp [D']; exact_mod_cast le_trans hp_deg (le_max_left D 1)
  have hM_ge : 1 ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero (primMinPoly_ne_zero halg)
  by_cases hM1 : (p.map (Int.castRingHom ℂ)).mahlerMeasure = 1
  · left
    rw [← algLogHeight_eq_zero_iff_isRootOfUnity hα0 halg]
    simp [algLogHeight, halg, p, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, hM1]
  · right
    have hM_gt : 1 < (p.map (Int.castRingHom ℂ)).mahlerMeasure := lt_of_le_of_ne hM_ge (Ne.symm hM1)
    have hlog_pos : 0 < (p.map (Int.castRingHom ℂ)).logMahlerMeasure := by
      rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
      exact Real.log_pos hM_gt
    have hh_ge : (p.map (Int.castRingHom ℂ)).logMahlerMeasure / D' ≤ algLogHeight α := by
      simp only [algLogHeight, halg, ↓reduceIte, p]
      exact div_le_div_of_nonneg_left hlog_pos.le (Nat.cast_pos.mpr hp_deg_pos) hp_deg_le_D'
    by_cases hle2 : (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2
    · have hp_mem : p ∈ S_gt := Finset.mem_filter.mpr
        ⟨hS_fin.mem_toFinset.mpr ⟨hp_deg, hle2⟩, hM_gt⟩
      have hne : S_gt.Nonempty := ⟨p, hp_mem⟩
      have hc₂_le : c₂ ≤ (p.map (Int.castRingHom ℂ)).logMahlerMeasure / D' := by
        dsimp [c₂]; rw [dif_pos hne]
        exact Finset.inf'_le _ hp_mem
      exact le_trans (min_le_right _ _) (le_trans hc₂_le hh_ge)
    · push Not at hle2
      have hc₁_le : c₁ ≤ (p.map (Int.castRingHom ℂ)).logMahlerMeasure / D' := by
        dsimp [c₁]
        rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
        exact div_le_div_of_nonneg_right (Real.log_le_log zero_lt_two hle2.le) hD'_pos.le
      exact le_trans (min_le_left _ _) (le_trans hc₁_le hh_ge)

/-- Bounded number of roots of unity in `ℂ` of algebraic degree at most `D`. -/
theorem card_rootsOfUnity_deg_le (D : ℕ) :
    ∃ N : ℕ, ∀ (S : Finset ℂ),
      (∀ ζ ∈ S, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧ (minpoly ℚ ζ).natDegree ≤ D) →
      S.card ≤ N := by
  classical
  let T : Set ℤ[X] := {p : ℤ[X] | p.natDegree ≤ D ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 1}
  have hT_fin : T.Finite := Polynomial.finite_mahlerMeasure_le D 1
  let allRoots : Finset ℂ := (hT_fin.toFinset.filter (· ≠ 0)).biUnion fun p =>
    (p.map (Int.castRingHom ℂ)).roots.toFinset
  refine ⟨allRoots.card, fun S hS => Finset.card_le_card fun ζ hζ => ?_⟩
  obtain ⟨⟨n, hn_pos, hpow⟩, hdeg⟩ := hS ζ hζ
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, zero_pow hn_pos.ne'] at hpow; exact zero_ne_one hpow
  have hQ_ne : (Polynomial.X ^ n - 1 : ℚ[X]) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : ℚ[X] => p.coeff n) h0
    simp [Polynomial.coeff_one, hn_pos.ne'] at h1
  have halg : IsAlgebraic ℚ ζ := ⟨Polynomial.X ^ n - 1, hQ_ne, by simp [hpow]⟩
  have hh0 : algLogHeight ζ = 0 :=
    (algLogHeight_eq_zero_iff_isRootOfUnity hζ0 halg).mpr ⟨n, hn_pos, hpow⟩
  have hM1 : ((primMinPoly ζ).map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    simp only [algLogHeight, halg, ↓reduceIte, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure] at hh0
    have hdeg_pos : (0 : ℝ) < ((primMinPoly ζ).natDegree : ℝ) :=
      Nat.cast_pos.mpr (primMinPoly_natDegree_pos halg)
    have hlog0 : Real.log ((primMinPoly ζ).map (Int.castRingHom ℂ)).mahlerMeasure = 0 :=
      (div_eq_zero_iff.mp hh0).resolve_right hdeg_pos.ne'
    have hpos : 0 < ((primMinPoly ζ).map (Int.castRingHom ℂ)).mahlerMeasure :=
      lt_of_lt_of_le zero_lt_one (Polynomial.one_le_mahlerMeasure_of_ne_zero (primMinPoly_ne_zero halg))
    rw [← Real.exp_log hpos, hlog0, Real.exp_zero]
  rw [Finset.mem_biUnion]
  refine ⟨primMinPoly ζ, Finset.mem_filter.mpr
    ⟨hT_fin.mem_toFinset.mpr ⟨by rw [primMinPoly_natDegree halg]; exact hdeg, hM1.le⟩,
      primMinPoly_ne_zero halg⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots ((Polynomial.map_ne_zero_iff
    (Int.castRingHom ℂ).injective_int).mpr (primMinPoly_ne_zero halg))]
  simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using primMinPoly_aeval halg

/-! #### Gauss norm, Galois invariance of `NumberField.Height`, and seminorm axioms -/

/-- Gauss norm `max_i v(f.coeff i)` of a polynomial over a field with an absolute value. -/
noncomputable def polyGaussNorm {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (f : K[X]) : ℝ :=
  if h : f.support.Nonempty then f.support.sup' h (fun i => v (f.coeff i)) else 0

lemma polyGaussNorm_zero {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    polyGaussNorm v 0 = 0 := by
  simp [polyGaussNorm]

lemma polyGaussNorm_nonneg {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (f : K[X]) :
    0 ≤ polyGaussNorm v f := by
  unfold polyGaussNorm
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (v.nonneg _) (Finset.le_sup' (fun j => v (f.coeff j)) hi)
  · exact le_rfl

lemma apply_coeff_le_polyGaussNorm {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (f : K[X]) (i : ℕ) : v (f.coeff i) ≤ polyGaussNorm v f := by
  by_cases hc : f.coeff i = 0
  · rw [hc, map_zero]; exact polyGaussNorm_nonneg v f
  · have hi : i ∈ f.support := Polynomial.mem_support_iff.mpr hc
    have hne : f.support.Nonempty := ⟨i, hi⟩
    simp only [polyGaussNorm, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun j => v (f.coeff j)) hi

lemma polyGaussNorm_le_iff {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (f : K[X]) {M : ℝ}
    (hM : 0 ≤ M) : polyGaussNorm v f ≤ M ↔ ∀ i, v (f.coeff i) ≤ M := by
  constructor
  · intro h i; exact le_trans (apply_coeff_le_polyGaussNorm v f i) h
  · intro h
    unfold polyGaussNorm
    split_ifs with hne
    · exact Finset.sup'_le hne _ fun i _ => h i
    · exact hM

lemma polyGaussNorm_C {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (c : K) :
    polyGaussNorm v (Polynomial.C c) = v c := by
  apply le_antisymm
  · rw [polyGaussNorm_le_iff v _ (v.nonneg c)]
    intro i
    rw [Polynomial.coeff_C]
    split_ifs
    · exact le_rfl
    · rw [map_zero]; exact v.nonneg c
  · simpa using apply_coeff_le_polyGaussNorm v (Polynomial.C c) 0

lemma polyGaussNorm_X_sub_C {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (a : K) :
    polyGaussNorm v (Polynomial.X - Polynomial.C a) = max (v a) 1 := by
  apply le_antisymm
  · rw [polyGaussNorm_le_iff v _ (le_trans zero_le_one (le_max_right _ _))]
    intro i
    rcases i with _ | _ | i
    · simp
    · simp
    · simp [Polynomial.coeff_X]
  · refine max_le ?_ ?_
    · have h0 := apply_coeff_le_polyGaussNorm v (Polynomial.X - Polynomial.C a) 0
      simpa using h0
    · have h1 := apply_coeff_le_polyGaussNorm v (Polynomial.X - Polynomial.C a) 1
      simpa using h1

/-- **Gauss's lemma for ultrametric absolute values:** `polyGaussNorm v (f * g) = polyGaussNorm v f * polyGaussNorm v g`. -/
lemma polyGaussNorm_mul {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnon : IsNonarchimedean v) (f g : K[X]) :
    polyGaussNorm v (f * g) = polyGaussNorm v f * polyGaussNorm v g := by
  classical
  by_cases hf : f = 0
  · simp [hf, polyGaussNorm_zero]
  by_cases hg : g = 0
  · simp [hg, polyGaussNorm_zero]
  have hle : polyGaussNorm v (f * g) ≤ polyGaussNorm v f * polyGaussNorm v g := by
    rw [polyGaussNorm_le_iff v _ (mul_nonneg (polyGaussNorm_nonneg v f) (polyGaussNorm_nonneg v g))]
    intro n
    rw [Polynomial.coeff_mul]
    have hsum_le : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → K) (M : ℝ), 0 ≤ M →
        (∀ p ∈ s, v (F p) ≤ M) → v (∑ p ∈ s, F p) ≤ M := by
      intro s F M hM hF
      induction s using Finset.induction with
      | empty => simpa using hM
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact le_trans (hnon _ _) (max_le (hF a (Finset.mem_insert_self _ _))
          (ih fun p hp => hF p (Finset.mem_insert_of_mem hp)))
    refine hsum_le _ _ _ (mul_nonneg (polyGaussNorm_nonneg v f) (polyGaussNorm_nonneg v g)) ?_
    intro p _
    rw [map_mul]
    exact mul_le_mul (apply_coeff_le_polyGaussNorm v f p.1)
      (apply_coeff_le_polyGaussNorm v g p.2) (v.nonneg _) (polyGaussNorm_nonneg v f)
  have hge : polyGaussNorm v f * polyGaussNorm v g ≤ polyGaussNorm v (f * g) := by
    have hf_ne : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
    have hg_ne : g.support.Nonempty := Polynomial.support_nonempty.mpr hg
    let Mf := polyGaussNorm v f
    let Mg := polyGaussNorm v g
    have hMf_pos : 0 < Mf := by
      obtain ⟨i, hi⟩ := hf_ne
      exact lt_of_lt_of_le (v.pos (Polynomial.mem_support_iff.mp hi))
        (apply_coeff_le_polyGaussNorm v f i)
    have hMg_pos : 0 < Mg := by
      obtain ⟨j, hj⟩ := hg_ne
      exact lt_of_lt_of_le (v.pos (Polynomial.mem_support_iff.mp hj))
        (apply_coeff_le_polyGaussNorm v g j)
    let Af := f.support.filter fun i => v (f.coeff i) = Mf
    let Ag := g.support.filter fun j => v (g.coeff j) = Mg
    have hAf_ne : Af.Nonempty := by
      obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hf_ne (fun i => v (f.coeff i))
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, by simpa [Mf, polyGaussNorm, hf_ne] using heq.symm⟩⟩
    have hAg_ne : Ag.Nonempty := by
      obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' hg_ne (fun j => v (g.coeff j))
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, by simpa [Mg, polyGaussNorm, hg_ne] using heq.symm⟩⟩
    let i₀ := Af.min' hAf_ne
    let j₀ := Ag.min' hAg_ne
    have hi₀_eq : v (f.coeff i₀) = Mf := (Finset.mem_filter.mp (Finset.min'_mem Af hAf_ne)).2
    have hj₀_eq : v (g.coeff j₀) = Mg := (Finset.mem_filter.mp (Finset.min'_mem Ag hAg_ne)).2
    have hlt_f : ∀ i < i₀, v (f.coeff i) < Mf := by
      intro i hi
      refine lt_of_le_of_ne (apply_coeff_le_polyGaussNorm v f i) fun heq => ?_
      have hisupp : i ∈ f.support := Polynomial.mem_support_iff.mpr fun h0 => by
        rw [h0, map_zero] at heq; linarith
      have hmem : i ∈ Af := Finset.mem_filter.mpr ⟨hisupp, heq⟩
      exact not_le_of_gt hi (Finset.min'_le Af i hmem)
    have hlt_g : ∀ j < j₀, v (g.coeff j) < Mg := by
      intro j hj
      refine lt_of_le_of_ne (apply_coeff_le_polyGaussNorm v g j) fun heq => ?_
      have hjsupp : j ∈ g.support := Polynomial.mem_support_iff.mpr fun h0 => by
        rw [h0, map_zero] at heq; linarith
      have hmem : j ∈ Ag := Finset.mem_filter.mpr ⟨hjsupp, heq⟩
      exact not_le_of_gt hj (Finset.min'_le Ag j hmem)
    have hmem_i₀ : i₀ ∈ Finset.range (i₀ + j₀ + 1) := Finset.mem_range.mpr (by omega)
    have hcoeff : (f * g).coeff (i₀ + j₀) =
        f.coeff i₀ * g.coeff j₀ +
        ∑ k ∈ (Finset.range (i₀ + j₀ + 1)).erase i₀, f.coeff k * g.coeff (i₀ + j₀ - k) := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * g.coeff b)]
      rw [← Finset.add_sum_erase _ _ hmem_i₀]
      simp
    have hrest_lt : v (∑ k ∈ (Finset.range (i₀ + j₀ + 1)).erase i₀,
        f.coeff k * g.coeff (i₀ + j₀ - k)) < Mf * Mg := by
      have hsum_lt : ∀ (s : Finset ℕ) (F : ℕ → K) (M : ℝ), 0 < M →
          (∀ k ∈ s, v (F k) < M) → v (∑ k ∈ s, F k) < M := by
        intro s F M hM hF
        induction s using Finset.induction with
        | empty => simpa using hM
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact lt_of_le_of_lt (hnon _ _) (max_lt (hF a (Finset.mem_insert_self _ _))
            (ih fun k hk => hF k (Finset.mem_insert_of_mem hk)))
      refine hsum_lt _ _ _ (mul_pos hMf_pos hMg_pos) fun k hk => ?_
      have hne_k : k ≠ i₀ := (Finset.mem_erase.mp hk).1
      have hlt_k : k < i₀ + j₀ + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      rw [map_mul]
      by_cases h1 : k < i₀
      · calc
          v (f.coeff k) * v (g.coeff (i₀ + j₀ - k)) ≤ v (f.coeff k) * Mg :=
            mul_le_mul_of_nonneg_left (apply_coeff_le_polyGaussNorm v g _) (v.nonneg _)
          _ < Mf * Mg := mul_lt_mul_of_pos_right (hlt_f k h1) hMg_pos
      · have h2 : i₀ + j₀ - k < j₀ := by omega
        calc
          v (f.coeff k) * v (g.coeff (i₀ + j₀ - k)) ≤ Mf * v (g.coeff (i₀ + j₀ - k)) :=
            mul_le_mul_of_nonneg_right (apply_coeff_le_polyGaussNorm v f k) (v.nonneg _)
          _ < Mf * Mg := mul_lt_mul_of_pos_left (hlt_g _ h2) hMf_pos
    have hmain : v (f.coeff i₀ * g.coeff j₀) = Mf * Mg := by
      rw [map_mul, hi₀_eq, hj₀_eq]
    have htri : Mf * Mg ≤ v ((f * g).coeff (i₀ + j₀)) := by
      have hsub : f.coeff i₀ * g.coeff j₀ =
          (f * g).coeff (i₀ + j₀) +
          (- ∑ k ∈ (Finset.range (i₀ + j₀ + 1)).erase i₀, f.coeff k * g.coeff (i₀ + j₀ - k)) := by
        rw [hcoeff]; ring
      have hle_max := hnon ((f * g).coeff (i₀ + j₀))
        (- ∑ k ∈ (Finset.range (i₀ + j₀ + 1)).erase i₀, f.coeff k * g.coeff (i₀ + j₀ - k))
      rw [← hsub, hmain, v.map_neg] at hle_max
      rcases le_max_iff.mp hle_max with h | h
      · exact h
      · linarith
    exact le_trans htri (apply_coeff_le_polyGaussNorm v (f * g) (i₀ + j₀))
  exact le_antisymm hle hge

lemma polyGaussNorm_primInt_eq_one {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnon : IsNonarchimedean v) {p : ℤ[X]} (hp : p.IsPrimitive) :
    polyGaussNorm v (p.map (Int.castRingHom K)) = 1 := by
  have hle1 : polyGaussNorm v (p.map (Int.castRingHom K)) ≤ 1 := by
    rw [polyGaussNorm_le_iff v _ zero_le_one]
    intro i
    rw [Polynomial.coeff_map, Int.coe_castRingHom]
    exact hnon.apply_intCast_le_one (by rw [map_zero, map_one]; exact zero_le_one) (map_one v) v.map_neg
  have hge1 : 1 ≤ polyGaussNorm v (p.map (Int.castRingHom K)) := by
    have hcont : p.support.gcd p.coeff = 1 := by
      simpa [Polynomial.content] using hp.content_eq_one
    obtain ⟨f, hf⟩ := Finset.gcd_eq_sum_mul p.support p.coeff
    rw [hcont] at hf
    have hsumK : (1 : K) = ∑ i ∈ p.support, (p.coeff i : K) * (f i : K) := by
      have h := congrArg (Int.cast : ℤ → K) hf
      simpa [Int.cast_sum, Int.cast_mul] using h
    have hsum_le : ∀ (s : Finset ℕ) (F : ℕ → K) (M : ℝ), 0 ≤ M →
        (∀ i ∈ s, v (F i) ≤ M) → v (∑ i ∈ s, F i) ≤ M := by
      intro s F M hM hF
      induction s using Finset.induction with
      | empty => simpa using hM
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact le_trans (hnon _ _) (max_le (hF a (Finset.mem_insert_self _ _))
          (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)))
    have h1 : v (1 : K) ≤ polyGaussNorm v (p.map (Int.castRingHom K)) := by
      rw [hsumK]
      refine hsum_le p.support _ _ (polyGaussNorm_nonneg v _) fun i _ => ?_
      rw [map_mul]
      calc
        v (p.coeff i : K) * v (f i : K) ≤ v (p.coeff i : K) * 1 :=
          mul_le_mul_of_nonneg_left (hnon.apply_intCast_le_one (by rw [map_zero, map_one]; exact zero_le_one) (map_one v) v.map_neg) (v.nonneg _)
        _ = v ((p.map (Int.castRingHom K)).coeff i) := by
          rw [mul_one, Polynomial.coeff_map, Int.coe_castRingHom]
        _ ≤ polyGaussNorm v (p.map (Int.castRingHom K)) :=
          apply_coeff_le_polyGaussNorm v _ i
    simpa using h1
  exact le_antisymm hle1 hge1

lemma polyGaussNorm_multiset_prod {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnon : IsNonarchimedean v) (s : Multiset K[X]) :
    polyGaussNorm v s.prod = (s.map (polyGaussNorm v)).prod := by
  induction s using Multiset.induction with
  | empty =>
    simp only [Multiset.prod_zero, Multiset.map_zero]
    simpa using polyGaussNorm_C v 1
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, polyGaussNorm_mul v hnon, ih]

private lemma ringOfIntegers_mapEquiv {L : Type*} [Field L] [NumberField L]
    (τ : L ≃ₐ[ℚ] L) :
    ∃ e : NumberField.RingOfIntegers L ≃+* NumberField.RingOfIntegers L,
      ∀ a : NumberField.RingOfIntegers L, ((e a : NumberField.RingOfIntegers L) : L) = τ (a : L) := by
  let fwd : NumberField.RingOfIntegers L →+* NumberField.RingOfIntegers L :=
    NumberField.RingOfIntegers.mapRingHom τ.toRingHom
  let bwd : NumberField.RingOfIntegers L →+* NumberField.RingOfIntegers L :=
    NumberField.RingOfIntegers.mapRingHom τ.symm.toRingHom
  refine ⟨{ toFun := fwd, invFun := bwd,
            left_inv := fun a => Subtype.ext (by change τ.symm (τ (a : L)) = (a : L); simp),
            right_inv := fun a => Subtype.ext (by change τ (τ.symm (a : L)) = (a : L); simp),
            map_mul' := fwd.map_mul,
            map_add' := fwd.map_add }, fun _ => rfl⟩

/-- Galois invariance of `Height.mulHeight₁` on a number field `L`. -/
lemma mulHeight₁_algEquiv {L : Type*} [Field L] [NumberField L]
    (τ : L ≃ₐ[ℚ] L) (x : L) :
    Height.mulHeight₁ (τ x) = Height.mulHeight₁ x := by
  rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq]
  congr 1
  · -- Infinite places: bijection `v ↦ mk (v.embedding.comp τ.toRingHom)` preserving `mult`.
    let fInf (σ : L ≃ₐ[ℚ] L) (v : NumberField.InfinitePlace L) : NumberField.InfinitePlace L :=
      NumberField.InfinitePlace.mk (v.embedding.comp σ.toRingHom)
    have hfInf_apply : ∀ (σ : L ≃ₐ[ℚ] L) (v : NumberField.InfinitePlace L) (y : L),
        fInf σ v y = v (σ y) := fun σ v y => by
      change ‖v.embedding (σ y)‖ = v (σ y)
      exact NumberField.InfinitePlace.norm_embedding_eq v (σ y)
    let eInf : NumberField.InfinitePlace L ≃ NumberField.InfinitePlace L :=
      { toFun := fInf τ
        invFun := fInf τ.symm
        left_inv := fun v => by
          apply Subtype.ext; apply AbsoluteValue.ext; intro y
          change fInf τ.symm (fInf τ v) y = v y
          rw [hfInf_apply, hfInf_apply, τ.apply_symm_apply]
        right_inv := fun v => by
          apply Subtype.ext; apply AbsoluteValue.ext; intro y
          change fInf τ (fInf τ.symm v) y = v y
          rw [hfInf_apply, hfInf_apply, τ.symm_apply_apply] }
    have hmult : ∀ v : NumberField.InfinitePlace L, (eInf v).mult = v.mult := by
      intro v
      have hreal : NumberField.InfinitePlace.IsReal (eInf v) ↔ NumberField.InfinitePlace.IsReal v := by
        change NumberField.InfinitePlace.IsReal (NumberField.InfinitePlace.mk (v.embedding.comp τ.toRingHom)) ↔ _
        rw [NumberField.InfinitePlace.isReal_mk_iff, NumberField.InfinitePlace.isReal_iff,
          NumberField.ComplexEmbedding.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
        constructor
        · intro h
          ext y
          have hy := RingHom.congr_fun h (τ.symm y)
          simpa [NumberField.ComplexEmbedding.conjugate] using hy
        · intro h
          ext y
          have hy := RingHom.congr_fun h (τ y)
          simpa [NumberField.ComplexEmbedding.conjugate] using hy
      by_cases hv : v.IsReal
      · simp [NumberField.InfinitePlace.mult, hv, hreal.mpr hv]
      · have hne : ¬ (eInf v).IsReal := fun h => hv (hreal.mp h)
        simp [NumberField.InfinitePlace.mult, hv, hne]
    refine Fintype.prod_equiv eInf _ _ fun v => ?_
    rw [hmult v]
    change max (v (τ x)) 1 ^ v.mult = max (fInf τ v x) 1 ^ v.mult
    rw [hfInf_apply]
  · -- Finite places: bijection induced by `τ` on `HeightOneSpectrum (𝓞 L)`.
    obtain ⟨eO, heO⟩ := ringOfIntegers_mapEquiv τ
    have heO_symm : ∀ a : NumberField.RingOfIntegers L, ((eO.symm a : NumberField.RingOfIntegers L) : L) = τ.symm (a : L) := by
      intro a
      have h1 := heO (eO.symm a)
      rw [eO.apply_symm_apply] at h1
      have h2 := congrArg τ.symm h1
      simpa using h2.symm
    let pullSpec (σ : NumberField.RingOfIntegers L ≃+* NumberField.RingOfIntegers L)
        (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) :
        IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L) :=
      { asIdeal := v.asIdeal.comap σ.toRingHom
        isPrime := v.isPrime.comap _
        ne_bot := by
          intro hbot
          apply v.ne_bot
          rw [eq_bot_iff]
          intro y hy
          have hmem : σ.symm y ∈ v.asIdeal.comap σ.toRingHom := by
            rw [Ideal.mem_comap]
            change σ (σ.symm y) ∈ v.asIdeal
            simpa using hy
          rw [hbot, Ideal.mem_bot] at hmem
          have hy0 : y = 0 := by
            have := congrArg σ hmem
            simpa using this
          simp [hy0] }
    have hmap_pull : ∀ (σ : NumberField.RingOfIntegers L ≃+* NumberField.RingOfIntegers L)
        (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)),
        (pullSpec σ v).asIdeal.map σ.toRingHom = v.asIdeal := by
      intro σ v
      ext y
      constructor
      · intro hy
        have hle : (v.asIdeal.comap σ.toRingHom).map σ.toRingHom ≤ v.asIdeal :=
          Ideal.map_comap_le
        exact hle hy
      · intro hy
        have hmem : σ.symm y ∈ (pullSpec σ v).asIdeal := by
          change σ (σ.symm y) ∈ v.asIdeal
          simpa using hy
        have := Ideal.mem_map_of_mem σ.toRingHom hmem
        simpa using this
    have habsNorm : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L),
        Ideal.absNorm (pullSpec eO v).asIdeal = Ideal.absNorm v.asIdeal := by
      intro v
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
      let qeq := Ideal.quotientEquiv (pullSpec eO v).asIdeal v.asIdeal eO (hmap_pull eO v).symm
      exact Nat.card_congr qeq.toEquiv
    have hintVal : ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L))
        (a : NumberField.RingOfIntegers L),
        (pullSpec eO v).intValuation a = v.intValuation (eO a) := by
      intro v a
      by_cases ha : a = 0
      · subst ha; simp
      have hea : eO a ≠ 0 := by simpa using eO.injective.ne ha
      have hiff : ∀ n : ℕ, (pullSpec eO v).intValuation a ≤ WithZero.exp (-(n : ℤ)) ↔
          v.intValuation (eO a) ≤ WithZero.exp (-(n : ℤ)) := by
        intro n
        rw [IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem,
          IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
        constructor
        · intro hmem
          have h1 := Ideal.mem_map_of_mem eO.toRingHom hmem
          rw [Ideal.map_pow, hmap_pull eO v] at h1
          exact h1
        · intro hmem
          rw [← hmap_pull eO v, ← Ideal.map_pow] at hmem
          have hsub : ((pullSpec eO v).asIdeal ^ n).map eO.toRingHom ≤
              ((pullSpec eO v).asIdeal ^ n).comap eO.symm.toRingHom := by
            rw [Ideal.map_le_iff_le_comap]
            intro w hw
            rw [Ideal.mem_comap, Ideal.mem_comap]
            change eO.symm (eO w) ∈ (pullSpec eO v).asIdeal ^ n
            simpa using hw
          have hmem' := hsub hmem
          rw [Ideal.mem_comap] at hmem'
          change eO.symm (eO a) ∈ (pullSpec eO v).asIdeal ^ n at hmem'
          simpa using hmem'
      have hv1_ne : (pullSpec eO v).intValuation a ≠ 0 :=
        IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero _ _ ha
      have hv2_ne : v.intValuation (eO a) ≠ 0 :=
        IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero _ _ hea
      have hv1_le : (pullSpec eO v).intValuation a ≤ 1 :=
        IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ a
      have hv2_le : v.intValuation (eO a) ≤ 1 :=
        IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ (eO a)
      set k1 : ℕ := (- WithZero.log ((pullSpec eO v).intValuation a)).toNat
      set k2 : ℕ := (- WithZero.log (v.intValuation (eO a))).toNat
      have hk1 : (pullSpec eO v).intValuation a = WithZero.exp (-(k1 : ℤ)) := by
        have hlog : WithZero.log ((pullSpec eO v).intValuation a) ≤ 0 := by
          rw [← WithZero.exp_log hv1_ne, ← WithZero.exp_zero, WithZero.exp_le_exp] at hv1_le
          exact hv1_le
        have hneg : 0 ≤ -WithZero.log ((pullSpec eO v).intValuation a) := by omega
        have heq : -(k1 : ℤ) = WithZero.log ((pullSpec eO v).intValuation a) := by
          dsimp [k1]; rw [Int.toNat_of_nonneg hneg]; omega
        rw [heq, WithZero.exp_log hv1_ne]
      have hk2 : v.intValuation (eO a) = WithZero.exp (-(k2 : ℤ)) := by
        have hlog : WithZero.log (v.intValuation (eO a)) ≤ 0 := by
          rw [← WithZero.exp_log hv2_ne, ← WithZero.exp_zero, WithZero.exp_le_exp] at hv2_le
          exact hv2_le
        have hneg : 0 ≤ -WithZero.log (v.intValuation (eO a)) := by omega
        have heq : -(k2 : ℤ) = WithZero.log (v.intValuation (eO a)) := by
          dsimp [k2]; rw [Int.toNat_of_nonneg hneg]; omega
        rw [heq, WithZero.exp_log hv2_ne]
      have h12 : k1 ≤ k2 := by
        have h := (hiff k1).mp (by rw [hk1])
        rw [hk2, WithZero.exp_le_exp] at h
        omega
      have h21 : k2 ≤ k1 := by
        have h := (hiff k2).mpr (by rw [hk2])
        rw [hk1, WithZero.exp_le_exp] at h
        omega
      rw [hk1, hk2, show k1 = k2 by omega]
    have hval : ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) (y : L),
        (pullSpec eO v).valuation L y = v.valuation L (τ y) := by
      intro v y
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := NumberField.RingOfIntegers L) y
      rw [map_div₀, map_div₀, map_div₀,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      have hτa : τ (algebraMap (NumberField.RingOfIntegers L) L a) =
          algebraMap (NumberField.RingOfIntegers L) L (eO a) := (heO a).symm
      have hτb : τ (algebraMap (NumberField.RingOfIntegers L) L b) =
          algebraMap (NumberField.RingOfIntegers L) L (eO b) := (heO b).symm
      rw [hτa, hτb,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        hintVal v a, hintVal v b]
    have hfp : ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) (y : L),
        NumberField.FinitePlace.mk (pullSpec eO v) y = NumberField.FinitePlace.mk v (τ y) := by
      intro v y
      rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.mk_apply,
        NumberField.FinitePlace.norm_embedding', NumberField.FinitePlace.norm_embedding',
        hval v y]
      have hne1 := NumberField.HeightOneSpectrum.absNorm_ne_zero (pullSpec eO v)
      have hne2 := NumberField.HeightOneSpectrum.absNorm_ne_zero v
      have hnn : (Ideal.absNorm (pullSpec eO v).asIdeal : NNReal) = (Ideal.absNorm v.asIdeal : NNReal) := by
        exact_mod_cast habsNorm v
      have htoNN : ∀ (c₁ c₂ : NNReal) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (z : WithZero (Multiplicative ℤ)),
          c₁ = c₂ → WithZeroMulInt.toNNReal hc₁ z = WithZeroMulInt.toNNReal hc₂ z := by
        rintro c₁ _ hc₁ _ z rfl; rfl
      exact congrArg (fun q : NNReal => (q : ℝ)) (htoNN _ _ hne1 hne2 _ hnn)
    let eSpec : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L) ≃
        IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L) :=
      { toFun := pullSpec eO
        invFun := pullSpec eO.symm
        left_inv := fun v => by
          ext a; change eO (eO.symm a) ∈ v.asIdeal ↔ a ∈ v.asIdeal; simp
        right_inv := fun v => by
          ext a; change eO.symm (eO a) ∈ v.asIdeal ↔ a ∈ v.asIdeal; simp }
    let eFin : NumberField.FinitePlace L ≃ NumberField.FinitePlace L :=
      NumberField.FinitePlace.equivHeightOneSpectrum.trans
        (eSpec.trans NumberField.FinitePlace.equivHeightOneSpectrum.symm)
    have heFin_apply : ∀ (w : NumberField.FinitePlace L) (y : L), eFin w y = w (τ y) := by
      intro w y
      change NumberField.FinitePlace.mk (pullSpec eO w.maximalIdeal) y = w (τ y)
      rw [hfp, NumberField.FinitePlace.mk_maximalIdeal]
    have hcongr : (∏ᶠ w : NumberField.FinitePlace L, max (w (τ x)) 1) =
        ∏ᶠ w : NumberField.FinitePlace L, max (eFin w x) 1 :=
      finprod_congr fun w => by simp [heFin_apply]
    exact hcongr.trans (finprod_comp_equiv eFin (f := fun w : NumberField.FinitePlace L => max (w x) 1))

/-- Key bridge: in any finite normal subfield `L ⊆ ℂ`, `algLogHeight (x : ℂ)` equals
`Height.logHeight₁ x / [L : ℚ]`. -/
theorem algLogHeight_eq_logHeight₁_div_finrank (L : IntermediateField ℚ ℂ)
    [NumberField L] [Normal ℚ L] (x : L) :
    algLogHeight (x : ℂ) = Height.logHeight₁ x / (Module.finrank ℚ L : ℝ) := by
  classical
  have hx_algL : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
  have hx_algC : IsAlgebraic ℚ (x : ℂ) := by
    obtain ⟨q, hq_ne, hq_root⟩ := hx_algL
    refine ⟨q, hq_ne, ?_⟩
    change Polynomial.aeval (L.val x) q = 0
    rw [Polynomial.aeval_algHom_apply, hq_root, map_zero]
  have hmin_eq : minpoly ℚ x = minpoly ℚ (x : ℂ) := by
    have h := minpoly.algHom_eq L.val L.val.injective x
    exact h.symm
  set p := primMinPoly (x : ℂ)
  set d := p.natDegree
  set a_d := p.leadingCoeff
  have hd_pos : 0 < d := primMinPoly_natDegree_pos hx_algC
  have had_pos : 0 < a_d := primMinPoly_leadingCoeff_pos hx_algC
  have had_neL : (a_d : L) ≠ 0 := Int.cast_ne_zero.mpr had_pos.ne'
  have hp_mapL : p.map (Int.castRingHom L) =
      Polynomial.C (a_d : L) * (minpoly ℚ x).map (algebraMap ℚ L) := by
    have h1 := congrArg (Polynomial.map (algebraMap ℚ L)) (primMinPoly_map_rat hx_algC)
    rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, ← hmin_eq] at h1
    have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L := by
      ext; simp
    rw [hcomp] at h1
    simpa using h1
  have hsplits_min : ((minpoly ℚ x).map (algebraMap ℚ L)).Splits :=
    (inferInstance : Normal ℚ L).splits x
  have hsplits_pL : (p.map (Int.castRingHom L)).Splits := by
    rw [hp_mapL]
    exact (Polynomial.Splits.C _).mul hsplits_min
  set R_L := (p.map (Int.castRingHom L)).roots
  have hRL_card : R_L.card = d := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits_pL,
      Polynomial.natDegree_map_eq_of_injective (Int.castRingHom L).injective_int]
  have hpL_fact : p.map (Int.castRingHom L) =
      Polynomial.C (a_d : L) * (R_L.map fun r => Polynomial.X - Polynomial.C r).prod := by
    have h := hsplits_pL.eq_prod_roots
    rw [Polynomial.leadingCoeff_map_of_injective (Int.castRingHom L).injective_int] at h
    simpa [a_d, R_L] using h
  -- Every root `r ∈ R_L` is Galois-conjugate to `x`, so `mulHeight₁ r = mulHeight₁ x`.
  have hconj : ∀ r ∈ R_L, Height.mulHeight₁ r = Height.mulHeight₁ x := by
    intro r hr
    have hr_root_p : Polynomial.aeval r (p.map (Int.castRingHom L)) = 0 := by
      have hne : p.map (Int.castRingHom L) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (Int.castRingHom L).injective_int).mpr (primMinPoly_ne_zero hx_algC)
      have := (Polynomial.mem_roots hne).mp hr
      simpa [Polynomial.IsRoot, Polynomial.aeval_def] using this
    rw [hp_mapL, map_mul, Polynomial.aeval_C] at hr_root_p
    have hC_ne : algebraMap L L (a_d : L) ≠ 0 := by simpa using had_neL
    have hr_min : Polynomial.aeval r (minpoly ℚ x) = 0 := by
      have h0 := (mul_eq_zero.mp hr_root_p).resolve_left hC_ne
      simpa [Polynomial.aeval_map_algebraMap] using h0
    obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root (K := ℚ) (L := L) (x := r) (y := x)
      hx_algL hr_min
    rw [← hτ]
    exact (mulHeight₁_algEquiv τ r).symm
  have hprod_lhs : (R_L.map Height.mulHeight₁).prod = Height.mulHeight₁ x ^ d := by
    have hmap : R_L.map Height.mulHeight₁ = Multiset.replicate d (Height.mulHeight₁ x) := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp [hRL_card], fun b hb => ?_⟩
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hb
      exact hconj r hr
    rw [hmap, Multiset.prod_replicate]
  -- Evaluate the product of `mulHeight₁ r` over `r ∈ R_L` via infinite and finite places!
  have hroots_emb : ∀ φ : L →+* ℂ, R_L.map φ = (p.map (Int.castRingHom ℂ)).roots := by
    intro φ
    have h1 : (p.map (Int.castRingHom L)).map φ = p.map (Int.castRingHom ℂ) := by
      rw [Polynomial.map_map]
      congr 1; ext; simp
    have h2 := congrArg (Polynomial.map φ) hpL_fact
    rw [h1, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map] at h2
    have hmap_lin : Multiset.map (Polynomial.map φ ∘ fun r => Polynomial.X - Polynomial.C r) R_L =
        (R_L.map φ).map fun z => Polynomial.X - Polynomial.C z := by
      rw [Multiset.map_map]
      congr 1; ext r; simp
    rw [hmap_lin] at h2
    have hneC : p.map (Int.castRingHom ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr (primMinPoly_ne_zero hx_algC)
    have hroots := congrArg Polynomial.roots h2
    have hCne : Polynomial.C (φ (a_d : L)) ≠ 0 := by
      simp [had_pos.ne']
    have hprod_ne : ((R_L.map φ).map fun z : ℂ => Polynomial.X - Polynomial.C z).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      obtain ⟨z, _, hz⟩ := Multiset.mem_map.mp h0
      exact Polynomial.X_sub_C_ne_zero z hz
    rw [Polynomial.roots_mul (mul_ne_zero hCne hprod_ne), Polynomial.roots_C, zero_add,
      Polynomial.roots_multiset_prod_X_sub_C] at hroots
    exact hroots.symm
  -- Infinite place product:
  set infRootProd : ℝ := ((p.map (Int.castRingHom ℂ)).roots.map fun z => max 1 ‖z‖).prod
  have hinf_v : ∀ v : NumberField.InfinitePlace L,
      (R_L.map fun r => max (v r) 1).prod = infRootProd := by
    intro v
    dsimp [infRootProd]
    rw [← hroots_emb v.embedding, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    change max (v r) 1 = max 1 ‖v.embedding r‖
    rw [NumberField.InfinitePlace.norm_embedding_eq, max_comm]
  have hinf_prod : (R_L.map fun r => ∏ v : NumberField.InfinitePlace L, max (v r) 1 ^ v.mult).prod =
      infRootProd ^ Module.finrank ℚ L := by
    have hswap : (R_L.map fun r => ∏ v : NumberField.InfinitePlace L, max (v r) 1 ^ v.mult).prod =
        ∏ v : NumberField.InfinitePlace L, ((R_L.map fun r => max (v r) 1).prod) ^ v.mult := by
      induction R_L using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, ih, ← Finset.prod_mul_distrib, mul_pow]
    rw [hswap]
    simp_rw [hinf_v]
    rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
  -- Finite place product:
  have hfin_v : ∀ v : NumberField.FinitePlace L,
      (R_L.map fun r => max (v r) 1).prod = (v (a_d : L))⁻¹ := by
    intro v
    have hnon : IsNonarchimedean v.val := NumberField.FinitePlace.add_le v
    have h1 := polyGaussNorm_primInt_eq_one v.val hnon (primMinPoly_isPrimitive hx_algC)
    rw [hpL_fact, polyGaussNorm_mul v.val hnon, polyGaussNorm_C,
      polyGaussNorm_multiset_prod v.val hnon, Multiset.map_map] at h1
    have hmap : Multiset.map (polyGaussNorm v.val ∘ fun r => Polynomial.X - Polynomial.C r) R_L =
        R_L.map fun r => max (v r) 1 := by
      refine Multiset.map_congr rfl fun r _ => ?_
      exact polyGaussNorm_X_sub_C v.val r
    rw [hmap] at h1
    have hv_pos : v (a_d : L) ≠ 0 := (NumberField.FinitePlace.pos_iff.mpr had_neL).ne'
    exact eq_inv_of_mul_eq_one_right (by simpa [NumberField.FinitePlace.coe_apply] using h1)
  have hfin_prod : (R_L.map fun r => ∏ᶠ v : NumberField.FinitePlace L, max (v r) 1).prod =
      (a_d : ℝ) ^ Module.finrank ℚ L := by
    have hsupp_r : ∀ r : L, (fun v : NumberField.FinitePlace L => max (v r) 1).HasFiniteMulSupport := by
      intro r
      by_cases hr0 : r = 0
      · subst hr0; simp [Function.HasFiniteMulSupport]
      · refine (NumberField.FinitePlace.hasFiniteMulSupport hr0).subset fun v hv => ?_
        simp only [Function.mem_mulSupport] at hv ⊢
        intro h1; rw [h1, max_self] at hv; exact hv rfl
    have hswap : (R_L.map fun r => ∏ᶠ v : NumberField.FinitePlace L, max (v r) 1).prod =
        ∏ᶠ v : NumberField.FinitePlace L, (R_L.map fun r => max (v r) 1).prod := by
      induction R_L using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, ih]
        have hs_supp : (fun v : NumberField.FinitePlace L => (s.map fun r => max (v r) 1).prod).HasFiniteMulSupport := by
          clear ih
          induction s using Multiset.induction with
          | empty => simp [Function.HasFiniteMulSupport]
          | cons b t iht =>
            simp only [Multiset.map_cons, Multiset.prod_cons]
            exact (hsupp_r b).mul iht
        rw [finprod_mul_distrib (hsupp_r a) hs_supp]
    rw [hswap]
    simp_rw [hfin_v]
    rw [finprod_inv_distrib]
    have hpf := Height.AdmissibleAbsValues.product_formula (K := L) had_neL
    rw [NumberField.prod_archAbsVal_eq] at hpf
    change (∏ v : NumberField.InfinitePlace L, v (a_d : L) ^ v.mult) *
        ∏ᶠ v : NumberField.FinitePlace L, v (a_d : L) = 1 at hpf
    have harch : ∏ v : NumberField.InfinitePlace L, v (a_d : L) ^ v.mult =
        (a_d : ℝ) ^ Module.finrank ℚ L := by
      have hv_ad : ∀ v : NumberField.InfinitePlace L, v (a_d : L) = (a_d : ℝ) := by
        intro v
        rw [← NumberField.InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast,
          abs_of_pos (Int.cast_pos.mpr had_pos)]
      simp_rw [hv_ad]
      rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
    rw [harch] at hpf
    have hfp_ne : (∏ᶠ v : NumberField.FinitePlace L, v (a_d : L)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hpf; exact zero_ne_one hpf
    exact (eq_inv_of_mul_eq_one_left hpf).symm
  -- Combine infinite and finite products!
  have hprod_rhs : (R_L.map Height.mulHeight₁).prod =
      ((p.map (Int.castRingHom ℂ)).mahlerMeasure) ^ Module.finrank ℚ L := by
    have hsplit : (R_L.map Height.mulHeight₁).prod =
        (R_L.map fun r => ∏ v : NumberField.InfinitePlace L, max (v r) 1 ^ v.mult).prod *
        (R_L.map fun r => ∏ᶠ v : NumberField.FinitePlace L, max (v r) 1).prod := by
      simp_rw [NumberField.mulHeight₁_eq]
      induction R_L using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, ih]
        ring
    rw [hsplit, hinf_prod, hfin_prod, ← mul_pow, mul_comm infRootProd]
    congr 1
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      Polynomial.leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int]
    simp [a_d, infRootProd, Complex.norm_intCast, abs_of_pos (Int.cast_pos.mpr had_pos)]
  have hpow_eq : Height.mulHeight₁ x ^ d =
      ((p.map (Int.castRingHom ℂ)).mahlerMeasure) ^ Module.finrank ℚ L :=
    hprod_lhs.symm.trans hprod_rhs
  have hlog_eq := congrArg Real.log hpow_eq
  rw [Real.log_pow, Real.log_pow] at hlog_eq
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hfr_rpos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  simp only [algLogHeight, hx_algC, ↓reduceIte, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
    Height.logHeight₁_eq_log_mulHeight₁]
  rw [div_eq_div_iff hd_rpos.ne' hfr_rpos.ne']
  linarith

private lemma exists_normal_numberField_of_two {α β : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) :
    ∃ (L : IntermediateField ℚ ℂ), NumberField L ∧ Normal ℚ L ∧ α ∈ L ∧ β ∈ L := by
  let f : ℚ[X] := minpoly ℚ α * minpoly ℚ β
  have hf_ne : f ≠ 0 := mul_ne_zero (minpoly.ne_zero hα.isIntegral) (minpoly.ne_zero hβ.isIntegral)
  have hsplits : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  have hsplitL : Polynomial.IsSplittingField ℚ L f :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplits
  have hfin : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L f
  have hnf : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hfin }
  have hnorm : Normal ℚ L := Normal.of_isSplittingField f
  refine ⟨L, hnf, hnorm, ?_, ?_⟩
  · refine IntermediateField.subset_adjoin ℚ _ ?_
    rw [Polynomial.mem_rootSet_of_ne hf_ne]
    simp [f, minpoly.aeval]
  · refine IntermediateField.subset_adjoin ℚ _ ?_
    rw [Polynomial.mem_rootSet_of_ne hf_ne]
    simp [f, minpoly.aeval]

theorem algLogHeight_mul_le {α β : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) :
    algLogHeight (α * β) ≤ algLogHeight α + algLogHeight β := by
  obtain ⟨L, hnf, hnorm, hαL, hβL⟩ := exists_normal_numberField_of_two hα hβ
  have := hnf; have := hnorm
  let a : L := ⟨α, hαL⟩
  let b : L := ⟨β, hβL⟩
  have h1 := algLogHeight_eq_logHeight₁_div_finrank L (a * b)
  have h2 := algLogHeight_eq_logHeight₁_div_finrank L a
  have h3 := algLogHeight_eq_logHeight₁_div_finrank L b
  change algLogHeight (α * β) = Height.logHeight₁ (a * b) / (Module.finrank ℚ L : ℝ) at h1
  rw [h1, h2, h3, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) (Nat.cast_nonneg _)

theorem algLogHeight_inv {α : ℂ} (hα : IsAlgebraic ℚ α) :
    algLogHeight α⁻¹ = algLogHeight α := by
  obtain ⟨L, hnf, hnorm, hαL, _⟩ := exists_normal_numberField_of_two hα hα
  have := hnf; have := hnorm
  let a : L := ⟨α, hαL⟩
  have h1 := algLogHeight_eq_logHeight₁_div_finrank L a⁻¹
  have h2 := algLogHeight_eq_logHeight₁_div_finrank L a
  change algLogHeight α⁻¹ = Height.logHeight₁ a⁻¹ / (Module.finrank ℚ L : ℝ) at h1
  rw [h1, h2, Height.logHeight₁_inv]

theorem algLogHeight_zpow {α : ℂ} (hα : IsAlgebraic ℚ α) (n : ℤ) :
    algLogHeight (α ^ n) = (n.natAbs : ℝ) * algLogHeight α := by
  obtain ⟨L, hnf, hnorm, hαL, _⟩ := exists_normal_numberField_of_two hα hα
  have := hnf; have := hnorm
  let a : L := ⟨α, hαL⟩
  have h1 := algLogHeight_eq_logHeight₁_div_finrank L (a ^ n)
  have h2 := algLogHeight_eq_logHeight₁_div_finrank L a
  change algLogHeight (α ^ n) = Height.logHeight₁ (a ^ n) / (Module.finrank ℚ L : ℝ) at h1
  rw [h1, h2, Height.logHeight₁_zpow, mul_div_assoc]

/-! #### The normed rational vector space `AlgHeightGroup = ℚ̄ˣ / μ_∞` -/

/-- Nonzero algebraic complex numbers, forming a `CommGroup`. -/
def AlgUnit : Type := { α : ℂ // α ≠ 0 ∧ IsAlgebraic ℚ α }

namespace AlgUnit

lemma isAlgebraic_mul {α β : ℂ} (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) :
    IsAlgebraic ℚ (α * β) :=
  (hα.isIntegral.mul hβ.isIntegral).isAlgebraic

lemma isAlgebraic_inv {α : ℂ} (hα : IsAlgebraic ℚ α) : IsAlgebraic ℚ α⁻¹ := by
  obtain ⟨L, hnf, _, hαL, _⟩ := exists_normal_numberField_of_two hα hα
  have := hnf
  let a : L := ⟨α, hαL⟩
  obtain ⟨q, hq_ne, hq_root⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a⁻¹
  refine ⟨q, hq_ne, ?_⟩
  change Polynomial.aeval (L.val a⁻¹) q = 0
  rw [Polynomial.aeval_algHom_apply, hq_root, map_zero]

noncomputable instance : CommGroup AlgUnit where
  mul a b := ⟨a.1 * b.1, mul_ne_zero a.2.1 b.2.1, isAlgebraic_mul a.2.2 b.2.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨1, one_ne_zero, isAlgebraic_one⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv a := ⟨a.1⁻¹, inv_ne_zero a.2.1, isAlgebraic_inv a.2.2⟩
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel₀ a.2.1)
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)

@[simp] lemma val_one : (1 : AlgUnit).1 = 1 := rfl
@[simp] lemma val_mul (a b : AlgUnit) : (a * b).1 = a.1 * b.1 := rfl
@[simp] lemma val_inv (a : AlgUnit) : a⁻¹.1 = a.1⁻¹ := rfl
@[simp] lemma val_div (a b : AlgUnit) : (a / b).1 = a.1 / b.1 := by
  change a.1 * b.1⁻¹ = a.1 / b.1; rw [div_eq_mul_inv]

@[simp] lemma val_pow (a : AlgUnit) (n : ℕ) : (a ^ n).1 = a.1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, val_mul, ih]

@[simp] lemma val_zpow (a : AlgUnit) (n : ℤ) : (a ^ n).1 = a.1 ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc]

/-- Subgroup of roots of unity in `AlgUnit`. -/
def rootOfUnitySubgroup : Subgroup AlgUnit where
  carrier := { a : AlgUnit | ∃ n : ℕ, 0 < n ∧ a.1 ^ n = 1 }
  mul_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [val_mul, mul_pow, pow_mul, ha, one_pow, one_mul, mul_comm, pow_mul, hb, one_pow]
  one_mem' := ⟨1, one_pos, pow_one 1⟩
  inv_mem' := by
    rintro a ⟨n, hn, ha⟩
    refine ⟨n, hn, ?_⟩
    rw [val_inv, inv_pow, ha, inv_one]

lemma mem_rootOfUnitySubgroup_iff (a : AlgUnit) :
    a ∈ rootOfUnitySubgroup ↔ algLogHeight a.1 = 0 :=
  (algLogHeight_eq_zero_iff_isRootOfUnity a.2.1 a.2.2).symm

/-- Every `a : AlgUnit` has a `d`-th root in `AlgUnit` for any `d ≥ 1`. -/
lemma exists_pow_eq (a : AlgUnit) {d : ℕ} (hd : 0 < d) : ∃ b : AlgUnit, b ^ d = a := by
  let p : ℂ[X] := Polynomial.X ^ d - Polynomial.C a.1
  have hdeg : p.degree ≠ 0 := by
    have hmonic : p.Monic := Polynomial.monic_X_pow_sub_C a.1 hd.ne'
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero]
    have hnd : p.natDegree = d := Polynomial.natDegree_X_pow_sub_C a.1
    rw [hnd]; exact_mod_cast hd.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hdeg
  have hz_pow : z ^ d = a.1 := by
    have : z ^ d - a.1 = 0 := by simpa [p, Polynomial.IsRoot] using hz
    exact sub_eq_zero.mp this
  have hz_ne : z ≠ 0 := fun h0 => a.2.1 (by rw [← hz_pow, h0, zero_pow hd.ne'])
  have hz_alg : IsAlgebraic ℚ z := by
    obtain ⟨q, hq_ne, hq_root⟩ := a.2.2
    let r : ℚ[X] := q.comp (Polynomial.X ^ d)
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hdeg_r : r.natDegree = q.natDegree * d := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      by_cases hqdeg : q.natDegree = 0
      · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hqdeg
        have hc_ne : c ≠ 0 := by simpa using hq_ne
        have : r = Polynomial.C c := by simp [r]
        rw [this] at hr0
        exact hc_ne (by simpa using hr0)
      · rw [hr0, Polynomial.natDegree_zero] at hdeg_r
        have : q.natDegree * d ≠ 0 := mul_ne_zero hqdeg hd.ne'
        exact this hdeg_r.symm
    refine ⟨r, hr_ne, ?_⟩
    rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow, hz_pow]
    exact hq_root
  let zU : AlgUnit := ⟨z, hz_ne, hz_alg⟩
  refine ⟨zU, Subtype.ext ?_⟩
  rw [val_pow]
  exact hz_pow

end AlgUnit

/-- The additive rational vector space `G = ℚ̄ˣ / μ_∞`. -/
abbrev AlgHeightGroup := Additive (AlgUnit ⧸ AlgUnit.rootOfUnitySubgroup)

namespace AlgHeightGroup

/-- Canonical map `AlgUnit → AlgHeightGroup`. -/
noncomputable def ofUnit (a : AlgUnit) : AlgHeightGroup :=
  Additive.ofMul (QuotientGroup.mk a)

lemma ofUnit_one : ofUnit 1 = 0 := rfl

lemma ofUnit_mul (a b : AlgUnit) : ofUnit (a * b) = ofUnit a + ofUnit b := rfl

lemma ofUnit_inv (a : AlgUnit) : ofUnit a⁻¹ = -ofUnit a := rfl

lemma ofUnit_div (a b : AlgUnit) : ofUnit (a / b) = ofUnit a - ofUnit b := by
  rw [div_eq_mul_inv, ofUnit_mul, ofUnit_inv, sub_eq_add_neg]

lemma ofUnit_pow (a : AlgUnit) (n : ℕ) : ofUnit (a ^ n) = n • ofUnit a := by
  induction n with
  | zero => simp [ofUnit_one]
  | succ n ih => rw [pow_succ, ofUnit_mul, ih, succ_nsmul]

lemma ofUnit_zpow (a : AlgUnit) (n : ℤ) : ofUnit (a ^ n) = n • ofUnit a := by
  cases n with
  | ofNat n => simp [ofUnit_pow]
  | negSucc n =>
    rw [zpow_negSucc, ofUnit_inv, ofUnit_pow, negSucc_zsmul]

lemma ofUnit_eq_iff (a b : AlgUnit) :
    ofUnit a = ofUnit b ↔ a / b ∈ AlgUnit.rootOfUnitySubgroup := by
  change QuotientGroup.mk (s := AlgUnit.rootOfUnitySubgroup) a = QuotientGroup.mk b ↔ _
  rw [QuotientGroup.eq, div_eq_mul_inv]
  constructor
  · intro h
    have hinv := AlgUnit.rootOfUnitySubgroup.inv_mem h
    simpa [mul_inv_rev, mul_comm] using hinv
  · intro h
    have hinv := AlgUnit.rootOfUnitySubgroup.inv_mem h
    simpa [mul_inv_rev, mul_comm] using hinv

lemma ofUnit_surjective : Function.Surjective ofUnit := fun g =>
  let ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul g)
  ⟨a, by simpa [ofUnit] using congrArg Additive.ofMul ha⟩

lemma nsmul_inj {n : ℕ} (hn : 0 < n) {g₁ g₂ : AlgHeightGroup} (h : n • g₁ = n • g₂) :
    g₁ = g₂ := by
  obtain ⟨a, rfl⟩ := ofUnit_surjective g₁
  obtain ⟨b, rfl⟩ := ofUnit_surjective g₂
  rw [← ofUnit_pow, ← ofUnit_pow, ofUnit_eq_iff] at h
  rw [ofUnit_eq_iff]
  obtain ⟨k, hk, hpow⟩ := h
  refine ⟨n * k, Nat.mul_pos hn hk, ?_⟩
  rw [pow_mul]
  have h1 : (a / b).1 ^ n = (a ^ n / b ^ n).1 := by
    rw [AlgUnit.val_div, AlgUnit.val_div, AlgUnit.val_pow, AlgUnit.val_pow, div_pow]
  rw [h1]
  exact hpow

/-- Scalar multiplication by `q : ℚ` on `AlgHeightGroup`: `q • [a] = [b]` where `b ^ q.den = a ^ q.num`. -/
noncomputable def smulQ (q : ℚ) (g : AlgHeightGroup) : AlgHeightGroup := by
  classical
  let a : AlgUnit := (ofUnit_surjective g).choose
  exact ofUnit (AlgUnit.exists_pow_eq (a ^ q.num) q.pos).choose

lemma smulQ_spec (q : ℚ) (g : AlgHeightGroup) :
    q.den • smulQ q g = q.num • g := by
  classical
  unfold smulQ
  set a : AlgUnit := (ofUnit_surjective g).choose
  have ha : ofUnit a = g := (ofUnit_surjective g).choose_spec
  set b : AlgUnit := (AlgUnit.exists_pow_eq (a ^ q.num) q.pos).choose
  have hb : b ^ q.den = a ^ q.num := (AlgUnit.exists_pow_eq (a ^ q.num) q.pos).choose_spec
  rw [← ofUnit_pow, hb, ofUnit_zpow, ha]

lemma smulQ_eq_iff (q : ℚ) (g h : AlgHeightGroup) :
    smulQ q g = h ↔ q.den • h = q.num • g := by
  constructor
  · rintro rfl; exact smulQ_spec q g
  · intro heq
    exact nsmul_inj q.pos (by rw [smulQ_spec, heq])

lemma smulQ_of_int_mul (q : ℚ) (a : ℤ) (d : ℕ) (hd : 0 < d) (hq : q = (a : ℚ) / (d : ℚ))
    (g : AlgHeightGroup) :
    d • smulQ q g = a • g := by
  have hcross : (q.num : ℤ) * (d : ℤ) = a * (q.den : ℤ) := by
    have hq' : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (d : ℚ) := by
      rw [Rat.num_div_den]; exact hq
    have hden1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hden2 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [div_eq_div_iff hden1 hden2] at hq'
    exact_mod_cast hq'
  apply nsmul_inj q.pos
  calc
    q.den • (d • smulQ q g) = d • (q.den • smulQ q g) := by rw [smul_comm]
    _ = d • (q.num • g) := by rw [smulQ_spec]
    _ = ((q.num : ℤ) * (d : ℤ)) • g := by rw [← natCast_zsmul, mul_comm, mul_zsmul]
    _ = (a * (q.den : ℤ)) • g := by rw [hcross]
    _ = q.den • (a • g) := by rw [mul_comm, mul_zsmul, natCast_zsmul]

noncomputable instance : Module ℚ AlgHeightGroup where
  smul := smulQ
  one_smul g := by
    change smulQ 1 g = g
    rw [smulQ_eq_iff]; simp
  mul_smul q₁ q₂ g := by
    change smulQ (q₁ * q₂) g = smulQ q₁ (smulQ q₂ g)
    apply nsmul_inj (Nat.mul_pos q₁.pos q₂.pos)
    have hq : q₁ * q₂ = ((q₁.num * q₂.num : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
      push_cast; ring
    rw [smulQ_of_int_mul (q₁ * q₂) (q₁.num * q₂.num) (q₁.den * q₂.den) (Nat.mul_pos q₁.pos q₂.pos) hq]
    calc
      (q₁.num * q₂.num) • g = q₁.num • (q₂.num • g) := by rw [mul_zsmul]
      _ = q₁.num • (q₂.den • smulQ q₂ g) := by rw [smulQ_spec]
      _ = q₂.den • (q₁.num • smulQ q₂ g) := by rw [smul_comm]
      _ = q₂.den • (q₁.den • smulQ q₁ (smulQ q₂ g)) := by rw [smulQ_spec]
      _ = (q₁.den * q₂.den) • smulQ q₁ (smulQ q₂ g) := by
            rw [mul_nsmul, smul_comm]
  smul_zero q := by
    change smulQ q 0 = 0
    rw [smulQ_eq_iff]; simp
  smul_add q g₁ g₂ := by
    change smulQ q (g₁ + g₂) = smulQ q g₁ + smulQ q g₂
    rw [smulQ_eq_iff, smul_add, smulQ_spec, smulQ_spec, smul_add]
  add_smul q₁ q₂ g := by
    change smulQ (q₁ + q₂) g = smulQ q₁ g + smulQ q₂ g
    apply nsmul_inj (Nat.mul_pos q₁.pos q₂.pos)
    have hq : q₁ + q₂ = ((q₁.num * q₂.den + q₂.num * q₁.den : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
      have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
      have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.pos.ne'
      conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
      push_cast; field_simp [hd1, hd2]
    rw [smulQ_of_int_mul (q₁ + q₂) _ (q₁.den * q₂.den) (Nat.mul_pos q₁.pos q₂.pos) hq]
    rw [smul_add, add_zsmul]
    congr 1
    · calc
        (q₁.num * (q₂.den : ℤ)) • g = (q₂.den : ℤ) • (q₁.num • g) := by rw [mul_comm, mul_zsmul]
        _ = q₂.den • (q₁.den • smulQ q₁ g) := by rw [natCast_zsmul, smulQ_spec]
        _ = (q₁.den * q₂.den) • smulQ q₁ g := by rw [mul_nsmul, smul_comm]
    · calc
        (q₂.num * (q₁.den : ℤ)) • g = (q₁.den : ℤ) • (q₂.num • g) := by rw [mul_comm, mul_zsmul]
        _ = q₁.den • (q₂.den • smulQ q₂ g) := by rw [natCast_zsmul, smulQ_spec]
        _ = (q₁.den * q₂.den) • smulQ q₂ g := by rw [mul_nsmul, smul_comm]
  zero_smul g := by
    change smulQ 0 g = 0
    rw [smulQ_eq_iff]; simp

/-- Weil height norm on `AlgHeightGroup = ℚ̄ˣ / μ_∞`. -/
noncomputable def normG (g : AlgHeightGroup) : ℝ :=
  algLogHeight (ofUnit_surjective g).choose.1

lemma normG_ofUnit (a : AlgUnit) : normG (ofUnit a) = algLogHeight a.1 := by
  unfold normG
  set b : AlgUnit := (ofUnit_surjective (ofUnit a)).choose
  have hb : ofUnit b = ofUnit a := (ofUnit_surjective (ofUnit a)).choose_spec
  have hdiv : b / a ∈ AlgUnit.rootOfUnitySubgroup := (ofUnit_eq_iff b a).mp hb
  have hinv : a / b ∈ AlgUnit.rootOfUnitySubgroup := by
    have := AlgUnit.rootOfUnitySubgroup.inv_mem hdiv
    simpa [inv_div] using this
  have hh1 : algLogHeight (b / a).1 = 0 := (AlgUnit.mem_rootOfUnitySubgroup_iff _).mp hdiv
  have hh2 : algLogHeight (a / b).1 = 0 := (AlgUnit.mem_rootOfUnitySubgroup_iff _).mp hinv
  have hle1 : algLogHeight b.1 ≤ algLogHeight a.1 := by
    have heq : b.1 = (b / a).1 * a.1 := by
      rw [AlgUnit.val_div, div_mul_cancel₀ _ a.2.1]
    rw [heq]
    have := algLogHeight_mul_le (b / a).2.2 a.2.2
    linarith
  have hle2 : algLogHeight a.1 ≤ algLogHeight b.1 := by
    have heq : a.1 = (a / b).1 * b.1 := by
      rw [AlgUnit.val_div, div_mul_cancel₀ _ b.2.1]
    rw [heq]
    have := algLogHeight_mul_le (a / b).2.2 b.2.2
    linarith
  exact le_antisymm hle1 hle2

lemma normG_nonneg (g : AlgHeightGroup) : 0 ≤ normG g :=
  algLogHeight_nonneg _

lemma normG_zero : normG 0 = 0 := by
  rw [← ofUnit_one, normG_ofUnit, AlgUnit.val_one]
  exact (algLogHeight_eq_zero_iff_isRootOfUnity one_ne_zero isAlgebraic_one).mpr ⟨1, one_pos, pow_one 1⟩

lemma normG_eq_zero_iff (g : AlgHeightGroup) : normG g = 0 ↔ g = 0 := by
  obtain ⟨a, rfl⟩ := ofUnit_surjective g
  rw [normG_ofUnit, ← AlgUnit.mem_rootOfUnitySubgroup_iff, ← ofUnit_one, ofUnit_eq_iff, div_one]

lemma normG_neg (g : AlgHeightGroup) : normG (-g) = normG g := by
  obtain ⟨a, rfl⟩ := ofUnit_surjective g
  rw [← ofUnit_inv, normG_ofUnit, normG_ofUnit, AlgUnit.val_inv, algLogHeight_inv a.2.2]

lemma normG_add_le (g₁ g₂ : AlgHeightGroup) : normG (g₁ + g₂) ≤ normG g₁ + normG g₂ := by
  obtain ⟨a, rfl⟩ := ofUnit_surjective g₁
  obtain ⟨b, rfl⟩ := ofUnit_surjective g₂
  rw [← ofUnit_mul, normG_ofUnit, normG_ofUnit, normG_ofUnit, AlgUnit.val_mul]
  exact algLogHeight_mul_le a.2.2 b.2.2

lemma normG_sum_le {ι : Type*} (s : Finset ι) (f : ι → AlgHeightGroup) :
    normG (∑ i ∈ s, f i) ≤ ∑ i ∈ s, normG (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [normG_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (normG_add_le _ _) (add_le_add le_rfl ih)

lemma normG_zsmul (n : ℤ) (g : AlgHeightGroup) : normG (n • g) = (n.natAbs : ℝ) * normG g := by
  obtain ⟨a, rfl⟩ := ofUnit_surjective g
  rw [← ofUnit_zpow, normG_ofUnit, normG_ofUnit, AlgUnit.val_zpow, algLogHeight_zpow a.2.2]

lemma normG_nsmul (n : ℕ) (g : AlgHeightGroup) : normG (n • g) = (n : ℝ) * normG g := by
  have := normG_zsmul (n : ℤ) g
  simpa using this

lemma normG_smul (q : ℚ) (g : AlgHeightGroup) : normG (q • g) = |(q : ℝ)| * normG g := by
  have hspec : q.den • (q • g) = q.num • g := smulQ_spec q g
  have hnorm := congrArg normG hspec
  rw [normG_nsmul, normG_zsmul] at hnorm
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have habs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    rw [abs_div, abs_of_pos hden_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs, div_mul_eq_mul_div, eq_div_iff hden_pos.ne', mul_comm]
  exact hnorm

/-! #### Block averaging over `AlgHeightGroup` and contraction via `CP238Spacing.row_dist_contraction` -/

/-- Rational block-averaging matrix corresponding to `CP238Spacing.avgMat`. -/
noncomputable def avgMatQ {s : ℕ} (blk : Fin s → ℕ) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun u v => if blk v = blk u then 1 / ((slotBlock blk u).card : ℚ) else 0

lemma avgMatQ_cast {s : ℕ} (blk : Fin s → ℕ) (u v : Fin s) :
    ((avgMatQ blk u v : ℚ) : ℝ) = avgMat blk u v := by
  unfold avgMatQ avgMat
  simp only [Matrix.of_apply]
  split_ifs <;> simp

/-- Backward product `B_0 * ... * B_{n-1}` over `ℚ`. -/
noncomputable def avgProdQ {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) : Matrix (Fin s) (Fin s) ℚ :=
  (List.finRange n).foldr (fun t M => avgMatQ (blks t) * M) 1

lemma avgProdQ_zero {s : ℕ} (blks : Fin 0 → (Fin s → ℕ)) : avgProdQ blks = 1 := rfl

lemma avgProdQ_succ {s n : ℕ} (blks : Fin (n + 1) → (Fin s → ℕ)) :
    avgProdQ blks = avgMatQ (blks 0) * avgProdQ (fun t : Fin n => blks t.succ) := by
  unfold avgProdQ
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]

lemma avgProdQ_cast {s n : ℕ} (blks : Fin n → (Fin s → ℕ)) (u v : Fin s) :
    ((avgProdQ blks u v : ℚ) : ℝ) = avgProd blks u v := by
  induction n generalizing u v with
  | zero =>
    rw [avgProdQ_zero, avgProd_zero]
    by_cases h : u = v <;> simp [Matrix.one_apply, h]
  | succ n ih =>
    rw [avgProdQ_succ, avgProd_succ, Matrix.mul_apply, Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [avgMatQ_cast, ih]

/-- Matrix-vector action of a rational matrix on `Fin s → AlgHeightGroup`. -/
noncomputable def mulVecG {s : ℕ} (M : Matrix (Fin s) (Fin s) ℚ) (x : Fin s → AlgHeightGroup) :
    Fin s → AlgHeightGroup :=
  fun u => ∑ v : Fin s, (M u v) • x v

lemma mulVecG_one {s : ℕ} (x : Fin s → AlgHeightGroup) :
    mulVecG (1 : Matrix (Fin s) (Fin s) ℚ) x = x := by
  ext u
  unfold mulVecG
  simp [Matrix.one_apply]

lemma mulVecG_mul {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℚ) (x : Fin s → AlgHeightGroup) :
    mulVecG (A * B) x = mulVecG A (mulVecG B x) := by
  ext u
  unfold mulVecG
  simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

/-- Block average of a vector `x : Fin s → AlgHeightGroup`. -/
noncomputable def blockAvgG {s : ℕ} (blk : Fin s → ℕ) (x : Fin s → AlgHeightGroup) :
    Fin s → AlgHeightGroup :=
  mulVecG (avgMatQ blk) x

lemma blockAvgG_apply {s : ℕ} (blk : Fin s → ℕ) (x : Fin s → AlgHeightGroup) (u : Fin s) :
    blockAvgG blk x u = (((slotBlock blk u).card : ℚ)⁻¹) • ∑ v ∈ slotBlock blk u, x v := by
  unfold blockAvgG mulVecG avgMatQ
  simp only [Matrix.of_apply, ite_smul, zero_smul]
  rw [← Finset.sum_filter]
  change ∑ v ∈ slotBlock blk u, (1 / ((slotBlock blk u).card : ℚ)) • x v = _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => by rw [one_div]

lemma blockAvgG_const {s : ℕ} (blk : Fin s → ℕ) (g : AlgHeightGroup) :
    blockAvgG blk (fun _ => g) = fun _ => g := by
  ext u
  rw [blockAvgG_apply, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have hne : ((slotBlock blk u).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (slotBlock_pos blk u).ne'
  rw [inv_mul_cancel₀ hne, one_smul]

/-- **Contraction of `AlgHeightGroup` vectors across `M` disjoint connected strings (§6):**
Direct consequence of `CP238Spacing.row_dist_contraction` and the triangle inequality for `normG`. -/
theorem normG_avgProd_sub_le {s n M : ℕ} (hs : 2 ≤ s) (blks : Fin n → (Fin s → ℕ))
    (seg : Fin M → ℕ × ℕ)
    (hseg_le : ∀ k, (seg k).1 ≤ (seg k).2 ∧ (seg k).2 ≤ n)
    (hseg_disj : ∀ k₁ k₂ : Fin M, k₁ < k₂ → (seg k₁).2 ≤ (seg k₂).1)
    (hseg_conn : ∀ k, SlotsConnected (fun i : Fin ((seg k).2 - (seg k).1) =>
      blks ⟨(seg k).1 + i.1, by have := hseg_le k; omega⟩))
    (x : Fin s → AlgHeightGroup) (H : ℝ) (hH : ∀ j, normG (x j) ≤ H) (u v : Fin s) :
    normG (mulVecG (avgProdQ blks) x u - mulVecG (avgProdQ blks) x v) ≤
      2 * (s : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (s : ℝ) ^ 3))) ^ M * H := by
  have hH_nn : 0 ≤ H := le_trans (normG_nonneg (x ⟨0, by omega⟩)) (hH ⟨0, by omega⟩)
  have hdiff : mulVecG (avgProdQ blks) x u - mulVecG (avgProdQ blks) x v =
      ∑ j : Fin s, (avgProdQ blks u j - avgProdQ blks v j) • x j := by
    unfold mulVecG
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
  rw [hdiff]
  calc
    normG (∑ j : Fin s, (avgProdQ blks u j - avgProdQ blks v j) • x j)
        ≤ ∑ j : Fin s, normG ((avgProdQ blks u j - avgProdQ blks v j) • x j) := normG_sum_le _ _
    _ = ∑ j : Fin s, |avgProd blks u j - avgProd blks v j| * normG (x j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [normG_smul]
        push_cast
        rw [avgProdQ_cast, avgProdQ_cast]
    _ ≤ ∑ j : Fin s, |avgProd blks u j - avgProd blks v j| * H :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hH j) (abs_nonneg _)
    _ = (∑ j : Fin s, |avgProd blks u j - avgProd blks v j|) * H := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * (s : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (s : ℝ) ^ 3))) ^ M) * H :=
        mul_le_mul_of_nonneg_right (row_dist_contraction hs blks seg hseg_le hseg_disj hseg_conn u v) hH_nn

end AlgHeightGroup

end WeilHeight

/-! ### Part 2: Formal Laurent Series Expansion and Reparametrization -/

section LaurentExpansion

variable {E : Type*} [Field E] [Algebra ℂ E]

/-- Residue map `x ↦ c ∈ ℂ` at a `CurveVal` with residue field `ℂ`. -/
noncomputable def valResidue (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1) (x : E) : ℂ :=
  if hx : v.val x ≤ 1 then (hres x hx).choose else 0

lemma valResidue_spec (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    {x : E} (hx : v.val x ≤ 1) :
    v.val (x - algebraMap ℂ E (valResidue v hres x)) < 1 := by
  simp only [valResidue, hx, ↓reduceDIte]
  exact (hres x hx).choose_spec.1

lemma val_lt_one_iff_le_exp_neg_one (v : CurveVal E) (x : E) :
    v.val x < 1 ↔ v.val x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [v.val_eq_exp_log hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

lemma val_zpow_uniformizer (v : CurveVal E) {π : E} (hπ : v.val π = WithZero.exp (-1 : ℤ))
    (k : ℤ) : v.val (π ^ k) = WithZero.exp (-k) := by
  rw [map_zpow₀, hπ]
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ← WithZero.exp_nsmul]
    simp
  | negSucc n =>
    rw [zpow_negSucc, ← WithZero.exp_nsmul]
    change (WithZero.exp (((n + 1 : ℕ) • (-1 : ℤ))))⁻¹ = WithZero.exp (-Int.negSucc n)
    rw [← WithZero.exp_neg]
    congr 1
    simp only [nsmul_eq_mul, mul_neg, mul_one, neg_neg, Int.negSucc_eq]
    omega

/-- Recursive remainder step `r_k` when expanding `x` starting from exponent `n₀`. -/
noncomputable def expandRem (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    (π : E) (n₀ : ℤ) (x : E) : ℕ → E
  | 0 => x
  | k + 1 =>
    let r := expandRem v hres π n₀ x k
    let c := valResidue v hres (r * π ^ (-(n₀ + k : ℤ)))
    r - algebraMap ℂ E c * π ^ (n₀ + k : ℤ)

/-- `k`-th coefficient in the expansion of `x` starting from exponent `n₀`. -/
noncomputable def expandCoeffStep (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    (π : E) (n₀ : ℤ) (x : E) (k : ℕ) : ℂ :=
  valResidue v hres (expandRem v hres π n₀ x k * π ^ (-(n₀ + k : ℤ)))

lemma expandRem_val_le (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    {π : E} (hπ : v.val π = WithZero.exp (-1 : ℤ))
    {n₀ : ℤ} {x : E} (hx : v.val x ≤ WithZero.exp (-n₀)) (k : ℕ) :
    v.val (expandRem v hres π n₀ x k) ≤ WithZero.exp (-(n₀ + k : ℤ)) := by
  have hπ0 : π ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
  induction k with
  | zero => simpa [expandRem] using hx
  | succ k ih =>
    change v.val (expandRem v hres π n₀ x k -
      algebraMap ℂ E (expandCoeffStep v hres π n₀ x k) * π ^ (n₀ + k : ℤ)) ≤ _
    set r := expandRem v hres π n₀ x k
    set c := expandCoeffStep v hres π n₀ x k
    have hr_le : v.val (r * π ^ (-(n₀ + k : ℤ))) ≤ 1 := by
      rw [map_mul, val_zpow_uniformizer v hπ, neg_neg]
      calc
        v.val r * WithZero.exp (n₀ + k : ℤ)
            ≤ WithZero.exp (-(n₀ + k : ℤ)) * WithZero.exp (n₀ + k : ℤ) :=
              mul_le_mul' ih le_rfl
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    have hlt : v.val (r * π ^ (-(n₀ + k : ℤ)) - algebraMap ℂ E c) < 1 :=
      valResidue_spec v hres hr_le
    have hle1 : v.val (r * π ^ (-(n₀ + k : ℤ)) - algebraMap ℂ E c) ≤ WithZero.exp (-1 : ℤ) :=
      (val_lt_one_iff_le_exp_neg_one v _).mp hlt
    have hfac : r - algebraMap ℂ E c * π ^ (n₀ + k : ℤ) =
        (r * π ^ (-(n₀ + k : ℤ)) - algebraMap ℂ E c) * π ^ (n₀ + k : ℤ) := by
      rw [sub_mul, mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one]
    rw [hfac, map_mul, val_zpow_uniformizer v hπ]
    calc
      v.val (r * π ^ (-(n₀ + k : ℤ)) - algebraMap ℂ E c) * WithZero.exp (-(n₀ + k : ℤ))
          ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-(n₀ + k : ℤ)) :=
            mul_le_mul' hle1 le_rfl
      _ = WithZero.exp (-(n₀ + (k + 1 : ℕ) : ℤ)) := by
            rw [← WithZero.exp_add]; congr 1; push_cast; ring

lemma expandRem_eq_sub_sum (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    (π : E) (n₀ : ℤ) (x : E) (k : ℕ) :
    expandRem v hres π n₀ x k =
      x - ∑ j ∈ Finset.range k, algebraMap ℂ E (expandCoeffStep v hres π n₀ x j) * π ^ (n₀ + j : ℤ) := by
  induction k with
  | zero => simp [expandRem]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    change expandRem v hres π n₀ x k -
      algebraMap ℂ E (expandCoeffStep v hres π n₀ x k) * π ^ (n₀ + k : ℤ) = _
    rw [ih]
    ring

/-- Base exponent `-log v(x)` (or `0` for `x = 0`). -/
noncomputable def baseOrd (v : CurveVal E) (x : E) : ℤ := by
  classical
  exact if x = 0 then 0 else -WithZero.log (v.val x)

lemma val_le_exp_neg_baseOrd (v : CurveVal E) (x : E) :
    v.val x ≤ WithZero.exp (-baseOrd v x) := by
  classical
  unfold baseOrd
  split_ifs with hx
  · subst hx; simp
  · rw [neg_neg, ← v.val_eq_exp_log hx]

/-- Raw Laurent series expansion of `x ∈ E` in powers of a uniformizer `π`. -/
noncomputable def laurentExpandπFun (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    (π : E) (x : E) : LaurentSeries ℂ :=
  HahnSeries.ofSuppBddBelow
    (fun n : ℤ => if baseOrd v x ≤ n then
      expandCoeffStep v hres π (baseOrd v x) x (n - baseOrd v x).toNat else 0)
    (⟨baseOrd v x, fun n hn => by
      simp only [Function.mem_support, ne_eq] at hn
      by_contra hlt
      push Not at hlt
      exact hn (if_neg (not_le_of_gt hlt))⟩ : BddBelow _)

lemma laurentExpandπFun_coeff (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    (π : E) (x : E) (n : ℤ) :
    (laurentExpandπFun v hres π x).coeff n =
      if baseOrd v x ≤ n then
        expandCoeffStep v hres π (baseOrd v x) x (n - baseOrd v x).toNat else 0 := by
  unfold laurentExpandπFun
  exact congrFun HahnSeries.coeff_ofSuppBddBelow n

lemma laurentExpandπFun_coeff_lt (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    (π : E) (x : E) {n : ℤ} (hn : n < baseOrd v x) :
    (laurentExpandπFun v hres π x).coeff n = 0 := by
  rw [laurentExpandπFun_coeff, if_neg (not_le_of_gt hn)]

/-- Truncated partial sum in `E` of a Laurent series over `[m, N)`. -/
noncomputable def laurentTruncE (π : E) (f : LaurentSeries ℂ) (m N : ℤ) : E :=
  ∑ k ∈ Finset.range (N - m).toNat, algebraMap ℂ E (f.coeff (m + k : ℤ)) * π ^ (m + k : ℤ)

/-- Truncated partial sum in `LaurentSeries ℂ` over `[m, N)`. -/
noncomputable def laurentTruncL (f : LaurentSeries ℂ) (m N : ℤ) : LaurentSeries ℂ :=
  ∑ k ∈ Finset.range (N - m).toNat, HahnSeries.single (m + k : ℤ) (f.coeff (m + k : ℤ))

lemma laurentExpandπFun_approx (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    {π : E} (hπ : v.val π = WithZero.exp (-1 : ℤ)) (x : E) (m N : ℤ)
    (hm : m ≤ baseOrd v x) (hN : m ≤ N) :
    v.val (x - laurentTruncE π (laurentExpandπFun v hres π x) m N) ≤ WithZero.exp (-N) := by
  by_cases hNb : N ≤ baseOrd v x
  · have hzero : laurentTruncE π (laurentExpandπFun v hres π x) m N = 0 := by
      unfold laurentTruncE
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hlt : m + (k : ℤ) < baseOrd v x := by omega
      rw [laurentExpandπFun_coeff_lt v hres π x hlt, map_zero, zero_mul]
    rw [hzero, sub_zero]
    refine le_trans (val_le_exp_neg_baseOrd v x) ?_
    rw [WithZero.exp_le_exp]; omega
  · push Not at hNb
    set n₀ := baseOrd v x
    have hsum_eq : laurentTruncE π (laurentExpandπFun v hres π x) m N =
        ∑ j ∈ Finset.range (N - n₀).toNat,
          algebraMap ℂ E (expandCoeffStep v hres π n₀ x j) * π ^ (n₀ + j : ℤ) := by
      unfold laurentTruncE
      have hsplit : (N - m).toNat = (n₀ - m).toNat + (N - n₀).toNat := by omega
      rw [hsplit, Finset.sum_range_add]
      have hfirst : ∑ k ∈ Finset.range (n₀ - m).toNat,
          algebraMap ℂ E ((laurentExpandπFun v hres π x).coeff (m + k : ℤ)) * π ^ (m + k : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [laurentExpandπFun_coeff_lt v hres π x (by omega), map_zero, zero_mul]
      rw [hfirst, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : m + (((n₀ - m).toNat + j : ℕ) : ℤ) = n₀ + (j : ℤ) := by omega
      rw [hidx, laurentExpandπFun_coeff]
      have hge : n₀ ≤ n₀ + (j : ℤ) := by omega
      rw [if_pos hge]
      have hsub : (n₀ + (j : ℤ) - n₀).toNat = j := by omega
      rw [hsub]
    rw [hsum_eq, ← expandRem_eq_sub_sum]
    have hval := expandRem_val_le v hres hπ (val_le_exp_neg_baseOrd v x) (N - n₀).toNat
    have heq : -(n₀ + ((N - n₀).toNat : ℤ)) = -N := by omega
    rwa [heq] at hval

/-- Uniqueness of finite Laurent expansions modulo `v ≤ exp (-N)`. -/
lemma coeff_eq_zero_of_val_sum_le (v : CurveVal E)
    {π : E} (hπ : v.val π = WithZero.exp (-1 : ℤ))
    (c : ℤ → ℂ) (m N : ℤ)
    (hle : v.val (∑ k ∈ Finset.range (N - m).toNat, algebraMap ℂ E (c (m + k : ℤ)) * π ^ (m + k : ℤ)) ≤
      WithZero.exp (-N)) :
    ∀ k < (N - m).toNat, c (m + k : ℤ) = 0 := by
  by_contra h
  push Not at h
  let S : Finset ℕ := (Finset.range (N - m).toNat).filter fun k : ℕ => c (m + (k : ℤ)) ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨k, hk, hck⟩ := h
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hck⟩⟩
  let k₀ : ℕ := S.min' hS_ne
  have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_ne
  have hk₀_lt : k₀ < (N - m).toNat := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
  have hck₀ : c (m + k₀ : ℤ) ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hval_k₀ : v.val (algebraMap ℂ E (c (m + k₀ : ℤ)) * π ^ (m + k₀ : ℤ)) =
      WithZero.exp (-(m + k₀ : ℤ)) := by
    rw [map_mul, v.trivial_C _ hck₀, one_mul, val_zpow_uniformizer v hπ]
  have hrest : v.val (∑ k ∈ (Finset.range (N - m).toNat).erase k₀,
      algebraMap ℂ E (c (m + k : ℤ)) * π ^ (m + k : ℤ)) < WithZero.exp (-(m + k₀ : ℤ)) := by
    have hle_rest : v.val (∑ k ∈ (Finset.range (N - m).toNat).erase k₀,
        algebraMap ℂ E (c (m + k : ℤ)) * π ^ (m + k : ℤ)) ≤ WithZero.exp (-(m + (k₀ + 1 : ℕ) : ℤ)) := by
      refine v.val.map_sum_le fun k hk => ?_
      have hkne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hkr : k ∈ Finset.range (N - m).toNat := (Finset.mem_erase.mp hk).2
      by_cases hck : c (m + k : ℤ) = 0
      · simp [hck]
      · have hk_ge : k₀ ≤ k := Finset.min'_le S k (Finset.mem_filter.mpr ⟨hkr, hck⟩)
        rw [map_mul, v.trivial_C _ hck, one_mul, val_zpow_uniformizer v hπ, WithZero.exp_le_exp]
        omega
    refine lt_of_le_of_lt hle_rest ?_
    rw [WithZero.exp_lt_exp]; omega
  have hsplit : ∑ k ∈ Finset.range (N - m).toNat, algebraMap ℂ E (c (m + k : ℤ)) * π ^ (m + k : ℤ) =
      algebraMap ℂ E (c (m + k₀ : ℤ)) * π ^ (m + k₀ : ℤ) +
      ∑ k ∈ (Finset.range (N - m).toNat).erase k₀,
        algebraMap ℂ E (c (m + k : ℤ)) * π ^ (m + k : ℤ) :=
    (Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk₀_lt)).symm
  rw [hsplit] at hle
  rw [v.val.map_add_eq_of_lt_left (hval_k₀.symm ▸ hrest), hval_k₀, WithZero.exp_le_exp] at hle
  omega

/-- Helper: if `f : LaurentSeries ℂ` approximates `x ∈ E` in `π` at arbitrarily high order,
then `laurentExpandπFun x = f`. -/
lemma laurentExpandπFun_eq_of_approx (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    {π : E} (hπ : v.val π = WithZero.exp (-1 : ℤ)) (x : E) (f : LaurentSeries ℂ)
    (hf : ∀ n : ℤ, ∃ m N : ℤ, m ≤ baseOrd v x ∧ m ≤ n ∧ n < N ∧
      v.val (x - laurentTruncE π f m N) ≤ WithZero.exp (-N)) :
    laurentExpandπFun v hres π x = f := by
  ext n
  obtain ⟨m, N, hm, hmn, hnN, happrox_f⟩ := hf n
  have happrox_x := laurentExpandπFun_approx v hres hπ x m N hm (by omega)
  set A : E := laurentTruncE π (laurentExpandπFun v hres π x) m N
  set B : E := laurentTruncE π f m N
  have hsum_eq : (∑ k ∈ Finset.range (N - m).toNat,
      algebraMap ℂ E ((laurentExpandπFun v hres π x).coeff (m + k : ℤ) - f.coeff (m + k : ℤ)) *
        π ^ (m + k : ℤ)) = A - B := by
    simp only [A, B, laurentTruncE, map_sub, sub_mul, Finset.sum_sub_distrib]
  have hdiff : v.val (∑ k ∈ Finset.range (N - m).toNat,
      algebraMap ℂ E ((laurentExpandπFun v hres π x).coeff (m + k : ℤ) - f.coeff (m + k : ℤ)) *
        π ^ (m + k : ℤ)) ≤ WithZero.exp (-N) := by
    rw [hsum_eq, show A - B = (x - B) + (-(x - A)) by ring]
    refine le_trans (v.val.map_add _ _) (max_le happrox_f ?_)
    rw [v.val.map_neg]; exact happrox_x
  have hzero := coeff_eq_zero_of_val_sum_le v hπ
    (fun j => (laurentExpandπFun v hres π x).coeff j - f.coeff j) m N hdiff (n - m).toNat (by omega)
  have hnm : m + ((n - m).toNat : ℤ) = n := by omega
  rw [hnm] at hzero
  exact sub_eq_zero.mp hzero

private lemma laurentExpandπFun_single (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    {π : E} (hπ : v.val π = WithZero.exp (-1 : ℤ)) (k₀ : ℤ) (c : ℂ) :
    laurentExpandπFun v hres π (algebraMap ℂ E c * π ^ k₀) = HahnSeries.single k₀ c := by
  refine laurentExpandπFun_eq_of_approx v hres hπ _ _ fun n => ?_
  set m : ℤ := min (min (baseOrd v (algebraMap ℂ E c * π ^ k₀)) k₀) n
  set N : ℤ := max (n + 1) (k₀ + 1)
  refine ⟨m, N, le_trans (min_le_left _ _) (min_le_left _ _), min_le_right _ _, by omega, ?_⟩
  have htr : laurentTruncE π (HahnSeries.single k₀ c) m N = algebraMap ℂ E c * π ^ k₀ := by
    unfold laurentTruncE
    have hk : (k₀ - m).toNat ∈ Finset.range (N - m).toNat := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (k₀ - m).toNat]
    · have heq : m + ((k₀ - m).toNat : ℤ) = k₀ := by omega
      rw [heq, HahnSeries.coeff_single_same]
    · intro k _ hne
      have hne' : m + (k : ℤ) ≠ k₀ := by omega
      rw [HahnSeries.coeff_single_of_ne hne', map_zero, zero_mul]
    · intro h; exact absurd hk h
  rw [htr, sub_self, map_zero]
  exact zero_le

/-- The `ℂ`-algebra homomorphism `E →ₐ[ℂ] LaurentSeries ℂ` expanding in powers of a uniformizer `π`. -/
noncomputable def laurentExpandπ (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    {π : E} (hπ : v.val π = WithZero.exp (-1 : ℤ)) :
    E →ₐ[ℂ] LaurentSeries ℂ where
  toFun := laurentExpandπFun v hres π
  map_one' := by
    have h := laurentExpandπFun_single v hres hπ 0 1
    simpa [HahnSeries.single_zero_one] using h
  map_zero' := by
    have h := laurentExpandπFun_single v hres hπ 0 0
    simpa using h
  map_add' x y := by
    refine laurentExpandπFun_eq_of_approx v hres hπ (x + y)
      (laurentExpandπFun v hres π x + laurentExpandπFun v hres π y) fun n => ?_
    set N : ℤ := n + 1
    set m : ℤ := min (min (baseOrd v (x + y)) (min (baseOrd v x) (baseOrd v y))) n
    refine ⟨m, N, le_trans (min_le_left _ _) (min_le_left _ _), min_le_right _ _, by omega, ?_⟩
    have hx := laurentExpandπFun_approx v hres hπ x m N
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) (by omega)
    have hy := laurentExpandπFun_approx v hres hπ y m N
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) (by omega)
    have hsplit : (x + y) - laurentTruncE π (laurentExpandπFun v hres π x + laurentExpandπFun v hres π y) m N =
        (x - laurentTruncE π (laurentExpandπFun v hres π x) m N) +
        (y - laurentTruncE π (laurentExpandπFun v hres π y) m N) := by
      set A := laurentTruncE π (laurentExpandπFun v hres π x) m N
      set B := laurentTruncE π (laurentExpandπFun v hres π y) m N
      have hAB : laurentTruncE π (laurentExpandπFun v hres π x + laurentExpandπFun v hres π y) m N = A + B := by
        simp only [A, B, laurentTruncE, HahnSeries.coeff_add, map_add, add_mul, Finset.sum_add_distrib]
      rw [hAB]; ring
    rw [hsplit]
    exact le_trans (v.val.map_add _ _) (max_le hx hy)
  map_mul' x y := by
    ext n
    set fx := laurentExpandπFun v hres π x
    set fy := laurentExpandπFun v hres π y
    set fxy := laurentExpandπFun v hres π (x * y)
    set mx := baseOrd v x
    set my := baseOrd v y
    set N : ℤ := n + 1
    set Nx : ℤ := max (N - my) mx
    set Ny : ℤ := max (N - mx) my
    set m : ℤ := min (min (baseOrd v (x * y)) (mx + my)) n
    have hπ0 : π ≠ 0 := by
      intro h0; rw [h0, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
    set Qx := laurentTruncE π fx mx Nx
    set Qy := laurentTruncE π fy my Ny
    set Px := laurentTruncL fx mx Nx
    set Py := laurentTruncL fy my Ny
    have hrx : v.val (x - Qx) ≤ WithZero.exp (-Nx) :=
      laurentExpandπFun_approx v hres hπ x mx Nx le_rfl (le_max_right _ _)
    have hry : v.val (y - Qy) ≤ WithZero.exp (-Ny) :=
      laurentExpandπFun_approx v hres hπ y my Ny le_rfl (le_max_right _ _)
    have hQx_le : v.val Qx ≤ WithZero.exp (-mx) := by
      unfold Qx laurentTruncE
      refine v.val.map_sum_le fun k _ => ?_
      by_cases hc : fx.coeff (mx + k : ℤ) = 0
      · simp [hc]
      · rw [map_mul, v.trivial_C _ hc, one_mul, val_zpow_uniformizer v hπ, WithZero.exp_le_exp]
        omega
    have hQy_le : v.val Qy ≤ WithZero.exp (-my) := by
      unfold Qy laurentTruncE
      refine v.val.map_sum_le fun k _ => ?_
      by_cases hc : fy.coeff (my + k : ℤ) = 0
      · simp [hc]
      · rw [map_mul, v.trivial_C _ hc, one_mul, val_zpow_uniformizer v hπ, WithZero.exp_le_exp]
        omega
    have hmul_E : v.val (x * y - Qx * Qy) ≤ WithZero.exp (-N) := by
      have hid : x * y - Qx * Qy = (x - Qx) * (y - Qy) + Qx * (y - Qy) + (x - Qx) * Qy := by ring
      rw [hid]
      refine le_trans (v.val.map_add _ _) (max_le (le_trans (v.val.map_add _ _) (max_le ?_ ?_)) ?_)
      · rw [map_mul]
        calc
          v.val (x - Qx) * v.val (y - Qy) ≤ WithZero.exp (-Nx) * WithZero.exp (-Ny) :=
            mul_le_mul' hrx hry
          _ = WithZero.exp (-(Nx + Ny)) := by rw [← WithZero.exp_add]; congr 1; ring
          _ ≤ WithZero.exp (-N) := by rw [WithZero.exp_le_exp]; omega
      · rw [map_mul]
        calc
          v.val Qx * v.val (y - Qy) ≤ WithZero.exp (-mx) * WithZero.exp (-Ny) :=
            mul_le_mul' hQx_le hry
          _ = WithZero.exp (-(mx + Ny)) := by rw [← WithZero.exp_add]; congr 1; ring
          _ ≤ WithZero.exp (-N) := by rw [WithZero.exp_le_exp]; omega
      · rw [map_mul]
        calc
          v.val (x - Qx) * v.val Qy ≤ WithZero.exp (-Nx) * WithZero.exp (-my) :=
            mul_le_mul' hrx hQy_le
          _ = WithZero.exp (-(Nx + my)) := by rw [← WithZero.exp_add]; congr 1; ring
          _ ≤ WithZero.exp (-N) := by rw [WithZero.exp_le_exp]; omega
    have hcoeff_PxPy : ∀ r : ℤ, (Px * Py).coeff r =
        ∑ a ∈ Finset.range (Nx - mx).toNat, ∑ b ∈ Finset.range (Ny - my).toNat,
          if (mx + a : ℤ) + (my + b : ℤ) = r then fx.coeff (mx + a : ℤ) * fy.coeff (my + b : ℤ) else 0 := by
      intro r
      unfold Px Py laurentTruncL
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, HahnSeries.single_mul_single, HahnSeries.coeff_sum,
        HahnSeries.coeff_single, eq_comm (a := r)]
    have hQxQy_approx : v.val (Qx * Qy - laurentTruncE π (Px * Py) m N) ≤ WithZero.exp (-N) := by
      have hQxQy_eq : Qx * Qy = ∑ a ∈ Finset.range (Nx - mx).toNat, ∑ b ∈ Finset.range (Ny - my).toNat,
          algebraMap ℂ E (fx.coeff (mx + a : ℤ) * fy.coeff (my + b : ℤ)) *
            π ^ ((mx + a : ℤ) + (my + b : ℤ)) := by
        unfold Qx Qy laurentTruncE
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul, mul_mul_mul_comm, ← zpow_add₀ hπ0]
      have htrunc_eq : laurentTruncE π (Px * Py) m N =
          ∑ a ∈ Finset.range (Nx - mx).toNat, ∑ b ∈ Finset.range (Ny - my).toNat,
            if (mx + a : ℤ) + (my + b : ℤ) < N then
              algebraMap ℂ E (fx.coeff (mx + a : ℤ) * fy.coeff (my + b : ℤ)) *
                π ^ ((mx + a : ℤ) + (my + b : ℤ))
            else 0 := by
        unfold laurentTruncE
        simp_rw [hcoeff_PxPy, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        set s : ℤ := (mx + a : ℤ) + (my + b : ℤ)
        by_cases hsN : s < N
        · rw [if_pos hsN]
          have hge : m ≤ s := by omega
          have hk_mem : (s - m).toNat ∈ Finset.range (N - m).toNat := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (s - m).toNat]
          · have heq : m + ((s - m).toNat : ℤ) = s := by omega
            rw [heq, if_pos rfl]
          · intro k _ hkne
            have hne : s ≠ m + (k : ℤ) := by omega
            rw [if_neg hne, map_zero, zero_mul]
          · intro h; exact absurd hk_mem h
        · rw [if_neg hsN]
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hne : s ≠ m + (k : ℤ) := by omega
          rw [if_neg hne, map_zero, zero_mul]
      rw [hQxQy_eq, htrunc_eq, ← Finset.sum_sub_distrib]
      refine v.val.map_sum_le fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine v.val.map_sum_le fun b _ => ?_
      split_ifs with hsN
      · rw [sub_self, map_zero]; exact zero_le
      · rw [sub_zero]
        by_cases hc : fx.coeff (mx + a : ℤ) * fy.coeff (my + b : ℤ) = 0
        · simp [hc]
        · rw [map_mul, v.trivial_C _ hc, one_mul, val_zpow_uniformizer v hπ, WithZero.exp_le_exp]
          omega
    have hfxy_approx := laurentExpandπFun_approx v hres hπ (x * y) m N
      (le_trans (min_le_left _ _) (min_le_left _ _)) (by omega)
    have hdiff_E : v.val (∑ k ∈ Finset.range (N - m).toNat,
        algebraMap ℂ E (fxy.coeff (m + k : ℤ) - (Px * Py).coeff (m + k : ℤ)) * π ^ (m + k : ℤ)) ≤
        WithZero.exp (-N) := by
      set A := laurentTruncE π fxy m N
      set B := laurentTruncE π (Px * Py) m N
      have hsum_eq : (∑ k ∈ Finset.range (N - m).toNat,
          algebraMap ℂ E (fxy.coeff (m + k : ℤ) - (Px * Py).coeff (m + k : ℤ)) * π ^ (m + k : ℤ)) =
          A - B := by
        simp only [A, B, laurentTruncE, map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hsum_eq, show A - B = (x * y - Qx * Qy) + (Qx * Qy - B) + (-(x * y - A)) by ring]
      refine le_trans (v.val.map_add _ _) (max_le (le_trans (v.val.map_add _ _) (max_le hmul_E hQxQy_approx)) ?_)
      rw [v.val.map_neg]; exact hfxy_approx
    have hzero := coeff_eq_zero_of_val_sum_le v hπ
      (fun j => fxy.coeff j - (Px * Py).coeff j) m N hdiff_E (n - m).toNat (by omega)
    have hnm : m + ((n - m).toNat : ℤ) = n := by omega
    rw [hnm] at hzero
    have hfxy_eq_PxPy : fxy.coeff n = (Px * Py).coeff n := sub_eq_zero.mp hzero
    have hval_fx : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) fx ≤
        WithZero.exp (-mx) := by
      rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
      intro j hj; exact laurentExpandπFun_coeff_lt v hres π x hj
    have hval_fy : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) fy ≤
        WithZero.exp (-my) := by
      rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
      intro j hj; exact laurentExpandπFun_coeff_lt v hres π y hj
    have hval_sub_x : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (fx - Px) ≤
        WithZero.exp (-Nx) := by
      rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
      intro j hj
      rw [HahnSeries.coeff_sub]
      by_cases hjmx : j < mx
      · rw [laurentExpandπFun_coeff_lt v hres π x hjmx]
        have hPx0 : Px.coeff j = 0 := by
          unfold Px laurentTruncL
          rw [HahnSeries.coeff_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [HahnSeries.coeff_single_of_ne (by omega)]
        rw [hPx0, sub_zero]
      · push Not at hjmx
        have hPxj : Px.coeff j = fx.coeff j := by
          unfold Px laurentTruncL
          rw [HahnSeries.coeff_sum]
          have hk : (j - mx).toNat ∈ Finset.range (Nx - mx).toNat := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (j - mx).toNat]
          · have heq : mx + ((j - mx).toNat : ℤ) = j := by omega
            rw [heq, HahnSeries.coeff_single_same]
          · intro k _ hkne; rw [HahnSeries.coeff_single_of_ne (by omega)]
          · intro h; exact absurd hk h
        rw [hPxj, sub_self]
    have hval_sub_y : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (fy - Py) ≤
        WithZero.exp (-Ny) := by
      rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
      intro j hj
      rw [HahnSeries.coeff_sub]
      by_cases hjmy : j < my
      · rw [laurentExpandπFun_coeff_lt v hres π y hjmy]
        have hPy0 : Py.coeff j = 0 := by
          unfold Py laurentTruncL
          rw [HahnSeries.coeff_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [HahnSeries.coeff_single_of_ne (by omega)]
        rw [hPy0, sub_zero]
      · push Not at hjmy
        have hPyj : Py.coeff j = fy.coeff j := by
          unfold Py laurentTruncL
          rw [HahnSeries.coeff_sum]
          have hk : (j - my).toNat ∈ Finset.range (Ny - my).toNat := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (j - my).toNat]
          · have heq : my + ((j - my).toNat : ℤ) = j := by omega
            rw [heq, HahnSeries.coeff_single_same]
          · intro k _ hkne; rw [HahnSeries.coeff_single_of_ne (by omega)]
          · intro h; exact absurd hk h
        rw [hPyj, sub_self]
    have hval_Px : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) Px ≤
        WithZero.exp (-mx) := by
      have : Px = fx - (fx - Px) := by ring
      rw [this]
      refine le_trans (Valued.v.map_sub _ _) (max_le hval_fx ?_)
      exact le_trans hval_sub_x (by rw [WithZero.exp_le_exp]; omega)
    have hval_mul_diff : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
        (fx * fy - Px * Py) ≤ WithZero.exp (-N) := by
      have hid : fx * fy - Px * Py = (fx - Px) * fy + Px * (fy - Py) := by ring
      rw [hid]
      refine le_trans (Valued.v.map_add _ _) (max_le ?_ ?_)
      · rw [map_mul]
        calc
          Valued.v (fx - Px) * Valued.v fy ≤ WithZero.exp (-Nx) * WithZero.exp (-my) :=
            mul_le_mul' hval_sub_x hval_fy
          _ = WithZero.exp (-(Nx + my)) := by rw [← WithZero.exp_add]; congr 1; ring
          _ ≤ WithZero.exp (-N) := by rw [WithZero.exp_le_exp]; omega
      · rw [map_mul]
        calc
          Valued.v Px * Valued.v (fy - Py) ≤ WithZero.exp (-mx) * WithZero.exp (-Ny) :=
            mul_le_mul' hval_Px hval_sub_y
          _ = WithZero.exp (-(mx + Ny)) := by rw [← WithZero.exp_add]; congr 1; ring
          _ ≤ WithZero.exp (-N) := by rw [WithZero.exp_le_exp]; omega
    have hcoeff_eq := LaurentSeries.coeff_zero_of_lt_valuation ℂ hval_mul_diff (n := n) (by omega)
    rw [HahnSeries.coeff_sub] at hcoeff_eq
    exact hfxy_eq_PxPy.trans (sub_eq_zero.mp hcoeff_eq).symm
  commutes' c := by
    have h := laurentExpandπFun_single v hres hπ 0 c
    simpa [LaurentSeries.algebraMap_apply, HahnSeries.C_apply] using h

lemma laurentExpandπ_uniformizer (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    {π : E} (hπ : v.val π = WithZero.exp (-1 : ℤ)) :
    laurentExpandπ v hres hπ π = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
  have h := laurentExpandπFun_single v hres hπ 1 1
  simpa [laurentExpandπ] using h

lemma laurentExpandπ_valuation (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    {π : E} (hπ : v.val π = WithZero.exp (-1 : ℤ)) (x : E) :
    (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      (laurentExpandπ v hres hπ x) = v.val x := by
  by_cases hx : x = 0
  · subst hx; simp
  · set n₀ := baseOrd v x
    have hvx : v.val x = WithZero.exp (-n₀) := by
      simp only [n₀, baseOrd, hx, ↓reduceIte, neg_neg]
      exact v.val_eq_exp_log hx
    have hle : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
        (laurentExpandπ v hres hπ x) ≤ WithZero.exp (-n₀) := by
      rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
      intro j hj
      exact laurentExpandπFun_coeff_lt v hres π x hj
    have hne : (laurentExpandπ v hres hπ x).coeff n₀ ≠ 0 := by
      intro h0
      have happ := laurentExpandπFun_approx v hres hπ x n₀ (n₀ + 1) le_rfl (by omega)
      have htr : laurentTruncE π (laurentExpandπFun v hres π x) n₀ (n₀ + 1) = 0 := by
        unfold laurentTruncE
        have h1 : (n₀ + 1 - n₀).toNat = 1 := by omega
        rw [h1, Finset.sum_range_one]
        change algebraMap ℂ E ((laurentExpandπ v hres hπ x).coeff (n₀ + (0 : ℕ) : ℤ)) * _ = 0
        simp [h0]
      rw [htr, sub_zero, hvx, WithZero.exp_le_exp] at happ
      omega
    have hge : WithZero.exp (-n₀) ≤ (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
        (laurentExpandπ v hres hπ x) := by
      by_contra hlt
      push Not at hlt
      have hle' : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
          (laurentExpandπ v hres hπ x) ≤ WithZero.exp (-(n₀ + 1)) := by
        by_cases hfx0 : laurentExpandπ v hres hπ x = 0
        · rw [hfx0, map_zero]; exact zero_le
        · have hvne : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
              (laurentExpandπ v hres hπ x) ≠ 0 := by
            intro h0; exact hfx0 (Valued.v.zero_iff.mp h0)
          rw [← WithZero.exp_log hvne, WithZero.exp_lt_exp] at hlt
          rw [← WithZero.exp_log hvne, WithZero.exp_le_exp]
          omega
      exact hne (LaurentSeries.coeff_zero_of_lt_valuation ℂ hle' (by omega))
    rw [hvx]
    exact le_antisymm hle hge

/-- **Uniqueness lemma:** Any two valuation-preserving `ℂ`-algebra homomorphisms
`E →ₐ[ℂ] LaurentSeries ℂ` agreeing on a uniformizer `π` are identical! -/
theorem laurentExpand_eq_of_uniformizer (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    {π : E} (hπ : v.val π = WithZero.exp (-1 : ℤ))
    (Φ₁ Φ₂ : E →ₐ[ℂ] LaurentSeries ℂ)
    (hval₁ : ∀ x : E, (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (Φ₁ x) = v.val x)
    (hval₂ : ∀ x : E, (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (Φ₂ x) = v.val x)
    (hπ_eq : Φ₁ π = Φ₂ π) :
    Φ₁ = Φ₂ := by
  ext x n
  set N : ℤ := n + 1
  set m : ℤ := min (baseOrd v x) n
  set P := laurentTruncE π (laurentExpandπFun v hres π x) m N
  have happrox := laurentExpandπFun_approx v hres hπ x m N (min_le_left _ _) (by omega)
  have hP_eq : Φ₁ P = Φ₂ P := by
    unfold P laurentTruncE
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, Φ₁.commutes, Φ₂.commutes, map_zpow₀, map_zpow₀, hπ_eq]
  have h1 : (Φ₁ (x - P)).coeff n = 0 :=
    LaurentSeries.coeff_zero_of_lt_valuation ℂ (by rw [hval₁]; exact happrox) (by omega)
  have h2 : (Φ₂ (x - P)).coeff n = 0 :=
    LaurentSeries.coeff_zero_of_lt_valuation ℂ (by rw [hval₂]; exact happrox) (by omega)
  rw [map_sub, HahnSeries.coeff_sub] at h1 h2
  have h1' : (Φ₁ x).coeff n = (Φ₁ P).coeff n := sub_eq_zero.mp h1
  have h2' : (Φ₂ x).coeff n = (Φ₂ P).coeff n := sub_eq_zero.mp h2
  rw [h1', h2', hP_eq]

/-! #### Laurent series substitution `laurentSubst` and recursive `d`-th roots -/

lemma valuation_powerSeries_of_order_one {F : PowerSeries ℂ}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : PowerSeries.coeff 1 F ≠ 0) :
    (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (F : LaurentSeries ℂ) =
      WithZero.exp (-1 : ℤ) := by
  have hle : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (F : LaurentSeries ℂ) ≤
      WithZero.exp (-1 : ℤ) := by
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    rw [PowerSeries.coeff_coe]
    split_ifs with hlt
    · rfl
    · have hn0 : n = 0 := by omega
      subst hn0; simpa using hF0
  have hge : WithZero.exp (-1 : ℤ) ≤
      (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (F : LaurentSeries ℂ) := by
    by_contra hlt
    push Not at hlt
    have hle2 : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (F : LaurentSeries ℂ) ≤
        WithZero.exp (-2 : ℤ) := by
      by_cases h0 : (F : LaurentSeries ℂ) = 0
      · rw [h0, map_zero]; exact zero_le
      · have hvne : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (F : LaurentSeries ℂ) ≠ 0 := by
          intro h; exact h0 (Valued.v.zero_iff.mp h)
        rw [← WithZero.exp_log hvne, WithZero.exp_lt_exp] at hlt
        rw [← WithZero.exp_log hvne, WithZero.exp_le_exp]
        omega
    have hc1 := LaurentSeries.coeff_zero_of_lt_valuation ℂ hle2 (n := 1) (by omega)
    rw [PowerSeries.coeff_coe] at hc1
    exact hF1 (by simpa using hc1)
  exact le_antisymm hle hge

lemma valuation_powerSeries_unit {u : PowerSeries ℂ} (hu : PowerSeries.constantCoeff u ≠ 0) :
    (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (u : LaurentSeries ℂ) = 1 := by
  have hle : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (u : LaurentSeries ℂ) ≤ 1 := by
    rw [LaurentSeries.val_le_one_iff_eq_coe]; exact ⟨u, rfl⟩
  have hge : 1 ≤ (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (u : LaurentSeries ℂ) := by
    by_contra hlt
    push Not at hlt
    have hle1 : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (u : LaurentSeries ℂ) ≤
        WithZero.exp (-1 : ℤ) := by
      by_cases h0 : (u : LaurentSeries ℂ) = 0
      · rw [h0, map_zero]; exact zero_le
      · have hvne : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (u : LaurentSeries ℂ) ≠ 0 := by
          intro h; exact h0 (Valued.v.zero_iff.mp h)
        rw [← WithZero.exp_log hvne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
        rw [← WithZero.exp_log hvne, WithZero.exp_le_exp]
        omega
    have hc0 := LaurentSeries.coeff_zero_of_lt_valuation ℂ hle1 (n := 0) (by omega)
    rw [PowerSeries.coeff_coe] at hc0
    exact hu (by simpa using hc0)
  exact le_antisymm hle hge

lemma valuation_laurentSeries_eq_exp_neg_order {g : LaurentSeries ℂ} (hg : g ≠ 0) :
    (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) g =
      WithZero.exp (-g.order) := by
  have hu : PowerSeries.constantCoeff g.powerSeriesPart ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hg
  conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart g]
  rw [map_mul, LaurentSeries.valuation_single_zpow, valuation_powerSeries_unit hu, mul_one]

/-- Substitution `g(X) ↦ g(F(X))` as a `ℂ`-algebra homomorphism on `LaurentSeries ℂ`
for any `F : PowerSeries ℂ` of order 1 (`coeff 0 F = 0`, `coeff 1 F ≠ 0`). -/
noncomputable def laurentSubstFun (F : PowerSeries ℂ) (g : LaurentSeries ℂ) : LaurentSeries ℂ :=
  (F : LaurentSeries ℂ) ^ g.order * ((PowerSeries.subst F g.powerSeriesPart : PowerSeries ℂ) : LaurentSeries ℂ)

lemma laurentSubstFun_single_mul_coe {F : PowerSeries ℂ}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : PowerSeries.coeff 1 F ≠ 0)
    (m : ℤ) (p : PowerSeries ℂ) :
    laurentSubstFun F (HahnSeries.single m (1 : ℂ) * (p : LaurentSeries ℂ)) =
      (F : LaurentSeries ℂ) ^ m * ((PowerSeries.subst F p : PowerSeries ℂ) : LaurentSeries ℂ) := by
  have hF_subst : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero hF0
  have hFL_ne : (F : LaurentSeries ℂ) ≠ 0 := by
    intro h0
    have hv := valuation_powerSeries_of_order_one hF0 hF1
    rw [h0, map_zero] at hv
    exact WithZero.zero_ne_coe hv
  by_cases hp : p = 0
  · subst hp
    have hs0 : PowerSeries.subst F (0 : PowerSeries ℂ) = 0 := by
      rw [← PowerSeries.coe_substAlgHom hF_subst, map_zero]
    simp [laurentSubstFun, hs0]
  · set k : ℕ := p.order.toNat
    obtain ⟨q, hq⟩ := PowerSeries.X_pow_order_dvd (φ := p)
    have hp_ord : p.order = (k : ENat) :=
      (ENat.natCast_toNat (PowerSeries.order_eq_top.not.mpr hp)).symm
    have hq0 : PowerSeries.constantCoeff q ≠ 0 := by
      intro h0
      have hpk : PowerSeries.coeff k p ≠ 0 := (PowerSeries.order_eq_nat.mp hp_ord).1
      have : PowerSeries.coeff k p = PowerSeries.constantCoeff q := by
        rw [hq, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
          PowerSeries.coeff_zero_eq_constantCoeff]
      exact hpk (this.trans h0)
    set g : LaurentSeries ℂ := HahnSeries.single m (1 : ℂ) * (p : LaurentSeries ℂ)
    have hg_eq : g = HahnSeries.single (m + k : ℤ) (1 : ℂ) * (q : LaurentSeries ℂ) := by
      dsimp [g]
      rw [hq, PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X,
        HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow, ← mul_assoc,
        HahnSeries.single_mul_single, one_mul]
    have hg_ne : g ≠ 0 := by
      rw [hg_eq]
      refine mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) ?_
      intro hqL0
      have hv := valuation_powerSeries_unit hq0
      rw [hqL0, map_zero] at hv
      exact WithZero.zero_ne_coe hv
    have hg_ord : g.order = m + (k : ℤ) := by
      have hv1 := valuation_laurentSeries_eq_exp_neg_order hg_ne
      have hv2 : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) g =
          WithZero.exp (-(m + k : ℤ)) := by
        rw [hg_eq, map_mul, LaurentSeries.valuation_single_zpow, valuation_powerSeries_unit hq0, mul_one]
      rw [hv1] at hv2
      have := WithZero.exp_injective hv2
      omega
    have hg_psp : g.powerSeriesPart = q := by
      have h1 : (g.powerSeriesPart : LaurentSeries ℂ) = (q : LaurentSeries ℂ) := by
        have hmul := LaurentSeries.single_order_mul_powerSeriesPart g
        rw [hg_ord] at hmul
        have heq : HahnSeries.single (m + k : ℤ) (1 : ℂ) * (g.powerSeriesPart : LaurentSeries ℂ) =
            HahnSeries.single (m + k : ℤ) (1 : ℂ) * (q : LaurentSeries ℂ) := hmul.trans hg_eq
        exact mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) heq
      exact HahnSeries.ofPowerSeries_injective h1
    unfold laurentSubstFun
    rw [hg_ord, hg_psp, hq, PowerSeries.subst_mul hF_subst, PowerSeries.subst_pow hF_subst,
      PowerSeries.subst_X hF_subst, PowerSeries.coe_mul, PowerSeries.coe_pow,
      zpow_add₀ hFL_ne, zpow_natCast, mul_assoc]

/-- `laurentSubst` as a `ℂ`-algebra homomorphism `LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ`. -/
noncomputable def laurentSubst {F : PowerSeries ℂ}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : PowerSeries.coeff 1 F ≠ 0) :
    LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ := by
  have hF_subst : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero hF0
  have hrep : ∀ (g₁ g₂ : LaurentSeries ℂ), ∃ (m : ℤ) (p₁ p₂ : PowerSeries ℂ),
      g₁ = HahnSeries.single m 1 * (p₁ : LaurentSeries ℂ) ∧
      g₂ = HahnSeries.single m 1 * (p₂ : LaurentSeries ℂ) := by
    intro g₁ g₂
    set m : ℤ := min g₁.order g₂.order
    refine ⟨m, PowerSeries.X ^ (g₁.order - m).toNat * g₁.powerSeriesPart,
      PowerSeries.X ^ (g₂.order - m).toNat * g₂.powerSeriesPart, ?_, ?_⟩
    · rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X,
        HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow, ← mul_assoc,
        HahnSeries.single_mul_single, one_mul,
        show m + ((g₁.order - m).toNat : ℤ) = g₁.order by omega,
        LaurentSeries.single_order_mul_powerSeriesPart]
    · rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X,
        HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow, ← mul_assoc,
        HahnSeries.single_mul_single, one_mul,
        show m + ((g₂.order - m).toNat : ℤ) = g₂.order by omega,
        LaurentSeries.single_order_mul_powerSeriesPart]
  refine
    { toFun := laurentSubstFun F
      map_one' := by
        have h := laurentSubstFun_single_mul_coe hF0 hF1 0 1
        have hs1 : PowerSeries.subst F (1 : PowerSeries ℂ) = 1 := by
          rw [← PowerSeries.coe_substAlgHom hF_subst, map_one]
        simpa [hs1] using h
      map_zero' := by
        have hs0 : PowerSeries.subst F (0 : PowerSeries ℂ) = 0 := by
          rw [← PowerSeries.coe_substAlgHom hF_subst, map_zero]
        simp [laurentSubstFun, hs0]
      map_add' := fun g₁ g₂ => by
        obtain ⟨m, p₁, p₂, rfl, rfl⟩ := hrep g₁ g₂
        rw [← mul_add, ← PowerSeries.coe_add,
          laurentSubstFun_single_mul_coe hF0 hF1,
          laurentSubstFun_single_mul_coe hF0 hF1,
          laurentSubstFun_single_mul_coe hF0 hF1,
          PowerSeries.subst_add hF_subst, PowerSeries.coe_add, mul_add]
      map_mul' := fun g₁ g₂ => by
        obtain ⟨m, p₁, p₂, rfl, rfl⟩ := hrep g₁ g₂
        have hmul : (HahnSeries.single m (1 : ℂ) * (p₁ : LaurentSeries ℂ)) *
            (HahnSeries.single m (1 : ℂ) * (p₂ : LaurentSeries ℂ)) =
            HahnSeries.single (m + m) (1 : ℂ) * ((p₁ * p₂ : PowerSeries ℂ) : LaurentSeries ℂ) := by
          have hsm : HahnSeries.single m (1 : ℂ) * HahnSeries.single m (1 : ℂ) =
              HahnSeries.single (m + m) (1 : ℂ) := by
            rw [HahnSeries.single_mul_single, mul_one]
          rw [PowerSeries.coe_mul, ← hsm]
          ring
        rw [hmul, laurentSubstFun_single_mul_coe hF0 hF1,
          laurentSubstFun_single_mul_coe hF0 hF1,
          laurentSubstFun_single_mul_coe hF0 hF1,
          PowerSeries.subst_mul hF_subst, PowerSeries.coe_mul]
        have hFL_ne : (F : LaurentSeries ℂ) ≠ 0 := by
          intro h0
          have hv := valuation_powerSeries_of_order_one hF0 hF1
          rw [h0, map_zero] at hv
          exact WithZero.zero_ne_coe hv
        rw [zpow_add₀ hFL_ne]; ring
      commutes' := fun c => by
        have h := laurentSubstFun_single_mul_coe hF0 hF1 0 (PowerSeries.C c)
        rw [PowerSeries.coe_C, HahnSeries.single_zero_one, one_mul, zpow_zero, one_mul,
          PowerSeries.subst_C] at h
        change laurentSubstFun F (HahnSeries.C c) =
          (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.C c) at h
        rw [PowerSeries.coe_C] at h
        simpa [LaurentSeries.algebraMap_apply] using h }

lemma laurentSubst_coe {F : PowerSeries ℂ}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : PowerSeries.coeff 1 F ≠ 0)
    (p : PowerSeries ℂ) :
    laurentSubst hF0 hF1 (p : LaurentSeries ℂ) = ((PowerSeries.subst F p : PowerSeries ℂ) : LaurentSeries ℂ) := by
  have h := laurentSubstFun_single_mul_coe hF0 hF1 0 p
  simpa [laurentSubst, HahnSeries.single_zero_one] using h

lemma laurentSubst_single_one {F : PowerSeries ℂ}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : PowerSeries.coeff 1 F ≠ 0) :
    laurentSubst hF0 hF1 (HahnSeries.single (1 : ℤ) (1 : ℂ)) = (F : LaurentSeries ℂ) := by
  rw [← PowerSeries.coe_X, laurentSubst_coe,
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hF0)]

lemma laurentSubst_valuation {F : PowerSeries ℂ}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : PowerSeries.coeff 1 F ≠ 0)
    (g : LaurentSeries ℂ) :
    (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (laurentSubst hF0 hF1 g) =
      Valued.v g := by
  by_cases hg : g = 0
  · subst hg; simp
  · change (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      ((F : LaurentSeries ℂ) ^ g.order *
        ((PowerSeries.subst F g.powerSeriesPart : PowerSeries ℂ) : LaurentSeries ℂ)) = Valued.v g
    rw [map_mul, map_zpow₀, valuation_powerSeries_of_order_one hF0 hF1]
    have hu0 : PowerSeries.constantCoeff g.powerSeriesPart ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, LaurentSeries.powerSeriesPart_coeff,
        Nat.cast_zero, add_zero]
      exact HahnSeries.coeff_order_eq_zero.not.mpr hg
    have hsubst_const : PowerSeries.constantCoeff (PowerSeries.subst F g.powerSeriesPart) =
        PowerSeries.constantCoeff g.powerSeriesPart := by
      have hF_subst := PowerSeries.HasSubst.of_constantCoeff_zero hF0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hF_subst]
      rw [finsum_eq_single _ 0]
      · simp
      · intro d hd
        have hd0 : 0 < d := Nat.pos_of_ne_zero hd
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hF0, zero_pow hd0.ne', smul_zero]
    rw [valuation_powerSeries_unit (hsubst_const.symm ▸ hu0), mul_one,
      valuation_laurentSeries_eq_exp_neg_order hg]
    cases g.order with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, ← WithZero.exp_nsmul]; simp
    | negSucc n =>
      rw [zpow_negSucc, ← WithZero.exp_nsmul]
      change (WithZero.exp (((n + 1 : ℕ) • (-1 : ℤ))))⁻¹ = WithZero.exp (-Int.negSucc n)
      rw [← WithZero.exp_neg]; congr 1
      simp only [nsmul_eq_mul, mul_neg, mul_one, neg_neg, Int.negSucc_eq]; omega

/-- Coefficients of the recursive `d`-th root of a unit power series `u` with `constantCoeff u = 1`. -/
private noncomputable def psRootCoeff (u : PowerSeries ℂ) (d : ℕ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
    let Pn : Polynomial ℂ :=
      ∑ j : Fin (n + 1), Polynomial.C (psRootCoeff u d j.1) * Polynomial.X ^ j.1
    (PowerSeries.coeff (n + 1) u - (Pn ^ d).coeff (n + 1)) / (d : ℂ)

/-- Recursive `d`-th root in `PowerSeries ℂ` for any unit power series with constant term `1`. -/
lemma exists_powerSeries_root (u : PowerSeries ℂ) (hu : PowerSeries.constantCoeff u = 1)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ r : PowerSeries ℂ, PowerSeries.constantCoeff r = 1 ∧ r ^ d = u := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let rCoeff := psRootCoeff u d
  have hr0 : rCoeff 0 = 1 := by simp [rCoeff, psRootCoeff]
  let P (n : ℕ) : Polynomial ℂ :=
    ∑ j ∈ Finset.range (n + 1), Polynomial.C (rCoeff j) * Polynomial.X ^ j
  have hr_succ : ∀ n : ℕ,
      rCoeff (n + 1) = (PowerSeries.coeff (n + 1) u - ((P n) ^ d).coeff (n + 1)) / (d : ℂ) := by
    intro n
    dsimp [rCoeff, P]
    rw [psRootCoeff]
    simp only []
    rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (psRootCoeff u d j) * Polynomial.X ^ j) (n + 1)]
  let r : PowerSeries ℂ := PowerSeries.mk rCoeff
  have hr_const : PowerSeries.constantCoeff r = 1 := by
    simp [r, PowerSeries.constantCoeff_mk, hr0]
  refine ⟨r, hr_const, ?_⟩
  have hP_coeff : ∀ n m : ℕ, m ≤ n → (P n).coeff m = rCoeff m := by
    intro n m hmn
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
      show m < n + 1 by omega, ↓reduceIte]
  have hP_const : ∀ n : ℕ, (P n).coeff 0 = 1 := fun n => by rw [hP_coeff n 0 (Nat.zero_le n), hr0]
  have hpow_agree : ∀ (n : ℕ) (f g : PowerSeries ℂ) (k : ℕ),
      (∀ j ≤ n, PowerSeries.coeff j f = PowerSeries.coeff j g) →
      ∀ j ≤ n, PowerSeries.coeff j (f ^ k) = PowerSeries.coeff j (g ^ k) := by
    intro n f g k hfg
    induction k with
    | zero => intro j _; simp
    | succ k ih =>
      intro j hj
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a (f ^ k) * PowerSeries.coeff b f),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a (g ^ k) * PowerSeries.coeff b g)]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [ih a (by omega), hfg (j - a) (by omega)]
  have hcoeff_r_pow : ∀ n : ℕ, PowerSeries.coeff n (r ^ d) = ((P n) ^ d).coeff n := by
    intro n
    have h1 := hpow_agree n r (P n : PowerSeries ℂ) d (fun j hj => by
      simp [r, hP_coeff n j hj]) n le_rfl
    rw [h1, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  ext n
  rw [hcoeff_r_pow n]
  cases n with
  | zero =>
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
      hP_const 0, one_pow, PowerSeries.coeff_zero_eq_constantCoeff, hu]
  | succ n =>
    have hP_step : P (n + 1) = P n + Polynomial.C (rCoeff (n + 1)) * Polynomial.X ^ (n + 1) := by
      simp [P, Finset.sum_range_succ]
    rw [hP_step, add_pow, Polynomial.finsetSum_coeff]
    have hsplit : ∑ m ∈ Finset.range (d + 1),
        (P n ^ m * (Polynomial.C (rCoeff (n + 1)) * Polynomial.X ^ (n + 1)) ^ (d - m) *
          ((d.choose m : ℕ) : Polynomial ℂ)).coeff (n + 1) =
        (P n ^ d).coeff (n + 1) +
        ((P n ^ (d - 1) * (Polynomial.C (rCoeff (n + 1)) * Polynomial.X ^ (n + 1)) *
          ((d.choose (d - 1) : ℕ) : Polynomial ℂ)).coeff (n + 1)) := by
      have hd_mem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
      have hd1_mem : d - 1 ∈ (Finset.range (d + 1)).erase d :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hd_mem, ← Finset.add_sum_erase _ _ hd1_mem]
      have hrest : ∑ m ∈ ((Finset.range (d + 1)).erase d).erase (d - 1),
          (P n ^ m * (Polynomial.C (rCoeff (n + 1)) * Polynomial.X ^ (n + 1)) ^ (d - m) *
            ((d.choose m : ℕ) : Polynomial ℂ)).coeff (n + 1) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm1 : m ≠ d - 1 := (Finset.mem_erase.mp hm).1
        have hm2 : m ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hmr : m < d + 1 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
        have hdm : 2 ≤ d - m := by omega
        have hmul_pow : (Polynomial.C (rCoeff (n + 1)) * Polynomial.X ^ (n + 1)) ^ (d - m) =
            Polynomial.C (rCoeff (n + 1) ^ (d - m)) * Polynomial.X ^ ((n + 1) * (d - m)) := by
          rw [mul_pow, ← map_pow, ← pow_mul]
        rw [hmul_pow]
        have hre : P n ^ m * (Polynomial.C (rCoeff (n + 1) ^ (d - m)) * Polynomial.X ^ ((n + 1) * (d - m))) *
            ((d.choose m : ℕ) : Polynomial ℂ) =
            Polynomial.X ^ ((n + 1) * (d - m)) *
              (P n ^ m * Polynomial.C (rCoeff (n + 1) ^ (d - m)) * ((d.choose m : ℕ) : Polynomial ℂ)) := by ring
        rw [hre, Polynomial.coeff_X_pow_mul']
        rw [if_neg (by nlinarith)]
      rw [hrest, add_zero, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
        show d - (d - 1) = 1 by omega, pow_one]
    rw [hsplit]
    have hterm1 : (P n ^ (d - 1) * (Polynomial.C (rCoeff (n + 1)) * Polynomial.X ^ (n + 1)) *
        ((d.choose (d - 1) : ℕ) : Polynomial ℂ)).coeff (n + 1) = (d : ℂ) * rCoeff (n + 1) := by
      have hre : P n ^ (d - 1) * (Polynomial.C (rCoeff (n + 1)) * Polynomial.X ^ (n + 1)) *
          ((d.choose (d - 1) : ℕ) : Polynomial ℂ) =
          Polynomial.X ^ (n + 1) * (Polynomial.C ((d : ℂ) * rCoeff (n + 1)) * P n ^ (d - 1)) := by
        have hch : d.choose (d - 1) = d := by
          rw [Nat.choose_symm (by omega), Nat.choose_one_right]
        rw [hch, map_mul, Polynomial.C_eq_natCast]
        ring
      rw [hre, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero, hP_const n, one_pow, mul_one]
    rw [hterm1, hr_succ n]
    field_simp [hdC]
    ring

/-- **Reparametrized Laurent expansion (`exists_laurentExpand_param`):**
Given `f ∈ E` with `v.poleOrder f = d ≥ 1`, there exists a `ℂ`-algebra homomorphism
`Φ : E →ₐ[ℂ] LaurentSeries ℂ` preserving the valuation `v` and satisfying
`Φ f = HahnSeries.single (-(d : ℤ)) 1` (i.e. `f = z^(-d)`). -/
theorem exists_laurentExpand_param (v : CurveVal E)
    (hres : ∀ x : E, v.val x ≤ 1 → ∃! c : ℂ, v.val (x - algebraMap ℂ E c) < 1)
    {f : E} (hf : 0 < v.poleOrder f) :
    ∃ Φ : E →ₐ[ℂ] LaurentSeries ℂ,
      (∀ x : E, (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (Φ x) = v.val x) ∧
      Φ f = HahnSeries.single (-(v.poleOrder f : ℤ)) (1 : ℂ) := by
  obtain ⟨π, hπ⟩ := v.surj_int (-1)
  let Φ₀ := laurentExpandπ v hres hπ
  set d := v.poleOrder f
  have hd : 1 ≤ d := hf
  have hf_ne : f ≠ 0 := by rintro rfl; simp [d] at hf
  have hval_finv : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (Φ₀ f⁻¹) =
      WithZero.exp (-(d : ℤ)) := by
    rw [laurentExpandπ_valuation, map_inv₀, v.val_eq_exp_poleOrder hf, ← WithZero.exp_neg]
  have hΦ₀_finv_ne : Φ₀ f⁻¹ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hval_finv; exact WithZero.zero_ne_coe hval_finv
  have hord_finv : (Φ₀ f⁻¹).order = (d : ℤ) := by
    have h1 := valuation_laurentSeries_eq_exp_neg_order hΦ₀_finv_ne
    rw [hval_finv] at h1
    have := WithZero.exp_injective h1
    omega
  set p := (Φ₀ f⁻¹).powerSeriesPart
  set c := PowerSeries.constantCoeff p
  have hc_ne : c ≠ 0 := by
    dsimp [c, p]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hΦ₀_finv_ne
  set u : PowerSeries ℂ := PowerSeries.C c⁻¹ * p
  have hu1 : PowerSeries.constantCoeff u = 1 := by
    simp [u, c, inv_mul_cancel₀ hc_ne]
  obtain ⟨c_root, hc_root⟩ : ∃ z : ℂ, z ^ d = c := by
    let q : ℂ[X] := Polynomial.X ^ d - Polynomial.C c
    have hmonic : q.Monic := Polynomial.monic_X_pow_sub_C c (by omega)
    have hdeg : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Polynomial.natDegree_X_pow_sub_C]
      exact_mod_cast (show d ≠ 0 by omega)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q hdeg
    exact ⟨z, sub_eq_zero.mp (by simpa [q, Polynomial.IsRoot] using hz)⟩
  have hc_root_ne : c_root ≠ 0 := fun h0 => hc_ne (by rw [← hc_root, h0, zero_pow (by omega)])
  obtain ⟨r, hr1, hrd⟩ := exists_powerSeries_root u hu1 hd
  set G : PowerSeries ℂ := (PowerSeries.C c_root * PowerSeries.X) * r
  have hG0 : PowerSeries.constantCoeff G = 0 := by simp [G]
  have hG1 : PowerSeries.coeff 1 G = c_root := by
    simp only [G, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, hr1, mul_one]
  have hG1_unit : IsUnit (PowerSeries.coeff 1 G) := by
    rw [hG1]; exact isUnit_iff_ne_zero.mpr hc_root_ne
  set F : PowerSeries ℂ := G.substInvOfIsUnit hG1_unit
  have hF0 : PowerSeries.constantCoeff F = 0 := PowerSeries.constantCoeff_substInvOfIsUnit G hG1_unit
  have hF1 : PowerSeries.coeff 1 F ≠ 0 := by
    rw [PowerSeries.coeff_one_substInvOfIsUnit]
    exact Units.ne_zero _
  have hGF : PowerSeries.subst F G = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_right G hG0 hG1_unit
  have hGd_eq : (G : LaurentSeries ℂ) ^ d = Φ₀ f⁻¹ := by
    have hGd : G ^ d = PowerSeries.X ^ d * p := by
      calc
        G ^ d = (PowerSeries.C c_root ^ d * PowerSeries.X ^ d) * r ^ d := by
          dsimp [G]; ring
        _ = PowerSeries.C c * PowerSeries.X ^ d * (PowerSeries.C c⁻¹ * p) := by
          rw [← map_pow, hc_root, hrd]
        _ = (PowerSeries.C c * PowerSeries.C c⁻¹) * (PowerSeries.X ^ d * p) := by ring
        _ = PowerSeries.X ^ d * p := by
          rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
    rw [← PowerSeries.coe_pow, hGd, PowerSeries.coe_mul, PowerSeries.coe_pow,
      PowerSeries.coe_X, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow, ← hord_finv,
      LaurentSeries.single_order_mul_powerSeriesPart]
  refine ⟨(laurentSubst hF0 hF1).comp Φ₀, fun x => ?_, ?_⟩
  · simp only [AlgHom.comp_apply, laurentSubst_valuation]
    exact laurentExpandπ_valuation v hres hπ x
  · have hinv : ((laurentSubst hF0 hF1).comp Φ₀) f⁻¹ = HahnSeries.single (d : ℤ) (1 : ℂ) := by
      rw [AlgHom.comp_apply, ← hGd_eq, map_pow, laurentSubst_coe, hGF, PowerSeries.coe_X,
        HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
    have hmul := congrArg ((laurentSubst hF0 hF1).comp Φ₀) (mul_inv_cancel₀ hf_ne)
    rw [map_mul, map_one, hinv] at hmul
    have hright : HahnSeries.single (-(d : ℤ)) (1 : ℂ) * HahnSeries.single (d : ℤ) (1 : ℂ) = 1 := by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]
    exact mul_right_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) (hmul.trans hright.symm)

end LaurentExpansion

/-! ### Part 3: Arithmetic of Leading Coefficients (§6) -/

section LeadingCoeffArithmetic

/-- Any element with a pole at `v : CurveVal E` is transcendental over `ℂ`. -/
lemma transcendental_of_poleOrder_pos {E : Type*} [Field E] [Algebra ℂ E]
    (v : CurveVal E) {x : E} (hx : 0 < v.poleOrder x) :
    ∀ p : ℂ[X], p ≠ 0 → Polynomial.aeval x p ≠ 0 := by
  intro p hp
  have hvx : 1 < v.val x := (v.poleOrder_pos_iff x).mp hx
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  set n := p.natDegree
  have hlead : v.val (algebraMap ℂ E p.leadingCoeff * x ^ n) = v.val x ^ n := by
    rw [map_mul, v.trivial_C _ hlc_ne, one_mul, map_pow]
  have hsum : Polynomial.aeval x p =
      algebraMap ℂ E p.leadingCoeff * x ^ n +
      ∑ k ∈ Finset.range n, algebraMap ℂ E (p.coeff k) * x ^ k := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
    simp only [Algebra.smul_def, Polynomial.leadingCoeff, n]
  have hlt_rest : v.val (∑ k ∈ Finset.range n, algebraMap ℂ E (p.coeff k) * x ^ k) < v.val x ^ n := by
    by_cases hn0 : n = 0
    · rw [hn0]; simp
    · have hle : v.val (∑ k ∈ Finset.range n, algebraMap ℂ E (p.coeff k) * x ^ k) ≤ v.val x ^ (n - 1) := by
        refine v.val.map_sum_le fun k hk => ?_
        rw [Finset.mem_range] at hk
        by_cases hc : p.coeff k = 0
        · simp [hc]
        · rw [map_mul, v.trivial_C _ hc, one_mul, map_pow]
          exact pow_le_pow_right' hvx.le (by omega)
      refine lt_of_le_of_lt hle ?_
      rw [v.val_eq_exp_poleOrder hx, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
      simp only [nsmul_eq_mul]
      have hpos_z : (0 : ℤ) < (v.poleOrder x : ℤ) := Int.natCast_pos.mpr hx
      have hlt_z : ((n - 1 : ℕ) : ℤ) < (n : ℤ) := by omega
      exact mul_lt_mul_of_pos_right hlt_z hpos_z
  intro h0
  rw [hsum] at h0
  have hv := v.val.map_add_eq_of_lt_left (hlead.symm ▸ hlt_rest)
  rw [h0, map_zero, hlead] at hv
  have hxne : x ≠ 0 := by rintro rfl; simp at hx
  exact (pow_ne_zero n (v.val_ne_zero_of_ne_zero hxne)) hv.symm

/-- Swap the two variables of a bivariate polynomial `ℂ[X][Y] ≃+* ℂ[Y][X]`. -/
noncomputable def polySwapHom : ℂ[X][X] →+* ℂ[X][X] :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)

lemma polySwapHom_C (p : ℂ[X]) : polySwapHom (Polynomial.C p) = p.map Polynomial.C := by
  simp [polySwapHom]

lemma polySwapHom_X : polySwapHom Polynomial.X = Polynomial.C Polynomial.X := by
  simp [polySwapHom]

lemma polySwapHom_invol (F : ℂ[X][X]) : polySwapHom (polySwapHom F) = F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      polySwapHom_C, polySwapHom_X, polySwapHom_C, Polynomial.map_X]
    congr 1
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, map_add]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, polySwapHom_C, polySwapHom_X,
        Polynomial.map_C, ← map_pow, ← map_mul]

/-- Bivariate swap as a ring equivalence `ℂ[X][Y] ≃+* ℂ[Y][X]`. -/
noncomputable def polySwapEquiv : ℂ[X][X] ≃+* ℂ[X][X] where
  toFun := polySwapHom
  invFun := polySwapHom
  left_inv := polySwapHom_invol
  right_inv := polySwapHom_invol
  map_mul' := polySwapHom.map_mul
  map_add' := polySwapHom.map_add

lemma polySwapHom_coeff_coeff (F : ℂ[X][X]) (i j : ℕ) :
    ((polySwapHom F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' generalizing i j with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polySwapHom_C, polySwapHom_X,
      ← map_pow, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_comm (Polynomial.X ^ n), Polynomial.coeff_C_mul_X_pow]
    by_cases hjn : j = n
    · subst hjn; simp
    · simp [hjn]

lemma polySwapHom_eval₂ {E : Type*} [CommRing E] [Algebra ℂ E] (F : ℂ[X][X]) (x y : E) :
    Polynomial.eval₂ (Polynomial.aeval y).toRingHom x (polySwapHom F) =
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polySwapHom_C, polySwapHom_X,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
    congr 1
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.map_add, Polynomial.eval₂_add, map_add, hp, hq]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X]
      simp [Polynomial.aeval_C]

/-- Isomorphism `RatFunc ℂ ≃ₐ[ℂ] IntermediateField.adjoin ℂ {x}` for a transcendental `x ∈ E`. -/
private noncomputable def ratFuncEquivAdjoinSimple {E : Type*} [Field E] [Algebra ℂ E] {x : E}
    (hx_trans : ∀ p : ℂ[X], p ≠ 0 → Polynomial.aeval x p ≠ 0) :
    RatFunc ℂ ≃ₐ[ℂ] IntermediateField.adjoin ℂ ({x} : Set E) := by
  let Kx := IntermediateField.adjoin ℂ ({x} : Set E)
  let xK : Kx := ⟨x, IntermediateField.mem_adjoin_simple_self ℂ x⟩
  let φ : ℂ[X] →ₐ[ℂ] Kx := Polynomial.aeval xK
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hval : Polynomial.aeval x p = 0 := by
      have h1 : Kx.val (Polynomial.aeval xK p) = 0 := by
        simpa [φ] using congrArg Kx.val hp
      rw [← Polynomial.aeval_algHom_apply] at h1
      exact h1
    exact hx_trans p hp0 hval
  let fwdRing : RatFunc ℂ →+* Kx := IsFractionRing.lift hφ_inj
  have hfwd_C : ∀ c : ℂ, fwdRing (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ Kx c := fun c => by
    have h1 : algebraMap ℂ (RatFunc ℂ) c = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c) :=
      IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ) c
    rw [h1, IsFractionRing.lift_algebraMap]
    simp [φ]
  let fwd : RatFunc ℂ →ₐ[ℂ] Kx := { fwdRing with commutes' := hfwd_C }
  have hfwd_bij : Function.Bijective fwd := by
    refine ⟨fwd.toRingHom.injective, fun y => ?_⟩
    have hy := y.2
    rw [IntermediateField.mem_adjoin_simple_iff] at hy
    obtain ⟨num, den, hden_eq⟩ := hy
    by_cases hd0 : den = 0
    · refine ⟨0, Subtype.ext ?_⟩
      simp only [hd0, map_zero, div_zero] at hden_eq
      rw [map_zero, ZeroMemClass.coe_zero, hden_eq]
    · refine ⟨algebraMap ℂ[X] (RatFunc ℂ) num / algebraMap ℂ[X] (RatFunc ℂ) den, Subtype.ext ?_⟩
      rw [map_div₀]
      have hnum : (fwd (algebraMap ℂ[X] (RatFunc ℂ) num) : E) = Polynomial.aeval x num := by
        have hlift : fwd (algebraMap ℂ[X] (RatFunc ℂ) num) = φ num :=
          IsFractionRing.lift_algebraMap hφ_inj num
        rw [hlift]
        have h := Polynomial.aeval_algHom_apply Kx.val xK num
        simpa [φ, xK] using h.symm
      have hden : (fwd (algebraMap ℂ[X] (RatFunc ℂ) den) : E) = Polynomial.aeval x den := by
        have hlift : fwd (algebraMap ℂ[X] (RatFunc ℂ) den) = φ den :=
          IsFractionRing.lift_algebraMap hφ_inj den
        rw [hlift]
        have h := Polynomial.aeval_algHom_apply Kx.val xK den
        simpa [φ, xK] using h.symm
      change (fwd (algebraMap ℂ[X] (RatFunc ℂ) num) : E) / (fwd (algebraMap ℂ[X] (RatFunc ℂ) den) : E) = y.1
      rw [hnum, hden, hden_eq]
  exact AlgEquiv.ofBijective fwd hfwd_bij

private lemma ratFuncEquivAdjoinSimple_algebraMap {E : Type*} [Field E] [Algebra ℂ E] {x : E}
    (hx_trans : ∀ p : ℂ[X], p ≠ 0 → Polynomial.aeval x p ≠ 0) (p : ℂ[X]) :
    ((ratFuncEquivAdjoinSimple hx_trans (algebraMap ℂ[X] (RatFunc ℂ) p) :
      IntermediateField.adjoin ℂ ({x} : Set E)) : E) = Polynomial.aeval x p := by
  let Kx := IntermediateField.adjoin ℂ ({x} : Set E)
  let xK : Kx := ⟨x, IntermediateField.mem_adjoin_simple_self ℂ x⟩
  have hφ_inj : Function.Injective (Polynomial.aeval xK : ℂ[X] →ₐ[ℂ] Kx).toRingHom := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra hq0
    have h1 : Kx.val (Polynomial.aeval xK q) = 0 := by
      simpa using congrArg Kx.val hq
    rw [← Polynomial.aeval_algHom_apply] at h1
    exact hx_trans q hq0 h1
  have h1 : (ratFuncEquivAdjoinSimple hx_trans (algebraMap ℂ[X] (RatFunc ℂ) p) : Kx) =
      Polynomial.aeval xK p :=
    IsFractionRing.lift_algebraMap (A := ℂ[X]) (K := RatFunc ℂ) hφ_inj p
  rw [h1]
  have h := Polynomial.aeval_algHom_apply Kx.val xK p
  simpa [xK] using h.symm

/-- **Bidegree `≤ (D, D)` relation (§6):**
If `fE, PE ∈ E` are transcendental over `ℂ` and `[E : ℂ(fE)] ≤ D`, `[E : ℂ(PE)] ≤ D`,
then the `(D + 1)^2` monomials `fE^i * PE^j` (`0 ≤ i, j ≤ D`) satisfy a nontrivial `ℂ`-linear relation. -/
theorem exists_bidegree_rel_of_finrank_le {E : Type*} [Field E] [Algebra ℂ E] {D : ℕ}
    {fE PE : E}
    (hf_trans : ∀ p : ℂ[X], p ≠ 0 → Polynomial.aeval fE p ≠ 0)
    (hP_trans : ∀ p : ℂ[X], p ≠ 0 → Polynomial.aeval PE p ≠ 0)
    (hf_fin : Module.Finite (IntermediateField.adjoin ℂ ({fE} : Set E)) E ∧
      Module.finrank (IntermediateField.adjoin ℂ ({fE} : Set E)) E ≤ D)
    (hP_fin : Module.Finite (IntermediateField.adjoin ℂ ({PE} : Set E)) E ∧
      Module.finrank (IntermediateField.adjoin ℂ ({PE} : Set E)) E ≤ D) :
    ∃ c : Fin (D + 1) × Fin (D + 1) → ℂ, (∃ p, c p ≠ 0) ∧
      ∑ p : Fin (D + 1) × Fin (D + 1), algebraMap ℂ E (c p) * fE ^ p.1.1 * PE ^ p.2.1 = 0 := by
  have : Module.Finite (IntermediateField.adjoin ℂ ({fE} : Set E)) E := hf_fin.1
  have : Module.Finite (IntermediateField.adjoin ℂ ({PE} : Set E)) E := hP_fin.1
  let Kf := IntermediateField.adjoin ℂ ({fE} : Set E)
  let KP := IntermediateField.adjoin ℂ ({PE} : Set E)
  let ef : RatFunc ℂ ≃ₐ[ℂ] Kf := ratFuncEquivAdjoinSimple hf_trans
  let eP : RatFunc ℂ ≃ₐ[ℂ] KP := ratFuncEquivAdjoinSimple hP_trans
  -- Helper: degree of `minpoly K y` is at most `[E : K]`.
  have hmin_le : ∀ (K : IntermediateField ℂ E) [Module.Finite K E] (y : E),
      (minpoly K y).natDegree ≤ Module.finrank K E := by
    intro K _ y
    have hy_int : IsIntegral K y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    have h1 : (minpoly K y).natDegree = Module.finrank K (IntermediateField.adjoin K ({y} : Set E)) :=
      (IntermediateField.adjoin.finrank hy_int).symm
    rw [h1]
    exact Submodule.finrank_le (IntermediateField.adjoin K ({y} : Set E)).toSubmodule
  -- Minimal polynomial of `PE` over `Kf ≃ RatFunc ℂ`.
  have hPE_int : IsIntegral Kf PE := (Algebra.IsAlgebraic.isAlgebraic PE).isIntegral
  let m : (RatFunc ℂ)[X] := (minpoly Kf PE).map ef.symm.toRingHom
  have hm_irr : Irreducible m := by
    have h := minpoly.irreducible hPE_int
    exact (MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv ef.symm).toMulEquiv).mpr h
  have hm_deg : m.natDegree ≤ D := by
    rw [Polynomial.natDegree_map_eq_of_injective ef.symm.injective]
    exact le_trans (hmin_le Kf PE) hf_fin.2
  -- Clear denominators and take primitive part in `(ℂ[X])[X]`.
  set F₁ : ℂ[X][X] := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) m
  let F : ℂ[X][X] := F₁.primPart
  have hF_prim : F.IsPrimitive := Polynomial.isPrimitive_primPart F₁
  have hF_ne : F ≠ 0 := hF_prim.ne_zero
  obtain ⟨c_norm, hc_mem, hc_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) m
  have hc_ne : c_norm ≠ 0 := nonZeroDivisors.ne_zero hc_mem
  have hF₁_ne : F₁ ≠ 0 := by
    intro h0
    change Polynomial.map (algebraMap ℂ[X] (RatFunc ℂ)) F₁ = c_norm • m at hc_eq
    rw [h0, Polynomial.map_zero] at hc_eq
    have hm_ne : m ≠ 0 := hm_irr.ne_zero
    have hsmul : c_norm • m = Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) c_norm) * m := by
      ext k; simp [Algebra.smul_def]
    rw [hsmul] at hc_eq
    have hCne : Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) c_norm) ≠ 0 := by
      simp [hc_ne]
    exact mul_ne_zero hCne hm_ne hc_eq.symm
  have hcont_ne : F₁.content ≠ 0 := fun h0 =>
    hF₁_ne (by rw [F₁.eq_C_content_mul_primPart, h0, map_zero, zero_mul])
  have hF_map_assoc : ∃ u : RatFunc ℂ, u ≠ 0 ∧
      F.map (algebraMap ℂ[X] (RatFunc ℂ)) = Polynomial.C u * m := by
    have hsplit := congrArg (Polynomial.map (algebraMap ℂ[X] (RatFunc ℂ))) F₁.eq_C_content_mul_primPart
    rw [Polynomial.map_mul, Polynomial.map_C, hc_eq] at hsplit
    have hsmul : c_norm • m = Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) c_norm) * m := by
      ext k; simp [Algebra.smul_def]
    rw [hsmul] at hsplit
    have hrc_ne : algebraMap ℂ[X] (RatFunc ℂ) F₁.content ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hcont_ne
    have hcn_ne : algebraMap ℂ[X] (RatFunc ℂ) c_norm ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hc_ne
    refine ⟨algebraMap ℂ[X] (RatFunc ℂ) c_norm / algebraMap ℂ[X] (RatFunc ℂ) F₁.content,
      div_ne_zero hcn_ne hrc_ne, ?_⟩
    have hCinv : Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) F₁.content)⁻¹ *
        Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) F₁.content) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hrc_ne, map_one]
    calc
      F.map (algebraMap ℂ[X] (RatFunc ℂ))
          = Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) F₁.content)⁻¹ *
              (Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) F₁.content) * F.map (algebraMap ℂ[X] (RatFunc ℂ))) := by
            rw [← mul_assoc, hCinv, one_mul]
      _ = Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) F₁.content)⁻¹ *
              (Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) c_norm) * m) := by rw [← hsplit]
      _ = Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) c_norm / algebraMap ℂ[X] (RatFunc ℂ) F₁.content) * m := by
            rw [← mul_assoc, ← map_mul, div_eq_inv_mul]
  obtain ⟨u, hu_ne, hF_map⟩ := hF_map_assoc
  -- `F` has `Y`-degree `≤ D`, is irreducible in `ℂ[X][Y]`, and vanishes at `(fE, PE)`.
  have hF_degY : F.natDegree ≤ D := by
    have h1 := congrArg Polynomial.natDegree hF_map
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective ℂ[X] (RatFunc ℂ)),
      Polynomial.natDegree_C_mul hu_ne] at h1
    rw [h1]; exact hm_deg
  have hF_irr : Irreducible F := by
    rw [Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℂ) hF_prim, hF_map]
    exact (Associated.irreducible_iff (associated_unit_mul_left _ _
      (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu_ne)))).mpr hm_irr
  have hF_eval : Polynomial.eval₂ (Polynomial.aeval fE).toRingHom PE F = 0 := by
    have hmap_Kf : (F.map (algebraMap ℂ[X] (RatFunc ℂ))).map ef.toRingHom =
        Polynomial.C (ef u) * minpoly Kf PE := by
      rw [hF_map, Polynomial.map_mul, Polynomial.map_C]
      congr 1
      dsimp [m]
      ext k
      simp only [Polynomial.coeff_map]
      change (ef (ef.symm ((minpoly Kf PE).coeff k)) : E) = ((minpoly Kf PE).coeff k : E)
      rw [ef.apply_symm_apply]
    have hcomp_eval : Polynomial.eval₂ (Polynomial.aeval fE).toRingHom PE F =
        Polynomial.aeval PE ((F.map (algebraMap ℂ[X] (RatFunc ℂ))).map ef.toRingHom) := by
      rw [Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
      refine RingHom.ext fun p : ℂ[X] => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact (ratFuncEquivAdjoinSimple_algebraMap hf_trans p).symm
    rw [hcomp_eval, hmap_Kf, map_mul, minpoly.aeval, mul_zero]
  -- Swap variables: `F' = polySwapHom F` is irreducible in `ℂ[Y][X]`, hence `F'.natDegree ≤ D`!
  let F' : ℂ[X][X] := polySwapHom F
  have hF'_irr : Irreducible F' := (MulEquiv.irreducible_iff polySwapEquiv.toMulEquiv).mpr hF_irr
  have hF'_degX : F'.natDegree ≤ D := by
    by_cases hdeg0 : F'.natDegree = 0
    · omega
    · have hF'_prim : F'.IsPrimitive := by
        have hsplit := F'.eq_C_content_mul_primPart
        rcases hF'_irr.isUnit_or_isUnit hsplit with hC_unit | hp_unit
        · have hcont_unit : IsUnit F'.content := Polynomial.isUnit_C.mp hC_unit
          intro r hr
          have hrd : r ∣ F'.content := (Polynomial.dvd_content_iff_C_dvd).mpr hr
          exact isUnit_of_dvd_unit hrd hcont_unit
        · exfalso
          have h0 : F'.primPart.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hp_unit
          rw [Polynomial.natDegree_primPart] at h0
          exact hdeg0 h0
      have hF'_map_irr : Irreducible (F'.map (algebraMap ℂ[X] (RatFunc ℂ))) :=
        (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℂ) hF'_prim).mp hF'_irr
      let GP : KP[X] := (F'.map (algebraMap ℂ[X] (RatFunc ℂ))).map eP.toRingHom
      have hGP_irr : Irreducible GP :=
        (MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv eP).toMulEquiv).mpr hF'_map_irr
      have hGP_eval : Polynomial.aeval fE GP = 0 := by
        have hcomp_eval : Polynomial.aeval fE GP =
            Polynomial.eval₂ (Polynomial.aeval PE).toRingHom fE F' := by
          dsimp [GP]
          rw [Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map]
          congr 1
          refine RingHom.ext fun p : ℂ[X] => ?_
          simp only [RingHom.comp_apply, RingHom.coe_coe]
          exact ratFuncEquivAdjoinSimple_algebraMap hP_trans p
        rw [hcomp_eval, polySwapHom_eval₂, hF_eval]
      have hfE_int : IsIntegral KP fE := (Algebra.IsAlgebraic.isAlgebraic fE).isIntegral
      have hdvd : minpoly KP fE ∣ GP := minpoly.dvd KP fE hGP_eval
      obtain ⟨Q, hQ⟩ := hdvd
      have hQ_unit : IsUnit Q := by
        rcases hGP_irr.isUnit_or_isUnit hQ with hm_u | hQ_u
        · exfalso; exact (minpoly.irreducible hfE_int).not_isUnit hm_u
        · exact hQ_u
      have hdeg_eq : GP.natDegree = (minpoly KP fE).natDegree := by
        rw [hQ, Polynomial.natDegree_mul (minpoly.ne_zero hfE_int) hQ_unit.ne_zero,
          Polynomial.natDegree_eq_zero_of_isUnit hQ_unit, add_zero]
      have hGP_deg : GP.natDegree = F'.natDegree := by
        have h1 : GP.natDegree = (Polynomial.map (algebraMap ℂ[X] (RatFunc ℂ)) F').natDegree :=
          Polynomial.natDegree_map_eq_of_injective (f := eP.toRingEquiv.toRingHom)
            (fun a b h => eP.injective h) _
        exact h1.trans (Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) F')
      rw [← hGP_deg, hdeg_eq]
      exact le_trans (hmin_le KP fE) hP_fin.2
  -- Extract coefficients `c (i, j) = (F.coeff j).coeff i` for `0 ≤ i, j ≤ D`.
  let c : Fin (D + 1) × Fin (D + 1) → ℂ := fun p => (F.coeff p.2.1).coeff p.1.1
  have hcoeff_degX : ∀ j : ℕ, (F.coeff j).natDegree ≤ D := by
    intro j
    by_cases hj : F.coeff j = 0
    · simp [hj]
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [← polySwapHom_coeff_coeff]
      have hi_gt : F'.natDegree < i := lt_of_le_of_lt hF'_degX hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_gt, Polynomial.coeff_zero]
  refine ⟨c, ?_, ?_⟩
  · have hFj_ne : F.coeff F.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF_ne
    have hci_ne : (F.coeff F.natDegree).coeff (F.coeff F.natDegree).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hFj_ne
    exact ⟨(⟨(F.coeff F.natDegree).natDegree, Nat.lt_succ_of_le (hcoeff_degX _)⟩,
      ⟨F.natDegree, Nat.lt_succ_of_le hF_degY⟩), hci_ne⟩
  · rw [Fintype.sum_prod_type_right]
    have hinner : ∀ j : Fin (D + 1),
        ∑ i : Fin (D + 1), algebraMap ℂ E (c (i, j)) * fE ^ i.1 * PE ^ j.1 =
          Polynomial.aeval fE (F.coeff j.1) * PE ^ j.1 := by
      intro j
      rw [← Finset.sum_mul]
      congr 1
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (hcoeff_degX j.1)),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.aeval fE (F.coeff j) * PE ^ j)]
    have hF_sum := Polynomial.eval₂_eq_sum_range' (f := (Polynomial.aeval fE).toRingHom) (x := PE)
      (p := F) (Nat.lt_succ_of_le hF_degY)
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Nat.succ_eq_add_one] using
      hF_sum.symm.trans hF_eval

/-- Bound `|det A| ≤ k! * K^k` for a `k × k` integer matrix with entries in `[-K, K]`. -/
lemma abs_det_le_factorial_mul_pow {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) {K : ℤ} (_hK : 0 ≤ K)
    (hA : ∀ i j, |A i j| ≤ K) :
    |A.det| ≤ (k.factorial : ℤ) * K ^ k := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), K ^ k := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : |Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i| = ∏ i : Fin k, |A (σ i) i| := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
              simp [h, Finset.abs_prod]
          rw [hsign]
          calc
            ∏ i : Fin k, |A (σ i) i| ≤ ∏ _i : Fin k, K :=
              Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hA (σ i) i)
            _ = K ^ k := by simp
    _ = (k.factorial : ℤ) * K ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Extract `k` linearly independent rows from a `ℚ`-matrix whose `k` columns are linearly independent. -/
private lemma exists_det_ne_zero_row_subset {α : Type*} [Fintype α] {k : ℕ}
    (M : Matrix α (Fin k) ℚ)
    (hcol : LinearIndependent ℚ (fun j : Fin k => fun x : α => M x j)) :
    ∃ r : Fin k → α, (Matrix.of fun i j => M (r i) j).det ≠ 0 := by
  classical
  -- Step 1: The rows `{M x | x : α}` span `Fin k → ℚ`.
  have hspan : Submodule.span ℚ (Set.range fun x : α => M x) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    let c : Fin k → ℚ := fun j => φ (Pi.single j 1)
    have hc_ne : ∃ j, c j ≠ 0 := by
      by_contra hall; push Not at hall
      apply hφ_ne; refine LinearMap.ext fun v => ?_
      have hv_eq : v = ∑ j : Fin k, v j • Pi.single j (1 : ℚ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv_eq]
      simp [map_sum, map_smul, c, hall]
    have hlin_dep : ∑ j : Fin k, c j • (fun x : α => M x j) = 0 := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hMx : M x = ∑ j : Fin k, M x j • Pi.single j (1 : ℚ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : φ (M x) = 0 :=
        (Submodule.mem_bot ℚ).mp (hφ_ker ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩))
      rw [hMx, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    obtain ⟨j₀, hj₀⟩ := hc_ne
    have := (Fintype.linearIndependent_iff.mp hcol c hlin_dep) j₀
    exact hj₀ this
  -- Step 2: Extract a basis of `Fin k → ℚ` from the generating set `Set.range M`.
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range fun x : α => M x)
  rw [hspan] at hs_span
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let b : Module.Basis s ℚ (Fin k → ℚ) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype]; exact le_of_eq hs_span.symm)
  have hcard : Fintype.card s = k := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hr_ex : ∀ i : Fin k, ∃ x : α, M x = (e i).1 := fun i => hs_sub (e i).2
  choose r hr using hr_ex
  refine ⟨r, ?_⟩
  let A : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => M (r i) j
  have hrows : LinearIndependent ℚ (fun i : Fin k => A i) := by
    have hA_eq : (fun i : Fin k => A i) = (fun i : Fin k => (e i).1) := funext fun i => by
      ext j; exact congrFun (hr i) j
    rw [hA_eq]
    exact hs_li.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

/-- **Integer kernel vector of bounded size via maximal independent columns + Cramer's rule (§6):**
If an integer matrix `M : Matrix α β ℤ` with entries in `[-K, K]` (`1 ≤ K`) has a nontrivial
complex kernel vector, then it has a nontrivial integer kernel vector `u` with
`|u j| ≤ (Fintype.card β)! * K ^ (Fintype.card β)`. -/
theorem exists_int_kernel_bounded {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M : Matrix α β ℤ) {K : ℤ} (hK : 1 ≤ K) (hM : ∀ x j, |M x j| ≤ K)
    (hkerC : ∃ c : β → ℂ, (∃ j, c j ≠ 0) ∧ ∀ x : α, ∑ j : β, (M x j : ℂ) * c j = 0) :
    ∃ u : β → ℤ, (∃ j, u j ≠ 0) ∧
      (∀ j, |u j| ≤ ((Fintype.card β).factorial : ℤ) * K ^ (Fintype.card β)) ∧
      (∀ x : α, ∑ j : β, M x j * u j = 0) := by
  classical
  let colQ : β → (α → ℚ) := fun j x => (M x j : ℚ)
  let indepSets : Finset (Finset β) :=
    Finset.univ.filter fun J : Finset β => LinearIndependent ℚ (fun j : J => colQ j.1)
  have hne_indep : indepSets.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact linearIndependent_empty_type
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image indepSets Finset.card hne_indep
  have hJ_li : LinearIndependent ℚ (fun j : J => colQ j.1) := (Finset.mem_filter.mp hJ_mem).2
  set k := J.card
  let e : Fin k ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  -- Claim: `k < Fintype.card β`, else `M` has a square submatrix with `det ≠ 0` contradicting `hkerC`.
  have hk_lt : k < Fintype.card β := by
    by_contra hge
    have hJ_le : J.card ≤ Fintype.card β := Finset.card_le_univ J
    have hJ_univ : J = Finset.univ := Finset.eq_univ_of_card J (by omega)
    let MJ : Matrix α (Fin k) ℚ := Matrix.of fun x i => (M x (e i).1 : ℚ)
    have hMJ_li : LinearIndependent ℚ (fun i : Fin k => fun x : α => MJ x i) :=
      hJ_li.comp e e.injective
    obtain ⟨r, hr_det⟩ := exists_det_ne_zero_row_subset MJ hMJ_li
    obtain ⟨c, ⟨j₀, hj₀⟩, hc⟩ := hkerC
    let AC : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => (M (r i) (e j).1 : ℂ)
    have hAC_det : AC.det ≠ 0 := by
      have hmap : AC = (Rat.castHom ℂ).mapMatrix (Matrix.of fun i j => MJ (r i) j) := by
        ext i j; simp [AC, MJ]
      rw [hmap, ← RingHom.map_det]
      exact (map_ne_zero_iff _ (Rat.castHom ℂ).injective).mpr hr_det
    let c' : Fin k → ℂ := fun j => c (e j).1
    have hmul0 : AC *ᵥ c' = 0 := by
      ext i
      simp only [AC, c', Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have heq : ∑ j : Fin k, (M (r i) (e j).1 : ℂ) * c (e j).1 =
          ∑ b : β, (M (r i) b : ℂ) * c b := by
        have h1 : ∑ j : Fin k, (M (r i) (e j).1 : ℂ) * c (e j).1 =
            ∑ j : J, (M (r i) j.1 : ℂ) * c j.1 :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        rw [h1, Finset.sum_coe_sort J (fun x => (M (r i) x : ℂ) * c x), hJ_univ]
      rw [heq]; exact hc (r i)
    have hadj := congrArg (AC.adjugate *ᵥ ·) hmul0
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    have hi₀ : j₀ ∈ J := hJ_univ ▸ Finset.mem_univ j₀
    have hc0 := congrFun hadj (e.symm ⟨j₀, hi₀⟩)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c', Equiv.apply_symm_apply] at hc0
    exact hj₀ ((mul_eq_zero.mp hc0).resolve_left hAC_det)
  -- Pick `j₀ ∉ J`.
  have hex_j₀ : ∃ j₀ : β, j₀ ∉ J := by
    by_contra hall; push Not at hall
    have : J = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have : k = Fintype.card β := by simp [k, this]
    omega
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  -- By maximality of `J`, `colQ j₀` is in the `ℚ`-span of `{colQ j | j ∈ J}`.
  have hnot_li : ¬ LinearIndependent ℚ (fun j : (insert j₀ J : Finset β) => colQ j.1) := by
    intro hli
    have hmem : insert j₀ J ∈ indepSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩
    have hle := hJ_max _ hmem
    rw [Finset.card_insert_of_notMem hj₀] at hle
    omega
  have hmem_span : colQ j₀ ∈ Submodule.span ℚ (Set.range fun j : J => colQ j.1) := by
    by_contra hnot
    apply hnot_li
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : ∑ j : (insert j₀ J : Finset β), g j • colQ j.1 =
        g ⟨j₀, Finset.mem_insert_self j₀ J⟩ • colQ j₀ +
        ∑ j : J, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • colQ j.1 := by
      have h1 : ∑ j : (insert j₀ J : Finset β), g j • colQ j.1 =
          ∑ x ∈ insert j₀ J, (if hx : x ∈ insert j₀ J then g ⟨x, hx⟩ • colQ x else 0) := by
        rw [← Finset.sum_attach (insert j₀ J)]
        refine Finset.sum_congr rfl fun j _ => by simp [j.2]
      rw [h1, Finset.sum_insert hj₀, dif_pos (Finset.mem_insert_self j₀ J)]
      congr 1
      rw [← Finset.sum_attach J]
      refine Finset.sum_congr rfl fun j _ => by simp [Finset.mem_insert_of_mem j.2]
    rw [hsplit] at hg
    have hg0 : g ⟨j₀, Finset.mem_insert_self j₀ J⟩ = 0 := by
      by_contra hne
      apply hnot
      have hcol : colQ j₀ = ∑ j : J, (-((g ⟨j₀, Finset.mem_insert_self j₀ J⟩)⁻¹ *
          g ⟨j.1, Finset.mem_insert_of_mem j.2⟩)) • colQ j.1 := by
        have h1 : g ⟨j₀, Finset.mem_insert_self j₀ J⟩ • colQ j₀ =
            - ∑ j : J, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • colQ j.1 := eq_neg_of_add_eq_zero_left hg
        have h2 := congrArg ((g ⟨j₀, Finset.mem_insert_self j₀ J⟩)⁻¹ • ·) h1
        rw [inv_smul_smul₀ hne, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_smul, neg_smul]
      rw [hcol]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [hg0, zero_smul, zero_add] at hg
    have hrest := Fintype.linearIndependent_iff.mp hJ_li
      (fun j : J => g ⟨j.1, Finset.mem_insert_of_mem j.2⟩) hg
    intro j
    by_cases hjj : j.1 = j₀
    · have : j = ⟨j₀, Finset.mem_insert_self j₀ J⟩ := Subtype.ext hjj
      rw [this]; exact hg0
    · have hjJ : j.1 ∈ J := (Finset.mem_insert.mp j.2).resolve_left hjj
      have := hrest ⟨j.1, hjJ⟩
      simpa using this
  -- Express `colQ j₀ = ∑ i : Fin k, q i • colQ (e i)`.
  have hmem_span' : colQ j₀ ∈ Submodule.span ℚ (Set.range fun i : Fin k => colQ (e i).1) := by
    have hrange : Set.range (fun i : Fin k => colQ (e i).1) = Set.range (fun j : J => colQ j.1) := by
      ext v; simp only [Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩
    rwa [hrange]
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem_span'
  obtain ⟨q_fs, hq_fs⟩ := hmem_span'
  let q : Fin k → ℚ := fun i => q_fs i
  have hq : ∑ i : Fin k, q i • colQ (e i).1 = colQ j₀ := by
    rw [← hq_fs]
    exact (Finsupp.sum_fintype q_fs (fun i a => a • colQ (e i).1) (fun _ => zero_smul ℚ _)).symm
  -- Extract `k` rows giving a nonsingular `k × k` integer matrix `A`.
  let MJ : Matrix α (Fin k) ℚ := Matrix.of fun x i => (M x (e i).1 : ℚ)
  have hMJ_li : LinearIndependent ℚ (fun i : Fin k => fun x : α => MJ x i) :=
    hJ_li.comp e e.injective
  obtain ⟨r, hr_det⟩ := exists_det_ne_zero_row_subset MJ hMJ_li
  let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => M (r i) (e j).1
  let b : Fin k → ℤ := fun i => M (r i) j₀
  have hdet_map : ∀ X : Matrix (Fin k) (Fin k) ℤ, (X.map (Int.castRingHom ℚ)).det = (X.det : ℚ) := fun X => by
    change ((Int.castRingHom ℚ).mapMatrix X).det = (Int.castRingHom ℚ) X.det
    exact (RingHom.map_det (Int.castRingHom ℚ) X).symm
  have hAQ_det : (A.map (Int.castRingHom ℚ)).det = (Matrix.of fun i j => MJ (r i) j).det := rfl
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    have h1 : (A.map (Int.castRingHom ℚ)).det = 0 := by
      rw [hdet_map, h0, Int.cast_zero]
    rw [hAQ_det] at h1
    exact hr_det h1
  -- Solve `A * q = b` over `ℚ` and multiply by `A.det` using `Matrix.cramer`!
  let w : Fin k → ℤ := A.cramer b
  have hw_eq : ∀ i : Fin k, (A.det : ℚ) * q i = (w i : ℚ) := by
    have hAq : A.map (Int.castRingHom ℚ) *ᵥ q = fun i => (b i : ℚ) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, b, Matrix.of_apply, Int.coe_castRingHom]
      have hri := congrFun hq (r i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colQ] at hri
      rw [← hri]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hadj := congrArg ((A.map (Int.castRingHom ℚ)).adjugate *ᵥ ·) hAq
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec] at hadj
    intro i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [hdet_map] at hi
    have hcram : ((A.map (Int.castRingHom ℚ)).cramer fun j => (b j : ℚ)) i = (w i : ℚ) := by
      rw [Matrix.cramer_apply]
      dsimp [w]
      rw [Matrix.cramer_apply]
      have hupd : (A.map (Int.castRingHom ℚ)).updateCol i (fun j => (b j : ℚ)) =
          (A.updateCol i b).map (Int.castRingHom ℚ) := by
        ext r' c'
        by_cases hc : c' = i <;> simp [hc]
      change ((A.map (Int.castRingHom ℚ)).updateCol i (fun j => (b j : ℚ))).det =
        ((A.updateCol i b).det : ℚ)
      rw [hupd, hdet_map]
    rw [hcram] at hi
    exact hi
  -- Define integer kernel vector `u : β → ℤ`.
  let u : β → ℤ := fun j =>
    if j = j₀ then A.det
    else if hj : j ∈ J then - w (e.symm ⟨j, hj⟩)
    else 0
  refine ⟨u, ⟨j₀, by simp [u, hA_det_ne]⟩, ?_, ?_⟩
  · -- Entry size bound `|u j| ≤ N! * K^N`.
    have hk_le : k ≤ Fintype.card β := hk_lt.le
    have hfac_le : (k.factorial : ℤ) * K ^ k ≤ ((Fintype.card β).factorial : ℤ) * K ^ Fintype.card β :=
      mul_le_mul (Int.ofNat_le.mpr (Nat.factorial_le hk_le))
        (pow_le_pow_right₀ hK hk_le) (pow_nonneg (by omega) k) (Int.natCast_nonneg _)
    intro j
    dsimp [u]
    split_ifs with hj0 hjJ
    · exact le_trans (abs_det_le_factorial_mul_pow A (by omega) fun r' c' => hM _ _) hfac_le
    · rw [abs_neg]
      dsimp [w]
      rw [Matrix.cramer_apply]
      refine le_trans (abs_det_le_factorial_mul_pow (A.updateCol (e.symm ⟨j, hjJ⟩) b) (by omega) ?_) hfac_le
      intro r' c'
      by_cases hc : c' = e.symm ⟨j, hjJ⟩
      · simp [hc, b, hM]
      · simp [hc, A, hM]
    · rw [abs_zero]
      exact mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (by omega) _)
  · -- Kernel equation `∑ j, M x j * u j = 0` for all `x : α`.
    intro x
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hsum_split : ∑ j : β, (M x j : ℚ) * (u j : ℚ) =
        (M x j₀ : ℚ) * (A.det : ℚ) - ∑ i : Fin k, (M x (e i).1 : ℚ) * (w i : ℚ) := by
      have h1 : ∑ j : β, (M x j : ℚ) * (u j : ℚ) =
          (M x j₀ : ℚ) * (u j₀ : ℚ) + ∑ j ∈ Finset.univ.erase j₀, (M x j : ℚ) * (u j : ℚ) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
      rw [h1]
      have hu0 : (u j₀ : ℚ) = (A.det : ℚ) := by simp [u]
      rw [hu0, sub_eq_add_neg]
      congr 1
      have hJsub : J ⊆ Finset.univ.erase j₀ := fun j hj =>
        Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ hj), Finset.mem_univ j⟩
      rw [← Finset.sum_subset hJsub]
      · rw [← Finset.sum_coe_sort J, ← Fintype.sum_equiv e (fun i : Fin k => (M x (e i).1 : ℚ) * (u (e i).1 : ℚ))
            (fun j : J => (M x j.1 : ℚ) * (u j.1 : ℚ)) (fun _ => rfl), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne : (e i).1 ≠ j₀ := fun h => hj₀ (h ▸ (e i).2)
        have hui : u (e i).1 = -w i := by
          simp [u, hne, (e i).2]
        rw [hui]; push_cast; ring
      · intro j _ hjnot
        have hne : j ≠ j₀ := (Finset.mem_erase.mp (by assumption)).1
        have : u j = 0 := by dsimp [u]; rw [if_neg hne, dif_neg hjnot]
        simp [this]
    rw [hsum_split]
    have hqx := congrFun hq x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colQ] at hqx
    have hmul := congrArg ((A.det : ℚ) * ·) hqx
    rw [Finset.mul_sum] at hmul
    have hrhs : ∑ i : Fin k, (M x (e i).1 : ℚ) * (w i : ℚ) = (M x j₀ : ℚ) * (A.det : ℚ) := by
      rw [mul_comm (M x j₀ : ℚ), ← hmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hw_eq i]; ring
    rw [hrhs, sub_self]

/-- **Leading coefficient degree and Weil height bound (§6 Part 3):**
Given `C : AffineCurve r D`, two nonconstant affine functions `f, P` with poles at `v`,
a valuation-preserving `Φ : C.FuncField →ₐ[ℂ] LaurentSeries ℂ` with `Φ (C.toFunc f) = single (-d) 1`,
and `S : Finset (Fin r → ℂ)` of `> 2 * D^2` points on `V(C.P)` where `f, P` take integer values
in `[-B, B]` (`1 ≤ B`), the leading coefficient `λ` of `Φ (C.toFunc P)` is nonzero, algebraic
over `ℚ` of degree `≤ D`, and has bounded logarithmic Weil height. -/
theorem leadingCoeff_deg_height_bound {r D : ℕ} (C : AffineCurve r D)
    (v : CurveVal C.FuncField)
    (Φ : C.FuncField →ₐ[ℂ] LaurentSeries ℂ)
    (hΦ_val : ∀ x : C.FuncField,
      (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (Φ x) = v.val x)
    (f P : MvPolynomial (Fin r) ℂ)
    (hf_deg : f.totalDegree ≤ 1)
    (hf_nc : ∀ c : ℂ, Ideal.Quotient.mk C.P f ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c))
    (hP_deg : P.totalDegree ≤ 1)
    (hP_nc : ∀ c : ℂ, Ideal.Quotient.mk C.P P ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c))
    (hf_pole : 0 < v.poleOrder (C.toFunc f))
    (hP_pole : 0 < v.poleOrder (C.toFunc P))
    (hΦ_f : Φ (C.toFunc f) = HahnSeries.single (-(v.poleOrder (C.toFunc f) : ℤ)) (1 : ℂ))
    (S : Finset (Fin r → ℂ))
    (hS_card : 2 * D * D < S.card)
    (B : ℕ) (hB : 1 ≤ B)
    (hS_pts : ∀ x ∈ S, x ∈ MvPolynomial.zeroLocus ℂ C.P ∧
      (∃ nf : ℤ, MvPolynomial.eval x f = (nf : ℂ) ∧ |nf| ≤ (B : ℤ)) ∧
      (∃ nP : ℤ, MvPolynomial.eval x P = (nP : ℂ) ∧ |nP| ≤ (B : ℤ))) :
    let w := v.poleOrder (C.toFunc P)
    let lam := (Φ (C.toFunc P)).coeff (-(w : ℤ))
    lam ≠ 0 ∧ IsAlgebraic ℚ lam ∧ (minpoly ℚ lam).natDegree ≤ D ∧
      algLogHeight lam ≤
        Real.log (((D + 1 : ℝ) * (((D + 1) ^ 2).factorial : ℝ)) * (B : ℝ) ^ (2 * D * (D + 1) ^ 2)) := by
  classical
  set d := v.poleOrder (C.toFunc f)
  set w := v.poleOrder (C.toFunc P)
  set lam := (Φ (C.toFunc P)).coeff (-(w : ℤ))
  -- Step 1: `Φ (C.toFunc P)` has order `-w` and nonzero leading coefficient `lam`.
  have hΦP_val : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (Φ (C.toFunc P)) =
      WithZero.exp (w : ℤ) := by
    rw [hΦ_val, v.val_eq_exp_poleOrder hP_pole]
  have hΦP_ne : Φ (C.toFunc P) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hΦP_val; exact WithZero.zero_ne_coe hΦP_val
  have hΦP_ord : (Φ (C.toFunc P)).order = -(w : ℤ) := by
    have h1 := valuation_laurentSeries_eq_exp_neg_order hΦP_ne
    rw [hΦP_val] at h1
    have := WithZero.exp_injective h1
    omega
  have hlam_ne : lam ≠ 0 := by
    dsimp [lam]; rw [← hΦP_ord]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hΦP_ne
  -- Step 2: Obtain a nontrivial `ℂ`-relation of bidegree `≤ (D, D)` between `f` and `P`.
  obtain ⟨c, hc_ne, hc_rel⟩ := exists_bidegree_rel_of_finrank_le
    (transcendental_of_poleOrder_pos v hf_pole)
    (transcendental_of_poleOrder_pos v hP_pole)
    (C.finrank_le f hf_deg hf_nc)
    (C.finrank_le P hP_deg hP_nc)
  -- The polynomial `∑ p, C (c p) * f^p.1 * P^p.2` lies in `C.P`, hence vanishes on every `x ∈ S`.
  have hrel_mem_P : ∑ p : Fin (D + 1) × Fin (D + 1),
      MvPolynomial.C (c p) * f ^ p.1.1 * P ^ p.2.1 ∈ C.P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply IsFractionRing.injective C.CoordRing C.FuncField
    rw [map_zero, map_sum, map_sum]
    convert hc_rel using 2 with p
    simp only [map_mul, map_pow, AffineCurve.toFunc]
    congr 2
  -- Step 3: Build integer evaluation matrix on `S` and extract a bounded integer kernel vector `u`.
  have hnf_ex : ∀ x : S, ∃ nf : ℤ, MvPolynomial.eval x.1 f = (nf : ℂ) ∧ |nf| ≤ (B : ℤ) :=
    fun x => (hS_pts x.1 x.2).2.1
  have hnP_ex : ∀ x : S, ∃ nP : ℤ, MvPolynomial.eval x.1 P = (nP : ℂ) ∧ |nP| ≤ (B : ℤ) :=
    fun x => (hS_pts x.1 x.2).2.2
  choose nf hnf_eval hnf_le using hnf_ex
  choose nP hnP_eval hnP_le using hnP_ex
  let I := Fin (D + 1) × Fin (D + 1)
  let M : Matrix S I ℤ := Matrix.of fun x p => nf x ^ p.1.1 * nP x ^ p.2.1
  have hK_pos : (1 : ℤ) ≤ (B : ℤ) ^ (2 * D) := one_le_pow₀ (by exact_mod_cast hB)
  have hM_bound : ∀ (x : S) (p : I), |M x p| ≤ (B : ℤ) ^ (2 * D) := by
    intro x p
    dsimp [M]
    rw [abs_mul, abs_pow, abs_pow]
    have h1 : |nf x| ^ p.1.1 ≤ (B : ℤ) ^ D :=
      le_trans (pow_le_pow_left₀ (abs_nonneg _) (hnf_le x) p.1.1)
        (pow_le_pow_right₀ (by exact_mod_cast hB) (Nat.lt_succ_iff.mp p.1.2))
    have h2 : |nP x| ^ p.2.1 ≤ (B : ℤ) ^ D :=
      le_trans (pow_le_pow_left₀ (abs_nonneg _) (hnP_le x) p.2.1)
        (pow_le_pow_right₀ (by exact_mod_cast hB) (Nat.lt_succ_iff.mp p.2.2))
    calc
      |nf x| ^ p.1.1 * |nP x| ^ p.2.1 ≤ (B : ℤ) ^ D * (B : ℤ) ^ D :=
        mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by omega) _)
      _ = (B : ℤ) ^ (2 * D) := by rw [← pow_add, two_mul]
  have hkerC : ∃ c' : I → ℂ, (∃ p, c' p ≠ 0) ∧ ∀ x : S, ∑ p : I, (M x p : ℂ) * c' p = 0 := by
    refine ⟨c, hc_ne, fun x => ?_⟩
    have hzero := (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mp (hS_pts x.1 x.2).1 _ hrel_mem_P
    simp only [map_sum, map_mul, map_pow, Algebra.algebraMap_self,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_id] at hzero
    have hzero' : ∑ p : I, c p * (nf x : ℂ) ^ p.1.1 * (nP x : ℂ) ^ p.2.1 = 0 := by
      convert hzero using 2 with p
      rw [← hnf_eval x, ← hnP_eval x, MvPolynomial.eval_C]
    rw [← hzero']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [M, Matrix.of_apply, Int.cast_mul, Int.cast_pow]
    ring
  obtain ⟨u, hu_ne, hu_bound, hu_ker⟩ := exists_int_kernel_bounded M hK_pos hM_bound hkerC
  have hcardI : Fintype.card I = (D + 1) ^ 2 := by simp [I, sq]
  -- Step 4: The integer polynomial `G_poly` vanishes on `S`, hence lies in `C.P` by `C.vanish_of_card_gt`.
  let G_poly : MvPolynomial (Fin r) ℂ :=
    ∑ p : I, MvPolynomial.C (u p : ℂ) * f ^ p.1.1 * P ^ p.2.1
  have hG_deg : G_poly.totalDegree ≤ 2 * D := by
    refine MvPolynomial.totalDegree_finsetSum_le fun p _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    refine le_trans (add_le_add (MvPolynomial.totalDegree_mul _ _) (MvPolynomial.totalDegree_pow _ _)) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have h1 := MvPolynomial.totalDegree_pow f p.1.1
    have hfp : p.1.1 ≤ D := Nat.lt_succ_iff.mp p.1.2
    have hPp : p.2.1 ≤ D := Nat.lt_succ_iff.mp p.2.2
    nlinarith only [h1, hf_deg, hP_deg, hfp, hPp]
  have hG_mem_P : G_poly ∈ C.P := by
    refine C.vanish_of_card_gt G_poly S (fun x hx => ⟨(hS_pts x hx).1, ?_⟩) ?_
    · simp only [G_poly, map_sum, map_mul, map_pow, MvPolynomial.eval_C]
      have hkx := hu_ker ⟨x, hx⟩
      have hcast := congrArg (Int.cast : ℤ → ℂ) hkx
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, M, Matrix.of_apply, Int.cast_pow] at hcast
      rw [← hcast]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hnf_eval ⟨x, hx⟩, hnP_eval ⟨x, hx⟩]; ring
    · nlinarith only [hG_deg, hS_card]
  have hG_func : ∑ p : I, algebraMap ℂ C.FuncField (u p : ℂ) *
      (C.toFunc f) ^ p.1.1 * (C.toFunc P) ^ p.2.1 = 0 := by
    have hq : Ideal.Quotient.mk C.P G_poly = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hG_mem_P
    have h0 : algebraMap C.CoordRing C.FuncField (Ideal.Quotient.mk C.P G_poly) = 0 := by
      rw [hq, map_zero]
    rw [← h0]
    simp only [G_poly, map_sum, map_mul, map_pow, AffineCurve.toFunc]
    rfl
  -- Step 5: Apply `Φ` and extract the maximal `d * i + w * j` coefficient!
  have hΦ_sum : ∑ p : I, HahnSeries.C (u p : ℂ) * (Φ (C.toFunc f)) ^ p.1.1 * (Φ (C.toFunc P)) ^ p.2.1 = 0 := by
    have h := congrArg Φ hG_func
    simp only [map_sum, map_mul, map_pow, AlgHom.commutes, map_zero, LaurentSeries.algebraMap_apply] at h
    exact h
  let supp : Finset I := Finset.univ.filter fun p : I => u p ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hu_ne
    exact ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩
  let M_ord : ℕ := supp.sup' hsupp_ne fun p => d * p.1.1 + w * p.2.1
  let topSet : Finset I := supp.filter fun p => d * p.1.1 + w * p.2.1 = M_ord
  have htop_ne : topSet.Nonempty := by
    obtain ⟨p₁, hp₁, heq⟩ := Finset.exists_mem_eq_sup' hsupp_ne (fun p => d * p.1.1 + w * p.2.1)
    exact ⟨p₁, Finset.mem_filter.mpr ⟨hp₁, heq.symm⟩⟩
  -- For each `p : I`, compute the `(-M_ord)`-th coefficient of `C (u p) * (Φ f)^i * (Φ P)^j`.
  have hterm_coeff : ∀ p : I,
      (HahnSeries.C (u p : ℂ) * (Φ (C.toFunc f)) ^ p.1.1 * (Φ (C.toFunc P)) ^ p.2.1).coeff (-(M_ord : ℤ)) =
        if p ∈ topSet then (u p : ℂ) * lam ^ p.2.1 else 0 := by
    intro p
    by_cases hup : u p = 0
    · have hnot : p ∉ topSet := fun hm => (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2 hup
      simp [hup, hnot]
    · have hp_supp : p ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup⟩
      have hord_le : d * p.1.1 + w * p.2.1 ≤ M_ord :=
        Finset.le_sup' (fun q : I => d * q.1.1 + w * q.2.1) hp_supp
      -- Compute `(Φ f)^i * (Φ P)^j`.
      have hf_pow : (Φ (C.toFunc f)) ^ p.1.1 = HahnSeries.single (-(d * p.1.1 : ℤ)) (1 : ℂ) := by
        have hexp : p.1.1 • (-(d : ℤ)) = -(d * p.1.1 : ℤ) := by
          rw [nsmul_eq_mul]; ring
        rw [hΦ_f, HahnSeries.single_pow, one_pow, hexp]
      have hP_pow_val : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
          ((Φ (C.toFunc P)) ^ p.2.1) = WithZero.exp ((w * p.2.1 : ℕ) : ℤ) := by
        rw [map_pow, hΦP_val, ← WithZero.exp_nsmul]
        simp [mul_comm]
      have hP_pow_ne : (Φ (C.toFunc P)) ^ p.2.1 ≠ 0 := pow_ne_zero p.2.1 hΦP_ne
      have hP_pow_ord : ((Φ (C.toFunc P)) ^ p.2.1).order = -((w * p.2.1 : ℕ) : ℤ) := by
        have h1 := valuation_laurentSeries_eq_exp_neg_order hP_pow_ne
        rw [hP_pow_val] at h1
        have := WithZero.exp_injective h1
        omega
      have hP_pow_lead : ((Φ (C.toFunc P)) ^ p.2.1).coeff (-((w * p.2.1 : ℕ) : ℤ)) = lam ^ p.2.1 := by
        have hgen : ∀ k : ℕ, ((Φ (C.toFunc P)) ^ k).leadingCoeff = lam ^ k := by
          intro k
          induction k with
          | zero => simp [HahnSeries.leadingCoeff_one]
          | succ k ih =>
            rw [pow_succ, pow_succ, HahnSeries.leadingCoeff_mul, ih,
              HahnSeries.leadingCoeff_eq, hΦP_ord]
        rw [← hP_pow_ord, ← HahnSeries.leadingCoeff_eq]
        exact hgen p.2.1
      rw [hf_pow, mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
      have hmul_single : (HahnSeries.single (-(d * p.1.1 : ℤ)) (1 : ℂ) * (Φ (C.toFunc P)) ^ p.2.1).coeff
          (-(M_ord : ℤ)) = ((Φ (C.toFunc P)) ^ p.2.1).coeff (-(M_ord : ℤ) + (d * p.1.1 : ℤ)) := by
        have hsub : -(M_ord : ℤ) = (-(M_ord : ℤ) + (d * p.1.1 : ℤ)) + (-(d * p.1.1 : ℤ)) := by ring
        conv_lhs => rw [hsub]
        rw [HahnSeries.coeff_single_mul_add, one_mul]
      rw [hmul_single]
      by_cases htop : p ∈ topSet
      · rw [if_pos htop]
        have heq_ord : d * p.1.1 + w * p.2.1 = M_ord := (Finset.mem_filter.mp htop).2
        have hidx : -(M_ord : ℤ) + (d * p.1.1 : ℤ) = -((w * p.2.1 : ℕ) : ℤ) := by
          push_cast; omega
        rw [hidx, hP_pow_lead]
      · rw [if_neg htop]
        have hlt_ord : d * p.1.1 + w * p.2.1 < M_ord := by
          have hne : d * p.1.1 + w * p.2.1 ≠ M_ord := fun h =>
            htop (Finset.mem_filter.mpr ⟨hp_supp, h⟩)
          omega
        have hlt_coeff : -(M_ord : ℤ) + (d * p.1.1 : ℤ) < ((Φ (C.toFunc P)) ^ p.2.1).order := by
          rw [hP_pow_ord]; push_cast; omega
        rw [HahnSeries.coeff_eq_zero_of_lt_order hlt_coeff, mul_zero]
  -- Define univariate integer polynomial `Q : ℤ[X]` from `topSet`.
  let Q : ℤ[X] := ∑ p ∈ topSet, Polynomial.C (u p) * Polynomial.X ^ p.2.1
  have htop_inj : ∀ p₁ ∈ topSet, ∀ p₂ ∈ topSet, p₁.2 = p₂.2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h2
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2' := (Finset.mem_filter.mp hp₂).2
    have h2val : p₁.2.1 = p₂.2.1 := congrArg Fin.val h2
    have h1val : p₁.1.1 = p₂.1.1 := by
      have : d * p₁.1.1 = d * p₂.1.1 := by rw [h2val] at h1; omega
      exact Nat.eq_of_mul_eq_mul_left hf_pole this
    exact Prod.ext (Fin.ext h1val) h2
  have hQ_coeff : ∀ j : ℕ, Q.coeff j =
      if h : ∃ p ∈ topSet, p.2.1 = j then u h.choose else 0 := by
    intro j
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    split_ifs with hex
    · set p₀ := hex.choose
      have hp₀_mem : p₀ ∈ topSet := hex.choose_spec.1
      have hp₀_j : p₀.2.1 = j := hex.choose_spec.2
      rw [Finset.sum_eq_single p₀]
      · simp [hp₀_j]
      · intro p hp hne
        rw [if_neg]
        intro heq
        exact hne (htop_inj p hp p₀ hp₀_mem (Fin.ext (heq.symm.trans hp₀_j.symm)))
      · intro h; exact absurd hp₀_mem h
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [if_neg]
      intro heq
      exact hex ⟨p, hp, heq.symm⟩
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨p₁, hp₁⟩ := htop_ne
    intro h0
    have hc := congrArg (fun q : ℤ[X] => q.coeff p₁.2.1) h0
    rw [Polynomial.coeff_zero, hQ_coeff, dif_pos ⟨p₁, hp₁, rfl⟩] at hc
    set p₀ := (⟨p₁, hp₁, rfl⟩ : ∃ p ∈ topSet, p.2.1 = p₁.2.1).choose
    have hp₀_mem : p₀ ∈ topSet := (⟨p₁, hp₁, rfl⟩ : ∃ p ∈ topSet, p.2.1 = p₁.2.1).choose_spec.1
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀_mem).1).2 hc
  have hQ_deg : Q.natDegree ≤ D := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hQ_coeff, dif_neg]
    rintro ⟨p, _, rfl⟩
    exact not_lt_of_ge (Nat.lt_succ_iff.mp p.2.2) hj
  have hQ_root : Polynomial.aeval lam Q = 0 := by
    have hcoeff0 := congrArg (fun g : LaurentSeries ℂ => g.coeff (-(M_ord : ℤ))) hΦ_sum
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_sum] at hcoeff0
    have hsum_top : ∑ p : I,
        (HahnSeries.C (u p : ℂ) * (Φ (C.toFunc f)) ^ p.1.1 * (Φ (C.toFunc P)) ^ p.2.1).coeff (-(M_ord : ℤ)) =
        ∑ p ∈ topSet, (u p : ℂ) * lam ^ p.2.1 := by
      rw [Finset.sum_congr rfl fun p _ => hterm_coeff p, ← Finset.sum_filter]
      congr 1; ext p; simp
    rw [hsum_top] at hcoeff0
    simp only [Q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact hcoeff0
  have hQ_rat_ne : Q.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr hQ_ne
  have hQ_rat_root : Polynomial.aeval lam (Q.map (Int.castRingHom ℚ)) = 0 := by
    change Polynomial.aeval lam (Q.map (algebraMap ℤ ℚ)) = 0
    rwa [Polynomial.aeval_map_algebraMap]
  have hlam_alg : IsAlgebraic ℚ lam := ⟨Q.map (Int.castRingHom ℚ), hQ_rat_ne, hQ_rat_root⟩
  have hlam_deg : (minpoly ℚ lam).natDegree ≤ D := by
    have hdvd : minpoly ℚ lam ∣ Q.map (Int.castRingHom ℚ) := minpoly.dvd ℚ lam hQ_rat_root
    have hle := Polynomial.natDegree_le_of_dvd hdvd hQ_rat_ne
    rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int] at hle
    exact le_trans hle hQ_deg
  -- Step 6: Apply `algLogHeight_le_of_intPoly`!
  have hsum_Q_bound : (Q.sum fun _ a => (|a| : ℝ)) ≤
      ((D + 1 : ℝ) * (((D + 1) ^ 2).factorial : ℝ)) * (B : ℝ) ^ (2 * D * (D + 1) ^ 2) := by
    rw [Polynomial.sum_def]
    have hsub : Q.support ⊆ Finset.range (D + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Polynomial.le_natDegree_of_mem_supp j hj) hQ_deg))
    have h1 : ∑ j ∈ Q.support, (|Q.coeff j| : ℝ) ≤ ∑ j ∈ Finset.range (D + 1), (|Q.coeff j| : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    let M_bd : ℝ := (((D + 1) ^ 2).factorial : ℝ) * (B : ℝ) ^ (2 * D * (D + 1) ^ 2)
    have h2 : ∑ j ∈ Finset.range (D + 1), (|Q.coeff j| : ℝ) ≤ ∑ _j ∈ Finset.range (D + 1), M_bd := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hQ_coeff]
      split_ifs with hex
      · have hb := hu_bound hex.choose
        rw [hcardI, ← pow_mul] at hb
        dsimp [M_bd]
        exact_mod_cast hb
      · rw [Int.cast_zero, abs_zero]; positivity
    have h3 : ∑ _j ∈ Finset.range (D + 1), M_bd =
        ((D + 1 : ℝ) * (((D + 1) ^ 2).factorial : ℝ)) * (B : ℝ) ^ (2 * D * (D + 1) ^ 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [M_bd]; push_cast; ring
    exact le_trans h1 (h3 ▸ h2)
  have hsum_Q_pos : 0 < Q.sum fun _ a => (|a| : ℝ) := by
    obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hQ_ne
    have hcj : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hpos_j : (0 : ℝ) < (|Q.coeff j| : ℝ) := abs_pos.mpr (Int.cast_ne_zero.mpr hcj)
    rw [Polynomial.sum_def]
    exact lt_of_lt_of_le hpos_j
      (Finset.single_le_sum (f := fun i => (|Q.coeff i| : ℝ)) (fun _ _ => by positivity) hj)
  refine ⟨hlam_ne, hlam_alg, hlam_deg, ?_⟩
  exact le_trans (algLogHeight_le_of_intPoly hQ_ne hQ_root)
    (Real.log_le_log hsum_Q_pos hsum_Q_bound)

end LeadingCoeffArithmetic

/-! ### Part 4: Backward Slot Assignment, Changing-Step Bound, and `J`-Value Count (§6) -/

section ChangingStepsAndJCount

/-- If `α, β : ℂ` are algebraic over `ℚ` of degrees `≤ D` and `β ≠ 0`, then `α ^ m / β ^ n`
is algebraic over `ℚ` of degree at most `D * D`. -/
lemma minpoly_natDegree_div_pow_le {D m n : ℕ} {α β : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (_hβ0 : β ≠ 0)
    (hdα : (minpoly ℚ α).natDegree ≤ D) (hdβ : (minpoly ℚ β).natDegree ≤ D) :
    IsAlgebraic ℚ (α ^ m / β ^ n) ∧ (minpoly ℚ (α ^ m / β ^ n)).natDegree ≤ D * D := by
  let K₁ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  have hfin₁ : Module.Finite ℚ K₁ := IntermediateField.adjoin.finiteDimensional hα.isIntegral
  have hrank₁ : Module.finrank ℚ K₁ ≤ D := by
    rw [IntermediateField.adjoin.finrank hα.isIntegral]; exact hdα
  let K₂ : IntermediateField K₁ ℂ := IntermediateField.adjoin K₁ ({β} : Set ℂ)
  have hβ_int : IsIntegral K₁ β := hβ.isIntegral.tower_top
  have hfin₂ : Module.Finite K₁ K₂ := IntermediateField.adjoin.finiteDimensional hβ_int
  have hrank₂ : Module.finrank K₁ K₂ ≤ D := by
    rw [IntermediateField.adjoin.finrank hβ_int]
    have hmap_ne : (minpoly ℚ β).map (algebraMap ℚ K₁) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ K₁).injective).mpr (minpoly.ne_zero hβ.isIntegral)
    have hmap_root : Polynomial.aeval β ((minpoly ℚ β).map (algebraMap ℚ K₁)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap, minpoly.aeval]
    have hdvd : minpoly K₁ β ∣ (minpoly ℚ β).map (algebraMap ℚ K₁) := minpoly.dvd K₁ β hmap_root
    have hle := Polynomial.natDegree_le_of_dvd hdvd hmap_ne
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K₁).injective] at hle
    exact le_trans hle hdβ
  have hfin_tot : Module.Finite ℚ K₂ := Module.Finite.trans K₁ K₂
  have hrank_tot : Module.finrank ℚ K₂ ≤ D * D := by
    haveI : Module.Free K₁ K₂ := Module.Free.of_divisionRing K₁ K₂
    rw [← Module.finrank_mul_finrank ℚ K₁ K₂]
    exact Nat.mul_le_mul hrank₁ hrank₂
  have hα_mem : α ∈ K₂ :=
    K₂.algebraMap_mem ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have hβ_mem : β ∈ K₂ := IntermediateField.mem_adjoin_simple_self K₁ β
  have hγ_mem : α ^ m / β ^ n ∈ K₂ := div_mem (pow_mem hα_mem m) (pow_mem hβ_mem n)
  let γ : K₂ := ⟨α ^ m / β ^ n, hγ_mem⟩
  have hγ_int : IsIntegral ℚ γ := Algebra.IsIntegral.isIntegral γ
  let valQ : K₂ →ₐ[ℚ] ℂ := K₂.val.restrictScalars ℚ
  have hvalQ_inj : Function.Injective valQ := Subtype.val_injective
  have hmin_eq : minpoly ℚ (α ^ m / β ^ n) = minpoly ℚ γ :=
    minpoly.algHom_eq valQ hvalQ_inj γ
  have hγ_alg : IsAlgebraic ℚ (α ^ m / β ^ n) := by
    refine ⟨minpoly ℚ γ, minpoly.ne_zero hγ_int, ?_⟩
    have h1 := congrArg valQ (minpoly.aeval ℚ γ)
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at h1
    exact h1
  refine ⟨hγ_alg, ?_⟩
  rw [hmin_eq, ← IntermediateField.adjoin.finrank hγ_int]
  exact le_trans (Submodule.finrank_le (IntermediateField.adjoin ℚ ({γ} : Set K₂)).toSubmodule) hrank_tot

/-- **Uniform separation gap in `AlgHeightGroup` (§6):**
Distinct elements `(1 / w₁) • [a₁]` and `(1 / w₂) • [a₂]` with `1 ≤ w_i ≤ D` and
`deg_ℚ(a_i) ≤ D` have `normG` distance at least a positive constant depending only on `D`. -/
theorem normG_sub_gap_of_deg_le (D : ℕ) (hD : 1 ≤ D) :
    ∃ c_gap : ℝ, 0 < c_gap ∧
      ∀ (a₁ a₂ : AlgUnit) (w₁ w₂ : ℕ), 1 ≤ w₁ → w₁ ≤ D → 1 ≤ w₂ → w₂ ≤ D →
        (minpoly ℚ a₁.1).natDegree ≤ D → (minpoly ℚ a₂.1).natDegree ≤ D →
        ((w₁ : ℚ)⁻¹) • AlgHeightGroup.ofUnit a₁ = ((w₂ : ℚ)⁻¹) • AlgHeightGroup.ofUnit a₂ ∨
        c_gap ≤ AlgHeightGroup.normG
          (((w₁ : ℚ)⁻¹) • AlgHeightGroup.ofUnit a₁ - ((w₂ : ℚ)⁻¹) • AlgHeightGroup.ofUnit a₂) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := algLogHeight_pos_gap (D * D)
  have hDD_pos : (0 : ℝ) < ((D * D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hD hD)
  refine ⟨c₀ / ((D * D : ℕ) : ℝ), div_pos hc₀_pos hDD_pos, fun a₁ a₂ w₁ w₂ hw₁1 hw₁D hw₂1 hw₂D hd₁ hd₂ => ?_⟩
  set g₁ := ((w₁ : ℚ)⁻¹) • AlgHeightGroup.ofUnit a₁
  set g₂ := ((w₂ : ℚ)⁻¹) • AlgHeightGroup.ofUnit a₂
  by_cases heq : g₁ = g₂
  · exact Or.inl heq
  · right
    have hw₁₂_pos : 0 < w₁ * w₂ := Nat.mul_pos hw₁1 hw₂1
    have hsmul_eq : (w₁ * w₂) • (g₁ - g₂) = AlgHeightGroup.ofUnit (a₁ ^ w₂ / a₂ ^ w₁) := by
      rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ]
      dsimp only [g₁, g₂]
      rw [smul_smul, smul_smul]
      have hw₁_ne : (w₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hw₂_ne : (w₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : ((w₁ * w₂ : ℕ) : ℚ) * (w₁ : ℚ)⁻¹ = (w₂ : ℚ) := by push_cast; field_simp [hw₁_ne]
      have h2 : ((w₁ * w₂ : ℕ) : ℚ) * (w₂ : ℚ)⁻¹ = (w₁ : ℚ) := by push_cast; field_simp [hw₂_ne]
      rw [h1, h2, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
        ← AlgHeightGroup.ofUnit_pow, ← AlgHeightGroup.ofUnit_pow, ← AlgHeightGroup.ofUnit_div]
    have hne0 : (w₁ * w₂) • (g₁ - g₂) ≠ 0 := fun h0 => by
      have hsub0 : g₁ - g₂ = 0 := AlgHeightGroup.nsmul_inj hw₁₂_pos (by simpa using h0)
      exact heq (sub_eq_zero.mp hsub0)
    have hnot_root : ¬∃ n : ℕ, 0 < n ∧ (a₁ ^ w₂ / a₂ ^ w₁).1 ^ n = 1 := by
      intro hroot
      apply hne0
      rw [hsmul_eq, ← AlgHeightGroup.ofUnit_one, AlgHeightGroup.ofUnit_eq_iff, div_one]
      exact hroot
    have hdeg_div := minpoly_natDegree_div_pow_le (m := w₂) (n := w₁) a₁.2.2 a₂.2.2 a₂.2.1 hd₁ hd₂
    have hval_div : (a₁ ^ w₂ / a₂ ^ w₁).1 = a₁.1 ^ w₂ / a₂.1 ^ w₁ := by
      rw [AlgUnit.val_div, AlgUnit.val_pow, AlgUnit.val_pow]
    have hge_c₀ : c₀ ≤ algLogHeight (a₁ ^ w₂ / a₂ ^ w₁).1 := by
      rcases hc₀ (a₁ ^ w₂ / a₂ ^ w₁).1 (a₁ ^ w₂ / a₂ ^ w₁).2.1 (a₁ ^ w₂ / a₂ ^ w₁).2.2
          (by rw [hval_div]; exact hdeg_div.2) with hr | hge
      · exact absurd hr hnot_root
      · exact hge
    have hnorm_eq : ((w₁ * w₂ : ℕ) : ℝ) * AlgHeightGroup.normG (g₁ - g₂) =
        algLogHeight (a₁ ^ w₂ / a₂ ^ w₁).1 := by
      rw [← AlgHeightGroup.normG_nsmul, hsmul_eq, AlgHeightGroup.normG_ofUnit]
    have hw₁₂_le : ((w₁ * w₂ : ℕ) : ℝ) ≤ ((D * D : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hw₁D hw₂D
    rw [div_le_iff₀ hDD_pos]
    calc
      c₀ ≤ ((w₁ * w₂ : ℕ) : ℝ) * AlgHeightGroup.normG (g₁ - g₂) := hnorm_eq ▸ hge_c₀
      _ ≤ ((D * D : ℕ) : ℝ) * AlgHeightGroup.normG (g₁ - g₂) :=
            mul_le_mul_of_nonneg_right hw₁₂_le (AlgHeightGroup.normG_nonneg _)
      _ = AlgHeightGroup.normG (g₁ - g₂) * ((D * D : ℕ) : ℝ) := mul_comm _ _

/-- `blockAvgG` is nonexpansive in the `L^∞`-norm on `AlgHeightGroup`. -/
lemma normG_blockAvgG_le {s : ℕ} (blk : Fin s → ℕ) (y : Fin s → AlgHeightGroup)
    {H : ℝ} (hH : ∀ u, AlgHeightGroup.normG (y u) ≤ H) (u : Fin s) :
    AlgHeightGroup.normG (AlgHeightGroup.blockAvgG blk y u) ≤ H := by
  rw [AlgHeightGroup.blockAvgG_apply, AlgHeightGroup.normG_smul]
  have hpos : (0 : ℝ) < ((slotBlock blk u).card : ℝ) := Nat.cast_pos.mpr (slotBlock_pos blk u)
  have habs : |((((slotBlock blk u).card : ℚ)⁻¹ : ℚ) : ℝ)| = ((slotBlock blk u).card : ℝ)⁻¹ := by
    push_cast; exact abs_of_pos (inv_pos.mpr hpos)
  rw [habs]
  calc
    ((slotBlock blk u).card : ℝ)⁻¹ * AlgHeightGroup.normG (∑ v ∈ slotBlock blk u, y v)
        ≤ ((slotBlock blk u).card : ℝ)⁻¹ * ∑ v ∈ slotBlock blk u, AlgHeightGroup.normG (y v) :=
          mul_le_mul_of_nonneg_left (AlgHeightGroup.normG_sum_le _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ ((slotBlock blk u).card : ℝ)⁻¹ * ∑ _v ∈ slotBlock blk u, H :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hH v) (inv_nonneg.mpr hpos.le)
    _ = H := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

lemma normG_le_of_blockAvgG_rec {s n : ℕ} (blks : Fin n → (Fin s → ℕ))
    (x : Fin (n + 1) → (Fin s → AlgHeightGroup))
    (hrec : ∀ t : Fin n, x t.castSucc = AlgHeightGroup.blockAvgG (blks t) (x t.succ))
    {H : ℝ} (hH : ∀ u, AlgHeightGroup.normG (x (Fin.last n) u) ≤ H) :
    ∀ t u, AlgHeightGroup.normG (x t u) ≤ H := by
  intro t
  have hdesc : ∀ d : ℕ, (hd : d ≤ n) → ∀ u, AlgHeightGroup.normG (x ⟨n - d, by omega⟩ u) ≤ H := by
    intro d
    induction d with
    | zero =>
      intro _ u
      have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [hlast]; exact hH u
    | succ d ih =>
      intro hd u
      have hidx : (⟨n - (d + 1), by omega⟩ : Fin (n + 1)) = (⟨n - (d + 1), by omega⟩ : Fin n).castSucc := rfl
      have hsucc : (⟨n - (d + 1), by omega⟩ : Fin n).succ = ⟨n - d, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hrec ⟨n - (d + 1), by omega⟩, hsucc]
      exact normG_blockAvgG_le _ _ (ih (by omega)) u
  have heq : t = ⟨n - (n - t.1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq]
  exact hdesc (n - t.1) (by omega)

/-- Subsegment action of `avgProdQ` matches backward `blockAvgG` recurrence. -/
lemma mulVecG_avgProdQ_sub {s n : ℕ} (blks : Fin n → (Fin s → ℕ))
    (x : Fin (n + 1) → (Fin s → AlgHeightGroup))
    (hrec : ∀ t : Fin n, x t.castSucc = AlgHeightGroup.blockAvgG (blks t) (x t.succ))
    (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    AlgHeightGroup.mulVecG
      (AlgHeightGroup.avgProdQ (fun i : Fin (b - a) => blks ⟨a + i.1, by omega⟩))
      (x ⟨b, by omega⟩) = x ⟨a, by omega⟩ := by
  have hgen : ∀ len : ℕ, ∀ (a : ℕ) (h : a + len ≤ n),
      AlgHeightGroup.mulVecG
        (AlgHeightGroup.avgProdQ (fun i : Fin len => blks ⟨a + i.1, by omega⟩))
        (x ⟨a + len, by omega⟩) = x ⟨a, by omega⟩ := by
    intro len
    induction len with
    | zero =>
      intro a _
      rw [AlgHeightGroup.avgProdQ_zero, AlgHeightGroup.mulVecG_one]
      congr 1
    | succ len ih =>
      intro a h
      rw [AlgHeightGroup.avgProdQ_succ, AlgHeightGroup.mulVecG_mul]
      have hshift : (fun t : Fin len => blks ⟨a + t.succ.1, by omega⟩) =
          (fun t : Fin len => blks ⟨(a + 1) + t.1, by omega⟩) := by
        funext t; congr 1; ext; dsimp; omega
      rw [hshift]
      have hidx1 : (⟨a + (len + 1), by omega⟩ : Fin (n + 1)) = ⟨(a + 1) + len, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1, ih (a + 1) (by omega)]
      have hstep := hrec ⟨a, by omega⟩
      have h0 : (⟨a + (0 : Fin (len + 1)).1, by omega⟩ : Fin n) = ⟨a, by omega⟩ := Fin.ext (by simp)
      have hs : (⟨a, by omega⟩ : Fin n).succ = ⟨a + 1, by omega⟩ := Fin.ext (by simp)
      rw [h0, ← hs]
      exact hstep.symm
  have hlen : a + (b - a) = b := Nat.add_sub_cancel' hab
  have h := hgen (b - a) a (by omega)
  have hb_eq : (⟨a + (b - a), by omega⟩ : Fin (n + 1)) = ⟨b, by omega⟩ := Fin.ext hlen
  rwa [hb_eq] at h

/-- Recursive upper bound `changingStepBound s M` on the number of changing steps of `s` slots
with contraction depth `M`. -/
def changingStepBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | s + 2, M => M + (M + 1) * (s + 2) * changingStepBound (s + 1) M

lemma changingStepBound_mono {s₁ s₂ M : ℕ} (h : s₁ ≤ s₂) :
    changingStepBound s₁ M ≤ changingStepBound s₂ M := by
  induction s₂ with
  | zero =>
    have : s₁ = 0 := by omega
    subst this; exact le_rfl
  | succ s₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · refine le_trans (ih (by omega)) ?_
      cases s₂ with
      | zero => simp [changingStepBound]
      | succ s₂' =>
        simp only [changingStepBound]
        have h1 : 1 ≤ (M + 1) * (s₂' + 2) := Nat.mul_pos (Nat.succ_pos M) (by omega)
        calc
          changingStepBound (s₂' + 1) M
              ≤ (M + 1) * (s₂' + 2) * changingStepBound (s₂' + 1) M := Nat.le_mul_of_pos_left _ h1
          _ ≤ M + (M + 1) * (s₂' + 2) * changingStepBound (s₂' + 1) M := Nat.le_add_left _ _

lemma changingStepBound_le_pow (s M : ℕ) :
    changingStepBound s M ≤ (2 * max s 1 * (M + 1)) ^ s := by
  induction s with
  | zero => simp [changingStepBound]
  | succ s ih =>
    cases s with
    | zero => simp [changingStepBound]
    | succ s' =>
      simp only [changingStepBound]
      have hmax1 : max (s' + 2) 1 = s' + 2 := max_eq_left (by omega)
      have hmax0 : max (s' + 1) 1 = s' + 1 := max_eq_left (by omega)
      rw [hmax0] at ih
      rw [hmax1]
      have hbase_le : 2 * (s' + 1) * (M + 1) ≤ 2 * (s' + 2) * (M + 1) := by nlinarith
      have hih : changingStepBound (s' + 1) M ≤ (2 * (s' + 2) * (M + 1)) ^ (s' + 1) :=
        le_trans ih (Nat.pow_le_pow_left hbase_le (s' + 1))
      have hpow_pos : 1 ≤ (2 * (s' + 2) * (M + 1)) ^ (s' + 1) :=
        Nat.one_le_pow _ _ (by positivity)
      calc
        M + (M + 1) * (s' + 2) * changingStepBound (s' + 1) M
            ≤ (M + 1) * (s' + 2) * (2 * (s' + 2) * (M + 1)) ^ (s' + 1) +
              (M + 1) * (s' + 2) * (2 * (s' + 2) * (M + 1)) ^ (s' + 1) := by
                refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hih)
                calc
                  M ≤ (M + 1) * (s' + 2) := by nlinarith
                  _ ≤ (M + 1) * (s' + 2) * (2 * (s' + 2) * (M + 1)) ^ (s' + 1) :=
                    Nat.le_mul_of_pos_right _ hpow_pos
        _ = (2 * (s' + 2) * (M + 1)) * (2 * (s' + 2) * (M + 1)) ^ (s' + 1) := by ring
        _ = (2 * (s' + 2) * (M + 1)) ^ (s' + 2) := by rw [← pow_succ']

open Classical in
/-- **Changing-step count bound (§6):**
Given a backward `blockAvgG` recurrence on `s` slots in `AlgHeightGroup` with terminal norm `≤ H`,
separation gap `c > 0`, and contraction depth `M` satisfying `2 s² θ_s^M H < c`,
the number of steps `t : Fin n` with `x t.castSucc ≠ x t.succ` is at most `changingStepBound s M`. -/
theorem card_changing_steps_le {s M : ℕ} {c H : ℝ} (_hc : 0 < c) (_hH_nn : 0 ≤ H)
    (hM : ∀ s' : ℕ, 2 ≤ s' → s' ≤ s →
      2 * (s' : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (s' : ℝ) ^ 3))) ^ M * H < c) :
    ∀ {n : ℕ} (blks : Fin n → (Fin s → ℕ)) (x : Fin (n + 1) → (Fin s → AlgHeightGroup)),
      (∀ t : Fin n, x t.castSucc = AlgHeightGroup.blockAvgG (blks t) (x t.succ)) →
      (∀ u, AlgHeightGroup.normG (x (Fin.last n) u) ≤ H) →
      (∀ (t : Fin (n + 1)) (u v : Fin s), x t u = x t v ∨ c ≤ AlgHeightGroup.normG (x t u - x t v)) →
      (Finset.univ.filter fun t : Fin n => x t.castSucc ≠ x t.succ).card ≤ changingStepBound s M := by
  classical
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro n blks x hrec hH_last hgap
    rcases Nat.lt_or_ge s 2 with hs_lt | hs2
    · -- Base case `s = 0` or `s = 1`: `blockAvgG` is the identity, so zero changing steps.
      have hempty : (Finset.univ.filter fun t : Fin n => x t.castSucc ≠ x t.succ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t _ hne
        apply hne
        rw [hrec t]
        ext u
        have hsub : Subsingleton (Fin s) := ⟨fun a b => Fin.ext (by omega)⟩
        have hblk : slotBlock (blks t) u = {u} := by
          ext v; simp [slotBlock, Subsingleton.elim v u]
        rw [AlgHeightGroup.blockAvgG_apply, hblk, Finset.card_singleton, Finset.sum_singleton]
        simp
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · -- Inductive case `s ≥ 2`.
      have hH_all := normG_le_of_blockAvgG_rec blks x hrec hH_last
      -- Helper: on any disconnected subinterval `[a, b]` (`a ≤ b ≤ n`), at most `s * changingStepBound (s - 1) M` changes.
      have hdisc_bound : ∀ (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n),
          ¬ SlotsConnected (fun i : Fin (b - a) => blks ⟨a + i.1, by omega⟩) →
          ((Finset.univ : Finset (Fin n)).filter fun t =>
            a ≤ t.1 ∧ t.1 < b ∧ x t.castSucc ≠ x t.succ).card ≤ s * changingStepBound (s - 1) M := by
        intro a b hab hbn hnot_conn
        let len := b - a
        let subBlks : Fin len → (Fin s → ℕ) := fun i => blks ⟨a + i.1, by omega⟩
        -- For each `u : Fin s`, its connected component `C u` has `1 ≤ (C u).card < s`.
        let comp (u : Fin s) : Finset (Fin s) :=
          Finset.univ.filter fun v => Relation.ReflTransGen (SlotAdj subBlks) u v
        have hsymm : ∀ u v, Relation.ReflTransGen (SlotAdj subBlks) u v →
            Relation.ReflTransGen (SlotAdj subBlks) v u := by
          intro u v h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨t, ht⟩
            exact Relation.ReflTransGen.head ⟨t, ht.symm⟩ ih
        have hcomp_lt : ∀ u : Fin s, (comp u).card < s := by
          intro u
          by_contra hge
          apply hnot_conn
          have hle : (comp u).card ≤ s := by simpa using Finset.card_le_univ (comp u)
          have heq : comp u = Finset.univ := Finset.eq_univ_of_card (comp u) (by simp; omega)
          intro v₁ v₂
          have hv₁ : Relation.ReflTransGen (SlotAdj subBlks) u v₁ :=
            (Finset.mem_filter.mp (heq ▸ Finset.mem_univ v₁)).2
          have hv₂ : Relation.ReflTransGen (SlotAdj subBlks) u v₂ :=
            (Finset.mem_filter.mp (heq ▸ Finset.mem_univ v₂)).2
          exact (hsymm u v₁ hv₁).trans hv₂
        have hcomp_closed : ∀ (u : Fin s) (i : Fin len) (v : Fin s), v ∈ comp u →
            ∀ w : Fin s, subBlks i w = subBlks i v → w ∈ comp u := by
          intro u i v hv w hbw
          have hv' := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.tail ⟨i, hbw.symm⟩⟩
        -- Bound changing steps detected on each component `comp u`.
        have hper_u : ∀ u : Fin s,
            ((Finset.univ : Finset (Fin n)).filter fun t =>
              a ≤ t.1 ∧ t.1 < b ∧ ∃ v ∈ comp u, x t.castSucc v ≠ x t.succ v).card ≤
              changingStepBound (s - 1) M := by
          intro u
          set s' := (comp u).card
          have hs'_lt : s' < s := hcomp_lt u
          let e : Fin s' ≃ comp u := (Fintype.equivFinOfCardEq (Fintype.card_coe (comp u))).symm
          let blks' : Fin len → (Fin s' → ℕ) := fun i j => subBlks i (e j).1
          let x' : Fin (len + 1) → (Fin s' → AlgHeightGroup) :=
            fun i j => x ⟨a + i.1, by omega⟩ (e j).1
          have hrec' : ∀ i : Fin len, x' i.castSucc = AlgHeightGroup.blockAvgG (blks' i) (x' i.succ) := by
            intro i
            ext j
            dsimp only [x']
            have hidx : (⟨a + i.castSucc.1, by omega⟩ : Fin (n + 1)) = (⟨a + i.1, by omega⟩ : Fin n).castSucc := rfl
            have hsucc : (⟨a + i.1, by omega⟩ : Fin n).succ = ⟨a + i.succ.1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx, hrec ⟨a + i.1, by omega⟩, hsucc,
              AlgHeightGroup.blockAvgG_apply, AlgHeightGroup.blockAvgG_apply]
            have hbij_blk : (slotBlock (blks' i) j).image (fun k => (e k).1) =
                slotBlock (blks ⟨a + i.1, by omega⟩) (e j).1 := by
              ext w
              simp only [Finset.mem_image, slotBlock, Finset.mem_filter, Finset.mem_univ, true_and, blks']
              constructor
              · rintro ⟨k, hk, rfl⟩; exact hk
              · intro hw
                have hw_mem : w ∈ comp u := hcomp_closed u i (e j).1 (e j).2 w hw
                exact ⟨e.symm ⟨w, hw_mem⟩, by simpa using hw, by simp⟩
            have hinj_e : Function.Injective (fun k : Fin s' => (e k).1) :=
              Subtype.val_injective.comp e.injective
            have hcard_eq : (slotBlock (blks ⟨a + i.1, by omega⟩) (e j).1).card =
                (slotBlock (blks' i) j).card := by
              rw [← hbij_blk, Finset.card_image_of_injective _ hinj_e]
            have hsum_eq : ∑ w ∈ slotBlock (blks ⟨a + i.1, by omega⟩) (e j).1,
                x ⟨a + i.succ.1, by omega⟩ w =
                ∑ k ∈ slotBlock (blks' i) j, x ⟨a + i.succ.1, by omega⟩ (e k).1 := by
              rw [← hbij_blk, Finset.sum_image (fun k₁ _ k₂ _ h => hinj_e h)]
            rw [hcard_eq, hsum_eq]
          have hbound_x' := ih s' hs'_lt (fun s'' h2 hle => hM s'' h2 (le_trans hle hs'_lt.le))
            blks' x' hrec'
            (fun j => hH_all ⟨a + (Fin.last len).1, by omega⟩ (e j).1)
            (fun i j₁ j₂ => hgap ⟨a + i.1, by omega⟩ (e j₁).1 (e j₂).1)
          -- Inject filtered `Fin n` steps into `{i : Fin len | x' i.castSucc ≠ x' i.succ}`.
          let S_n := (Finset.univ : Finset (Fin n)).filter fun t =>
            a ≤ t.1 ∧ t.1 < b ∧ ∃ v ∈ comp u, x t.castSucc v ≠ x t.succ v
          let S_len := (Finset.univ : Finset (Fin len)).filter fun i => x' i.castSucc ≠ x' i.succ
          have hcard_le : S_n.card ≤ S_len.card := by
            by_cases hlen0 : len = 0
            · have hemp : S_n = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro t _ h; omega
              simp [hemp]
            · refine Finset.card_le_card_of_injOn
                (fun t => if h : t.1 < b then ⟨t.1 - a, by omega⟩ else ⟨0, by omega⟩) ?_ ?_
              · intro t ht
                rcases (Finset.mem_filter.mp ht).2 with ⟨ha, hb_lt, v, hv, hne⟩
                dsimp only
                rw [dif_pos hb_lt]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => hne ?_⟩
                have hj := congrFun heq (e.symm ⟨v, hv⟩)
                have h1 : (⟨a + (t.1 - a), by omega⟩ : Fin (n + 1)) = t.castSucc := Fin.ext (by dsimp; omega)
                have h2 : (⟨a + ((t.1 - a) + 1), by omega⟩ : Fin (n + 1)) = t.succ := Fin.ext (by dsimp; omega)
                simpa [x', h1, h2] using hj
              · intro t₁ ht₁ t₂ ht₂ heq
                have h1 := (Finset.mem_filter.mp ht₁).2
                have h2 := (Finset.mem_filter.mp ht₂).2
                dsimp only at heq
                rw [dif_pos h1.2.1, dif_pos h2.2.1] at heq
                have hval := congrArg Fin.val heq
                dsimp only at hval
                exact Fin.ext (by omega)
          exact le_trans hcard_le (le_trans hbound_x' (changingStepBound_mono (by omega)))
        -- Union over all `u : Fin s` covers every changing step in `[a, b)`.
        have hsub_u : ((Finset.univ : Finset (Fin n)).filter fun t => a ≤ t.1 ∧ t.1 < b ∧ x t.castSucc ≠ x t.succ) ⊆
            Finset.univ.biUnion fun u : Fin s =>
              (Finset.univ : Finset (Fin n)).filter fun t =>
                a ≤ t.1 ∧ t.1 < b ∧ ∃ v ∈ comp u, x t.castSucc v ≠ x t.succ v := by
          intro t ht
          rcases (Finset.mem_filter.mp ht).2 with ⟨ha, hb_lt, hne⟩
          have hex : ∃ u : Fin s, x t.castSucc u ≠ x t.succ u := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨u, hu⟩ := hex
          have hu_mem : u ∈ comp u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb_lt, u, hu_mem, hu⟩⟩
        calc
          ((Finset.univ : Finset (Fin n)).filter fun t => a ≤ t.1 ∧ t.1 < b ∧ x t.castSucc ≠ x t.succ).card
              ≤ ∑ u : Fin s, ((Finset.univ : Finset (Fin n)).filter fun t =>
                  a ≤ t.1 ∧ t.1 < b ∧ ∃ v ∈ comp u, x t.castSucc v ≠ x t.succ v).card :=
                le_trans (Finset.card_le_card hsub_u) Finset.card_biUnion_le
          _ ≤ ∑ _u : Fin s, changingStepBound (s - 1) M := Finset.sum_le_sum fun u _ => hper_u u
          _ = s * changingStepBound (s - 1) M := by simp
      -- Peel up to `M` shortest connected suffixes from the right!
      set B := changingStepBound (s - 1) M
      have hpeel : ∀ k : ℕ,
          (Finset.univ.filter fun t : Fin n => x t.castSucc ≠ x t.succ).card ≤
            k * (1 + s * B) + s * B ∨
          ∃ (a : ℕ) (ha : a ≤ n) (seg : Fin k → ℕ × ℕ)
            (hbd : ∀ j, a ≤ (seg j).1 ∧ (seg j).1 ≤ (seg j).2 ∧ (seg j).2 ≤ n),
            (∀ j₁ j₂ : Fin k, j₁ < j₂ → (seg j₁).2 ≤ (seg j₂).1) ∧
            (∀ j, SlotsConnected (fun i : Fin ((seg j).2 - (seg j).1) =>
              blks ⟨(seg j).1 + i.1, by have := hbd j; omega⟩)) ∧
            ((Finset.univ : Finset (Fin n)).filter fun t => a ≤ t.1 ∧ x t.castSucc ≠ x t.succ).card ≤
              k * (1 + s * B) := by
        intro k
        induction k with
        | zero =>
          right
          refine ⟨n, le_rfl, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
          have hemp : ((Finset.univ : Finset (Fin n)).filter fun t => n ≤ t.1 ∧ x t.castSucc ≠ x t.succ) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro t _ h; omega
          simp [hemp]
        | succ k ihk =>
          rcases ihk with hdone | ⟨a, ha, seg, hseg_bd, hseg_disj, hseg_conn, hseg_chg⟩
          · left; nlinarith
          · by_cases hconn_pre : SlotsConnected (fun i : Fin a => blks ⟨0 + i.1, by omega⟩)
            · -- `[0, a)` is connected (so `0 < a` since `s ≥ 2`). Take largest `a' < a` with `[a', a)` connected!
              have ha_pos : 0 < a := by
                by_contra h0
                have ha0 : a = 0 := by omega
                have hrel := hconn_pre ⟨0, by omega⟩ ⟨1, by omega⟩
                rcases Relation.ReflTransGen.cases_head hrel with heq | ⟨_, ⟨i, _⟩, _⟩
                · simp [Fin.ext_iff] at heq
                · have := i.2; omega
              let good : Finset ℕ := (Finset.range a).filter fun a' =>
                SlotsConnected (fun i : Fin (a - a') => blks ⟨a' + i.1, by omega⟩)
              have h0_good : 0 ∈ good := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_pos, ?_⟩
                have hsub : a - 0 = a := Nat.sub_zero a
                simpa [hsub] using hconn_pre
              let a' := good.max' ⟨0, h0_good⟩
              have ha'_mem : a' ∈ good := Finset.max'_mem good ⟨0, h0_good⟩
              have ha'_lt : a' < a := Finset.mem_range.mp (Finset.mem_filter.mp ha'_mem).1
              have ha'_conn : SlotsConnected (fun i : Fin (a - a') => blks ⟨a' + i.1, by omega⟩) :=
                (Finset.mem_filter.mp ha'_mem).2
              have ha'_succ_not_conn : ¬ SlotsConnected (fun i : Fin (a - (a' + 1)) => blks ⟨(a' + 1) + i.1, by omega⟩) := by
                intro hc
                by_cases hlt1 : a' + 1 < a
                · have hmem1 : a' + 1 ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt1, hc⟩
                  have hle := Finset.le_max' good (a' + 1) hmem1
                  omega
                · have hsub0 : a - (a' + 1) = 0 := by omega
                  have hrel := hc ⟨0, by omega⟩ ⟨1, by omega⟩
                  rcases Relation.ReflTransGen.cases_head hrel with heq | ⟨_, ⟨i, _⟩, _⟩
                  · simp [Fin.ext_iff] at heq
                  · have := i.2; omega
              have hmid_chg := hdisc_bound (a' + 1) a (by omega) ha ha'_succ_not_conn
              -- Count changing steps in `[a', n)` ≤ `1` (at `a'`) + `s * B` (in `[a'+1, a)`) + `k*(1+s*B)` (in `[a, n)`).
              have hsub_chg : ((Finset.univ : Finset (Fin n)).filter fun t => a' ≤ t.1 ∧ x t.castSucc ≠ x t.succ) ⊆
                  ({⟨a', by omega⟩} : Finset (Fin n)) ∪
                  (((Finset.univ : Finset (Fin n)).filter fun t => a' + 1 ≤ t.1 ∧ t.1 < a ∧ x t.castSucc ≠ x t.succ) ∪
                   ((Finset.univ : Finset (Fin n)).filter fun t => a ≤ t.1 ∧ x t.castSucc ≠ x t.succ)) := by
                intro t ht
                rcases (Finset.mem_filter.mp ht).2 with ⟨ht_ge, hne⟩
                simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases heq : t.1 = a'
                · exact Or.inl (Fin.ext heq)
                · by_cases hlt : t.1 < a
                  · exact Or.inr (Or.inl ⟨by omega, hlt, hne⟩)
                  · exact Or.inr (Or.inr ⟨by omega, hne⟩)
              have htot_chg : ((Finset.univ : Finset (Fin n)).filter fun t => a' ≤ t.1 ∧ x t.castSucc ≠ x t.succ).card ≤
                  (k + 1) * (1 + s * B) := by
                let S_mid := (Finset.univ : Finset (Fin n)).filter fun t => a' + 1 ≤ t.1 ∧ t.1 < a ∧ x t.castSucc ≠ x t.succ
                let S_tail := (Finset.univ : Finset (Fin n)).filter fun t => a ≤ t.1 ∧ x t.castSucc ≠ x t.succ
                have h1 : ((Finset.univ : Finset (Fin n)).filter fun t => a' ≤ t.1 ∧ x t.castSucc ≠ x t.succ).card ≤
                    (({⟨a', by omega⟩} : Finset (Fin n)) ∪ (S_mid ∪ S_tail)).card := Finset.card_le_card hsub_chg
                have h2 := Finset.card_union_le ({⟨a', by omega⟩} : Finset (Fin n)) (S_mid ∪ S_tail)
                have h3 := Finset.card_union_le S_mid S_tail
                have hmid : S_mid.card ≤ s * B := hmid_chg
                have htail : S_tail.card ≤ k * (1 + s * B) := hseg_chg
                rw [Finset.card_singleton] at h2
                nlinarith
              -- Prepend `(a', a)` to `seg`!
              let seg' : Fin (k + 1) → ℕ × ℕ := Fin.cons (a', a) seg
              right
              refine ⟨a', by omega, seg', ?_, ?_, ?_, htot_chg⟩
              · intro j
                refine Fin.cases ?_ (fun j' => ?_) j
                · simp only [seg', Fin.cons_zero]; exact ⟨le_rfl, ha'_lt.le, ha⟩
                · simp only [seg', Fin.cons_succ]
                  have h := hseg_bd j'; exact ⟨by omega, h.2.1, h.2.2⟩
              · intro j₁ j₂
                refine Fin.cases ?_ (fun j₁' => ?_) j₁ <;> refine Fin.cases ?_ (fun j₂' => ?_) j₂ <;> intro hlt
                · exact absurd hlt (lt_irrefl _)
                · simp only [seg', Fin.cons_zero, Fin.cons_succ]; exact (hseg_bd j₂').1
                · exact absurd hlt (not_lt_of_ge (Fin.zero_le _))
                · simp only [seg', Fin.cons_succ]
                  exact hseg_disj j₁' j₂' (Fin.succ_lt_succ_iff.mp hlt)
              · intro j; refine Fin.cases ha'_conn (fun j' => hseg_conn j') j
            · -- `[0, a)` is disconnected! Combine `[0, a)` and `[a, n)` → case (a)!
              left
              have hpre_chg := hdisc_bound 0 a (Nat.zero_le a) ha (by simpa using hconn_pre)
              have hsub_all : (Finset.univ.filter fun t : Fin n => x t.castSucc ≠ x t.succ) ⊆
                  ((Finset.univ : Finset (Fin n)).filter fun t => 0 ≤ t.1 ∧ t.1 < a ∧ x t.castSucc ≠ x t.succ) ∪
                  ((Finset.univ : Finset (Fin n)).filter fun t => a ≤ t.1 ∧ x t.castSucc ≠ x t.succ) := by
                intro t ht
                have hne := (Finset.mem_filter.mp ht).2
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hlt : t.1 < a
                · exact Or.inl ⟨Nat.zero_le _, hlt, hne⟩
                · exact Or.inr ⟨by omega, hne⟩
              have h1 := le_trans (Finset.card_le_card hsub_all) (Finset.card_union_le _ _)
              nlinarith
      -- Apply `hpeel M`!
      have hbound_eq : changingStepBound s M = M + (M + 1) * s * B := by
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
        simp [changingStepBound, B]
      rw [hbound_eq]
      rcases hpeel M with hdone | ⟨a, ha, seg, hseg_bd, hseg_disj, hseg_conn, hseg_chg⟩
      · nlinarith
      · -- `M` disjoint connected segments inside `[a, n)` contract `x a` to a constant vector!
        let subBlks : Fin (n - a) → (Fin s → ℕ) := fun i => blks ⟨a + i.1, by omega⟩
        let seg_sh : Fin M → ℕ × ℕ := fun j => ((seg j).1 - a, (seg j).2 - a)
        have hxa_eq : AlgHeightGroup.mulVecG (AlgHeightGroup.avgProdQ subBlks) (x (Fin.last n)) =
            x ⟨a, by omega⟩ := by
          simpa [subBlks, Fin.last] using mulVecG_avgProdQ_sub blks x hrec a n ha le_rfl
        have hxa_const : ∀ u v : Fin s, x ⟨a, by omega⟩ u = x ⟨a, by omega⟩ v := by
          intro u v
          have hdist := AlgHeightGroup.normG_avgProd_sub_le hs2 subBlks seg_sh
            (fun j => by have := hseg_bd j; dsimp [seg_sh]; omega)
            (fun j₁ j₂ hlt => by
              have h1 := hseg_bd j₁; have h2 := hseg_bd j₂; have hd := hseg_disj j₁ j₂ hlt
              dsimp [seg_sh]; omega)
            (fun j => by
              have hb := hseg_bd j
              have hlen : (seg_sh j).2 - (seg_sh j).1 = (seg j).2 - (seg j).1 := by
                dsimp [seg_sh]; omega
              have hc := hseg_conn j
              intro u₁ u₂
              have hrel := hc u₁ u₂
              induction hrel with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hstep ih =>
                rcases hstep with ⟨i, hi⟩
                refine ih.tail ⟨⟨i.1, by omega⟩, ?_⟩
                have hidx : a + ((seg_sh j).1 + i.1) = (seg j).1 + i.1 := by dsimp [seg_sh]; omega
                simpa [subBlks, hidx] using hi)
            (x (Fin.last n)) H hH_last u v
          rw [hxa_eq] at hdist
          have hlt_c := lt_of_le_of_lt hdist (hM s hs2 le_rfl)
          rcases hgap ⟨a, by omega⟩ u v with heq | hge
          · exact heq
          · exact absurd (lt_of_le_of_lt hge hlt_c) (lt_irrefl _)
        -- Since `x a` is constant, `x t = x a` for ALL `t ≤ a`, so ZERO changing steps before `a`!
        let g₀ := x ⟨a, by omega⟩ ⟨0, by omega⟩
        have hconst_pre : ∀ d : ℕ, (hd : d ≤ a) → x ⟨a - d, by omega⟩ = fun _ => g₀ := by
          intro d
          induction d with
          | zero =>
            intro _; ext u; exact hxa_const u ⟨0, by omega⟩
          | succ d ih =>
            intro hd
            have hidx : (⟨a - (d + 1), by omega⟩ : Fin (n + 1)) = (⟨a - (d + 1), by omega⟩ : Fin n).castSucc := rfl
            have hsucc : (⟨a - (d + 1), by omega⟩ : Fin n).succ = ⟨a - d, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx, hrec ⟨a - (d + 1), by omega⟩, hsucc, ih (by omega), AlgHeightGroup.blockAvgG_const]
        have hsub_ge : (Finset.univ.filter fun t : Fin n => x t.castSucc ≠ x t.succ) ⊆
            (Finset.univ.filter fun t : Fin n => a ≤ t.1 ∧ x t.castSucc ≠ x t.succ) := by
          intro t ht
          have hne := (Finset.mem_filter.mp ht).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hne⟩
          by_contra hlt
          have h1 : t.castSucc = ⟨a - (a - t.1), by omega⟩ := Fin.ext (by dsimp; omega)
          have h2 : t.succ = ⟨a - (a - (t.1 + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
          apply hne
          rw [h1, h2, hconst_pre (a - t.1) (by omega), hconst_pre (a - (t.1 + 1)) (by omega)]
        have hle := le_trans (Finset.card_le_card hsub_ge) hseg_chg
        nlinarith

/-- Leading coefficient of `U e f` when `f : LaurentSeries ℂ` has strictly negative order `-w`. -/
lemma leadingCoeff_U_of_order_neg {e : ℕ} (_he : 1 ≤ e) {f : LaurentSeries ℂ}
    (hf : f ≠ 0) (hord : f.order < 0) :
    (U e f).order = (e : ℤ) * f.order ∧ (U e f).leadingCoeff = f.leadingCoeff ^ e := by
  have hpow_ne : ∀ k : ℕ, f ^ k ≠ 0 := fun k => pow_ne_zero k hf
  have hpow_ord : ∀ k : ℕ, (f ^ k).order = (k : ℤ) * f.order := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, HahnSeries.order_mul (hpow_ne k) hf, ih]; push_cast; ring
  have hpow_lc : ∀ k : ℕ, (f ^ k).leadingCoeff = f.leadingCoeff ^ k := by
    intro k
    induction k with
    | zero => simp [HahnSeries.leadingCoeff_one]
    | succ k ih => rw [pow_succ, pow_succ, HahnSeries.leadingCoeff_mul, ih]
  have hsplit : U e f = f ^ e + ∑ k ∈ Finset.range e, f ^ k := by
    unfold U; rw [Finset.sum_range_succ, add_comm]
  have hrest_ord : ∀ n : ℤ, n ≤ (e : ℤ) * f.order → (∑ k ∈ Finset.range e, f ^ k).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < e := Finset.mem_range.mp hk
    have hlt : n < (f ^ k).order := by rw [hpow_ord k]; nlinarith
    exact HahnSeries.coeff_eq_zero_of_lt_order hlt
  have hcoeff_lt : ∀ n : ℤ, n < (e : ℤ) * f.order → (U e f).coeff n = 0 := by
    intro n hn
    rw [hsplit, HahnSeries.coeff_add, hrest_ord n hn.le, add_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hpow_ord e]; exact hn)
  have hcoeff_eq : (U e f).coeff ((e : ℤ) * f.order) = f.leadingCoeff ^ e := by
    rw [hsplit, HahnSeries.coeff_add, hrest_ord _ le_rfl, add_zero, ← hpow_ord e,
      ← HahnSeries.leadingCoeff_eq, hpow_lc e]
  have hlc_ne : f.leadingCoeff ^ e ≠ 0 := pow_ne_zero e (HahnSeries.leadingCoeff_ne_zero.mpr hf)
  have hU_ne : U e f ≠ 0 := fun h0 => hlc_ne (by rw [← hcoeff_eq, h0, HahnSeries.coeff_zero])
  have hU_ord : (U e f).order = (e : ℤ) * f.order := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (hcoeff_eq.symm ▸ hlc_ne)
    · by_contra hlt; push Not at hlt
      exact HahnSeries.coeff_order_eq_zero.not.mpr hU_ne (hcoeff_lt _ hlt)
  refine ⟨hU_ord, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, hU_ord, hcoeff_eq]

/-- **Backward coherent slot assignment and exact `AlgHeightGroup` recurrence for a `CurveWordRep` (§6):**
Given `R : CurveWordRep C W` whose prime functions all have poles at `v`, fix the final slot
assignment `partFin` for `Fin.last l` (depending only on the final list `(w_fin, e_fin, poly_fin)`).
Then there exist slot block partitions `blks : Fin l → (Fin s → ℕ)` and slot vectors
`x : Fin (l + 1) → (Fin s → AlgHeightGroup)` whose terminal vector is fixed by the final list,
whose transitions satisfy `x t.castSucc = blockAvgG (blks t) (x t.succ)`, and every simple-pole
leading coefficient `λ_{ti}` (`w_{ti} = 1`) realizes `ofUnit ⟨λ_{ti}, ...⟩ = x t.castSucc u` for some slot `u`. -/
private lemma backward_slot_height_rec {r D b l : ℕ} {C : AffineCurve r D} {W : OrderedWord b l}
    (v : CurveVal C.FuncField) (Φ : C.FuncField →ₐ[ℂ] LaurentSeries ℂ)
    (hΦ_val : ∀ y : C.FuncField,
      (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (Φ y) = v.val y)
    (R : CurveWordRep C W)
    (hpole : ∀ (t : Fin (l + 1)) (i : Fin (W.w t)), 0 < v.poleOrder (R.func t i))
    (hlam_ne : ∀ (t : Fin (l + 1)) (i : Fin (W.w t)),
      (Φ (R.func t i)).coeff (-(v.poleOrder (R.func t i) : ℤ)) ≠ 0)
    (halg : ∀ (t : Fin (l + 1)) (i : Fin (W.w t)),
      IsAlgebraic ℚ ((Φ (R.func t i)).coeff (-(v.poleOrder (R.func t i) : ℤ))))
    {s : ℕ} (partFin : Fin (W.w (Fin.last l)) → Finset (Fin s))
    (hpf_card : ∀ j, (partFin j).card = W.e (Fin.last l) j * v.poleOrder (R.func (Fin.last l) j))
    (hpf_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (partFin j₁) (partFin j₂))
    (hpf_union : Finset.univ.biUnion partFin = Finset.univ) :
    ∃ (blks : Fin l → (Fin s → ℕ)) (x : Fin (l + 1) → (Fin s → AlgHeightGroup)),
      (∀ t : Fin l, x t.castSucc = AlgHeightGroup.blockAvgG (blks t) (x t.succ)) ∧
      (∀ (j : Fin (W.w (Fin.last l))) (u : Fin s), u ∈ partFin j →
        x (Fin.last l) u = ((v.poleOrder (R.func (Fin.last l) j) : ℚ)⁻¹) •
          AlgHeightGroup.ofUnit ⟨(Φ (R.func (Fin.last l) j)).coeff (-(v.poleOrder (R.func (Fin.last l) j) : ℤ)),
            hlam_ne (Fin.last l) j, halg (Fin.last l) j⟩) ∧
      (∀ (t : Fin (l + 1)) (u : Fin s), ∃ i : Fin (W.w t),
        x t u = ((v.poleOrder (R.func t i) : ℚ)⁻¹) •
          AlgHeightGroup.ofUnit ⟨(Φ (R.func t i)).coeff (-(v.poleOrder (R.func t i) : ℤ)),
            hlam_ne t i, halg t i⟩) ∧
      (∀ (t : Fin l) (i : Fin (W.w t.castSucc)), ∃ u : Fin s,
        x t.castSucc u = ((v.poleOrder (R.func t.castSucc i) : ℚ)⁻¹) •
          AlgHeightGroup.ofUnit ⟨(Φ (R.func t.castSucc i)).coeff (-(v.poleOrder (R.func t.castSucc i) : ℤ)),
            hlam_ne t.castSucc i, halg t.castSucc i⟩) := by
  classical
  let wt : ∀ t : Fin (l + 1), Fin (W.w t) → ℕ := fun t i => v.poleOrder (R.func t i)
  let lam : ∀ t : Fin (l + 1), Fin (W.w t) → ℂ := fun t i => (Φ (R.func t i)).coeff (-(wt t i : ℤ))
  have hΦ_ne : ∀ t i, Φ (R.func t i) ≠ 0 := fun t i h0 => by
    have hv := hΦ_val (R.func t i); rw [h0, map_zero, v.val_eq_exp_poleOrder (hpole t i)] at hv
    exact WithZero.zero_ne_coe hv
  have hΦ_ord : ∀ t i, (Φ (R.func t i)).order = -(wt t i : ℤ) := fun t i => by
    have h1 := valuation_laurentSeries_eq_exp_neg_order (hΦ_ne t i)
    rw [hΦ_val, v.val_eq_exp_poleOrder (hpole t i)] at h1
    have h2 := WithZero.exp_injective h1
    dsimp [wt]; linarith
  have hΦ_lc : ∀ t i, (Φ (R.func t i)).leadingCoeff = lam t i := fun t i => by
    rw [HahnSeries.leadingCoeff_eq, hΦ_ord t i]
  let lamU : ∀ t : Fin (l + 1), Fin (W.w t) → AlgUnit :=
    fun t i => ⟨lam t i, hlam_ne t i, halg t i⟩
  -- Exact pole-order and leading-coefficient transfer identities at every `(t, i)`!
  have htrans_ord_lc : ∀ (t : Fin l) (i : Fin (W.w t.castSucc)),
      W.e t.castSucc i * wt t.castSucc i = ∑ j : Fin (W.w t.succ), W.m t i j * wt t.succ j ∧
      (lam t.castSucc i) ^ W.e t.castSucc i = ∏ j : Fin (W.w t.succ), (lam t.succ j) ^ W.m t i j := by
    intro t i
    have htr := congrArg Φ (R.transfer_eq_func t i)
    have hU_Φ : Φ (U (W.e t.castSucc i) (R.func t.castSucc i)) = U (W.e t.castSucc i) (Φ (R.func t.castSucc i)) := by
      simp [U, map_sum, map_pow]
    rw [hU_Φ, map_prod] at htr
    simp_rw [map_pow] at htr
    have hU_res := leadingCoeff_U_of_order_neg (W.e_pos t.castSucc i) (hΦ_ne t.castSucc i)
      (by rw [hΦ_ord]; dsimp [wt]; have := hpole t.castSucc i; omega)
    have hprod_ne : ∀ S : Finset (Fin (W.w t.succ)),
        (∏ j ∈ S, Φ (R.func t.succ j) ^ W.m t i j) ≠ 0 := fun S =>
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hΦ_ne t.succ j)
    have hprod_ord : ∀ S : Finset (Fin (W.w t.succ)),
        (∏ j ∈ S, Φ (R.func t.succ j) ^ W.m t i j).order =
          -∑ j ∈ S, ((W.m t i j * wt t.succ j : ℕ) : ℤ) := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj,
          HahnSeries.order_mul (pow_ne_zero _ (hΦ_ne t.succ j)) (hprod_ne S), ih]
        have hpow_o : ∀ k : ℕ, (Φ (R.func t.succ j) ^ k).order = -((k * wt t.succ j : ℕ) : ℤ) := by
          intro k; induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ, HahnSeries.order_mul (pow_ne_zero _ (hΦ_ne t.succ j)) (hΦ_ne t.succ j),
              ihk, hΦ_ord t.succ j]; push_cast; ring
        rw [hpow_o]; ring
    have hprod_lc : ∀ S : Finset (Fin (W.w t.succ)),
        (∏ j ∈ S, Φ (R.func t.succ j) ^ W.m t i j).leadingCoeff =
          ∏ j ∈ S, (lam t.succ j) ^ W.m t i j := by
      intro S
      induction S using Finset.induction with
      | empty => simp [HahnSeries.leadingCoeff_one]
      | insert j S hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj, HahnSeries.leadingCoeff_mul, ih]
        congr 1
        induction (W.m t i j) with
        | zero => simp [HahnSeries.leadingCoeff_one]
        | succ k ihk => rw [pow_succ, pow_succ, HahnSeries.leadingCoeff_mul, ihk, hΦ_lc]
    constructor
    · have hord_eq := congrArg HahnSeries.order htr
      rw [hU_res.1, hΦ_ord, hprod_ord] at hord_eq
      have hcast : ((W.e t.castSucc i * wt t.castSucc i : ℕ) : ℤ) =
          ((∑ j : Fin (W.w t.succ), W.m t i j * wt t.succ j : ℕ) : ℤ) := by
        rw [Nat.cast_sum]; push_cast at hord_eq ⊢; linarith
      exact_mod_cast hcast
    · have hlc_eq := congrArg HahnSeries.leadingCoeff htr
      rw [hU_res.2, hΦ_lc, hprod_lc] at hlc_eq
      exact hlc_eq
  -- Build coherent partitions `part t : Fin (W.w t) → Finset (Fin s)` BACKWARDS from `Fin.last l`!
  let PartStruct (t : Fin (l + 1)) :=
    { part : Fin (W.w t) → Finset (Fin s) //
      (∀ i, (part i).card = W.e t i * wt t i) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (part i₁) (part i₂)) ∧
      Finset.univ.biUnion part = Finset.univ }
  have hex_back : ∀ (t : Fin l) (Q : PartStruct t.succ),
      ∃ P : PartStruct t.castSucc, ∀ i j, (P.1 i ∩ Q.1 j).card = W.m t i j * wt t.succ j := by
    intro t Q
    -- Subdivide each `Q.1 j` of size `e_{t+1,j} * wt_{t+1,j}` into `sub j i` of size `m t i j * wt_{t+1,j}`.
    have hsub_j : ∀ j : Fin (W.w t.succ),
        ∃ sub : Fin (W.w t.castSucc) → Finset (Fin s),
          (∀ i, (sub i).card = W.m t i j * wt t.succ j) ∧
          (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (sub i₁) (sub i₂)) ∧
          Finset.univ.biUnion sub = Q.1 j := fun j =>
      finset_subdivide (Q.1 j) (fun i => W.m t i j * wt t.succ j) (by
        rw [Q.2.1 j, ← Finset.sum_mul, W.col_sum t j])
    choose sub hsub_card hsub_disj hsub_union using hsub_j
    let Ppart : Fin (W.w t.castSucc) → Finset (Fin s) := fun i => Finset.univ.biUnion fun j => sub j i
    have hsub_disj_j : ∀ i (j₁ j₂ : Fin (W.w t.succ)), j₁ ≠ j₂ → Disjoint (sub j₁ i) (sub j₂ i) := by
      intro i j₁ j₂ hne
      refine Disjoint.mono ?_ ?_ (Q.2.2.1 j₁ j₂ hne)
      · rw [← hsub_union j₁]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)
      · rw [← hsub_union j₂]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)
    have hP_card : ∀ i, (Ppart i).card = W.e t.castSucc i * wt t.castSucc i := by
      intro i
      dsimp [Ppart]
      rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hsub_disj_j i j₁ j₂ hne)]
      rw [(htrans_ord_lc t i).1]
      exact Finset.sum_congr rfl fun j _ => hsub_card j i
    have hP_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (Ppart i₁) (Ppart i₂) := by
      intro i₁ i₂ hne
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨j₁, _, h₁⟩ := Finset.mem_biUnion.mp hu₁
      obtain ⟨j₂, _, h₂⟩ := Finset.mem_biUnion.mp hu₂
      have hj12 : j₁ = j₂ := by
        by_contra hne_j
        have hm1 : u ∈ Q.1 j₁ := hsub_union j₁ ▸ Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _, h₁⟩
        have hm2 : u ∈ Q.1 j₂ := hsub_union j₂ ▸ Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, h₂⟩
        exact Finset.disjoint_left.mp (Q.2.2.1 j₁ j₂ hne_j) hm1 hm2
      subst hj12
      exact Finset.disjoint_left.mp (hsub_disj j₁ i₁ i₂ hne) h₁ h₂
    have hP_union : Finset.univ.biUnion Ppart = Finset.univ := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, Ppart]
      have huQ : u ∈ Finset.univ.biUnion Q.1 := by rw [Q.2.2.2]; exact Finset.mem_univ u
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp huQ
      rw [← hsub_union j, Finset.mem_biUnion] at hj
      obtain ⟨i, _, hi⟩ := hj
      exact ⟨i, j, hi⟩
    refine ⟨⟨Ppart, hP_card, hP_disj, hP_union⟩, fun i j => ?_⟩
    have hinter : Ppart i ∩ Q.1 j = sub j i := by
      ext u
      simp only [Finset.mem_inter, Ppart, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j', hu'⟩, huQ⟩
        have hjj' : j' = j := by
          by_contra hne
          have huQ' : u ∈ Q.1 j' := hsub_union j' ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu'⟩
          exact Finset.disjoint_left.mp (Q.2.2.1 j' j hne) huQ' huQ
        rwa [← hjj']
      · intro hu
        exact ⟨⟨j, hu⟩, hsub_union j ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩⟩
    rw [hinter, hsub_card j i]
  -- Chain backwards from `d = 0` (`t = l`) to `d = l` (`t = 0`).
  let prevFn (t : Fin l) (Q : PartStruct t.succ) : PartStruct t.castSucc :=
    Classical.choose (hex_back t Q)
  have hprev_spec (t : Fin l) (Q : PartStruct t.succ) :
      ∀ i j, ((prevFn t Q).1 i ∩ Q.1 j).card = W.m t i j * wt t.succ j :=
    Classical.choose_spec (hex_back t Q)
  let go : (d : ℕ) → (hd : d ≤ l) → PartStruct ⟨l - d, by omega⟩ :=
    Nat.rec (motive := fun d => (hd : d ≤ l) → PartStruct ⟨l - d, by omega⟩)
      (fun _ => ⟨partFin, hpf_card, hpf_disj, hpf_union⟩)
      (fun d ih hd =>
        let t : Fin l := ⟨l - (d + 1), by omega⟩
        let Q' : PartStruct t.succ := by
          have hsucc : t.succ = ⟨l - d, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          exact hsucc ▸ ih (by omega)
        prevFn t Q')
  let P : ∀ t : Fin (l + 1), PartStruct t := fun t => by
    have ht : (⟨l - (l - t.1), by omega⟩ : Fin (l + 1)) = t := Fin.ext (by dsimp; omega)
    exact ht ▸ go (l - t.1) (by omega)
  have hP_last : P (Fin.last l) = ⟨partFin, hpf_card, hpf_disj, hpf_union⟩ := by
    dsimp only [P]
    have hsub : l - (Fin.last l).1 = 0 := Nat.sub_self l
    have hgo0 : ∀ (d : ℕ) (hd : d ≤ l) (h0 : d = 0) (ht : (⟨l - d, by omega⟩ : Fin (l + 1)) = Fin.last l),
        ht ▸ go d hd = (⟨partFin, hpf_card, hpf_disj, hpf_union⟩ : PartStruct (Fin.last l)) := by
      intro d hd h0 ht; subst h0; rfl
    exact hgo0 (l - (Fin.last l).1) (by omega) hsub _
  have hP_inter : ∀ (t : Fin l) i j,
      ((P t.castSucc).1 i ∩ (P t.succ).1 j).card = W.m t i j * wt t.succ j := by
    intro t i j
    set d := l - t.succ.1
    have hd_lt : d + 1 ≤ l := by dsimp [d]; omega
    have h1 : l - t.castSucc.1 = d + 1 := by dsimp [d]; omega
    have hP_cast : P t.castSucc = prevFn t (P t.succ) := by
      have hcast_eq : ∀ (d₁ d₂ : ℕ) (h₁ : d₁ ≤ l) (h₂ : d₂ ≤ l) (heq : d₁ = d₂)
          (ht₁ : (⟨l - d₁, by omega⟩ : Fin (l + 1)) = t.castSucc)
          (ht₂ : (⟨l - d₂, by omega⟩ : Fin (l + 1)) = t.castSucc),
          ht₁ ▸ go d₁ h₁ = ht₂ ▸ go d₂ h₂ := by
        intro d₁ d₂ h₁ h₂ heq ht₁ ht₂; subst heq; rfl
      have hgo_step : ∀ (d' : ℕ) (hd' : d' + 1 ≤ l) (t' : Fin l)
          (heq_t : (⟨l - (d' + 1), by omega⟩ : Fin l) = t')
          (ht1 : (⟨l - (d' + 1), by omega⟩ : Fin (l + 1)) = t'.castSucc)
          (ht2 : (⟨l - d', by omega⟩ : Fin (l + 1)) = t'.succ),
          ht1 ▸ go (d' + 1) hd' = prevFn t' (ht2 ▸ go d' (by omega)) := by
        intro d' hd' t' heq_t ht1 ht2
        subst heq_t
        rfl
      dsimp only [P]
      rw [hcast_eq (l - t.castSucc.1) (d + 1) (by omega) hd_lt h1 _ (Fin.ext (by dsimp [d]; omega))]
      exact hgo_step d hd_lt t (Fin.ext (by dsimp [d]; omega)) _ _
    rw [hP_cast]
    exact hprev_spec t (P t.succ) i j
  -- Unique prime index `idx t u : Fin (W.w t)` for each date `t` and slot `u`.
  have hex_idx : ∀ (t : Fin (l + 1)) (u : Fin s), ∃ i : Fin (W.w t), u ∈ (P t).1 i := by
    intro t u
    have hu : u ∈ Finset.univ.biUnion (P t).1 := by rw [(P t).2.2.2]; exact Finset.mem_univ u
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    exact ⟨i, hi⟩
  choose idx hidx using hex_idx
  have hidx_eq : ∀ (t : Fin (l + 1)) (u : Fin s) (i : Fin (W.w t)), u ∈ (P t).1 i ↔ idx t u = i := by
    intro t u i
    constructor
    · intro hi
      by_contra hne
      exact Finset.disjoint_left.mp ((P t).2.2.1 (idx t u) i hne) (hidx t u) hi
    · rintro rfl; exact hidx t u
  let blks : Fin l → (Fin s → ℕ) := fun t u => (idx t.castSucc u).1
  let x : Fin (l + 1) → (Fin s → AlgHeightGroup) :=
    fun t u => ((wt t (idx t u) : ℚ)⁻¹) • AlgHeightGroup.ofUnit (lamU t (idx t u))
  refine ⟨blks, x, ?_, ?_, ?_, ?_⟩
  · -- Verify `x t.castSucc = blockAvgG (blks t) (x t.succ)`.
    intro t
    ext u
    set i := idx t.castSucc u
    have hslot_eq : slotBlock (blks t) u = (P t.castSucc).1 i := by
      ext v
      simp only [slotBlock, Finset.mem_filter, Finset.mem_univ, true_and, blks, hidx_eq, Fin.ext_iff, i]
    rw [AlgHeightGroup.blockAvgG_apply, hslot_eq, (P t.castSucc).2.1 i]
    have hsum_v : ∑ v ∈ (P t.castSucc).1 i, x t.succ v =
        ∑ j : Fin (W.w t.succ), W.m t i j • AlgHeightGroup.ofUnit (lamU t.succ j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := idx t.succ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfilt : ((P t.castSucc).1 i).filter (fun v => idx t.succ v = j) = (P t.castSucc).1 i ∩ (P t.succ).1 j := by
        ext v; simp [hidx_eq]
      rw [hfilt]
      have hconst : ∀ v ∈ (P t.castSucc).1 i ∩ (P t.succ).1 j,
          x t.succ v = ((wt t.succ j : ℚ)⁻¹) • AlgHeightGroup.ofUnit (lamU t.succ j) := fun v hv => by
        have hj : idx t.succ v = j := (hidx_eq t.succ v j).mp (Finset.mem_inter.mp hv).2
        simp only [x, hj]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hP_inter t i j,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      have hw_ne : (wt t.succ j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpole t.succ j).ne'
      have hq : ((W.m t i j * wt t.succ j : ℕ) : ℚ) * (wt t.succ j : ℚ)⁻¹ = (W.m t i j : ℚ) := by
        push_cast; field_simp [hw_ne]
      rw [hq, Nat.cast_smul_eq_nsmul]
    rw [hsum_v]
    -- Use `(lam t.castSucc i) ^ e = ∏ j, (lam t.succ j) ^ (m t i j)`!
    have hprod_unit : (lamU t.castSucc i) ^ W.e t.castSucc i =
        ∏ j : Fin (W.w t.succ), (lamU t.succ j) ^ W.m t i j := by
      apply Subtype.ext
      rw [AlgUnit.val_pow, (htrans_ord_lc t i).2]
      have hprod_val : ∀ S : Finset (Fin (W.w t.succ)),
          (∏ j ∈ S, (lamU t.succ j) ^ W.m t i j).1 = ∏ j ∈ S, (lam t.succ j) ^ W.m t i j := by
        intro S
        induction S using Finset.induction with
        | empty => rfl
        | insert j S hj ih =>
          rw [Finset.prod_insert hj, Finset.prod_insert hj, AlgUnit.val_mul, AlgUnit.val_pow, ih]
      exact (hprod_val Finset.univ).symm
    have hsum_eq_e : ∑ j : Fin (W.w t.succ), W.m t i j • AlgHeightGroup.ofUnit (lamU t.succ j) =
        W.e t.castSucc i • AlgHeightGroup.ofUnit (lamU t.castSucc i) := by
      have hof_prod : ∀ S : Finset (Fin (W.w t.succ)),
          AlgHeightGroup.ofUnit (∏ j ∈ S, (lamU t.succ j) ^ W.m t i j) =
            ∑ j ∈ S, W.m t i j • AlgHeightGroup.ofUnit (lamU t.succ j) := by
        intro S
        induction S using Finset.induction with
        | empty => simp [AlgHeightGroup.ofUnit_one]
        | insert j S hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, AlgHeightGroup.ofUnit_mul,
            AlgHeightGroup.ofUnit_pow, ih]
      rw [← hof_prod Finset.univ, ← hprod_unit, AlgHeightGroup.ofUnit_pow]
    rw [hsum_eq_e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    have he_ne : (W.e t.castSucc i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (W.e_pos t.castSucc i).ne'
    have hq : ((W.e t.castSucc i * wt t.castSucc i : ℕ) : ℚ)⁻¹ * (W.e t.castSucc i : ℚ) =
        (wt t.castSucc i : ℚ)⁻¹ := by
      push_cast; field_simp [he_ne]
    rw [hq]
  · intro j u hu
    have huP : u ∈ (P (Fin.last l)).1 j := by rw [hP_last]; exact hu
    have hj : idx (Fin.last l) u = j := (hidx_eq (Fin.last l) u j).mp huP
    simp only [x, hj]; rfl
  · intro t u
    exact ⟨idx t u, rfl⟩
  · intro t i
    have hcard_pos : 0 < ((P t.castSucc).1 i).card := by
      rw [(P t.castSucc).2.1 i]
      exact Nat.mul_pos (W.e_pos t.castSucc i) (hpole t.castSucc i)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_pos
    have hi : idx t.castSucc u = i := (hidx_eq t.castSucc u i).mp hu
    exact ⟨u, by simp only [x, hi]; rfl⟩

/-- Canonical representative `blk' : Fin s → Fin s` of a partition `blk : Fin s → ℕ`
producing the exact same `slotBlock` and `blockAvgG`. -/
private def canonPart {s : ℕ} (blk : Fin s → ℕ) : Fin s → Fin s :=
  fun u => (slotBlock blk u).min' (Finset.card_pos.mp (slotBlock_pos blk u))

private lemma slotBlock_canonPart {s : ℕ} (blk : Fin s → ℕ) (u : Fin s) :
    slotBlock (fun v => (canonPart blk v).1) u = slotBlock blk u := by
  ext v
  rw [slotBlock, slotBlock, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hmin
    have h1 : canonPart blk v ∈ slotBlock blk v := Finset.min'_mem _ _
    have h2 : canonPart blk u ∈ slotBlock blk u := Finset.min'_mem _ _
    have hmin_eq : canonPart blk v = canonPart blk u := Fin.ext hmin
    rw [hmin_eq] at h1
    have hb1 : blk (canonPart blk u) = blk v := (Finset.mem_filter.mp h1).2
    have hb2 : blk (canonPart blk u) = blk u := (Finset.mem_filter.mp h2).2
    exact hb1.symm.trans hb2
  · intro hbv
    have hset : slotBlock blk v = slotBlock blk u := by
      ext w; simp [slotBlock, hbv]
    have heq : canonPart blk v = canonPart blk u := by
      unfold canonPart; congr 1
    exact congrArg Fin.val heq

private lemma blockAvgG_canonPart {s : ℕ} (blk : Fin s → ℕ) (y : Fin s → AlgHeightGroup) :
    AlgHeightGroup.blockAvgG (fun v => (canonPart blk v).1) y = AlgHeightGroup.blockAvgG blk y := by
  ext u
  rw [AlgHeightGroup.blockAvgG_apply, AlgHeightGroup.blockAvgG_apply, slotBlock_canonPart]

/-- **Explicit finite cardinality bound on possible `J` values (§6 Part 4):**
Given fixed `C_plus : AffineCurve r D`, fixed pole `v`, fixed reparametrized Laurent expansion `Φ`,
fixed final list `(w_fin, e_fin, poly_fin)`, length `l ≥ 1`, integer height bound `B ≥ 1`,
and a set `J_set : Finset ℂ` of `J`-values realized by representations with poles at `v` and
`> 2 * D^2` integral samples bounded by `B`, the cardinality of `J_set` is explicitly bounded
in terms of `b, D, l, B` alone. -/
theorem card_J_values_explicit_bound (b D : ℕ) (hD : 1 ≤ D) :
    ∃ (c_gap : ℝ) (N_root : ℕ), 0 < c_gap ∧ 1 ≤ N_root ∧
      ∀ {r l B : ℕ} (_hB : 1 ≤ B) (C : AffineCurve r D)
        (v : CurveVal C.FuncField) (Φ : C.FuncField →ₐ[ℂ] LaurentSeries ℂ)
        (_hΦ_val : ∀ y : C.FuncField,
          (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (Φ y) = v.val y)
        (f : MvPolynomial (Fin r) ℂ)
        (_hf_deg : f.totalDegree ≤ 1)
        (_hf_nc : ∀ c : ℂ, Ideal.Quotient.mk C.P f ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c))
        (_hf_pole : 0 < v.poleOrder (C.toFunc f))
        (_hΦ_f : Φ (C.toFunc f) = HahnSeries.single (-(v.poleOrder (C.toFunc f) : ℤ)) (1 : ℂ))
        (w_fin : ℕ) (e_fin : Fin w_fin → ℕ) (poly_fin : Fin w_fin → MvPolynomial (Fin r) ℂ)
        (_he_fin_pos : ∀ j, 1 ≤ e_fin j) (_he_fin_sum : ∑ j, e_fin j ≤ b)
        (_hpf_deg : ∀ j, (poly_fin j).totalDegree ≤ 1)
        (_hpf_nc : ∀ j (c : ℂ), Ideal.Quotient.mk C.P (poly_fin j) ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c))
        (_hpf_pole : ∀ j, 0 < v.poleOrder (C.toFunc (poly_fin j)))
        (M : ℕ)
        (_hM : ∀ s' : ℕ, 2 ≤ s' → s' ≤ ∑ j : Fin w_fin, e_fin j * v.poleOrder (C.toFunc (poly_fin j)) →
          2 * (s' : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (s' : ℝ) ^ 3))) ^ M *
            max 0 (Real.log (((D + 1 : ℝ) * (((D + 1) ^ 2).factorial : ℝ)) * (B : ℝ) ^ (2 * D * (D + 1) ^ 2))) < c_gap)
        (J_set : Finset ℂ),
          (∀ J ∈ J_set, ∃ (W : OrderedWord b l) (R : CurveWordRep C W) (hwl : W.w (Fin.last l) = w_fin),
            (∀ j, W.e (Fin.last l) j = e_fin (Fin.cast hwl j) ∧
              Ideal.Quotient.mk C.P (R.poly (Fin.last l) j) =
                Ideal.Quotient.mk C.P (poly_fin (Fin.cast hwl j))) ∧
            (∀ t i, 0 < v.poleOrder (R.func t i)) ∧
            (∃ S : Finset (Fin r → ℂ), 2 * D * D < S.card ∧
              ∀ x ∈ S, x ∈ MvPolynomial.zeroLocus ℂ C.P ∧
                (∃ nf : ℤ, MvPolynomial.eval x f = (nf : ℂ) ∧ |nf| ≤ (B : ℤ)) ∧
                ∀ t i, ∃ nP : ℤ, MvPolynomial.eval x (R.poly t i) = (nP : ℂ) ∧ |nP| ≤ (B : ℤ)) ∧
            J = ∑ t : Fin l, ∑ i : Fin (W.w t.castSucc),
              if v.poleOrder (R.func t.castSucc i) = 1 then
                ((Φ (R.func t.castSucc i)).coeff (-1))⁻¹ else 0) →
          let s := ∑ j : Fin w_fin, e_fin j * v.poleOrder (C.toFunc (poly_fin j))
          J_set.card ≤
            (1 + l * s ^ s) ^ (changingStepBound s M) *
              (b * l + 1) ^ (s * (changingStepBound s M + 1) * N_root) := by
  classical
  obtain ⟨c_gap, hc_gap_pos, hc_gap⟩ := normG_sub_gap_of_deg_le D hD
  obtain ⟨N_root₀, hN_root₀⟩ := card_rootsOfUnity_deg_le (D * D)
  let N_root := max N_root₀ 1
  refine ⟨c_gap, N_root, hc_gap_pos, le_max_right _ _, ?_⟩
  intro r l B hB C v Φ hΦ_val f hf_deg hf_nc hf_pole hΦ_f
    w_fin e_fin poly_fin he_fin_pos he_fin_sum hpf_deg hpf_nc hpf_pole M hM J_set hJ_set
  dsimp only
  set H_bd := max 0 (Real.log (((D + 1 : ℝ) * (((D + 1) ^ 2).factorial : ℝ)) * (B : ℝ) ^ (2 * D * (D + 1) ^ 2)))
  set s := ∑ j : Fin w_fin, e_fin j * v.poleOrder (C.toFunc (poly_fin j))
  -- Step 1: Fix a canonical final slot partition `partFin₀ : Fin w_fin → Finset (Fin s)` ONCE!
  obtain ⟨partFin₀, hpf0_card, hpf0_disj, hpf0_union⟩ :=
    finset_subdivide (Finset.univ : Finset (Fin s))
      (fun j => e_fin j * v.poleOrder (C.toFunc (poly_fin j))) (by simp [s])
  -- Step 2: For any `g : AlgHeightGroup`, fix a finite candidate set `candFor g : Finset ℂ` of
  -- size `≤ N_root` containing EVERY nonzero algebraic `α` of degree `≤ D` with `ofUnit α = g`!
  have hex_cand : ∀ g : AlgHeightGroup, ∃ F : Finset ℂ, F.card ≤ N_root ∧
      ∀ (a : AlgUnit), (minpoly ℚ a.1).natDegree ≤ D → AlgHeightGroup.ofUnit a = g → a.1 ∈ F := by
    intro g
    by_cases hex : ∃ a : AlgUnit, (minpoly ℚ a.1).natDegree ≤ D ∧ AlgHeightGroup.ofUnit a = g
    · obtain ⟨a₀, ha₀_deg, ha₀_g⟩ := hex
      -- Every `a` with `ofUnit a = g` and `deg ≤ D` has `a / a₀` a root of unity of degree `≤ D*D`!
      let T : Set ℂ := {ζ : ℂ | (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧ (minpoly ℚ ζ).natDegree ≤ D * D}
      have hT_fin : T.Finite := by
        by_contra hinf
        obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (N_root₀ + 1)
        have hle := hN_root₀ S (fun ζ hζ => hS_sub hζ)
        omega
      let F : Finset ℂ := hT_fin.toFinset.image (· * a₀.1)
      refine ⟨F, le_trans Finset.card_image_le (le_trans (hN_root₀ _ fun ζ hζ => hT_fin.mem_toFinset.mp hζ) (le_max_left _ _)),
        fun a ha_deg ha_g => ?_⟩
      have hdiv_root : a / a₀ ∈ AlgUnit.rootOfUnitySubgroup :=
        (AlgHeightGroup.ofUnit_eq_iff a a₀).mp (ha_g.trans ha₀_g.symm)
      have hdiv_deg := (minpoly_natDegree_div_pow_le (m := 1) (n := 1) a.2.2 a₀.2.2 a₀.2.1 ha_deg ha₀_deg).2
      simp only [pow_one] at hdiv_deg
      refine Finset.mem_image.mpr ⟨a.1 / a₀.1, hT_fin.mem_toFinset.mpr ⟨?_, hdiv_deg⟩, div_mul_cancel₀ _ a₀.2.1⟩
      obtain ⟨n, hn, hpow⟩ := hdiv_root
      exact ⟨n, hn, by simpa [AlgUnit.val_div] using hpow⟩
    · refine ⟨∅, Nat.zero_le _, fun a ha_deg ha_g => absurd ⟨a, ha_deg, ha_g⟩ hex⟩
  choose candFor hcandFor_card hcandFor_mem using hex_cand
  -- Step 3: For each fixed final value `x_fin : Fin s → AlgHeightGroup` (determined by the fixed
  -- `poly_fin` if `J_set` is nonempty!), any record `rec : Fin (changingStepBound s M) → Option (Fin l × (Fin s → Fin s))`
  -- reconstructs the entire slot trajectory `x_rec` backwards from `Fin.last l`!
  by_cases hJ_emp : J_set = ∅
  · subst hJ_emp; simp
  have hJ_ne : J_set.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ_emp
  -- Fix the unique `x_fin : Fin s → AlgHeightGroup` using ANY witness in `J_set` (all witnesses agree on `poly_fin`!).
  obtain ⟨J₀, hJ₀⟩ := hJ_ne
  obtain ⟨W₀, R₀, hwl₀, hfin₀, hpole₀, ⟨S₀, hS₀_card, hS₀_pts⟩, _⟩ := hJ_set J₀ hJ₀
  have hfin_alg : ∀ j : Fin w_fin,
      let wj := v.poleOrder (C.toFunc (poly_fin j))
      let lamj := (Φ (C.toFunc (poly_fin j))).coeff (-(wj : ℤ))
      lamj ≠ 0 ∧ IsAlgebraic ℚ lamj := by
    intro j
    let j' : Fin (W₀.w (Fin.last l)) := Fin.cast hwl₀.symm j
    have heq_f : R₀.func (Fin.last l) j' = C.toFunc (poly_fin j) := by
      have h1 := (hfin₀ j').2
      have hcast_j : Fin.cast hwl₀ j' = j := Fin.ext (by simp [j'])
      rw [hcast_j] at h1
      dsimp only [CurveWordRep.func, AffineCurve.toFunc]; rw [h1]
    have hbd := leadingCoeff_deg_height_bound C v Φ hΦ_val f (R₀.poly (Fin.last l) j')
      hf_deg hf_nc (R₀.deg_le _ _) (R₀.nonconst _ _) hf_pole (hpole₀ _ _) hΦ_f S₀ hS₀_card B hB
      (fun x hx => ⟨(hS₀_pts x hx).1, (hS₀_pts x hx).2.1, (hS₀_pts x hx).2.2 _ _⟩)
    have hlam_eq : (Φ (C.toFunc (poly_fin j))).coeff (-(v.poleOrder (C.toFunc (poly_fin j)) : ℤ)) =
        (Φ (C.toFunc (R₀.poly (Fin.last l) j'))).coeff (-(v.poleOrder (C.toFunc (R₀.poly (Fin.last l) j')) : ℤ)) := by
      change (Φ (C.toFunc (poly_fin j))).coeff (-(v.poleOrder (C.toFunc (poly_fin j)) : ℤ)) =
        (Φ (R₀.func (Fin.last l) j')).coeff (-(v.poleOrder (R₀.func (Fin.last l) j') : ℤ))
      rw [heq_f]
    dsimp only
    rw [hlam_eq]
    exact ⟨hbd.1, hbd.2.1⟩
  have hex_idx0 : ∀ u : Fin s, ∃ j : Fin w_fin, u ∈ partFin₀ j := fun u => by
    have hu : u ∈ Finset.univ.biUnion partFin₀ := by rw [hpf0_union]; exact Finset.mem_univ u
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu; exact ⟨j, hj⟩
  choose idx0 hidx0 using hex_idx0
  let x_fin : Fin s → AlgHeightGroup := fun u =>
    let j := idx0 u
    let wj := v.poleOrder (C.toFunc (poly_fin j))
    ((wj : ℚ)⁻¹) • AlgHeightGroup.ofUnit
      ⟨(Φ (C.toFunc (poly_fin j))).coeff (-(wj : ℤ)), (hfin_alg j).1, (hfin_alg j).2⟩
  -- Step 4: Replay a record `rec : Fin K → Option (Fin l × (Fin s → Fin s))` backwards from `x_fin`!
  set K := changingStepBound s M
  let RecType := Fin K → Option (Fin l × (Fin s → Fin s))
  let replayStep (rec : RecType) (t : Fin l) (y : Fin s → AlgHeightGroup) : Fin s → AlgHeightGroup :=
    if h : ∃ q : Fin K, ∃ p, rec q = some (t, p) then
      AlgHeightGroup.blockAvgG (fun u => (h.choose_spec.choose u).1) y
    else y
  let replayGo (rec : RecType) : (d : ℕ) → (d ≤ l) → (Fin s → AlgHeightGroup) :=
    Nat.rec (motive := fun d => (d ≤ l) → (Fin s → AlgHeightGroup))
      (fun _ => x_fin)
      (fun d ih hd => replayStep rec ⟨l - (d + 1), by omega⟩ (ih (by omega)))
  let replayX (rec : RecType) (t : Fin (l + 1)) : Fin s → AlgHeightGroup :=
    replayGo rec (l - t.1) (by omega)
  -- Distinct values occurring in `replayX rec` lie in a Finset of card `≤ s * (K + 1)`!
  let recValSet (rec : RecType) : Finset AlgHeightGroup :=
    (Finset.univ.image x_fin) ∪
      (Finset.univ.biUnion fun q : Fin K =>
        match rec q with
        | none => ∅
        | some (t, _) => Finset.univ.image (replayX rec t.castSucc))
  have hrecValSet_card : ∀ rec : RecType, (recValSet rec).card ≤ s * (K + 1) := by
    intro rec
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 : (Finset.univ.image x_fin).card ≤ s := by
      simpa using (Finset.card_image_le (f := x_fin) (s := Finset.univ))
    have h2 : (Finset.univ.biUnion fun q : Fin K =>
        match rec q with | none => ∅ | some (t, _) => Finset.univ.image (replayX rec t.castSucc)).card ≤ K * s := by
      refine le_trans Finset.card_biUnion_le ?_
      calc
        ∑ q : Fin K, (match rec q with | none => ∅ | some (t, _) => Finset.univ.image (replayX rec t.castSucc)).card
            ≤ ∑ _q : Fin K, s := by
              refine Finset.sum_le_sum fun q _ => ?_
              cases rec q with
              | none => simp
              | some tp => simpa using (Finset.card_image_le (f := replayX rec tp.1.castSucc) (s := Finset.univ))
        _ = K * s := by simp
    nlinarith
  -- Candidate simple-pole `λ` Finset for a given record `rec`: size `≤ s * (K + 1) * N_root`!
  let candLam (rec : RecType) : Finset ℂ := (recValSet rec).biUnion candFor
  have hcandLam_card : ∀ rec : RecType, (candLam rec).card ≤ s * (K + 1) * N_root := by
    intro rec
    refine le_trans Finset.card_biUnion_le ?_
    calc
      ∑ g ∈ recValSet rec, (candFor g).card ≤ ∑ _g ∈ recValSet rec, N_root :=
        Finset.sum_le_sum fun g _ => hcandFor_card g
      _ = (recValSet rec).card * N_root := by simp
      _ ≤ s * (K + 1) * N_root := Nat.mul_le_mul_right N_root (hrecValSet_card rec)
  -- Enumerate `candLam rec` into `Fin (s * (K + 1) * N_root)` to define a fixed-size decoding map!
  set N_lam := s * (K + 1) * N_root
  let decode (rec : RecType) (mult : Fin N_lam → Fin (b * l + 1)) : ℂ :=
    let L := (candLam rec).toList
    ∑ k : Fin N_lam,
      if hk : k.1 < L.length then ((mult k).1 : ℂ) * (L.get ⟨k.1, hk⟩)⁻¹ else 0
  -- Step 5: Show every `J ∈ J_set` is `decode rec mult` for some `(rec, mult)`!
  have hJ_mem_img : ∀ J ∈ J_set, ∃ p : RecType × (Fin N_lam → Fin (b * l + 1)), decode p.1 p.2 = J := by
    intro J hJ
    obtain ⟨W, R, hwl, hfin, hpole, ⟨S, hS_card, hS_pts⟩, hJ_eq⟩ := hJ_set J hJ
    -- Arithmetic bounds for every `(t, i)` from Part 3 (`leadingCoeff_deg_height_bound`)!
    have hcoeff_bd : ∀ (t : Fin (l + 1)) (i : Fin (W.w t)),
        let wti := v.poleOrder (R.func t i)
        let lti := (Φ (R.func t i)).coeff (-(wti : ℤ))
        lti ≠ 0 ∧ IsAlgebraic ℚ lti ∧ (minpoly ℚ lti).natDegree ≤ D ∧ algLogHeight lti ≤ H_bd := by
      intro t i
      have h := leadingCoeff_deg_height_bound C v Φ hΦ_val f (R.poly t i)
        hf_deg hf_nc (R.deg_le t i) (R.nonconst t i) hf_pole (hpole t i) hΦ_f S hS_card B hB
        (fun x hx => ⟨(hS_pts x hx).1, (hS_pts x hx).2.1, (hS_pts x hx).2.2 t i⟩)
      exact ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2 (le_max_right _ _)⟩
    -- Transport `partFin₀` to `Fin (W.w (Fin.last l))` via `Fin.cast hwl`.
    let partFin : Fin (W.w (Fin.last l)) → Finset (Fin s) := fun j => partFin₀ (Fin.cast hwl j)
    have hfunc_fin : ∀ j : Fin (W.w (Fin.last l)), R.func (Fin.last l) j = C.toFunc (poly_fin (Fin.cast hwl j)) := fun j => by
      dsimp only [CurveWordRep.func, AffineCurve.toFunc]; rw [(hfin j).2]
    have hpf_card : ∀ j, (partFin j).card = W.e (Fin.last l) j * v.poleOrder (R.func (Fin.last l) j) := fun j => by
      dsimp only [partFin]; rw [hpf0_card, (hfin j).1, hfunc_fin j]
    have hpf_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (partFin j₁) (partFin j₂) := fun j₁ j₂ hne =>
      hpf0_disj _ _ fun h => hne (by simpa [Fin.ext_iff] using h)
    have hpf_union : Finset.univ.biUnion partFin = Finset.univ := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, partFin]
      have hu : u ∈ Finset.univ.biUnion partFin₀ := by rw [hpf0_union]; exact Finset.mem_univ u
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
      exact ⟨Fin.cast hwl.symm j, by simpa using hj⟩
    obtain ⟨blks, x, hx_rec, hx_last, hx_all, hx_wit⟩ :=
      backward_slot_height_rec v Φ hΦ_val R hpole (fun t i => (hcoeff_bd t i).1)
        (fun t i => (hcoeff_bd t i).2.1) partFin hpf_card hpf_disj hpf_union
    -- Check `x (Fin.last l) = x_fin`!
    have hx_last_eq : x (Fin.last l) = x_fin := by
      ext u
      let j := idx0 u
      have hu : u ∈ partFin (Fin.cast hwl.symm j) := by simpa [partFin] using hidx0 u
      have h1 := hx_last (Fin.cast hwl.symm j) u hu
      rw [h1]
      dsimp only [x_fin]
      have hfeq : R.func (Fin.last l) (Fin.cast hwl.symm j) = C.toFunc (poly_fin j) := by
        simpa using hfunc_fin (Fin.cast hwl.symm j)
      exact congrArg₂ (· • ·)
        (congrArg (fun z => ((v.poleOrder z : ℚ)⁻¹)) hfeq)
        (congrArg AlgHeightGroup.ofUnit (Subtype.ext (by dsimp only; rw [hfeq])))
    -- Verify `normG ≤ H_bd` at `Fin.last l` and separation gap `c_gap` at every date!
    have hH_last : ∀ u, AlgHeightGroup.normG (x (Fin.last l) u) ≤ H_bd := by
      intro u
      obtain ⟨i, hi⟩ := hx_all (Fin.last l) u
      let a_i : AlgUnit := ⟨(Φ (R.func (Fin.last l) i)).coeff (-(v.poleOrder (R.func (Fin.last l) i) : ℤ)),
        (hcoeff_bd (Fin.last l) i).1, (hcoeff_bd (Fin.last l) i).2.1⟩
      rw [hi, AlgHeightGroup.normG_smul, AlgHeightGroup.normG_ofUnit a_i]
      have hw1 : (1 : ℝ) ≤ (v.poleOrder (R.func (Fin.last l) i) : ℝ) := by
        exact_mod_cast hpole (Fin.last l) i
      have habs : |(((v.poleOrder (R.func (Fin.last l) i) : ℚ)⁻¹ : ℚ) : ℝ)| ≤ 1 := by
        push_cast; rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]; exact inv_le_one_of_one_le₀ hw1
      calc
        |(((v.poleOrder (R.func (Fin.last l) i) : ℚ)⁻¹ : ℚ) : ℝ)| *
            algLogHeight ((Φ (R.func (Fin.last l) i)).coeff (-(v.poleOrder (R.func (Fin.last l) i) : ℤ)))
            ≤ 1 * H_bd := mul_le_mul habs (hcoeff_bd (Fin.last l) i).2.2.2 (algLogHeight_nonneg _) zero_le_one
        _ = H_bd := one_mul _
    have hgap_x : ∀ (t : Fin (l + 1)) (u₁ u₂ : Fin s),
        x t u₁ = x t u₂ ∨ c_gap ≤ AlgHeightGroup.normG (x t u₁ - x t u₂) := by
      intro t u₁ u₂
      obtain ⟨i₁, hi₁⟩ := hx_all t u₁
      obtain ⟨i₂, hi₂⟩ := hx_all t u₂
      rw [hi₁, hi₂]
      exact hc_gap _ _ _ _ (hpole t i₁)
        ((C.pole_card_le (R.poly t i₁) (R.deg_le t i₁) (R.nonconst t i₁)).1 v)
        (hpole t i₂)
        ((C.pole_card_le (R.poly t i₂) (R.deg_le t i₂) (R.nonconst t i₂)).1 v)
        (hcoeff_bd t i₁).2.2.1 (hcoeff_bd t i₂).2.2.1
    -- Bound changing steps by `K = changingStepBound s M`!
    let chgSet : Finset (Fin l) := Finset.univ.filter fun t => x t.castSucc ≠ x t.succ
    have hchg_le : chgSet.card ≤ K :=
      card_changing_steps_le hc_gap_pos (le_max_left _ _) hM blks x hx_rec hH_last hgap_x
    -- Build `rc : RecType` listing `(t, canonPart (blks t))` for `t ∈ chgSet`!
    let eChg : Fin chgSet.card ≃ chgSet := (Fintype.equivFinOfCardEq (Fintype.card_coe chgSet)).symm
    let rc : RecType := fun q =>
      if hq : q.1 < chgSet.card then
        let t := (eChg ⟨q.1, hq⟩).1
        some (t, canonPart (blks t))
      else none
    -- Verify `replayX rc t = x t` for ALL `t : Fin (l + 1)`!
    have hreplay_eq : ∀ t : Fin (l + 1), replayX rc t = x t := by
      have hgo : ∀ d : ℕ, (hd : d ≤ l) → replayGo rc d hd = x ⟨l - d, by omega⟩ := by
        intro d
        induction d with
        | zero =>
          intro _; exact hx_last_eq.symm
        | succ d ih =>
          intro hd
          change replayStep rc ⟨l - (d + 1), by omega⟩ (replayGo rc d (by omega)) = _
          rw [ih (by omega)]
          set t : Fin l := ⟨l - (d + 1), by omega⟩
          have hsucc : t.succ = ⟨l - d, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hcast : t.castSucc = ⟨l - (d + 1), by omega⟩ := rfl
          rw [← hsucc, ← hcast]
          by_cases ht : t ∈ chgSet
          · let q₀ : Fin K := ⟨(eChg.symm ⟨t, ht⟩).1, lt_of_lt_of_le (eChg.symm ⟨t, ht⟩).2 hchg_le⟩
            have hex_q : ∃ q : Fin K, ∃ p, rc q = some (t, p) := by
              refine ⟨q₀, canonPart (blks t), ?_⟩
              simp only [rc, q₀, (eChg.symm ⟨t, ht⟩).2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
            have hstep_d : replayStep rc t (x t.succ) =
                AlgHeightGroup.blockAvgG (fun u => (hex_q.choose_spec.choose u).1) (x t.succ) := by
              simp only [replayStep, hex_q, ↓reduceDIte]
            rw [hstep_d]
            have hpc : ∀ (q : Fin K) (p : Fin s → Fin s), rc q = some (t, p) → p = canonPart (blks t) := by
              intro q p hqp
              dsimp only [rc] at hqp
              split_ifs at hqp with hq_lt
              have hpair := Option.some.inj hqp
              have ht_eq : (eChg ⟨q.1, hq_lt⟩).1 = t := (Prod.mk.inj hpair).1
              have hp_eq : canonPart (blks (eChg ⟨q.1, hq_lt⟩).1) = p := (Prod.mk.inj hpair).2
              rw [← hp_eq, ht_eq]
            rw [hpc _ _ hex_q.choose_spec.choose_spec, blockAvgG_canonPart, hx_rec t]
          · have hno : ¬∃ q : Fin K, ∃ p, rc q = some (t, p) := by
              rintro ⟨q, p, hqp⟩
              dsimp only [rc] at hqp
              split_ifs at hqp with hq_lt
              have ht_eq : (eChg ⟨q.1, hq_lt⟩).1 = t := congrArg Prod.fst (Option.some.inj hqp)
              exact ht (ht_eq ▸ (eChg ⟨q.1, hq_lt⟩).2)
            have hstep_d : replayStep rc t (x t.succ) = x t.succ := by
              simp only [replayStep, hno, ↓reduceDIte]
            rw [hstep_d]
            have hnot_ne : ¬(x t.castSucc ≠ x t.succ) := fun hne =>
              ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            exact (not_not.mp hnot_ne).symm
      intro t
      have heq : (⟨l - (l - t.1), by omega⟩ : Fin (l + 1)) = t := Fin.ext (by dsimp; omega)
      have := hgo (l - t.1) (by omega)
      rwa [heq] at this
    -- Show EVERY `x t u` belongs to `recValSet rc`!
    have hx_mem_valSet : ∀ (t : Fin (l + 1)) (u : Fin s), x t u ∈ recValSet rc := by
      have hdesc : ∀ d : ℕ, (hd : d ≤ l) → ∀ u : Fin s, x ⟨l - d, by omega⟩ u ∈ recValSet rc := by
        intro d
        induction d with
        | zero =>
          intro _ u
          have hlast : (⟨l - 0, by omega⟩ : Fin (l + 1)) = Fin.last l := Fin.ext (by simp)
          rw [hlast, hx_last_eq]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
        | succ d ih =>
          intro hd u
          set t : Fin l := ⟨l - (d + 1), by omega⟩
          have hsucc : t.succ = ⟨l - d, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hcast : t.castSucc = ⟨l - (d + 1), by omega⟩ := rfl
          rw [← hcast]
          by_cases ht : t ∈ chgSet
          · let q₀ : Fin K := ⟨(eChg.symm ⟨t, ht⟩).1, lt_of_lt_of_le (eChg.symm ⟨t, ht⟩).2 hchg_le⟩
            have hrec_q₀ : rc q₀ = some (t, canonPart (blks t)) := by
              simp only [rc, q₀, (eChg.symm ⟨t, ht⟩).2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q₀, Finset.mem_univ _, ?_⟩)
            rw [hrec_q₀]
            exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, (congrFun (hreplay_eq t.castSucc) u)⟩
          · have hxeq : x t.castSucc = x t.succ := by
              by_contra hne; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            rw [hxeq, hsucc]
            exact ih (by omega) u
      intro t u
      have heq : (⟨l - (l - t.1), by omega⟩ : Fin (l + 1)) = t := Fin.ext (by dsimp; omega)
      rw [← heq]
      exact hdesc (l - t.1) (by omega) u
    -- Therefore every simple-pole leading coefficient `λ_{ti}` (`w_{ti} = 1`) lies in `candLam rc`!
    have hsimple_mem : ∀ (t : Fin l) (i : Fin (W.w t.castSucc)),
        v.poleOrder (R.func t.castSucc i) = 1 →
        (Φ (R.func t.castSucc i)).coeff (-1) ∈ candLam rc := by
      intro t i hw1
      obtain ⟨u, hu⟩ := hx_wit t i
      have hbd := hcoeff_bd t.castSucc i
      have hlam_eq : (Φ (R.func t.castSucc i)).coeff (-(v.poleOrder (R.func t.castSucc i) : ℤ)) =
          (Φ (R.func t.castSucc i)).coeff (-1) := by rw [hw1]; rfl
      let a : AlgUnit := ⟨(Φ (R.func t.castSucc i)).coeff (-1), hlam_eq ▸ hbd.1, hlam_eq ▸ hbd.2.1⟩
      have ha_g : AlgHeightGroup.ofUnit a = x t.castSucc u := by
        rw [hu]
        have hq1 : ((v.poleOrder (R.func t.castSucc i) : ℚ)⁻¹) = 1 := by rw [hw1]; simp
        rw [hq1, one_smul]
        congr 1; apply Subtype.ext; exact hlam_eq.symm
      have ha_deg : (minpoly ℚ a.1).natDegree ≤ D := by
        dsimp only [a]; rw [← hlam_eq]; exact hbd.2.2.1
      exact Finset.mem_biUnion.mpr ⟨x t.castSucc u, hx_mem_valSet t.castSucc u,
        hcandFor_mem _ a ha_deg ha_g⟩
    -- Count multiplicities of each element of `L := (candLam rc).toList` in the `J`-sum!
    let simplePairs : Finset (Σ t : Fin l, Fin (W.w t.castSucc)) :=
      Finset.univ.filter fun p => v.poleOrder (R.func p.1.castSucc p.2) = 1
    have hsp_card : simplePairs.card ≤ b * l := by
      calc
        simplePairs.card ≤ (Finset.univ : Finset (Σ t : Fin l, Fin (W.w t.castSucc))).card :=
          Finset.card_filter_le _ _
        _ = ∑ t : Fin l, W.w t.castSucc := by simp
        _ ≤ ∑ _t : Fin l, b := Finset.sum_le_sum fun t _ => W.w_le t.castSucc
        _ = b * l := by simp [mul_comm]
    let L := (candLam rc).toList
    have hL_len : L.length ≤ N_lam := by
      rw [Finset.length_toList]; exact hcandLam_card rc
    let cnt (c : ℂ) : ℕ :=
      (simplePairs.filter fun p => (Φ (R.func p.1.castSucc p.2)).coeff (-1) = c).card
    have hcnt_le : ∀ c, cnt c ≤ b * l := fun c => le_trans (Finset.card_filter_le _ _) hsp_card
    let mult : Fin N_lam → Fin (b * l + 1) := fun k =>
      if hk : k.1 < L.length then ⟨cnt (L.get ⟨k.1, hk⟩), Nat.lt_succ_of_le (hcnt_le _)⟩ else 0
    refine ⟨(rc, mult), ?_⟩
    -- Prove `decode rc mult = J`!
    dsimp only [decode]
    have hsum_decode : (∑ k : Fin N_lam,
        if hk : k.1 < L.length then ((mult k).1 : ℂ) * (L.get ⟨k.1, hk⟩)⁻¹ else 0) =
        ∑ c ∈ candLam rc, (cnt c : ℂ) * c⁻¹ := by
      have h1 : (∑ k : Fin N_lam,
          if hk : k.1 < L.length then ((mult k).1 : ℂ) * (L.get ⟨k.1, hk⟩)⁻¹ else 0) =
          ∑ k : Fin L.length, (cnt (L.get k) : ℂ) * (L.get k)⁻¹ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N_lam => k.1 < L.length)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin N_lam => ¬ k.1 < L.length),
            (if hk : k.1 < L.length then ((mult k).1 : ℂ) * (L.get ⟨k.1, hk⟩)⁻¹ else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => dif_neg (Finset.mem_filter.mp hk).2
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ _ k₂ _ h => Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) h))
          (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hL_len⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun k hk => by
            have hlt : k.1 < L.length := (Finset.mem_filter.mp hk).2
            simp [mult, hlt])
      rw [h1]
      refine Finset.sum_bij (fun k _ => L.get k)
        (fun k _ => Finset.mem_toList.mp (List.get_mem L k))
        (fun k₁ _ k₂ _ h => (List.nodup_iff_injective_get.mp (Finset.nodup_toList (candLam rc))) h)
        (fun c hc => by
          obtain ⟨k, hk⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hc)
          exact ⟨k, Finset.mem_univ _, hk⟩)
        (fun _ _ => rfl)
    rw [hsum_decode, hJ_eq]
    have hJ_sigma : (∑ t : Fin l, ∑ i : Fin (W.w t.castSucc),
        if v.poleOrder (R.func t.castSucc i) = 1 then ((Φ (R.func t.castSucc i)).coeff (-1))⁻¹ else 0) =
        ∑ p ∈ simplePairs, ((Φ (R.func p.1.castSucc p.2)).coeff (-1))⁻¹ := by
      rw [Finset.sum_filter, Fintype.sum_sigma]
    rw [hJ_sigma, ← Finset.sum_fiberwise_of_maps_to (s := simplePairs) (t := candLam rc)
      (g := fun p => (Φ (R.func p.1.castSucc p.2)).coeff (-1))
      (fun p hp => hsimple_mem p.1 p.2 (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hconst : ∀ p ∈ simplePairs.filter (fun p => (Φ (R.func p.1.castSucc p.2)).coeff (-1) = c),
        ((Φ (R.func p.1.castSucc p.2)).coeff (-1))⁻¹ = c⁻¹ := fun p hp => by
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Step 6: Surjection from `RecType × (Fin N_lam → Fin (b * l + 1))` onto `J_set` gives the cardinality bound!
  have hsub : J_set ⊆ Finset.univ.image (fun p : RecType × (Fin N_lam → Fin (b * l + 1)) => decode p.1 p.2) :=
    fun J hJ => let ⟨p, hp⟩ := hJ_mem_img J hJ; Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩
  calc
    J_set.card ≤ (Finset.univ.image (fun p : RecType × (Fin N_lam → Fin (b * l + 1)) => decode p.1 p.2)).card :=
      Finset.card_le_card hsub
    _ ≤ Fintype.card (RecType × (Fin N_lam → Fin (b * l + 1))) := by
      simpa using (Finset.card_image_le (f := fun p : RecType × (Fin N_lam → Fin (b * l + 1)) => decode p.1 p.2)
        (s := Finset.univ))
    _ = (1 + l * s ^ s) ^ K * (b * l + 1) ^ N_lam := by
      simp [RecType, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, add_comm]

end ChangingStepsAndJCount

/-! ### Part 5: Telescoping, Jet Rigidity, and Uniform Map Count Bound (§6) -/

section TelescopingAndMapCount

/-- Valuation upper bound on a single Laurent monomial `HahnSeries.single n c`. -/
private lemma valuation_single_le (n : ℤ) (c : ℂ) :
    (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (HahnSeries.single n c) ≤
      WithZero.exp (-n) := by
  rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  intro m hm
  exact HahnSeries.coeff_single_of_ne (by omega)

/-- Exact valuation of a nonzero single Laurent monomial `HahnSeries.single n c`. -/
private lemma valuation_single_eq (n : ℤ) {c : ℂ} (hc : c ≠ 0) :
    (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (HahnSeries.single n c) =
      WithZero.exp (-n) := by
  have hmul : HahnSeries.single n c = ((PowerSeries.C c : PowerSeries ℂ) : LaurentSeries ℂ) * HahnSeries.single n 1 := by
    rw [PowerSeries.coe_C, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hmul, map_mul, valuation_powerSeries_unit (by simpa using hc), one_mul,
    LaurentSeries.valuation_single_zpow]

/-- `u = 1 + α * z^d + O(z^{d+1})` in `LaurentSeries ℂ` (`d ≥ 1`). -/
private def isOnePlusLead (u : LaurentSeries ℂ) (d : ℕ) (α : ℂ) : Prop :=
  (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
    (u - (1 + HahnSeries.single (d : ℤ) α)) ≤ WithZero.exp (-((d + 1 : ℕ) : ℤ))

private lemma isOnePlusLead_one (d : ℕ) : isOnePlusLead 1 d 0 := by
  simp [isOnePlusLead]

private lemma isOnePlusLead_val_eq {u : LaurentSeries ℂ} {d : ℕ} (hd : 1 ≤ d) {α : ℂ}
    (hu : isOnePlusLead u d α) :
    (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) u = 1 := by
  have hsplit : u = 1 + (HahnSeries.single (d : ℤ) α + (u - (1 + HahnSeries.single (d : ℤ) α))) := by ring
  have hlt1 : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      (HahnSeries.single (d : ℤ) α) < 1 := by
    refine lt_of_le_of_lt (valuation_single_le (d : ℤ) α) ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hlt2 : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      (u - (1 + HahnSeries.single (d : ℤ) α)) < 1 := by
    refine lt_of_le_of_lt hu ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hlt : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      (HahnSeries.single (d : ℤ) α + (u - (1 + HahnSeries.single (d : ℤ) α))) <
      (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) 1 := by
    rw [map_one]
    exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hlt1 hlt2)
  rw [hsplit, Valued.v.map_add_eq_of_lt_left hlt, map_one]

private lemma isOnePlusLead_ne_zero {u : LaurentSeries ℂ} {d : ℕ} (hd : 1 ≤ d) {α : ℂ}
    (hu : isOnePlusLead u d α) : u ≠ 0 := by
  intro h0
  have hv := isOnePlusLead_val_eq hd hu
  rw [h0, map_zero] at hv
  exact WithZero.zero_ne_coe hv

private lemma isOnePlusLead_mul {u w : LaurentSeries ℂ} {d : ℕ} (hd : 1 ≤ d) {α β : ℂ}
    (hu : isOnePlusLead u d α) (hw : isOnePlusLead w d β) :
    isOnePlusLead (u * w) d (α + β) := by
  unfold isOnePlusLead
  have hid : u * w - (1 + HahnSeries.single (d : ℤ) (α + β)) =
      (u - (1 + HahnSeries.single (d : ℤ) α)) * w +
      (1 + HahnSeries.single (d : ℤ) α) * (w - (1 + HahnSeries.single (d : ℤ) β)) +
      HahnSeries.single (d : ℤ) α * HahnSeries.single (d : ℤ) β := by
    rw [HahnSeries.single_add]; ring
  rw [hid]
  have hv_w : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) w = 1 :=
    isOnePlusLead_val_eq hd hw
  have hv_1α : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      (1 + HahnSeries.single (d : ℤ) α) ≤ 1 := by
    refine le_trans (Valued.v.map_add _ _) (max_le (by simp) ?_)
    refine le_trans (valuation_single_le (d : ℤ) α) ?_
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  refine le_trans (Valued.v.map_add _ _) (max_le (le_trans (Valued.v.map_add _ _) (max_le ?_ ?_)) ?_)
  · rw [map_mul, hv_w, mul_one]; exact hu
  · rw [map_mul]
    calc
      Valued.v (1 + HahnSeries.single (d : ℤ) α) * Valued.v (w - (1 + HahnSeries.single (d : ℤ) β))
          ≤ 1 * WithZero.exp (-((d + 1 : ℕ) : ℤ)) := mul_le_mul' hv_1α hw
      _ = WithZero.exp (-((d + 1 : ℕ) : ℤ)) := one_mul _
  · rw [HahnSeries.single_mul_single]
    refine le_trans (valuation_single_le _ _) ?_
    rw [WithZero.exp_le_exp]; omega

private lemma isOnePlusLead_prod {ι : Type*} {d : ℕ} (hd : 1 ≤ d) (S : Finset ι)
    (u : ι → LaurentSeries ℂ) (α : ι → ℂ) (hu : ∀ i ∈ S, isOnePlusLead (u i) d (α i)) :
    isOnePlusLead (∏ i ∈ S, u i) d (∑ i ∈ S, α i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using isOnePlusLead_one d
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isOnePlusLead_mul hd (hu a (Finset.mem_insert_self a S))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

private lemma isOnePlusLead_pow {u : LaurentSeries ℂ} {d : ℕ} (hd : 1 ≤ d) {α : ℂ}
    (hu : isOnePlusLead u d α) (n : ℕ) :
    isOnePlusLead (u ^ n) d ((n : ℂ) * α) := by
  induction n with
  | zero => simpa using isOnePlusLead_one d
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact isOnePlusLead_mul hd ih hu

private lemma isOnePlusLead_inv {u : LaurentSeries ℂ} {d : ℕ} (hd : 1 ≤ d) {α : ℂ}
    (hu : isOnePlusLead u d α) :
    isOnePlusLead u⁻¹ d (-α) := by
  have hu_ne : u ≠ 0 := isOnePlusLead_ne_zero hd hu
  have hvu : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) u = 1 :=
    isOnePlusLead_val_eq hd hu
  have hprod : isOnePlusLead (u * (1 + HahnSeries.single (d : ℤ) (-α))) d 0 := by
    have h1 : isOnePlusLead (1 + HahnSeries.single (d : ℤ) (-α)) d (-α) := by
      simp [isOnePlusLead]
    have h2 := isOnePlusLead_mul hd hu h1
    rwa [add_neg_cancel] at h2
  unfold isOnePlusLead at hprod ⊢
  have hs0 : HahnSeries.single (d : ℤ) (0 : ℂ) = 0 := by ext n; simp
  rw [hs0, add_zero] at hprod
  have hid : u⁻¹ - (1 + HahnSeries.single (d : ℤ) (-α)) =
      -(u⁻¹ * (u * (1 + HahnSeries.single (d : ℤ) (-α)) - 1)) := by
    field_simp [hu_ne]; ring
  rw [hid, Valued.v.map_neg, map_mul, map_inv₀, hvu, inv_one, one_mul]
  exact hprod

private lemma isOnePlusLead_zpow {u : LaurentSeries ℂ} {d : ℕ} (hd : 1 ≤ d) {α : ℂ}
    (hu : isOnePlusLead u d α) (m : ℤ) :
    isOnePlusLead (u ^ m) d ((m : ℂ) * α) := by
  cases m with
  | ofNat n =>
    simpa using isOnePlusLead_pow hd hu n
  | negSucc n =>
    rw [zpow_negSucc, Int.cast_negSucc, neg_mul]
    exact isOnePlusLead_inv hd (isOnePlusLead_pow hd hu (n + 1))

private lemma isOnePlusLead_coeff_eq {u : LaurentSeries ℂ} {d : ℕ} {α : ℂ}
    (hu : isOnePlusLead u d α) {n : ℤ} (hn : n < (d + 1 : ℕ)) :
    u.coeff n = (1 + HahnSeries.single (d : ℤ) α).coeff n := by
  have h0 := LaurentSeries.coeff_zero_of_lt_valuation ℂ hu (n := n) (by omega)
  rw [HahnSeries.coeff_sub] at h0
  exact sub_eq_zero.mp h0

/-- For `g ≠ 0` of pole order `w ≥ 1` (`g.order = -w`) and `e ≥ 1`,
`U e g / g^e = 1 + (if w = 1 then (g.coeff (-1))⁻¹ else 0) * z + O(z^2)`. -/
private lemma isOnePlusLead_U_div_pow {g : LaurentSeries ℂ} (hg : g ≠ 0) {w e : ℕ}
    (hw : 1 ≤ w) (he : 1 ≤ e) (hg_ord : g.order = -(w : ℤ)) :
    isOnePlusLead (U e g / g ^ e) 1 (if w = 1 then (g.coeff (-1))⁻¹ else 0) := by
  have hge_ne : g ^ e ≠ 0 := pow_ne_zero e hg
  have hdiv_eq : U e g / g ^ e = ∑ j ∈ Finset.range (e + 1), g⁻¹ ^ j := by
    rw [div_eq_iff hge_ne, Finset.sum_mul, U]
    have hterm : ∀ j ∈ Finset.range (e + 1), g⁻¹ ^ j * g ^ e = g ^ (e - j) := by
      intro j hj
      have hj_le : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero j hg), ← pow_add, Nat.sub_add_cancel hj_le]
    rw [Finset.sum_congr rfl hterm]
    simpa [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun k => g ^ k) (e + 1)).symm
  have hv_ginv : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) g⁻¹ =
      WithZero.exp (-(w : ℤ)) := by
    rw [map_inv₀, valuation_laurentSeries_eq_exp_neg_order hg, hg_ord, neg_neg, ← WithZero.exp_neg]
  -- Split `∑_{j=0}^e g⁻¹^j = 1 + g⁻¹ + ∑_{j=2}^e g⁻¹^j`.
  have he2 : e + 1 = (e - 1) + 2 := by omega
  have hsum_split : (∑ j ∈ Finset.range (e + 1), g⁻¹ ^ j) =
      1 + g⁻¹ + ∑ j ∈ Finset.Ico 2 (e + 1), g⁻¹ ^ j := by
    have h01 : (Finset.range (e + 1)) = ({0, 1} : Finset ℕ) ∪ Finset.Ico 2 (e + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico]; omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (e + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
      rw [Finset.mem_Ico] at hj2; omega
    rw [h01, Finset.sum_union hdisj, Finset.sum_pair (by decide), pow_zero, pow_one]
  have htail_le : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      (∑ j ∈ Finset.Ico 2 (e + 1), g⁻¹ ^ j) ≤ WithZero.exp (-2 : ℤ) := by
    refine Valued.v.map_sum_le fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [map_pow, hv_ginv, ← WithZero.exp_nsmul, WithZero.exp_le_exp]
    simp only [nsmul_eq_mul, mul_neg]
    have hmul : (2 : ℤ) ≤ (j : ℤ) * (w : ℤ) := by nlinarith
    omega
  unfold isOnePlusLead
  rw [Nat.cast_one, hdiv_eq, hsum_split]
  have hre : (1 + g⁻¹ + ∑ j ∈ Finset.Ico 2 (e + 1), g⁻¹ ^ j) -
      (1 + HahnSeries.single (1 : ℤ) (if w = 1 then (g.coeff (-1))⁻¹ else 0)) =
      (g⁻¹ - HahnSeries.single (1 : ℤ) (if w = 1 then (g.coeff (-1))⁻¹ else 0)) +
      ∑ j ∈ Finset.Ico 2 (e + 1), g⁻¹ ^ j := by ring
  rw [hre]
  refine le_trans (Valued.v.map_add _ _) (max_le ?_ htail_le)
  by_cases hw1 : w = 1
  · subst hw1
    simp only [↓reduceIte]
    have hginv_ne : g⁻¹ ≠ 0 := inv_ne_zero hg
    have hginv_ord : g⁻¹.order = 1 := by
      have h1 := valuation_laurentSeries_eq_exp_neg_order hginv_ne
      rw [hv_ginv] at h1
      have := WithZero.exp_injective h1
      omega
    have hlc_mul : g.coeff (-1) * g⁻¹.coeff 1 = 1 := by
      have h1 : (g * g⁻¹).leadingCoeff = 1 := by rw [mul_inv_cancel₀ hg, HahnSeries.leadingCoeff_one]
      rw [HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq,
        hg_ord, hginv_ord] at h1
      simpa using h1
    have hgc_ne : g.coeff (-1) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hlc_mul; exact zero_ne_one hlc_mul
    have hginv_c1 : g⁻¹.coeff 1 = (g.coeff (-1))⁻¹ := by
      apply mul_left_cancel₀ hgc_ne
      rw [hlc_mul, mul_inv_cancel₀ hgc_ne]
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    rw [HahnSeries.coeff_sub]
    by_cases hn1 : n = 1
    · subst hn1; rw [hginv_c1, HahnSeries.coeff_single_same, sub_self]
    · have hn_lt : n < g⁻¹.order := by omega
      rw [HahnSeries.coeff_eq_zero_of_lt_order hn_lt, HahnSeries.coeff_single_of_ne hn1, sub_self]
  · have hs0 : HahnSeries.single (1 : ℤ) (0 : ℂ) = 0 := by ext n; simp
    simp only [hw1, ↓reduceIte, hs0, sub_zero, hv_ginv, WithZero.exp_le_exp]
    omega

/-- **Telescoping Laurent identity (§6):**
In `LaurentSeries ℂ`, `Φ(A_fin / A_init) = 1 + J * z + O(z^2)`. -/
private lemma telescoping_laurent_coeffs {r D b l : ℕ} {C : AffineCurve r D} {W : OrderedWord b l}
    (v : CurveVal C.FuncField) (Φ : C.FuncField →ₐ[ℂ] LaurentSeries ℂ)
    (hΦ_val : ∀ y : C.FuncField,
      (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (Φ y) = v.val y)
    (R : CurveWordRep C W)
    (hpole : ∀ (t : Fin (l + 1)) (i : Fin (W.w t)), 0 < v.poleOrder (R.func t i)) :
    let A_init : C.FuncField := ∏ i : Fin (W.w 0), (R.func 0 i) ^ W.e 0 i
    let A_fin : C.FuncField := ∏ j : Fin (W.w (Fin.last l)), (R.func (Fin.last l) j) ^ W.e (Fin.last l) j
    let J : ℂ := ∑ t : Fin l, ∑ i : Fin (W.w t.castSucc),
      if v.poleOrder (R.func t.castSucc i) = 1 then ((Φ (R.func t.castSucc i)).coeff (-1))⁻¹ else 0
    isOnePlusLead (Φ (A_fin / A_init)) 1 J := by
  intro A_init A_fin J
  let A (t : Fin (l + 1)) : C.FuncField := ∏ i : Fin (W.w t), (R.func t i) ^ W.e t i
  have hA_ne : ∀ t, A t ≠ 0 := fun t =>
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (R.func_ne_zero t i)
  have hstep : ∀ t : Fin l, A t.succ =
      A t.castSucc * ∏ i : Fin (W.w t.castSucc),
        (U (W.e t.castSucc i) (R.func t.castSucc i) / (R.func t.castSucc i) ^ W.e t.castSucc i) := by
    intro t
    have h1 : A t.succ = ∏ i : Fin (W.w t.castSucc), U (W.e t.castSucc i) (R.func t.castSucc i) := by
      dsimp only [A]
      calc
        ∏ j : Fin (W.w t.succ), (R.func t.succ j) ^ W.e t.succ j
            = ∏ j : Fin (W.w t.succ), (R.func t.succ j) ^ (∑ i : Fin (W.w t.castSucc), W.m t i j) :=
              Finset.prod_congr rfl fun j _ => by rw [W.col_sum t j]
        _ = ∏ j : Fin (W.w t.succ), ∏ i : Fin (W.w t.castSucc), (R.func t.succ j) ^ W.m t i j :=
              Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum _ _ _ |>.symm
        _ = ∏ i : Fin (W.w t.castSucc), ∏ j : Fin (W.w t.succ), (R.func t.succ j) ^ W.m t i j :=
              Finset.prod_comm
        _ = ∏ i : Fin (W.w t.castSucc), U (W.e t.castSucc i) (R.func t.castSucc i) :=
              Finset.prod_congr rfl fun i _ => (R.transfer_eq_func t i).symm
    rw [h1]
    dsimp only [A]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (R.func_ne_zero t.castSucc i))).symm
  -- Telescope `A_fin / A_init` by induction on `k ≤ l`!
  have htele : ∀ k : ℕ, (hk : k ≤ l) →
      A ⟨k, by omega⟩ = A 0 * ∏ t ∈ (Finset.univ : Finset (Fin l)).filter (fun t => t.1 < k),
        ∏ i : Fin (W.w t.castSucc),
          (U (W.e t.castSucc i) (R.func t.castSucc i) / (R.func t.castSucc i) ^ W.e t.castSucc i) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : (Finset.univ : Finset (Fin l)).filter (fun t => t.1 < 0) = ∅ := by
        ext t; simp
      rw [hemp, Finset.prod_empty, mul_one]; rfl
    | succ k ih =>
      intro hk
      set t₀ : Fin l := ⟨k, by omega⟩
      have hsucc : (⟨k + 1, by omega⟩ : Fin (l + 1)) = t₀.succ := rfl
      have hcast : (⟨k, by omega⟩ : Fin (l + 1)) = t₀.castSucc := rfl
      have hfilt : (Finset.univ : Finset (Fin l)).filter (fun t => t.1 < k + 1) =
          insert t₀ ((Finset.univ : Finset (Fin l)).filter (fun t => t.1 < k)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, t₀]; omega
      have hnot : t₀ ∉ (Finset.univ : Finset (Fin l)).filter (fun t => t.1 < k) := by
        simp [t₀]
      have ihk : A t₀.castSucc = A 0 * ∏ t ∈ (Finset.univ : Finset (Fin l)).filter (fun t => t.1 < k),
          ∏ i : Fin (W.w t.castSucc),
            (U (W.e t.castSucc i) (R.func t.castSucc i) / (R.func t.castSucc i) ^ W.e t.castSucc i) :=
        ih (by omega)
      rw [hsucc, hstep t₀, ihk, hfilt, Finset.prod_insert hnot]
      ring
  have hdiv_tele : A_fin / A_init =
      ∏ t : Fin l, ∏ i : Fin (W.w t.castSucc),
        (U (W.e t.castSucc i) (R.func t.castSucc i) / (R.func t.castSucc i) ^ W.e t.castSucc i) := by
    have hlast := htele l le_rfl
    have hall : (Finset.univ : Finset (Fin l)).filter (fun t => t.1 < l) = Finset.univ := by
      ext t; simp
    rw [hall] at hlast
    change A (Fin.last l) / A 0 = _
    rw [div_eq_iff (hA_ne 0), mul_comm]
    exact hlast
  rw [hdiv_tele, map_prod]
  simp_rw [map_prod]
  refine isOnePlusLead_prod le_rfl Finset.univ _ _ fun t _ => ?_
  refine isOnePlusLead_prod le_rfl Finset.univ _ _ fun i _ => ?_
  rw [map_div₀, map_pow]
  have hU_Φ : Φ (U (W.e t.castSucc i) (R.func t.castSucc i)) =
      U (W.e t.castSucc i) (Φ (R.func t.castSucc i)) := by
    simp [U, map_sum, map_pow]
  rw [hU_Φ]
  have hΦ_ne : Φ (R.func t.castSucc i) ≠ 0 := fun h0 => by
    have hv := hΦ_val (R.func t.castSucc i)
    rw [h0, map_zero, v.val_eq_exp_poleOrder (hpole t.castSucc i)] at hv
    exact WithZero.zero_ne_coe hv
  have hΦ_ord : (Φ (R.func t.castSucc i)).order = -(v.poleOrder (R.func t.castSucc i) : ℤ) := by
    have h1 := valuation_laurentSeries_eq_exp_neg_order hΦ_ne
    rw [hΦ_val, v.val_eq_exp_poleOrder (hpole t.castSucc i)] at h1
    have h2 := WithZero.exp_injective h1
    omega
  exact isOnePlusLead_U_div_pow hΦ_ne (hpole t.castSucc i) (W.e_pos t.castSucc i) hΦ_ord

/-- Composition of `laurentSubst` equals `laurentSubst` of `PowerSeries.subst`. -/
private lemma powerSeries_subst_order_one {F₁ F₂ : PowerSeries ℂ}
    (hF₁0 : PowerSeries.constantCoeff F₁ = 0) (_hF₁1 : PowerSeries.coeff 1 F₁ ≠ 0)
    (hF₂0 : PowerSeries.constantCoeff F₂ = 0) (_hF₂1 : PowerSeries.coeff 1 F₂ ≠ 0) :
    PowerSeries.constantCoeff (PowerSeries.subst F₂ F₁) = 0 ∧
    PowerSeries.coeff 1 (PowerSeries.subst F₂ F₁) =
      PowerSeries.coeff 1 F₁ * PowerSeries.coeff 1 F₂ ∧
    PowerSeries.coeff 2 (PowerSeries.subst F₂ F₁) =
      PowerSeries.coeff 1 F₁ * PowerSeries.coeff 2 F₂ +
      PowerSeries.coeff 2 F₁ * (PowerSeries.coeff 1 F₂) ^ 2 := by
  have hF₂_sub : PowerSeries.HasSubst F₂ := PowerSeries.HasSubst.of_constantCoeff_zero hF₂0
  have hpow_coeff_lt : ∀ d n : ℕ, n < d → PowerSeries.coeff n (F₂ ^ d) = 0 := by
    intro d
    induction d with
    | zero => intro n hn; omega
    | succ d ih =>
      intro n hn
      rw [pow_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a (F₂ ^ d) * PowerSeries.coeff b F₂)]
      refine Finset.sum_eq_zero fun a ha => ?_
      have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases hna : n - a = 0
      · rw [hna, PowerSeries.coeff_zero_eq_constantCoeff, hF₂0, mul_zero]
      · rw [ih a (by omega), zero_mul]
  have hpow2_c2 : PowerSeries.coeff 2 (F₂ ^ 2) = (PowerSeries.coeff 1 F₂) ^ 2 := by
    rw [sq, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a F₂ * PowerSeries.coeff b F₂)]
    simp [Finset.sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff, hF₂0]
  refine ⟨?_, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hF₂_sub]
    rw [finsum_eq_single _ 0]
    · simp [PowerSeries.coeff_zero_eq_constantCoeff, hF₁0]
    · intro d hd
      rw [hpow_coeff_lt d 0 (Nat.pos_of_ne_zero hd), smul_zero]
  · rw [PowerSeries.coeff_subst' hF₂_sub]
    rw [finsum_eq_single _ 1]
    · simp [smul_eq_mul]
    · intro d hd
      rcases Nat.lt_or_gt_of_ne hd with hlt | hgt
      · have hd0 : d = 0 := by omega
        subst hd0; simp [PowerSeries.coeff_zero_eq_constantCoeff, hF₁0]
      · rw [hpow_coeff_lt d 1 hgt, smul_zero]
  · rw [PowerSeries.coeff_subst' hF₂_sub]
    have hfin : (Function.support fun d : ℕ => PowerSeries.coeff d F₁ • PowerSeries.coeff 2 (F₂ ^ d)) ⊆
        ({1, 2} : Finset ℕ) := by
      intro d hd
      simp only [Function.mem_support, ne_eq] at hd
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra hne
      push Not at hne
      apply hd
      by_cases hd0 : d = 0
      · subst hd0; simp [PowerSeries.coeff_zero_eq_constantCoeff, hF₁0]
      · rw [hpow_coeff_lt d 2 (by omega), smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hfin, Finset.sum_pair (by decide),
      pow_one, hpow2_c2, smul_eq_mul, smul_eq_mul]

private lemma laurentSubst_comp {F₁ F₂ : PowerSeries ℂ}
    (hF₁0 : PowerSeries.constantCoeff F₁ = 0) (hF₁1 : PowerSeries.coeff 1 F₁ ≠ 0)
    (hF₂0 : PowerSeries.constantCoeff F₂ = 0) (hF₂1 : PowerSeries.coeff 1 F₂ ≠ 0) :
    let h12 := powerSeries_subst_order_one hF₁0 hF₁1 hF₂0 hF₂1
    (laurentSubst hF₂0 hF₂1).comp (laurentSubst hF₁0 hF₁1) =
      laurentSubst h12.1 (by rw [h12.2.1]; exact mul_ne_zero hF₁1 hF₂1) := by
  intro h12
  have hF₁_sub : PowerSeries.HasSubst F₁ := PowerSeries.HasSubst.of_constantCoeff_zero hF₁0
  have hF₂_sub : PowerSeries.HasSubst F₂ := PowerSeries.HasSubst.of_constantCoeff_zero hF₂0
  ext g n
  set m := g.order
  set p := g.powerSeriesPart
  have hg : g = HahnSeries.single m 1 * (p : LaurentSeries ℂ) :=
    (LaurentSeries.single_order_mul_powerSeriesPart g).symm
  have h1 : (laurentSubst hF₂0 hF₂1) ((laurentSubst hF₁0 hF₁1) g) =
      laurentSubst h12.1 (by rw [h12.2.1]; exact mul_ne_zero hF₁1 hF₂1) g := by
    conv_lhs => rw [hg]
    conv_rhs => rw [hg]
    change laurentSubst hF₂0 hF₂1 (laurentSubstFun F₁ (HahnSeries.single m 1 * (p : LaurentSeries ℂ))) =
      laurentSubstFun (PowerSeries.subst F₂ F₁) (HahnSeries.single m 1 * (p : LaurentSeries ℂ))
    rw [laurentSubstFun_single_mul_coe hF₁0 hF₁1,
      laurentSubstFun_single_mul_coe h12.1 (by rw [h12.2.1]; exact mul_ne_zero hF₁1 hF₂1),
      map_mul, map_zpow₀, laurentSubst_coe, laurentSubst_coe,
      PowerSeries.subst_comp_subst_apply hF₁_sub hF₂_sub]
  exact congrArg (fun x : LaurentSeries ℂ => x.coeff n) h1

private lemma laurentSubst_X :
    laurentSubst (F := (PowerSeries.X : PowerSeries ℂ)) PowerSeries.constantCoeff_X (by simp) =
      AlgHom.id ℂ (LaurentSeries ℂ) := by
  have hsubst_X : ∀ p : PowerSeries ℂ, PowerSeries.subst (PowerSeries.X : PowerSeries ℂ) p = p := by
    intro p
    ext n
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero PowerSeries.constantCoeff_X)]
    rw [finsum_eq_single _ n]
    · rw [PowerSeries.coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one]
    · intro d hd; rw [PowerSeries.coeff_X_pow, if_neg (Ne.symm hd), smul_zero]
  ext g n
  have hg : g = HahnSeries.single g.order 1 * (g.powerSeriesPart : LaurentSeries ℂ) :=
    (LaurentSeries.single_order_mul_powerSeriesPart g).symm
  have h1 : laurentSubst (F := (PowerSeries.X : PowerSeries ℂ)) PowerSeries.constantCoeff_X (by simp) g = g := by
    conv_lhs => rw [hg]
    change laurentSubstFun (PowerSeries.X : PowerSeries ℂ)
      (HahnSeries.single g.order 1 * (g.powerSeriesPart : LaurentSeries ℂ)) = g
    rw [laurentSubstFun_single_mul_coe PowerSeries.constantCoeff_X (by simp), hsubst_X, PowerSeries.coe_X]
    have hpow : (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ g.order = HahnSeries.single g.order (1 : ℂ) := by
      cases g.order with
      | ofNat k => simp [HahnSeries.single_pow]
      | negSucc k =>
        rw [zpow_negSucc, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
          HahnSeries.inv_single, inv_one]
        rfl
    rw [hpow, LaurentSeries.single_order_mul_powerSeriesPart]
  exact congrArg (fun x : LaurentSeries ℂ => x.coeff n) h1

/-- **Leading and subleading coefficients under substitution (§6):**
If `g = a u^{-s} (1 + r u + O(u^2))` (`s ≥ 1, a ≠ 0`) and `F = c z (1 + h z + O(z^2))` (`c ≠ 0`),
then `laurentSubst F g = (a c^{-s}) z^{-s} (1 + (r c - s h) z + O(z^2))`. -/
private lemma laurentSubst_zpow_lead_sublead {F : PowerSeries ℂ}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : PowerSeries.coeff 1 F ≠ 0)
    {g : LaurentSeries ℂ} (hg : g ≠ 0) {s : ℕ} (_hs : 1 ≤ s) (hg_ord : g.order = -(s : ℤ)) :
    let c := PowerSeries.coeff 1 F
    let h := PowerSeries.coeff 2 F / c
    let a := g.coeff (-(s : ℤ))
    let r := g.coeff (-(s : ℤ) + 1) / a
    ∃ u : LaurentSeries ℂ,
      isOnePlusLead u 1 (r * c - (s : ℂ) * h) ∧
      laurentSubst hF0 hF1 g =
        HahnSeries.single (-(s : ℤ)) (a * c ^ (-(s : ℤ))) * u := by
  intro c h a r
  have ha_ne : a ≠ 0 := by
    dsimp [a]; rw [← hg_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hg
  have hc_ne : c ≠ 0 := hF1
  -- Decompose `(F : LaurentSeries ℂ) = single 1 c * u_F` with `isOnePlusLead u_F 1 h`.
  let u_F : LaurentSeries ℂ := (F : LaurentSeries ℂ) * HahnSeries.single (-1 : ℤ) c⁻¹
  have hF_eq : (F : LaurentSeries ℂ) = HahnSeries.single 1 c * u_F := by
    dsimp only [u_F]
    rw [mul_comm _ (HahnSeries.single (-1) c⁻¹), ← mul_assoc, HahnSeries.single_mul_single,
      add_neg_cancel, mul_inv_cancel₀ hc_ne, HahnSeries.single_zero_one, one_mul]
  have huF : isOnePlusLead u_F 1 h := by
    rw [isOnePlusLead, Nat.cast_one, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_mul_single, PowerSeries.coeff_coe]
    by_cases hn0 : n < 0
    · have hLHS : (if n - -1 < 0 then (0 : ℂ) else PowerSeries.coeff (n - -1).natAbs F) = 0 := by
        split_ifs with hlt
        · rfl
        · have heq0 : (n - -1).natAbs = 0 := by omega
          rw [heq0, PowerSeries.coeff_zero_eq_constantCoeff, hF0]
      rw [hLHS, zero_mul, HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg (by omega),
        HahnSeries.coeff_single_of_ne (by omega), add_zero, sub_self]
    · by_cases hne0 : n = 0
      · subst hne0
        have h1 : (if (0 : ℤ) - -1 < 0 then (0 : ℂ) else PowerSeries.coeff ((0 : ℤ) - -1).natAbs F) = c := by
          rw [if_neg (by decide)]; rfl
        rw [h1, HahnSeries.coeff_add, HahnSeries.coeff_one, if_pos rfl,
          HahnSeries.coeff_single_of_ne (by decide : (0 : ℤ) ≠ 1), add_zero, mul_inv_cancel₀ hc_ne, sub_self]
      · have hn1 : n = 1 := by omega
        subst hn1
        have h2 : (if (1 : ℤ) - -1 < 0 then (0 : ℂ) else PowerSeries.coeff ((1 : ℤ) - -1).natAbs F) =
            PowerSeries.coeff 2 F := by
          rw [if_neg (by decide)]; rfl
        rw [h2, HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg (by decide : (1 : ℤ) ≠ 0),
          zero_add, HahnSeries.coeff_single_same]
        simp [h, div_eq_mul_inv]
  -- Decompose `g = single (-s) a * u_g` with `isOnePlusLead u_g 1 r`.
  let u_g : LaurentSeries ℂ := g * HahnSeries.single (s : ℤ) a⁻¹
  have hg_eq : g = HahnSeries.single (-(s : ℤ)) a * u_g := by
    dsimp only [u_g]
    rw [mul_comm _ (HahnSeries.single (s : ℤ) a⁻¹), ← mul_assoc, HahnSeries.single_mul_single,
      neg_add_cancel, mul_inv_cancel₀ ha_ne, HahnSeries.single_zero_one, one_mul]
  have hug : isOnePlusLead u_g 1 r := by
    rw [isOnePlusLead, Nat.cast_one, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_mul_single]
    by_cases hn0 : n < 0
    · have hlt : n - (s : ℤ) < g.order := by omega
      rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, zero_mul, HahnSeries.coeff_add,
        HahnSeries.coeff_one, if_neg (by omega), HahnSeries.coeff_single_of_ne (by omega),
        add_zero, sub_self]
    · by_cases hne0 : n = 0
      · subst hne0
        rw [zero_sub, HahnSeries.coeff_add, HahnSeries.coeff_one, if_pos rfl,
          HahnSeries.coeff_single_of_ne (by decide : (0 : ℤ) ≠ 1), add_zero]
        change a * a⁻¹ - 1 = 0
        rw [mul_inv_cancel₀ ha_ne, sub_self]
      · have hn1 : n = 1 := by omega
        subst hn1
        rw [HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg (by decide : (1 : ℤ) ≠ 0),
          zero_add, HahnSeries.coeff_single_same, show (1 : ℤ) - (s : ℤ) = -(s : ℤ) + 1 by ring]
        simp [r, div_eq_mul_inv]
  -- Show `isOnePlusLead (laurentSubst hF0 hF1 u_g) 1 (r * c)`!
  have hsub_ug : isOnePlusLead (laurentSubst hF0 hF1 u_g) 1 (r * c) := by
    unfold isOnePlusLead
    rw [Nat.cast_one]
    have hsub1 : laurentSubst hF0 hF1 (1 + HahnSeries.single (1 : ℤ) r) =
        1 + HahnSeries.C r * (F : LaurentSeries ℂ) := by
      have hsr : HahnSeries.single (1 : ℤ) r = HahnSeries.C r * HahnSeries.single (1 : ℤ) 1 := by
        rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
      rw [map_add, map_one, hsr, map_mul, laurentSubst_single_one]
      congr 1; congr 1
      have hcomm := (laurentSubst hF0 hF1).commutes r
      rw [LaurentSeries.algebraMap_apply] at hcomm
      exact hcomm
    have hdecomp : laurentSubst hF0 hF1 u_g - (1 + HahnSeries.single (1 : ℤ) (r * c)) =
        laurentSubst hF0 hF1 (u_g - (1 + HahnSeries.single (1 : ℤ) r)) +
        HahnSeries.C r * ((F : LaurentSeries ℂ) - HahnSeries.single (1 : ℤ) c) := by
      rw [map_sub, hsub1]
      have hrc : HahnSeries.C r * HahnSeries.single (1 : ℤ) c = HahnSeries.single (1 : ℤ) (r * c) := by
        rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
      rw [mul_sub, hrc]; ring
    rw [hdecomp]
    refine le_trans (Valued.v.map_add _ _) (max_le ?_ ?_)
    · rw [laurentSubst_valuation]; exact hug
    · rw [map_mul]
      have hCr_le : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (HahnSeries.C r) ≤ 1 := by
        rw [HahnSeries.C_apply]; exact le_trans (valuation_single_le 0 r) (by simp)
      have hF_sub : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
          ((F : LaurentSeries ℂ) - HahnSeries.single (1 : ℤ) c) ≤ WithZero.exp (-2 : ℤ) := by
        rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
        intro n hn
        rw [HahnSeries.coeff_sub, PowerSeries.coeff_coe]
        by_cases hn1 : n = 1
        · subst hn1; simp [c]
        · rw [HahnSeries.coeff_single_of_ne hn1, sub_zero]
          split_ifs with hlt
          · rfl
          · have hn0 : n.natAbs = 0 := by omega
            rw [hn0, PowerSeries.coeff_zero_eq_constantCoeff, hF0]
      calc
        Valued.v (HahnSeries.C r) * Valued.v ((F : LaurentSeries ℂ) - HahnSeries.single 1 c)
            ≤ 1 * WithZero.exp (-2 : ℤ) := mul_le_mul' hCr_le hF_sub
        _ = WithZero.exp (-2 : ℤ) := one_mul _
  -- Compute `laurentSubst hF0 hF1 (single (-s) a)`!
  have hsub_lead : laurentSubst hF0 hF1 (HahnSeries.single (-(s : ℤ)) a) =
      HahnSeries.single (-(s : ℤ)) (a * c ^ (-(s : ℤ))) * u_F ^ (-(s : ℤ)) := by
    have hsa : HahnSeries.single (-(s : ℤ)) a =
        HahnSeries.C a * (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ (-(s : ℤ)) := by
      have hpow : (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ (-(s : ℤ)) = HahnSeries.single (-(s : ℤ)) 1 := by
        rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
          HahnSeries.inv_single, inv_one]
      rw [hpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    have hCa : laurentSubst hF0 hF1 (HahnSeries.C a) = HahnSeries.C a := by
      simpa [LaurentSeries.algebraMap_apply] using (laurentSubst hF0 hF1).commutes a
    have hsc_pow : (HahnSeries.single (1 : ℤ) c) ^ (-(s : ℤ)) =
        HahnSeries.single (-(s : ℤ)) (c ^ (-(s : ℤ))) := by
      rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, nsmul_eq_mul, mul_one,
        HahnSeries.inv_single, zpow_neg, zpow_natCast]
    rw [hsa, map_mul, hCa, map_zpow₀, laurentSubst_single_one, hF_eq, mul_zpow, hsc_pow,
      ← mul_assoc, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
  refine ⟨u_F ^ (-(s : ℤ)) * laurentSubst hF0 hF1 u_g, ?_, ?_⟩
  · have huF_pow := isOnePlusLead_zpow le_rfl huF (-(s : ℤ))
    have hmul := isOnePlusLead_mul le_rfl huF_pow hsub_ug
    simpa [sub_eq_add_neg, add_comm, neg_mul] using hmul
  · conv_lhs => rw [hg_eq, map_mul, hsub_lead]
    rw [mul_assoc]

/-- **Higher-order jet difference (`laurentSubst_sub_self_order`):**
If `G = X + c_k X^k + O(X^{k+1})` (`k ≥ 3, c_k ≠ 0`), then for any `g ≠ 0` of nonzero order `m`,
`laurentSubst G g - g ≠ 0` and `(laurentSubst G g - g).order = m + (k - 1)`. -/
private lemma laurentSubst_sub_self_order {G : PowerSeries ℂ}
    (hG0 : PowerSeries.constantCoeff G = 0) (hG1 : PowerSeries.coeff 1 G = 1)
    (hG1' : PowerSeries.coeff 1 G ≠ 0)
    (hG2 : PowerSeries.coeff 2 G = 0) (hG_ne : G ≠ PowerSeries.X) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ g : LaurentSeries ℂ, g ≠ 0 → g.order ≠ 0 →
      laurentSubst hG0 hG1' g - g ≠ 0 ∧
      (laurentSubst hG0 hG1' g - g).order = g.order + (d : ℤ) := by
  classical
  have hex_k : ∃ k : ℕ, PowerSeries.coeff k G ≠ PowerSeries.coeff k (PowerSeries.X : PowerSeries ℂ) := by
    by_contra hall; push Not at hall
    exact hG_ne (PowerSeries.ext hall)
  let k := Nat.find hex_k
  have hk_ne : PowerSeries.coeff k G ≠ PowerSeries.coeff k (PowerSeries.X : PowerSeries ℂ) :=
    Nat.find_spec hex_k
  have hk_lt : ∀ j < k, PowerSeries.coeff j G = PowerSeries.coeff j (PowerSeries.X : PowerSeries ℂ) :=
    fun j hj => by_contra (Nat.find_min hex_k hj)
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ 2 := by omega
    interval_cases k
    · exact hk_ne (by simp [PowerSeries.coeff_zero_eq_constantCoeff, hG0])
    · exact hk_ne (by simp [hG1])
    · exact hk_ne (by simp [hG2, PowerSeries.coeff_X])
  set d := k - 1
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  set ck := PowerSeries.coeff k G
  have hck_ne : ck ≠ 0 := by
    dsimp [ck]; rwa [PowerSeries.coeff_X, if_neg (by omega)] at hk_ne
  -- Write `(G : LaurentSeries ℂ) = single 1 1 * u_G` with `isOnePlusLead u_G d ck`!
  let u_G : LaurentSeries ℂ := (G : LaurentSeries ℂ) * HahnSeries.single (-1 : ℤ) 1
  have hG_eq : (G : LaurentSeries ℂ) = HahnSeries.single 1 1 * u_G := by
    dsimp only [u_G]
    rw [mul_comm _ (HahnSeries.single (-1) 1), ← mul_assoc, HahnSeries.single_mul_single,
      add_neg_cancel, mul_one, HahnSeries.single_zero_one, one_mul]
  have huG : isOnePlusLead u_G d ck := by
    rw [isOnePlusLead, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_mul_single, mul_one, PowerSeries.coeff_coe]
    by_cases hn0 : n < 0
    · have hLHS : (if n - -1 < 0 then (0 : ℂ) else PowerSeries.coeff (n - -1).natAbs G) = 0 := by
        split_ifs with hlt
        · rfl
        · have heq0 : (n - -1).natAbs = 0 := by omega
          rw [heq0, PowerSeries.coeff_zero_eq_constantCoeff, hG0]
      rw [hLHS, HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg (by omega),
        HahnSeries.coeff_single_of_ne (by omega), add_zero, sub_self]
    · have hnonneg : ¬(n - (-1 : ℤ) < 0) := by omega
      rw [if_neg hnonneg]
      by_cases hne0 : n = 0
      · subst hne0
        simp [hG1, HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ (d : ℤ) by omega)]
      · by_cases hnd : n = (d : ℤ)
        · subst hnd
          have hna : ((d : ℤ) - -1).natAbs = k := by omega
          rw [hna, HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg (by omega),
            zero_add, HahnSeries.coeff_single_same, sub_self]
        · have hlt_k : (n - -1).natAbs < k := by omega
          have hgt1 : (n - -1).natAbs ≠ 1 := by omega
          rw [hk_lt _ hlt_k, PowerSeries.coeff_X, if_neg hgt1, HahnSeries.coeff_add,
            HahnSeries.coeff_one, if_neg hne0, HahnSeries.coeff_single_of_ne hnd, add_zero, sub_self]
  -- Evaluate `laurentSubst hG0 hG1' (single m c) - single m c`!
  have hmon_diff : ∀ (m : ℤ) (c : ℂ),
      laurentSubst hG0 hG1' (HahnSeries.single m c) - HahnSeries.single m c =
        HahnSeries.single m c * (u_G ^ m - 1) := by
    intro m c
    have hsm : HahnSeries.single m c = HahnSeries.C c * (HahnSeries.single (1 : ℤ) 1) ^ m := by
      have hpow : (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ m = HahnSeries.single m 1 := by
        cases m with
        | ofNat j => simp [HahnSeries.single_pow]
        | negSucc j =>
          rw [zpow_negSucc, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
            HahnSeries.inv_single, inv_one]; rfl
      rw [hpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    have hCc : laurentSubst hG0 hG1' (HahnSeries.C c) = HahnSeries.C c := by
      simpa [LaurentSeries.algebraMap_apply] using (laurentSubst hG0 hG1').commutes c
    have hpow1 : (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ m = HahnSeries.single m 1 := by
      cases m with
      | ofNat j => simp [HahnSeries.single_pow]
      | negSucc j =>
        rw [zpow_negSucc, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
          HahnSeries.inv_single, inv_one]; rfl
    rw [hsm, map_mul, hCc, map_zpow₀, laurentSubst_single_one, hG_eq, mul_zpow, hpow1,
      ← mul_assoc, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    ring
  have hval_uG_sub_le : ∀ m : ℤ,
      (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (u_G ^ m - 1) ≤
        WithZero.exp (-(d : ℤ)) := by
    intro m
    have h1 := isOnePlusLead_zpow hd1 huG m
    have hre : u_G ^ m - 1 = HahnSeries.single (d : ℤ) ((m : ℂ) * ck) +
        (u_G ^ m - (1 + HahnSeries.single (d : ℤ) ((m : ℂ) * ck))) := by ring
    rw [hre]
    refine le_trans (Valued.v.map_add _ _) (max_le (valuation_single_le _ _) ?_)
    exact le_trans h1 (by rw [WithZero.exp_le_exp]; omega)
  have hval_uG_sub_eq : ∀ m : ℤ, m ≠ 0 →
      (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (u_G ^ m - 1) =
        WithZero.exp (-(d : ℤ)) := by
    intro m hm
    have h1 := isOnePlusLead_zpow hd1 huG m
    have hmc_ne : (m : ℂ) * ck ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) hck_ne
    have hre : u_G ^ m - 1 = HahnSeries.single (d : ℤ) ((m : ℂ) * ck) +
        (u_G ^ m - (1 + HahnSeries.single (d : ℤ) ((m : ℂ) * ck))) := by ring
    rw [hre]
    have hlt : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
        (u_G ^ m - (1 + HahnSeries.single (d : ℤ) ((m : ℂ) * ck))) <
        (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
          (HahnSeries.single (d : ℤ) ((m : ℂ) * ck)) := by
      rw [valuation_single_eq (d : ℤ) hmc_ne]
      refine lt_of_le_of_lt h1 ?_
      rw [WithZero.exp_lt_exp]; omega
    rw [Valued.v.map_add_eq_of_lt_left hlt, valuation_single_eq (d : ℤ) hmc_ne]
  refine ⟨d, hd2, fun g hg hm0 => ?_⟩
  set m := g.order
  have hgm_ne : g.coeff m ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hg
  let mid : LaurentSeries ℂ :=
    ∑ j ∈ Finset.range d, HahnSeries.single (m + 1 + (j : ℤ)) (g.coeff (m + 1 + (j : ℤ)))
  let rem : LaurentSeries ℂ := g - (HahnSeries.single m (g.coeff m) + mid)
  have hrem_val : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) rem ≤
      WithZero.exp (-(m + 1 + (d : ℤ))) := by
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    dsimp only [rem, mid]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    by_cases hnm : n < m
    · rw [HahnSeries.coeff_eq_zero_of_lt_order hnm, HahnSeries.coeff_single_of_ne (by omega)]
      have h0 : ∑ j ∈ Finset.range d, (HahnSeries.single (m + 1 + (j : ℤ)) (g.coeff (m + 1 + (j : ℤ)))).coeff n = 0 :=
        Finset.sum_eq_zero fun j _ => HahnSeries.coeff_single_of_ne (by omega)
      rw [h0, add_zero, sub_self]
    · by_cases hneq : n = m
      · subst hneq
        rw [HahnSeries.coeff_single_same]
        have h0 : ∑ j ∈ Finset.range d, (HahnSeries.single (m + 1 + (j : ℤ)) (g.coeff (m + 1 + (j : ℤ)))).coeff m = 0 :=
          Finset.sum_eq_zero fun j _ => HahnSeries.coeff_single_of_ne (by omega)
        rw [h0, add_zero, sub_self]
      · rw [HahnSeries.coeff_single_of_ne hneq, zero_add]
        set j₀ := (n - (m + 1)).toNat
        have hj₀_mem : j₀ ∈ Finset.range d := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single j₀]
        · have heq : m + 1 + (j₀ : ℤ) = n := by omega
          rw [heq, HahnSeries.coeff_single_same, sub_self]
        · intro j _ hjne
          rw [HahnSeries.coeff_single_of_ne (by omega)]
        · intro h; exact absurd hj₀_mem h
  have hsplit_g : laurentSubst hG0 hG1' g - g =
      (laurentSubst hG0 hG1' (HahnSeries.single m (g.coeff m)) - HahnSeries.single m (g.coeff m)) +
      ((laurentSubst hG0 hG1' mid - mid) + (laurentSubst hG0 hG1' rem - rem)) := by
    have hg_eq : g = HahnSeries.single m (g.coeff m) + mid + rem := by dsimp [rem]; ring
    conv_lhs => rw [hg_eq, map_add, map_add]
    ring
  have hv_lead : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      (laurentSubst hG0 hG1' (HahnSeries.single m (g.coeff m)) - HahnSeries.single m (g.coeff m)) =
      WithZero.exp (-(m + (d : ℤ))) := by
    rw [hmon_diff, map_mul, valuation_single_eq m hgm_ne, hval_uG_sub_eq m hm0, ← WithZero.exp_add]
    congr 1; ring
  have hv_mid : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      (laurentSubst hG0 hG1' mid - mid) ≤ WithZero.exp (-(m + 1 + (d : ℤ))) := by
    dsimp only [mid]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Valued.v.map_sum_le fun j _ => ?_
    rw [hmon_diff, map_mul]
    calc
      Valued.v (HahnSeries.single (m + 1 + (j : ℤ)) (g.coeff (m + 1 + (j : ℤ)))) *
          Valued.v (u_G ^ (m + 1 + (j : ℤ)) - 1)
          ≤ WithZero.exp (-(m + 1 + (j : ℤ))) * WithZero.exp (-(d : ℤ)) :=
            mul_le_mul' (valuation_single_le _ _) (hval_uG_sub_le _)
      _ = WithZero.exp (-(m + 1 + (j : ℤ) + (d : ℤ))) := by rw [← WithZero.exp_add]; congr 1; ring
      _ ≤ WithZero.exp (-(m + 1 + (d : ℤ))) := by rw [WithZero.exp_le_exp]; omega
  have hv_rem : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      (laurentSubst hG0 hG1' rem - rem) ≤ WithZero.exp (-(m + 1 + (d : ℤ))) := by
    refine le_trans (Valued.v.map_sub _ _) (max_le ?_ hrem_val)
    rw [laurentSubst_valuation]; exact hrem_val
  have hv_tail_lt : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      ((laurentSubst hG0 hG1' mid - mid) + (laurentSubst hG0 hG1' rem - rem)) <
      (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
        (laurentSubst hG0 hG1' (HahnSeries.single m (g.coeff m)) - HahnSeries.single m (g.coeff m)) := by
    rw [hv_lead]
    refine lt_of_le_of_lt (le_trans (Valued.v.map_add _ _) (max_le hv_mid hv_rem)) ?_
    rw [WithZero.exp_lt_exp]; omega
  have hv_total : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
      (laurentSubst hG0 hG1' g - g) = WithZero.exp (-(m + (d : ℤ))) := by
    rw [hsplit_g, Valued.v.map_add_eq_of_lt_left hv_tail_lt, hv_lead]
  have hne_diff : laurentSubst hG0 hG1' g - g ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv_total; exact WithZero.zero_ne_coe hv_total
  refine ⟨hne_diff, ?_⟩
  have h1 := valuation_laurentSeries_eq_exp_neg_order hne_diff
  rw [hv_total] at h1
  have h2 := WithZero.exp_injective h1
  omega

/-- Extensionality for `AffineMapC` via pointwise evaluation. -/
private lemma affineMapC_ext_of_eval {r₁ r₂ : ℕ} {φ₁ φ₂ : AffineMapC r₁ r₂}
    (h : ∀ x : Fin r₁ → ℂ, φ₁.eval x = φ₂.eval x) : φ₁ = φ₂ := by
  have hconst : φ₁.const = φ₂.const := by
    funext i
    have h0 := congrFun (h 0) i
    simpa [AffineMapC.eval] using h0
  have hlin : φ₁.lin = φ₂.lin := by
    ext i j
    have hj := congrFun (h (Pi.single j 1)) i
    simp only [AffineMapC.eval, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hconst] at hj
    exact add_left_cancel hj
  cases φ₁; cases φ₂; congr

/-- Extensionality for `AffineIsoC` via pointwise evaluation of `toFun`. -/
private lemma affineIsoC_ext_of_eval {r₁ r₂ : ℕ} {φ₁ φ₂ : AffineIsoC r₁ r₂}
    (h : ∀ x : Fin r₁ → ℂ, φ₁.toFun.eval x = φ₂.toFun.eval x) : φ₁ = φ₂ := by
  have hto : φ₁.toFun = φ₂.toFun := affineMapC_ext_of_eval h
  have hinv : φ₁.invFun = φ₂.invFun := affineMapC_ext_of_eval fun y => by
    calc
      φ₁.invFun.eval y = φ₁.invFun.eval (φ₂.toFun.eval (φ₂.invFun.eval y)) := by rw [φ₂.right_inv]
      _ = φ₁.invFun.eval (φ₁.toFun.eval (φ₂.invFun.eval y)) := by rw [hto]
      _ = φ₂.invFun.eval y := φ₁.left_inv _
  cases φ₁; cases φ₂; congr

/-- **Jet rigidity for affine curve isomorphisms (§6):**
If two affine isomorphisms `φ₁, φ₂ : C_plus → C_minus` (with `C_plus` in its affine span)
induce Laurent reparametrizations `F₁, F₂` agreeing in coefficients `1` and `2`, then `φ₁ = φ₂`. -/
theorem affineIso_eq_of_jet_eq {r_minus r_plus D : ℕ}
    (C_minus : AffineCurve r_minus D) (C_plus : AffineCurve r_plus D)
    (hspan : C_plus.InAffineSpan)
    (v : CurveVal C_plus.FuncField) (Φ_plus : C_plus.FuncField →ₐ[ℂ] LaurentSeries ℂ)
    (hΦ_plus_val : ∀ x : C_plus.FuncField,
      (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (Φ_plus x) = v.val x)
    (Φ_minus : C_minus.FuncField →ₐ[ℂ] LaurentSeries ℂ)
    (φ₁ φ₂ : AffineIsoC r_plus r_minus)
    (hP₁ : C_minus.P = C_plus.P.comap φ₁.toFun.pullback.toRingHom)
    (hP₂ : C_minus.P = C_plus.P.comap φ₂.toFun.pullback.toRingHom)
    (F₁ F₂ : PowerSeries ℂ)
    (hF₁0 : PowerSeries.constantCoeff F₁ = 0) (hF₁1 : PowerSeries.coeff 1 F₁ ≠ 0)
    (hF₂0 : PowerSeries.constantCoeff F₂ = 0) (hF₂1 : PowerSeries.coeff 1 F₂ ≠ 0)
    (hcomp₁ : Φ_plus.comp (IsFractionRing.algEquivOfAlgEquiv (K := C_minus.FuncField)
      (L := C_plus.FuncField) (φ₁.quotientEquiv C_plus.P C_minus.P hP₁)).toAlgHom =
      (laurentSubst hF₁0 hF₁1).comp Φ_minus)
    (hcomp₂ : Φ_plus.comp (IsFractionRing.algEquivOfAlgEquiv (K := C_minus.FuncField)
      (L := C_plus.FuncField) (φ₂.quotientEquiv C_plus.P C_minus.P hP₂)).toAlgHom =
      (laurentSubst hF₂0 hF₂1).comp Φ_minus)
    (hc1 : PowerSeries.coeff 1 F₁ = PowerSeries.coeff 1 F₂)
    (hc2 : PowerSeries.coeff 2 F₁ = PowerSeries.coeff 2 F₂) :
    φ₁ = φ₂ := by
  classical
  let e₁ := φ₁.quotientEquiv C_plus.P C_minus.P hP₁
  let e₂ := φ₂.quotientEquiv C_plus.P C_minus.P hP₂
  let e₁F : C_minus.FuncField ≃ₐ[ℂ] C_plus.FuncField := IsFractionRing.algEquivOfAlgEquiv e₁
  let e₂F : C_minus.FuncField ≃ₐ[ℂ] C_plus.FuncField := IsFractionRing.algEquivOfAlgEquiv e₂
  let ψ : AffineIsoC r_plus r_plus := φ₁.trans φ₂.symm
  let ψ_coord : C_plus.CoordRing ≃ₐ[ℂ] C_plus.CoordRing := e₂.symm.trans e₁
  let ψ_field : C_plus.FuncField ≃ₐ[ℂ] C_plus.FuncField := e₂F.symm.trans e₁F
  have hψ_coord_mk : ∀ f : MvPolynomial (Fin r_plus) ℂ,
      ψ_coord (Ideal.Quotient.mk C_plus.P f) = Ideal.Quotient.mk C_plus.P (ψ.toFun.pullback f) := by
    intro f
    change e₁ (e₂.symm (Ideal.Quotient.mk C_plus.P f)) = _
    have h2 : e₂.symm (Ideal.Quotient.mk C_plus.P f) = Ideal.Quotient.mk C_minus.P (φ₂.invFun.pullback f) := rfl
    have h1 : e₁ (Ideal.Quotient.mk C_minus.P (φ₂.invFun.pullback f)) =
        Ideal.Quotient.mk C_plus.P (φ₁.toFun.pullback (φ₂.invFun.pullback f)) := rfl
    rw [h2, h1]
    congr 1
    change φ₁.toFun.pullback (φ₂.invFun.pullback f) = (φ₂.invFun.comp φ₁.toFun).pullback f
    rw [AffineMapC.pullback_comp]; rfl
  have hψ_field_alg : ∀ z : C_plus.CoordRing,
      ψ_field (algebraMap C_plus.CoordRing C_plus.FuncField z) =
        algebraMap C_plus.CoordRing C_plus.FuncField (ψ_coord z) := by
    intro z
    change e₁F (e₂F.symm (algebraMap C_plus.CoordRing C_plus.FuncField z)) = _
    rw [IsFractionRing.algEquivOfAlgEquiv_symm, IsFractionRing.algEquivOfAlgEquiv_algebraMap,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap]
    rfl
  -- Construct `G := PowerSeries.subst F₁ F₂_inv` satisfying `Φ_plus ∘ ψ_field = laurentSubst G ∘ Φ_plus`!
  have hF₂_unit : IsUnit (PowerSeries.coeff 1 F₂) := isUnit_iff_ne_zero.mpr hF₂1
  let F₂_inv : PowerSeries ℂ := F₂.substInvOfIsUnit hF₂_unit
  have hF₂_inv0 : PowerSeries.constantCoeff F₂_inv = 0 := PowerSeries.constantCoeff_substInvOfIsUnit F₂ hF₂_unit
  have hF₂_inv1 : PowerSeries.coeff 1 F₂_inv ≠ 0 := by
    rw [PowerSeries.coeff_one_substInvOfIsUnit]; exact Units.ne_zero _
  let G : PowerSeries ℂ := PowerSeries.subst F₁ F₂_inv
  have hG_info := powerSeries_subst_order_one hF₂_inv0 hF₂_inv1 hF₁0 hF₁1
  have hG0 : PowerSeries.constantCoeff G = 0 := hG_info.1
  have hG1' : PowerSeries.coeff 1 G ≠ 0 := by rw [hG_info.2.1]; exact mul_ne_zero hF₂_inv1 hF₁1
  have hGF₂ : PowerSeries.subst G F₂ = F₁ := by
    dsimp only [G]
    rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hF₂_inv0)
      (PowerSeries.HasSubst.of_constantCoeff_zero hF₁0),
      PowerSeries.subst_substInvOfIsUnit_right F₂ hF₂0 hF₂_unit,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hF₁0)]
  have hGF₂_info := powerSeries_subst_order_one hF₂0 hF₂1 hG0 hG1'
  have hG1 : PowerSeries.coeff 1 G = 1 := by
    have h1 := hGF₂_info.2.1
    rw [hGF₂, hc1] at h1
    exact mul_left_cancel₀ hF₂1 (by rw [← h1, mul_one])
  have hG2 : PowerSeries.coeff 2 G = 0 := by
    have h2 := hGF₂_info.2.2
    rw [hGF₂, hc2, hG1, one_pow, mul_one] at h2
    have hmul0 : PowerSeries.coeff 1 F₂ * PowerSeries.coeff 2 G = 0 := by
      linear_combination -h2
    exact (mul_eq_zero.mp hmul0).resolve_left hF₂1
  have hΦ_conj : ∀ x : C_plus.FuncField, Φ_plus (ψ_field x) = laurentSubst hG0 hG1' (Φ_plus x) := by
    intro x
    set y : C_minus.FuncField := e₂F.symm x
    have hx : x = e₂F y := (e₂F.apply_symm_apply x).symm
    have hψx : ψ_field x = e₁F y := rfl
    have h1 : Φ_plus (e₁F y) = laurentSubst hF₁0 hF₁1 (Φ_minus y) :=
      AlgHom.congr_fun hcomp₁ y
    have h2 : Φ_plus (e₂F y) = laurentSubst hF₂0 hF₂1 (Φ_minus y) :=
      AlgHom.congr_fun hcomp₂ y
    have hinv_comp : (laurentSubst hF₂_inv0 hF₂_inv1).comp (laurentSubst hF₂0 hF₂1) =
        AlgHom.id ℂ (LaurentSeries ℂ) := by
      rw [laurentSubst_comp]
      have hsubX : PowerSeries.subst F₂_inv F₂ = PowerSeries.X :=
        PowerSeries.subst_substInvOfIsUnit_right F₂ hF₂0 hF₂_unit
      have hsub_eq : ∀ (h0 : PowerSeries.constantCoeff (PowerSeries.subst F₂_inv F₂) = 0)
          (h1 : PowerSeries.coeff 1 (PowerSeries.subst F₂_inv F₂) ≠ 0),
          laurentSubst h0 h1 = AlgHom.id ℂ (LaurentSeries ℂ) := by
        intro h0 h1
        have hsubst_ext : ∀ (A B : PowerSeries ℂ) (hA0 : PowerSeries.constantCoeff A = 0)
            (hA1 : PowerSeries.coeff 1 A ≠ 0) (hB0 : PowerSeries.constantCoeff B = 0)
            (hB1 : PowerSeries.coeff 1 B ≠ 0), A = B → laurentSubst hA0 hA1 = laurentSubst hB0 hB1 := by
          rintro A _ _ _ _ _ rfl; rfl
        rw [hsubst_ext _ _ h0 h1 (by simp) (by simp) hsubX, laurentSubst_X]
      exact hsub_eq _ _
    have hmy : Φ_minus y = laurentSubst hF₂_inv0 hF₂_inv1 (Φ_plus x) := by
      rw [hx, h2]
      have := AlgHom.congr_fun hinv_comp (Φ_minus y)
      simpa using this.symm
    rw [hψx, h1, hmy]
    have hcompG := AlgHom.congr_fun (laurentSubst_comp hF₂_inv0 hF₂_inv1 hF₁0 hF₁1) (Φ_plus x)
    exact hcompG
  -- Show `G = PowerSeries.X` via local finiteness on finite-degree subspaces of `C_plus.CoordRing`!
  have hG_eq_X : G = PowerSeries.X := by
    by_contra hG_ne
    obtain ⟨d, hd2, hord_step⟩ := laurentSubst_sub_self_order hG0 hG1 hG1' hG2 hG_ne
    -- Pick a uniformizer `π = a / b` in `C_plus.FuncField`; one of `a, b ∈ C_plus.CoordRing` has order `∤ d`!
    obtain ⟨π, hπ⟩ := v.surj_int (-1)
    obtain ⟨⟨a, b⟩, hπ_eq⟩ := IsLocalization.surj (nonZeroDivisors C_plus.CoordRing) π
    have hb_ne : (b : C_plus.CoordRing) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hπ_ne : π ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
    have ha_ne : a ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hπ_eq
      have hbF : algebraMap C_plus.CoordRing C_plus.FuncField b ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb_ne
      exact mul_ne_zero hπ_ne hbF hπ_eq
    have hΦa_ne : Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField a) ≠ 0 :=
      (map_ne_zero_iff _ Φ_plus.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha_ne)
    have hΦb_ne : Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField b) ≠ 0 :=
      (map_ne_zero_iff _ Φ_plus.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb_ne)
    have hΦπ_ne : Φ_plus π ≠ 0 := (map_ne_zero_iff _ Φ_plus.injective).mpr hπ_ne
    have hΦπ_ord : (Φ_plus π).order = 1 := by
      have h1 := valuation_laurentSeries_eq_exp_neg_order hΦπ_ne
      rw [hΦ_plus_val, hπ] at h1
      have := WithZero.exp_injective h1; omega
    have hord_diff : (Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField a)).order -
        (Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField b)).order = 1 := by
      have hmul := congrArg (fun x => (Φ_plus x).order) hπ_eq
      dsimp only at hmul
      rw [map_mul, HahnSeries.order_mul hΦπ_ne hΦb_ne, hΦπ_ord] at hmul
      omega
    have hex_z0 : ∃ z₀ : C_plus.CoordRing,
        z₀ ≠ 0 ∧ ¬((d : ℤ) ∣ (Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField z₀)).order) := by
      by_cases hda : (d : ℤ) ∣ (Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField a)).order
      · refine ⟨b, hb_ne, fun hdb => ?_⟩
        have hd1 : (d : ℤ) ∣ 1 := hord_diff ▸ dvd_sub hda hdb
        have hle : d ≤ 1 := by exact_mod_cast Int.le_of_dvd zero_lt_one hd1
        omega
      · exact ⟨a, ha_ne, hda⟩
    obtain ⟨z₀, hz₀_ne, hz₀_ndvd⟩ := hex_z0
    obtain ⟨p₀, hp₀_eq⟩ := Ideal.Quotient.mk_surjective (I := C_plus.P) z₀
    set M := p₀.totalDegree
    -- Build the finite-dimensional `ℂ`-subspace `W_M ⊆ C_plus.CoordRing` of degree-`≤ M` polynomials!
    let exps : Finset (Fin r_plus → Fin (M + 1)) :=
      Finset.univ.filter fun e => ∑ i : Fin r_plus, (e i).1 ≤ M
    let monGen : Finset C_plus.CoordRing :=
      exps.image fun e => Ideal.Quotient.mk C_plus.P
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (e i).1) 1)
    let W_M : Submodule ℂ C_plus.CoordRing := Submodule.span ℂ (monGen : Set C_plus.CoordRing)
    have hWM_fin : Module.Finite ℂ W_M := Module.Finite.span_of_finite ℂ (Finset.finite_toSet monGen)
    have hmem_WM : ∀ p : MvPolynomial (Fin r_plus) ℂ, p.totalDegree ≤ M →
        Ideal.Quotient.mk C_plus.P p ∈ W_M := by
      intro p hp
      rw [MvPolynomial.as_sum p, map_sum]
      refine W_M.sum_mem fun m hm => ?_
      have hm_deg : ∑ i : Fin r_plus, m i ≤ M := by
        have h1 := le_trans (MvPolynomial.le_totalDegree hm) hp
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
      let e : Fin r_plus → Fin (M + 1) := fun i =>
        ⟨m i, Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (f := fun j => m j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hm_deg)⟩
      have he_mem : e ∈ exps := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_deg⟩
      have hm_eq : Finsupp.equivFunOnFinite.symm (fun i => (e i).1) = m := by ext i; simp [e]
      have hmon_eq : Ideal.Quotient.mk C_plus.P (MvPolynomial.monomial m (p.coeff m)) =
          p.coeff m • Ideal.Quotient.mk C_plus.P (MvPolynomial.monomial m 1) := by
        change Ideal.Quotient.mkₐ ℂ C_plus.P (MvPolynomial.monomial m (p.coeff m)) =
          p.coeff m • Ideal.Quotient.mkₐ ℂ C_plus.P (MvPolynomial.monomial m 1)
        rw [← map_smul]
        congr 1
        simp [MvPolynomial.smul_monomial]
      rw [hmon_eq]
      refine W_M.smul_mem _ (Submodule.subset_span ?_)
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨e, he_mem, by rw [hm_eq]⟩
    -- Define the linear operator `T := ψ_coord - id` and show `T` maps `W_M` into `W_M`!
    let T : C_plus.CoordRing →ₗ[ℂ] C_plus.CoordRing := ψ_coord.toLinearMap - LinearMap.id
    have hT_WM : ∀ z ∈ W_M, T z ∈ W_M := by
      intro z hz
      refine Submodule.span_induction (p := fun w _ => T w ∈ W_M) ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [map_add]; exact W_M.add_mem ha hb)
        (fun c _ _ hw => by rw [map_smul]; exact W_M.smul_mem c hw) hz
      intro w hw
      rw [Finset.mem_coe, Finset.mem_image] at hw
      obtain ⟨e, he, rfl⟩ := hw
      let f : MvPolynomial (Fin r_plus) ℂ :=
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (e i).1) 1
      have hf_deg : f.totalDegree ≤ M := by
        rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simpa using (Finset.mem_filter.mp he).2
      change ψ_coord (Ideal.Quotient.mk C_plus.P f) - Ideal.Quotient.mk C_plus.P f ∈ W_M
      rw [hψ_coord_mk]
      exact W_M.sub_mem (hmem_WM _ (le_trans (ψ.toFun.totalDegree_pullback_le f) hf_deg))
        (hmem_WM f hf_deg)
    -- Iterate `T^[n] z₀`: stays in `W_M` and has strictly increasing orders `m₀ + n * d`!
    let seq : ℕ → C_plus.CoordRing := fun n => T^[n] z₀
    have hseq_mem : ∀ n : ℕ, seq n ∈ W_M := by
      intro n
      induction n with
      | zero =>
        change z₀ ∈ W_M
        rw [← hp₀_eq]; exact hmem_WM p₀ le_rfl
      | succ n ih =>
        have hstep : seq (n + 1) = T (seq n) := Function.iterate_succ_apply' T n z₀
        rw [hstep]
        exact hT_WM (seq n) ih
    set m₀ := (Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField z₀)).order
    have hseq_ord : ∀ n : ℕ,
        Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField (seq n)) ≠ 0 ∧
        (Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField (seq n))).order = m₀ + (n : ℤ) * (d : ℤ) := by
      intro n
      induction n with
      | zero =>
        refine ⟨(map_ne_zero_iff _ Φ_plus.injective).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hz₀_ne), by simp [seq, m₀]⟩
      | succ n ih =>
        have hstep_seq : seq (n + 1) = ψ_coord (seq n) - seq n :=
          Function.iterate_succ_apply' T n z₀
        have hΦ_step : Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField (seq (n + 1))) =
            laurentSubst hG0 hG1' (Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField (seq n))) -
              Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField (seq n)) := by
          rw [hstep_seq, map_sub, map_sub, ← hψ_field_alg, hΦ_conj]
        have hord_nz : (Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField (seq n))).order ≠ 0 := by
          rw [ih.2]
          intro h0
          apply hz₀_ndvd
          refine ⟨-(n : ℤ), by linarith⟩
        have hres := hord_step _ ih.1 hord_nz
        rw [hΦ_step]
        refine ⟨hres.1, ?_⟩
        rw [hres.2, ih.2]; push_cast; ring
    -- The first `finrank ℂ W_M + 1` iterates are linearly independent in `W_M`, contradiction!
    set N := Module.finrank ℂ W_M + 1
    have hli : LinearIndependent ℂ (fun j : Fin N => (⟨seq j.1, hseq_mem j.1⟩ : W_M)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hnot
      push Not at hnot
      let nz : Finset (Fin N) := Finset.univ.filter fun j => c j ≠ 0
      have hnz_ne : nz.Nonempty := by
        obtain ⟨j, hj⟩ := hnot
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      let j₀ := nz.min' hnz_ne
      have hj₀_mem : j₀ ∈ nz := Finset.min'_mem nz hnz_ne
      have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
      have hsum0 : ∑ j ∈ nz, algebraMap ℂ (LaurentSeries ℂ) (c j) *
          Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField (seq j.1)) = 0 := by
        have hval0 : ∑ j : Fin N, c j • seq j.1 = 0 := by
          have := congrArg Subtype.val hc
          simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] using this
        have hmap := congrArg (fun z => Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField z)) hval0
        rw [map_zero, map_zero, map_sum, map_sum] at hmap
        rw [← hmap]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ nz)]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def (c j) (seq j.1), map_mul, map_mul, ← IsScalarTower.algebraMap_apply,
            Φ_plus.commutes]
        · intro j _ hjnot
          have hcj : c j = 0 := by
            by_contra h; exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hcj]
      rw [← Finset.add_sum_erase _ _ hj₀_mem] at hsum0
      have hv_lead : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
          (algebraMap ℂ (LaurentSeries ℂ) (c j₀) *
            Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField (seq j₀.1))) =
          WithZero.exp (-(m₀ + (j₀.1 : ℤ) * (d : ℤ))) := by
        rw [map_mul, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, valuation_single_eq 0 hj₀_ne,
          neg_zero, WithZero.exp_zero, one_mul, valuation_laurentSeries_eq_exp_neg_order (hseq_ord j₀.1).1,
          (hseq_ord j₀.1).2]
      have hv_rest : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
          (∑ j ∈ nz.erase j₀, algebraMap ℂ (LaurentSeries ℂ) (c j) *
            Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField (seq j.1))) <
          (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
            (algebraMap ℂ (LaurentSeries ℂ) (c j₀) *
              Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField (seq j₀.1))) := by
        rw [hv_lead]
        by_cases hemp : (nz.erase j₀).Nonempty
        · have hle : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
              (∑ j ∈ nz.erase j₀, algebraMap ℂ (LaurentSeries ℂ) (c j) *
                Φ_plus (algebraMap C_plus.CoordRing C_plus.FuncField (seq j.1))) ≤
              WithZero.exp (-(m₀ + ((j₀.1 + 1 : ℕ) : ℤ) * (d : ℤ))) := by
            refine Valued.v.map_sum_le fun j hj => ?_
            have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            have hj_mem : j ∈ nz := (Finset.mem_erase.mp hj).2
            have hj_ge : j₀ ≤ j := Finset.min'_le nz j hj_mem
            have hj_gt : j₀.1 + 1 ≤ j.1 := by
              have hlt : j₀.1 < j.1 := lt_of_le_of_ne hj_ge (fun h => hj_ne.symm (Fin.ext h))
              omega
            have hcj : c j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
            rw [map_mul, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, valuation_single_eq 0 hcj,
              neg_zero, WithZero.exp_zero, one_mul, valuation_laurentSeries_eq_exp_neg_order (hseq_ord j.1).1,
              (hseq_ord j.1).2, WithZero.exp_le_exp]
            have hj_gt_z : ((j₀.1 + 1 : ℕ) : ℤ) ≤ (j.1 : ℤ) := by exact_mod_cast hj_gt
            have hd_nn : (0 : ℤ) ≤ (d : ℤ) := by omega
            nlinarith
          refine lt_of_le_of_lt hle ?_
          rw [WithZero.exp_lt_exp]
          have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
          push_cast; nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, map_zero]
          exact WithZero.zero_lt_coe _
      have hv0 := Valued.v.map_add_eq_of_lt_left hv_rest
      rw [hsum0, map_zero, hv_lead] at hv0
      exact WithZero.zero_ne_coe hv0
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  -- Now `G = PowerSeries.X`, so `laurentSubst G = id`, so `ψ_field = id`, so `ψ = id`, so `φ₁ = φ₂`!
  have hψ_id : ∀ x : C_plus.FuncField, ψ_field x = x := by
    intro x
    apply Φ_plus.injective
    change Φ_plus (ψ_field x) = Φ_plus x
    rw [hΦ_conj x]
    have hsub_ext : ∀ (A B : PowerSeries ℂ) (hA0 : PowerSeries.constantCoeff A = 0)
        (hA1 : PowerSeries.coeff 1 A ≠ 0) (hB0 : PowerSeries.constantCoeff B = 0)
        (hB1 : PowerSeries.coeff 1 B ≠ 0), A = B → laurentSubst hA0 hA1 = laurentSubst hB0 hB1 := by
      rintro A _ _ _ _ _ rfl; rfl
    rw [hsub_ext G PowerSeries.X hG0 hG1' (by simp) (by simp) hG_eq_X, laurentSubst_X]
    rfl
  have hψ_coord_id : ∀ a : Fin r_plus, ψ.toFun.coordPoly a = MvPolynomial.X a := by
    intro a
    have h1 := hψ_id (C_plus.toFunc (MvPolynomial.X a))
    dsimp only [AffineCurve.toFunc] at h1
    rw [hψ_field_alg, hψ_coord_mk] at h1
    have hq : Ideal.Quotient.mk C_plus.P (ψ.toFun.pullback (MvPolynomial.X a)) =
        Ideal.Quotient.mk C_plus.P (MvPolynomial.X a) :=
      IsFractionRing.injective C_plus.CoordRing C_plus.FuncField h1
    have hmem : ψ.toFun.coordPoly a - MvPolynomial.X a ∈ C_plus.P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      have hpb : ψ.toFun.pullback (MvPolynomial.X a) = ψ.toFun.coordPoly a := by
        simp [AffineMapC.pullback]
      rw [← hpb, hq, sub_self]
    have hdeg : (ψ.toFun.coordPoly a - MvPolynomial.X a).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_sub _ _)
        (max_le (ψ.toFun.coordPoly_totalDegree_le a) (by simp [MvPolynomial.totalDegree_X]))
    exact sub_eq_zero.mp (hspan _ hdeg hmem)
  refine affineIsoC_ext_of_eval fun x => ?_
  have hψx : ψ.toFun.eval x = x := by
    ext a
    rw [← ψ.toFun.eval_coordPoly, hψ_coord_id a, MvPolynomial.eval_X]
  calc
    φ₁.toFun.eval x = φ₂.toFun.eval (φ₂.invFun.eval (φ₁.toFun.eval x)) := (φ₂.right_inv _).symm
    _ = φ₂.toFun.eval (ψ.toFun.eval x) := by
          congr 1; exact (AffineMapC.eval_comp φ₂.invFun φ₁.toFun x).symm
    _ = φ₂.toFun.eval x := by rw [hψx]

/-- Elementary subpolynomial bound: for every `N : ℕ` and `u ≥ 1`,
`(1 + Real.log u) ^ N ≤ (4 * (N + 1) : ℝ) ^ N * u ^ ((1 : ℝ) / 2)`. -/
private lemma one_add_log_pow_le_rpow (N : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    (1 + Real.log u) ^ N ≤ (4 * ((N : ℝ) + 1)) ^ N * u ^ ((1 : ℝ) / 2) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  set α : ℝ := 1 / (2 * ((N : ℝ) + 1))
  have hα_pos : 0 < α := by positivity
  have hlog_u : Real.log u ≤ (1 / α) * u ^ α := by
    have h1 : Real.log (u ^ α) ≤ u ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos α)
    rw [Real.log_rpow hu_pos] at h1
    have h2 : α * Real.log u ≤ u ^ α := by linarith
    calc
      Real.log u = (1 / α) * (α * Real.log u) := by field_simp [hα_pos.ne']
      _ ≤ (1 / α) * u ^ α := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h1_le : (1 : ℝ) ≤ (1 / α) * u ^ α := by
    have h1a : (1 : ℝ) ≤ 1 / α := by
      dsimp [α]; rw [one_div_one_div]; linarith [show (0 : ℝ) ≤ N by positivity]
    have h1u : (1 : ℝ) ≤ u ^ α := Real.one_le_rpow hu hα_pos.le
    nlinarith
  have hbase : 1 + Real.log u ≤ (4 * ((N : ℝ) + 1)) * u ^ α := by
    have h4 : 2 * (1 / α) = 4 * ((N : ℝ) + 1) := by dsimp [α]; rw [one_div_one_div]; ring
    calc
      1 + Real.log u ≤ (1 / α) * u ^ α + (1 / α) * u ^ α := by linarith
      _ = (2 * (1 / α)) * u ^ α := by ring
      _ = (4 * ((N : ℝ) + 1)) * u ^ α := by rw [h4]
  have hnn : 0 ≤ 1 + Real.log u := by linarith [Real.log_nonneg hu]
  calc
    (1 + Real.log u) ^ N ≤ ((4 * ((N : ℝ) + 1)) * u ^ α) ^ N :=
      pow_le_pow_left₀ hnn hbase N
    _ = (4 * ((N : ℝ) + 1)) ^ N * (u ^ α) ^ N := mul_pow _ _ N
    _ = (4 * ((N : ℝ) + 1)) ^ N * u ^ ((N : ℝ) * α) := by
      rw [← Real.rpow_natCast (u ^ α) N, ← Real.rpow_mul hu_pos.le, mul_comm α (N : ℝ)]
    _ ≤ (4 * ((N : ℝ) + 1)) ^ N * u ^ ((1 : ℝ) / 2) := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu ?_) (by positivity)
      dsimp [α]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith

private lemma curveVal_ext {E : Type*} [Field E] [Algebra ℂ E] {v₁ v₂ : CurveVal E}
    (h : v₁.val = v₂.val) : v₁ = v₂ := by
  cases v₁; cases v₂; cases h; rfl

/-- **Explicit finite map-count bound (§6, algebraic core):**
Given the gap/root constants `(c_gap, N_root)` from `card_J_values_explicit_bound`, fixed
curves `C_minus, C_plus` (`C_plus.InAffineSpan`), pole `v` of `f`, boundary lists, integer
bound `B ≥ 1`, and contraction depth `M` satisfying the height contraction condition,
the number of affine isomorphisms in `Φset` is explicitly bounded by
`D * s * ((1 + l * s^s) ^ K * (b * l + 1) ^ (s * (K + 1) * N_root))`. -/
private lemma card_affineIso_explicit_bound {b D r_minus r_plus l B M N_root : ℕ} {c_gap : ℝ}
    (_hB_pos : 1 ≤ B)
    (hJ_bound : ∀ (C : AffineCurve r_plus D) (v : CurveVal C.FuncField)
      (Φ : C.FuncField →ₐ[ℂ] LaurentSeries ℂ),
      (∀ y : C.FuncField, (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ))) (Φ y) = v.val y) →
      ∀ (f : MvPolynomial (Fin r_plus) ℂ),
        f.totalDegree ≤ 1 →
        (∀ c : ℂ, Ideal.Quotient.mk C.P f ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c)) →
        0 < v.poleOrder (C.toFunc f) →
        Φ (C.toFunc f) = HahnSeries.single (-(v.poleOrder (C.toFunc f) : ℤ)) (1 : ℂ) →
        ∀ (w_fin : ℕ) (e_fin : Fin w_fin → ℕ) (poly_fin : Fin w_fin → MvPolynomial (Fin r_plus) ℂ),
          (∀ j, 1 ≤ e_fin j) → (∑ j, e_fin j ≤ b) →
          (∀ j, (poly_fin j).totalDegree ≤ 1) →
          (∀ j (c : ℂ), Ideal.Quotient.mk C.P (poly_fin j) ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c)) →
          (∀ j, 0 < v.poleOrder (C.toFunc (poly_fin j))) →
          (∀ s' : ℕ, 2 ≤ s' → s' ≤ ∑ j : Fin w_fin, e_fin j * v.poleOrder (C.toFunc (poly_fin j)) →
            2 * (s' : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (s' : ℝ) ^ 3))) ^ M *
              max 0 (Real.log (((D + 1 : ℝ) * (((D + 1) ^ 2).factorial : ℝ)) * (B : ℝ) ^ (2 * D * (D + 1) ^ 2))) < c_gap) →
          ∀ (J_set : Finset ℂ),
            (∀ J ∈ J_set, ∃ (W : OrderedWord b l) (R : CurveWordRep C W) (hwl : W.w (Fin.last l) = w_fin),
              (∀ j, W.e (Fin.last l) j = e_fin (Fin.cast hwl j) ∧
                Ideal.Quotient.mk C.P (R.poly (Fin.last l) j) =
                  Ideal.Quotient.mk C.P (poly_fin (Fin.cast hwl j))) ∧
              (∀ t i, 0 < v.poleOrder (R.func t i)) ∧
              (∃ S : Finset (Fin r_plus → ℂ), 2 * D * D < S.card ∧
                ∀ x ∈ S, x ∈ MvPolynomial.zeroLocus ℂ C.P ∧
                  (∃ nf : ℤ, MvPolynomial.eval x f = (nf : ℂ) ∧ |nf| ≤ (B : ℤ)) ∧
                  ∀ t i, ∃ nP : ℤ, MvPolynomial.eval x (R.poly t i) = (nP : ℂ) ∧ |nP| ≤ (B : ℤ)) ∧
              J = ∑ t : Fin l, ∑ i : Fin (W.w t.castSucc),
                if v.poleOrder (R.func t.castSucc i) = 1 then
                  ((Φ (R.func t.castSucc i)).coeff (-1))⁻¹ else 0) →
            let s := ∑ j : Fin w_fin, e_fin j * v.poleOrder (C.toFunc (poly_fin j))
            J_set.card ≤
              (1 + l * s ^ s) ^ (changingStepBound s M) *
                (b * l + 1) ^ (s * (changingStepBound s M + 1) * N_root))
    (C_minus : AffineCurve r_minus D) (C_plus : AffineCurve r_plus D) (hspan : C_plus.InAffineSpan)
    (v : CurveVal C_plus.FuncField) (f : MvPolynomial (Fin r_plus) ℂ)
    (hf_deg : f.totalDegree ≤ 1)
    (hf_nc : ∀ c : ℂ, Ideal.Quotient.mk C_plus.P f ≠ Ideal.Quotient.mk C_plus.P (MvPolynomial.C c))
    (hf_pole : 0 < v.poleOrder (C_plus.toFunc f))
    (w_init : ℕ) (hw_init : 1 ≤ w_init)
    (e_init : Fin w_init → ℕ)
    (poly_init : Fin w_init → MvPolynomial (Fin r_minus) ℂ)
    (hpi_deg : ∀ i, (poly_init i).totalDegree ≤ 1)
    (hpi_nc : ∀ i (c : ℂ), Ideal.Quotient.mk C_minus.P (poly_init i) ≠ Ideal.Quotient.mk C_minus.P (MvPolynomial.C c))
    (w_fin : ℕ) (hw_fin : 1 ≤ w_fin)
    (e_fin : Fin w_fin → ℕ) (he_fin_pos : ∀ j, 1 ≤ e_fin j) (he_fin_sum : ∑ j, e_fin j ≤ b)
    (poly_fin : Fin w_fin → MvPolynomial (Fin r_plus) ℂ)
    (hpf_deg : ∀ j, (poly_fin j).totalDegree ≤ 1)
    (hpf_nc : ∀ j (c : ℂ), Ideal.Quotient.mk C_plus.P (poly_fin j) ≠ Ideal.Quotient.mk C_plus.P (MvPolynomial.C c))
    (hpf_pole : ∀ j, 0 < v.poleOrder (C_plus.toFunc (poly_fin j)))
    (hM_cond : ∀ s' : ℕ, 2 ≤ s' → s' ≤ ∑ j : Fin w_fin, e_fin j * v.poleOrder (C_plus.toFunc (poly_fin j)) →
      2 * (s' : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (s' : ℝ) ^ 3))) ^ M *
        max 0 (Real.log (((D + 1 : ℝ) * (((D + 1) ^ 2).factorial : ℝ)) * (B : ℝ) ^ (2 * D * (D + 1) ^ 2))) < c_gap)
    (Φset : Finset (AffineIsoC r_plus r_minus))
    (hΦset : ∀ φ ∈ Φset,
      C_minus.P = C_plus.P.comap φ.toFun.pullback.toRingHom ∧
      ∃ (W : OrderedWord b l) (R : CurveWordRep C_plus W)
        (hw0 : W.w 0 = w_init) (hwl : W.w (Fin.last l) = w_fin),
        (∀ i, W.e 0 i = e_init (Fin.cast hw0 i) ∧
          Ideal.Quotient.mk C_plus.P (R.poly 0 i) =
            Ideal.Quotient.mk C_plus.P (φ.toFun.pullback (poly_init (Fin.cast hw0 i)))) ∧
        (∀ j, W.e (Fin.last l) j = e_fin (Fin.cast hwl j) ∧
          Ideal.Quotient.mk C_plus.P (R.poly (Fin.last l) j) =
            Ideal.Quotient.mk C_plus.P (poly_fin (Fin.cast hwl j))) ∧
        (∀ t i, 0 < v.poleOrder (R.func t i)) ∧
        (∃ S : Finset (Fin r_plus → ℂ), 2 * D * D < S.card ∧
          ∀ x ∈ S, x ∈ MvPolynomial.zeroLocus ℂ C_plus.P ∧
            (∃ nf : ℤ, MvPolynomial.eval x f = (nf : ℂ) ∧ |nf| ≤ (B : ℤ)) ∧
            ∀ t i, ∃ nP : ℤ, MvPolynomial.eval x (R.poly t i) = (nP : ℂ) ∧ |nP| ≤ (B : ℤ))) :
    let s := ∑ j : Fin w_fin, e_fin j * v.poleOrder (C_plus.toFunc (poly_fin j))
    Φset.card ≤
      D * s * ((1 + l * s ^ s) ^ (changingStepBound s M) *
        (b * l + 1) ^ (s * (changingStepBound s M + 1) * N_root)) := by
  classical
  dsimp only
  set s : ℕ := ∑ j : Fin w_fin, e_fin j * v.poleOrder (C_plus.toFunc (poly_fin j))
  have hs_pos : 1 ≤ s := by
    let j0 : Fin w_fin := ⟨0, by omega⟩
    have h1 : 1 ≤ e_fin j0 * v.poleOrder (C_plus.toFunc (poly_fin j0)) :=
      Nat.mul_pos (he_fin_pos j0) (hpf_pole j0)
    exact le_trans h1 (Finset.single_le_sum (f := fun j => e_fin j * v.poleOrder (C_plus.toFunc (poly_fin j)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0))
  obtain ⟨Φ_plus, hΦ_plus_val, hΦ_plus_f⟩ :=
    exists_laurentExpand_param v (C_plus.exists_unique_residue_C v) hf_pole
  let i0_init : Fin w_init := ⟨0, by omega⟩
  obtain ⟨_, Vs_minus, hVs_card, hVs_mem⟩ :=
    C_minus.pole_card_le (poly_init i0_init) (hpi_deg i0_init) (hpi_nc i0_init)
  let hasPlace (val' : Valuation C_minus.FuncField (WithZero (Multiplicative ℤ))) : Prop :=
    ∃ v' : CurveVal C_minus.FuncField, v'.val = val'
  let vOf (val' : Valuation C_minus.FuncField (WithZero (Multiplicative ℤ))) (h : hasPlace val') :
      CurveVal C_minus.FuncField := Classical.choose h
  have hvOf_val : ∀ val' (h : hasPlace val'), (vOf val' h).val = val' :=
    fun val' h => Classical.choose_spec h
  let πOf (val' : Valuation C_minus.FuncField (WithZero (Multiplicative ℤ))) (h : hasPlace val') :
      C_minus.FuncField := Classical.choose ((vOf val' h).surj_int (-1))
  have hπOf_val : ∀ val' (h : hasPlace val'), (vOf val' h).val (πOf val' h) = WithZero.exp (-1) :=
    fun val' h => Classical.choose_spec ((vOf val' h).surj_int (-1))
  let ΦmOf (val' : Valuation C_minus.FuncField (WithZero (Multiplicative ℤ))) (h : hasPlace val') :
      C_minus.FuncField →ₐ[ℂ] LaurentSeries ℂ :=
    laurentExpandπ (vOf val' h) (C_minus.exists_unique_residue_C (vOf val' h)) (hπOf_val val' h)
  let A_minus : C_minus.FuncField := ∏ i : Fin w_init, (C_minus.toFunc (poly_init i)) ^ e_init i
  let A_plus : C_plus.FuncField := ∏ j : Fin w_fin, (C_plus.toFunc (poly_fin j)) ^ e_fin j
  have hAplus_val : v.val A_plus = WithZero.exp (s : ℤ) := by
    dsimp only [A_plus, s]
    rw [map_prod]
    have hterm : ∀ j : Fin w_fin,
        v.val ((C_plus.toFunc (poly_fin j)) ^ e_fin j) =
          WithZero.exp ((e_fin j * v.poleOrder (C_plus.toFunc (poly_fin j)) : ℕ) : ℤ) := fun j => by
      rw [map_pow, v.val_eq_exp_poleOrder (hpf_pole j), ← WithZero.exp_nsmul, nsmul_eq_mul, Nat.cast_mul]
    rw [Finset.prod_congr rfl fun j _ => hterm j]
    clear hterm
    induction (Finset.univ : Finset (Fin w_fin)) using Finset.induction with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← WithZero.exp_add, Nat.cast_add]
  have hΦAplus_ne : Φ_plus A_plus ≠ 0 := by
    intro h0; have hv := hΦ_plus_val A_plus; rw [h0, map_zero, hAplus_val] at hv
    exact WithZero.zero_ne_coe hv
  have hΦAplus_ord : (Φ_plus A_plus).order = -(s : ℤ) := by
    have h1 := valuation_laurentSeries_eq_exp_neg_order hΦAplus_ne
    rw [hΦ_plus_val, hAplus_val] at h1
    have := WithZero.exp_injective h1; omega
  set a_plus : ℂ := (Φ_plus A_plus).coeff (-(s : ℤ))
  have ha_plus_ne : a_plus ≠ 0 := by
    dsimp [a_plus]; rw [← hΦAplus_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hΦAplus_ne
  let cSet (val' : Valuation C_minus.FuncField (WithZero (Multiplicative ℤ))) : Finset ℂ :=
    if h : hasPlace val' then
      let a_m := (ΦmOf val' h A_minus).coeff (-(s : ℤ))
      ((Polynomial.X ^ s - Polynomial.C (a_m / a_plus) : ℂ[X]).roots).toFinset
    else ∅
  have hcSet_card : ∀ val', (cSet val').card ≤ s := by
    intro val'
    dsimp only [cSet]
    split_ifs with h
    · refine le_trans (Multiset.toFinset_card_le _) ?_
      refine le_trans (Polynomial.card_roots' _) ?_
      rw [Polynomial.natDegree_X_pow_sub_C]
    · simp
  have hφ_data : ∀ φ (hφ : φ ∈ Φset), ∃ (val' : Valuation C_minus.FuncField (WithZero (Multiplicative ℤ)))
      (c : ℂ) (J : ℂ) (hpl : hasPlace val') (F : PowerSeries ℂ)
      (hF0 : PowerSeries.constantCoeff F = 0) (hF1 : PowerSeries.coeff 1 F ≠ 0),
      val' ∈ Vs_minus ∧ c ∈ cSet val' ∧
      (∃ (W : OrderedWord b l) (R : CurveWordRep C_plus W) (hwl : W.w (Fin.last l) = w_fin),
        (∀ j, W.e (Fin.last l) j = e_fin (Fin.cast hwl j) ∧
          Ideal.Quotient.mk C_plus.P (R.poly (Fin.last l) j) =
            Ideal.Quotient.mk C_plus.P (poly_fin (Fin.cast hwl j))) ∧
        (∀ t i, 0 < v.poleOrder (R.func t i)) ∧
        (∃ S : Finset (Fin r_plus → ℂ), 2 * D * D < S.card ∧
          ∀ x ∈ S, x ∈ MvPolynomial.zeroLocus ℂ C_plus.P ∧
            (∃ nf : ℤ, MvPolynomial.eval x f = (nf : ℂ) ∧ |nf| ≤ (B : ℤ)) ∧
            ∀ t i, ∃ nP : ℤ, MvPolynomial.eval x (R.poly t i) = (nP : ℂ) ∧ |nP| ≤ (B : ℤ)) ∧
        J = ∑ t : Fin l, ∑ i : Fin (W.w t.castSucc),
          if v.poleOrder (R.func t.castSucc i) = 1 then
            ((Φ_plus (R.func t.castSucc i)).coeff (-1))⁻¹ else 0) ∧
      Φ_plus.comp (IsFractionRing.algEquivOfAlgEquiv (K := C_minus.FuncField) (L := C_plus.FuncField)
        (φ.quotientEquiv C_plus.P C_minus.P (hΦset φ hφ).1)).toAlgHom =
        (laurentSubst hF0 hF1).comp (ΦmOf val' hpl) ∧
      PowerSeries.coeff 1 F = c ∧
      PowerSeries.coeff 2 F =
        c * ((((ΦmOf val' hpl A_minus).coeff (-(s : ℤ) + 1) /
          (ΦmOf val' hpl A_minus).coeff (-(s : ℤ))) * c + J -
          ((Φ_plus A_plus).coeff (-(s : ℤ) + 1) / a_plus)) / (s : ℂ)) := by
    intro φ hφ
    obtain ⟨hPφ, W, R, hw0, hwl, hinit, hfin, hpole, S, hS_card, hS_pts⟩ := hΦset φ hφ
    let eφ := φ.quotientEquiv C_plus.P C_minus.P hPφ
    let eφF : C_minus.FuncField ≃ₐ[ℂ] C_plus.FuncField := IsFractionRing.algEquivOfAlgEquiv eφ
    let v' : CurveVal C_minus.FuncField := v.comapEquiv eφF
    have hpl : hasPlace v'.val := ⟨v', rfl⟩
    have heφ_init : ∀ i : Fin w_init,
        eφF (C_minus.toFunc (poly_init i)) = R.func 0 (Fin.cast hw0.symm i) := by
      intro i
      dsimp only [eφF, CurveWordRep.func, AffineCurve.toFunc]
      rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
      congr 1
      have h1 := (hinit (Fin.cast hw0.symm i)).2
      have hcast : Fin.cast hw0 (Fin.cast hw0.symm i) = i := Fin.ext rfl
      rw [hcast] at h1
      exact h1.symm
    have hv'_pole0 : 0 < v'.poleOrder (C_minus.toFunc (poly_init i0_init)) := by
      rw [CurveVal.poleOrder_comapEquiv, heφ_init i0_init]
      exact hpole 0 _
    have hv'_mem : v'.val ∈ Vs_minus := hVs_mem v' hv'_pole0
    have hvOf_eq : vOf v'.val hpl = v' := curveVal_ext (hvOf_val v'.val hpl)
    let π' := πOf v'.val hpl
    have hπ'_val : v'.val π' = WithZero.exp (-1) := hvOf_eq ▸ hπOf_val v'.val hpl
    have hu_val : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
        (Φ_plus (eφF π')) = WithZero.exp (-1) := by
      rw [hΦ_plus_val]; exact hπ'_val
    have hu_le1 : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
        (Φ_plus (eφF π')) ≤ 1 := le_trans hu_val.le (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
    rw [LaurentSeries.val_le_one_iff_eq_coe] at hu_le1
    obtain ⟨F, hF_eq⟩ := hu_le1
    have hF0 : PowerSeries.constantCoeff F = 0 := by
      have hc0 := LaurentSeries.coeff_zero_of_lt_valuation ℂ hu_val.le (n := 0) (by omega)
      rw [← hF_eq, PowerSeries.coeff_coe] at hc0
      simpa using hc0
    have hF1 : PowerSeries.coeff 1 F ≠ 0 := by
      intro h0
      have hle2 : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
          (Φ_plus (eφF π')) ≤ WithZero.exp (-2 : ℤ) := by
        rw [← hF_eq, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
        intro n hn
        rw [PowerSeries.coeff_coe]
        split_ifs with hlt
        · rfl
        · have hn_le : n.natAbs ≤ 1 := by omega
          interval_cases hn_val : n.natAbs
          · rw [PowerSeries.coeff_zero_eq_constantCoeff, hF0]
          · exact h0
      rw [hu_val, WithZero.exp_le_exp] at hle2; omega
    have hcomp_eq : Φ_plus.comp eφF.toAlgHom = (laurentSubst hF0 hF1).comp (ΦmOf v'.val hpl) := by
      refine laurentExpand_eq_of_uniformizer (vOf v'.val hpl)
        (C_minus.exists_unique_residue_C (vOf v'.val hpl)) (hπOf_val v'.val hpl) _ _
        (fun x => by
          simp only [AlgHom.comp_apply, hΦ_plus_val, hvOf_eq]
          rfl)
        (fun x => by
          simp only [AlgHom.comp_apply, laurentSubst_valuation]
          exact laurentExpandπ_valuation _ _ _ x)
        ?_
      simp only [AlgHom.comp_apply, ΦmOf, laurentExpandπ_uniformizer, laurentSubst_single_one]
      exact hF_eq.symm
    have hA_init_eq : eφF A_minus = ∏ i : Fin (W.w 0), (R.func 0 i) ^ W.e 0 i := by
      dsimp only [A_minus]
      rw [map_prod]
      have h1 : ∏ i : Fin w_init, (eφF (C_minus.toFunc (poly_init i))) ^ e_init i =
          ∏ i : Fin (W.w 0), (eφF (C_minus.toFunc (poly_init (Fin.cast hw0 i)))) ^ e_init (Fin.cast hw0 i) := by
        refine (Finset.prod_bij (fun i _ => Fin.cast hw0 i) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun i _ => ⟨Fin.cast hw0.symm i, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)).symm
      simp_rw [map_pow]
      rw [h1]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [heφ_init, (hinit i).1]
      congr 2
    have hA_fin_eq : A_plus = ∏ j : Fin (W.w (Fin.last l)), (R.func (Fin.last l) j) ^ W.e (Fin.last l) j := by
      dsimp only [A_plus]
      have h1 : ∏ j : Fin w_fin, (C_plus.toFunc (poly_fin j)) ^ e_fin j =
          ∏ j : Fin (W.w (Fin.last l)), (C_plus.toFunc (poly_fin (Fin.cast hwl j))) ^ e_fin (Fin.cast hwl j) := by
        refine (Finset.prod_bij (fun j _ => Fin.cast hwl j) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun j _ => ⟨Fin.cast hwl.symm j, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)).symm
      rw [h1]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [(hfin j).1]
      congr 1
      dsimp only [CurveWordRep.func, AffineCurve.toFunc]; rw [(hfin j).2]
    set J : ℂ := ∑ t : Fin l, ∑ i : Fin (W.w t.castSucc),
      if v.poleOrder (R.func t.castSucc i) = 1 then ((Φ_plus (R.func t.castSucc i)).coeff (-1))⁻¹ else 0
    have htele := telescoping_laurent_coeffs v Φ_plus hΦ_plus_val R hpole
    rw [← hA_init_eq, ← hA_fin_eq] at htele
    have hv_quot : (Valued.v : Valuation (LaurentSeries ℂ) (WithZero (Multiplicative ℤ)))
        (Φ_plus (A_plus / eφF A_minus)) = 1 := isOnePlusLead_val_eq le_rfl htele
    have hAm_val : (vOf v'.val hpl).val A_minus = WithZero.exp (s : ℤ) := by
      rw [hvOf_eq]
      have h1 : v.val (A_plus / eφF A_minus) = 1 := by rw [← hΦ_plus_val, hv_quot]
      rw [map_div₀, hAplus_val, div_eq_one_iff_eq] at h1
      · exact h1.symm
      · intro h0
        have heφ_ne : eφF A_minus ≠ 0 := by
          rw [hA_init_eq]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (R.func_ne_zero 0 i)
        exact v.val_ne_zero_of_ne_zero heφ_ne h0
    have hΦm_Am_ne : ΦmOf v'.val hpl A_minus ≠ 0 := by
      intro h0
      have hv := laurentExpandπ_valuation (vOf v'.val hpl) (C_minus.exists_unique_residue_C _)
        (hπOf_val v'.val hpl) A_minus
      change Valued.v (ΦmOf v'.val hpl A_minus) = (vOf v'.val hpl).val A_minus at hv
      rw [h0, map_zero, hAm_val] at hv
      exact WithZero.zero_ne_coe hv
    have hΦm_Am_ord : (ΦmOf v'.val hpl A_minus).order = -(s : ℤ) := by
      have h1 := valuation_laurentSeries_eq_exp_neg_order hΦm_Am_ne
      have hv := laurentExpandπ_valuation (vOf v'.val hpl) (C_minus.exists_unique_residue_C _)
        (hπOf_val v'.val hpl) A_minus
      change Valued.v (ΦmOf v'.val hpl A_minus) = (vOf v'.val hpl).val A_minus at hv
      rw [hv, hAm_val] at h1
      have := WithZero.exp_injective h1; omega
    obtain ⟨u_sub, hu_sub, hsub_eq⟩ := laurentSubst_zpow_lead_sublead hF0 hF1 hΦm_Am_ne hs_pos hΦm_Am_ord
    set c := PowerSeries.coeff 1 F
    set h := PowerSeries.coeff 2 F / c
    set a_m := (ΦmOf v'.val hpl A_minus).coeff (-(s : ℤ))
    set r_m := (ΦmOf v'.val hpl A_minus).coeff (-(s : ℤ) + 1) / a_m
    have hΦ_eAm : Φ_plus (eφF A_minus) =
        HahnSeries.single (-(s : ℤ)) (a_m * c ^ (-(s : ℤ))) * u_sub := by
      have hc : Φ_plus (eφF A_minus) = laurentSubst hF0 hF1 (ΦmOf v'.val hpl A_minus) :=
        AlgHom.congr_fun hcomp_eq A_minus
      exact hc.trans hsub_eq
    have heAm_ne : eφF A_minus ≠ 0 := by
      rw [hA_init_eq]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (R.func_ne_zero 0 i)
    have hΦAplus_prod : Φ_plus A_plus =
        HahnSeries.single (-(s : ℤ)) (a_m * c ^ (-(s : ℤ))) *
          (u_sub * Φ_plus (A_plus / eφF A_minus)) := by
      have h1 : A_plus = eφF A_minus * (A_plus / eφF A_minus) := (mul_div_cancel₀ _ heAm_ne).symm
      conv_lhs => rw [h1, map_mul, hΦ_eAm, mul_assoc]
    have hu_tot : isOnePlusLead (u_sub * Φ_plus (A_plus / eφF A_minus)) 1 (r_m * c - (s : ℂ) * h + J) :=
      isOnePlusLead_mul le_rfl hu_sub htele
    have hcoeff_lead : a_plus = a_m * c ^ (-(s : ℤ)) := by
      have h0 := congrArg (fun x : LaurentSeries ℂ => x.coeff (-(s : ℤ))) hΦAplus_prod
      rw [HahnSeries.coeff_single_mul, sub_self, isOnePlusLead_coeff_eq hu_tot (by omega)] at h0
      simpa [a_plus, Nat.cast_one, HahnSeries.coeff_single_of_ne (by decide : (0 : ℤ) ≠ 1)] using h0
    have hcoeff_sub : (Φ_plus A_plus).coeff (-(s : ℤ) + 1) =
        a_plus * (r_m * c - (s : ℂ) * h + J) := by
      have h1 := congrArg (fun x : LaurentSeries ℂ => x.coeff (-(s : ℤ) + 1)) hΦAplus_prod
      rw [HahnSeries.coeff_single_mul, show -(s : ℤ) + 1 - -(s : ℤ) = 1 by ring,
        isOnePlusLead_coeff_eq hu_tot (by omega), HahnSeries.coeff_add, HahnSeries.coeff_one,
        if_neg (by decide), zero_add, Nat.cast_one, HahnSeries.coeff_single_same, ← hcoeff_lead] at h1
      exact h1
    have hc_mem : c ∈ cSet v'.val := by
      simp only [cSet, hpl, ↓reduceDIte, Multiset.mem_toFinset]
      have hmon : (Polynomial.X ^ s - Polynomial.C (a_m / a_plus) : ℂ[X]).Monic :=
        Polynomial.monic_X_pow_sub_C _ (by omega)
      rw [Polynomial.mem_roots hmon.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
      have hcs : c ^ s = a_m / a_plus := by
        rw [eq_div_iff ha_plus_ne, hcoeff_lead, zpow_neg, zpow_natCast]
        have hcs_ne : c ^ s ≠ 0 := pow_ne_zero s hF1
        field_simp [hcs_ne]
      exact hcs
    have hcoeff2_eq : PowerSeries.coeff 2 F =
        c * ((r_m * c + J - ((Φ_plus A_plus).coeff (-(s : ℤ) + 1) / a_plus)) / (s : ℂ)) := by
      have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hh_eq : h = (r_m * c + J - ((Φ_plus A_plus).coeff (-(s : ℤ) + 1) / a_plus)) / (s : ℂ) := by
        rw [hcoeff_sub, mul_div_cancel_left₀ _ ha_plus_ne]
        field_simp [hsC]; ring
      rw [← hh_eq]
      dsimp only [h]
      exact (mul_div_cancel₀ _ hF1).symm
    exact ⟨v'.val, c, J, hpl, F, hF0, hF1, hv'_mem, hc_mem,
      ⟨W, R, hwl, hfin, hpole, ⟨S, hS_card, hS_pts⟩, rfl⟩, hcomp_eq, rfl, hcoeff2_eq⟩
  choose valOf cOf JOf hplOf FOf hF0Of hF1Of hvalMem hcMem hJwit hcompOf hc1Of hc2Of using
    fun φ : Φset => hφ_data φ.1 φ.2
  let J_set : Finset ℂ := Finset.univ.image JOf
  have hJ_card : J_set.card ≤
      (1 + l * s ^ s) ^ (changingStepBound s M) *
        (b * l + 1) ^ (s * (changingStepBound s M + 1) * N_root) := by
    refine hJ_bound C_plus v Φ_plus hΦ_plus_val f hf_deg hf_nc hf_pole hΦ_plus_f
      w_fin e_fin poly_fin he_fin_pos he_fin_sum hpf_deg hpf_nc hpf_pole hM_cond J_set ?_
    intro J hJ
    obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hJ
    exact hJwit φ
  let code (φ : Φset) : (Σ val' : Vs_minus, cSet val'.1) × J_set :=
    (⟨⟨valOf φ, hvalMem φ⟩, ⟨cOf φ, hcMem φ⟩⟩, ⟨JOf φ, Finset.mem_image_of_mem JOf (Finset.mem_univ φ)⟩)
  have hcode_inj : Function.Injective code := by
    intro φ₁ φ₂ heq
    have hval_eq : valOf φ₁ = valOf φ₂ :=
      congrArg (fun p : (Σ val' : Vs_minus, cSet val'.1) × J_set => p.1.1.1) heq
    have hc_eq : cOf φ₁ = cOf φ₂ :=
      congrArg (fun p : (Σ val' : Vs_minus, cSet val'.1) × J_set => p.1.2.1) heq
    have hJ_eq : JOf φ₁ = JOf φ₂ :=
      congrArg (fun p : (Σ val' : Vs_minus, cSet val'.1) × J_set => p.2.1) heq
    have hΦm_eq : ΦmOf (valOf φ₂) (hplOf φ₂) = ΦmOf (valOf φ₁) (hplOf φ₁) := by
      congr 1; exact hval_eq.symm
    have hcomp₂' : Φ_plus.comp (IsFractionRing.algEquivOfAlgEquiv (K := C_minus.FuncField)
        (L := C_plus.FuncField) (φ₂.1.quotientEquiv C_plus.P C_minus.P (hΦset φ₂.1 φ₂.2).1)).toAlgHom =
        (laurentSubst (hF0Of φ₂) (hF1Of φ₂)).comp (ΦmOf (valOf φ₁) (hplOf φ₁)) := by
      rw [← hΦm_eq]; exact hcompOf φ₂
    have hc1_eq : PowerSeries.coeff 1 (FOf φ₁) = PowerSeries.coeff 1 (FOf φ₂) := by
      rw [hc1Of φ₁, hc1Of φ₂, hc_eq]
    have hc2_eq : PowerSeries.coeff 2 (FOf φ₁) = PowerSeries.coeff 2 (FOf φ₂) := by
      rw [hc2Of φ₁, hc2Of φ₂, hΦm_eq, hc_eq, hJ_eq]
    exact Subtype.ext (affineIso_eq_of_jet_eq C_minus C_plus hspan v Φ_plus hΦ_plus_val
      (ΦmOf (valOf φ₁) (hplOf φ₁)) φ₁.1 φ₂.1 (hΦset φ₁.1 φ₁.2).1 (hΦset φ₂.1 φ₂.2).1
      (FOf φ₁) (FOf φ₂) (hF0Of φ₁) (hF1Of φ₁) (hF0Of φ₂) (hF1Of φ₂)
      (hcompOf φ₁) hcomp₂' hc1_eq hc2_eq)
  have h1 := Fintype.card_le_of_injective code hcode_inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe] at h1
  have hsig : ∑ val' : Vs_minus, Fintype.card (cSet val'.1) ≤ D * s := by
    calc
      ∑ val' : Vs_minus, Fintype.card (cSet val'.1)
          = ∑ val' : Vs_minus, (cSet val'.1).card := Finset.sum_congr rfl fun _ _ => Fintype.card_coe _
      _ ≤ ∑ _val' : Vs_minus, s := Finset.sum_le_sum fun val' _ => hcSet_card val'.1
      _ = Vs_minus.card * s := by simp
      _ ≤ D * s := Nat.mul_le_mul_right s hVs_card
  exact le_trans h1 (Nat.mul_le_mul hsig hJ_card)

/-- Elementary asymptotic bound turning the explicit §6 map count into `(X : ℝ) ^ ε`. -/
private lemma map_count_asymptotic_bound {b D A Smax N_root X s l M cardΦ : ℕ}
    {C_A C_M C_K C_L C_tot C_fin ε : ℝ}
    (hb : 2 ≤ b) (hD : 1 ≤ D) (hSmax2 : 2 ≤ Smax) (hs_pos : 1 ≤ s) (hs_le : s ≤ Smax)
    (hX_ge3 : 3 ≤ X) (hε : 0 < ε) (hcard_pos : 1 ≤ cardΦ)
    (hCA_ge1 : 1 ≤ C_A) (hCM_eq : C_M = 4 * (Smax : ℝ) ^ 3 * (Real.log C_A + 1) + 3)
    (hCK_eq : C_K = (2 * ((Smax : ℝ) + 1) * (C_M + 1)) ^ Smax)
    (hCL_eq : C_L = Real.log (2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3) + (A : ℝ) + 1)
    (hCtot_eq : C_tot = Real.log ((D : ℝ) * (Smax : ℝ)) + 1 +
      (C_K + (Smax : ℝ) * (C_K + 1) * (N_root : ℝ)) * C_L)
    (hCfin_eq : C_fin = C_tot * (4 * (((Smax + 1 : ℕ) : ℝ) + 1)) ^ (Smax + 1))
    (hlogX_ge2 : 2 ≤ Real.log (X : ℝ))
    (hlogX_big : 2 * (C_fin / ε) ^ 2 ≤ Real.log (X : ℝ))
    (hl_le : l ≤ Nat.ceil ((Real.log (X : ℝ)) ^ A))
    (hM_eq : M = Nat.ceil (4 * (Smax : ℝ) ^ 3 * Real.log (C_A * (1 + Real.log (X : ℝ)))) + 1)
    (hcard_nat : cardΦ ≤
      D * s * ((1 + l * s ^ s) ^ (changingStepBound s M) *
        (b * l + 1) ^ (s * (changingStepBound s M + 1) * N_root))) :
    (cardΦ : ℝ) ≤ (X : ℝ) ^ ε := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  set u : ℝ := 1 + Real.log (X : ℝ)
  have hu_ge1 : 1 ≤ u := by dsimp [u]; linarith
  have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg hu_ge1
  have hlogCA_nn : 0 ≤ Real.log C_A := Real.log_nonneg hCA_ge1
  have hCM_pos : 0 < C_M := by rw [hCM_eq]; positivity
  have hCL_pos : 0 < C_L := by
    rw [hCL_eq]
    have h1 : (1 : ℝ) ≤ 2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3 := by
      linarith [show (0 : ℝ) ≤ 2 * (Smax : ℝ) ^ Smax * (b : ℝ) by positivity]
    have h2 : 0 ≤ Real.log (2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3) := Real.log_nonneg h1
    positivity
  have hCK_ge1 : 1 ≤ C_K := by
    rw [hCK_eq]
    refine one_le_pow₀ ?_
    have h1 : (2 : ℝ) ≤ 2 * ((Smax : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ (Smax : ℝ) by positivity]
    have h2 : (1 : ℝ) ≤ C_M + 1 := by linarith
    exact le_trans (by norm_num) (mul_le_mul h1 h2 zero_le_one (by positivity))
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hS1 : (1 : ℝ) ≤ (Smax : ℝ) := by exact_mod_cast (show 1 ≤ Smax by omega)
  have hlogDS_nn : 0 ≤ Real.log ((D : ℝ) * (Smax : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hD1 hS1)
  have hCtot_pos : 0 < C_tot := by rw [hCtot_eq]; positivity
  have hCfin_pos : 0 < C_fin := by rw [hCfin_eq]; positivity
  -- Bound `M + 1 ≤ (C_M + 1) * (1 + Real.log u)`.
  have hM_le : (M : ℝ) + 1 ≤ (C_M + 1) * (1 + Real.log u) := by
    have hprod_ge1 : 1 ≤ C_A * u := one_le_mul_of_one_le_of_one_le hCA_ge1 hu_ge1
    have hceil_le : (Nat.ceil (4 * (Smax : ℝ) ^ 3 * Real.log (C_A * u)) : ℝ) ≤
        4 * (Smax : ℝ) ^ 3 * Real.log (C_A * u) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg hprod_ge1))).le
    have hlog_prod : Real.log (C_A * u) = Real.log C_A + Real.log u :=
      Real.log_mul (by linarith) (by linarith)
    rw [hlog_prod] at hceil_le
    have hM_cast : (M : ℝ) = (Nat.ceil (4 * (Smax : ℝ) ^ 3 * Real.log (C_A * u)) : ℝ) + 1 := by
      rw [hM_eq]; push_cast; rfl
    rw [hlog_prod] at hM_cast
    have h1 : (M : ℝ) + 1 ≤ 4 * (Smax : ℝ) ^ 3 * (Real.log C_A + Real.log u) + 3 := by linarith
    have hadd_le : Real.log C_A + Real.log u ≤ (Real.log C_A + 1) * (1 + Real.log u) := by
      nlinarith only [hlogCA_nn, hlog_u_nn]
    have hmul_le : 4 * (Smax : ℝ) ^ 3 * (Real.log C_A + Real.log u) ≤
        4 * (Smax : ℝ) ^ 3 * ((Real.log C_A + 1) * (1 + Real.log u)) :=
      mul_le_mul_of_nonneg_left hadd_le (by positivity)
    have h3_le : (3 : ℝ) ≤ 3 * (1 + Real.log u) := by linarith
    have h4 : 4 * (Smax : ℝ) ^ 3 * (Real.log C_A + Real.log u) + 3 ≤ C_M * (1 + Real.log u) := by
      rw [hCM_eq]; linarith
    have h5 : C_M * (1 + Real.log u) ≤ (C_M + 1) * (1 + Real.log u) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  -- Bound `K_M := changingStepBound s M ≤ C_K * (1 + Real.log u) ^ Smax`.
  set K_M := changingStepBound s M
  have hKM_le : (K_M : ℝ) ≤ C_K * (1 + Real.log u) ^ Smax := by
    have h1 : K_M ≤ (2 * (s + 1) * (M + 1)) ^ s :=
      le_trans (changingStepBound_le_pow s M)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right (M + 1) (by omega)) s)
    have h1r : (K_M : ℝ) ≤ (2 * ((s : ℝ) + 1) * ((M : ℝ) + 1)) ^ s := by exact_mod_cast h1
    have hs_r : (s : ℝ) ≤ (Smax : ℝ) := by exact_mod_cast hs_le
    have hbase_le : 2 * ((s : ℝ) + 1) * ((M : ℝ) + 1) ≤
        (2 * ((Smax : ℝ) + 1) * (C_M + 1)) * (1 + Real.log u) := by
      have h1_2 : 2 * ((s : ℝ) + 1) ≤ 2 * ((Smax : ℝ) + 1) := by linarith
      calc
        2 * ((s : ℝ) + 1) * ((M : ℝ) + 1)
            ≤ 2 * ((Smax : ℝ) + 1) * ((C_M + 1) * (1 + Real.log u)) :=
              mul_le_mul h1_2 hM_le (by positivity) (by positivity)
        _ = (2 * ((Smax : ℝ) + 1) * (C_M + 1)) * (1 + Real.log u) := by ring
    have hbase_ge1 : (1 : ℝ) ≤ (2 * ((Smax : ℝ) + 1) * (C_M + 1)) * (1 + Real.log u) := by
      have h1a : (1 : ℝ) ≤ 2 * ((Smax : ℝ) + 1) * (C_M + 1) := by
        have ha : (2 : ℝ) ≤ 2 * ((Smax : ℝ) + 1) := by linarith
        have hb' : (1 : ℝ) ≤ C_M + 1 := by linarith
        exact le_trans (by norm_num) (mul_le_mul ha hb' zero_le_one (by positivity))
      exact one_le_mul_of_one_le_of_one_le h1a (by linarith)
    calc
      (K_M : ℝ) ≤ (2 * ((s : ℝ) + 1) * ((M : ℝ) + 1)) ^ s := h1r
      _ ≤ ((2 * ((Smax : ℝ) + 1) * (C_M + 1)) * (1 + Real.log u)) ^ s :=
            pow_le_pow_left₀ (by positivity) hbase_le s
      _ ≤ ((2 * ((Smax : ℝ) + 1) * (C_M + 1)) * (1 + Real.log u)) ^ Smax :=
            pow_le_pow_right₀ hbase_ge1 hs_le
      _ = C_K * (1 + Real.log u) ^ Smax := by rw [mul_pow, hCK_eq]
  have hl_r : (l : ℝ) ≤ 2 * u ^ A := by
    have h1 : (l : ℝ) ≤ (Nat.ceil ((Real.log (X : ℝ)) ^ A) : ℝ) := by exact_mod_cast hl_le
    have h2 : (Nat.ceil ((Real.log (X : ℝ)) ^ A) : ℝ) ≤ (Real.log (X : ℝ)) ^ A + 1 :=
      (Nat.ceil_lt_add_one (pow_nonneg hlogX_pos.le A)).le
    have h3 : (Real.log (X : ℝ)) ^ A ≤ u ^ A := pow_le_pow_left₀ hlogX_pos.le (by dsimp [u]; linarith) A
    have h4 : (1 : ℝ) ≤ u ^ A := one_le_pow₀ hu_ge1
    linarith
  have hlog_const_nn : 0 ≤ Real.log (2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 2 * (Smax : ℝ) ^ Smax * (b : ℝ) by positivity])
  have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  have hlog_fac1 : Real.log (1 + (l : ℝ) * (s : ℝ) ^ s) ≤ C_L * (1 + Real.log u) := by
    have hs_r : (s : ℝ) ≤ (Smax : ℝ) := by exact_mod_cast hs_le
    have hss : (s : ℝ) ^ s ≤ (Smax : ℝ) ^ Smax :=
      le_trans (pow_le_pow_left₀ (by positivity) hs_r s) (pow_le_pow_right₀ hS1 hs_le)
    have hle : 1 + (l : ℝ) * (s : ℝ) ^ s ≤ (2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3) * u ^ A := by
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
      have h1u : (1 : ℝ) ≤ u ^ A := one_le_pow₀ hu_ge1
      have hls : (l : ℝ) * (s : ℝ) ^ s ≤ (2 * u ^ A) * (Smax : ℝ) ^ Smax :=
        mul_le_mul hl_r hss (by positivity) (by positivity)
      have h2s : (2 * u ^ A) * (Smax : ℝ) ^ Smax ≤ (2 * (Smax : ℝ) ^ Smax * (b : ℝ)) * u ^ A := by
        have hnn : 0 ≤ 2 * (Smax : ℝ) ^ Smax * u ^ A := by positivity
        nlinarith only [hb1, hnn]
      nlinarith only [h1u, hls, h2s]
    calc
      Real.log (1 + (l : ℝ) * (s : ℝ) ^ s)
          ≤ Real.log ((2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3) * u ^ A) := Real.log_le_log (by positivity) hle
      _ = Real.log (2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3) + (A : ℝ) * Real.log u := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ C_L * (1 + Real.log u) := by rw [hCL_eq]; nlinarith only [hlog_const_nn, hlog_u_nn, hA_nn]
  have hlog_fac2 : Real.log ((b : ℝ) * (l : ℝ) + 1) ≤ C_L * (1 + Real.log u) := by
    have hle : (b : ℝ) * (l : ℝ) + 1 ≤ (2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3) * u ^ A := by
      have hS_pow : (1 : ℝ) ≤ (Smax : ℝ) ^ Smax := one_le_pow₀ hS1
      have h1u : (1 : ℝ) ≤ u ^ A := one_le_pow₀ hu_ge1
      have hbl : (b : ℝ) * (l : ℝ) ≤ (b : ℝ) * (2 * u ^ A) :=
        mul_le_mul_of_nonneg_left hl_r (by positivity)
      have hnn : 0 ≤ 2 * (b : ℝ) * u ^ A := by positivity
      nlinarith only [hS_pow, h1u, hbl, hnn]
    calc
      Real.log ((b : ℝ) * (l : ℝ) + 1)
          ≤ Real.log ((2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3) * u ^ A) := Real.log_le_log (by positivity) hle
      _ = Real.log (2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3) + (A : ℝ) * Real.log u := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ C_L * (1 + Real.log u) := by rw [hCL_eq]; nlinarith only [hlog_const_nn, hlog_u_nn, hA_nn]
  have hΦ_pos : (0 : ℝ) < (cardΦ : ℝ) := by exact_mod_cast hcard_pos
  have hlog_card : Real.log (cardΦ : ℝ) ≤ ε * Real.log (X : ℝ) := by
    have hcard_r : (cardΦ : ℝ) ≤
        ((D : ℝ) * (s : ℝ)) * ((1 + (l : ℝ) * (s : ℝ) ^ s) ^ K_M *
          ((b : ℝ) * (l : ℝ) + 1) ^ (s * (K_M + 1) * N_root)) := by
      exact_mod_cast hcard_nat
    have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hlog1 : Real.log (cardΦ : ℝ) ≤
        Real.log ((D : ℝ) * (s : ℝ)) +
          (K_M : ℝ) * Real.log (1 + (l : ℝ) * (s : ℝ) ^ s) +
          ((s : ℝ) * ((K_M : ℝ) + 1) * (N_root : ℝ)) * Real.log ((b : ℝ) * (l : ℝ) + 1) := by
      calc
        Real.log (cardΦ : ℝ)
            ≤ Real.log (((D : ℝ) * (s : ℝ)) * ((1 + (l : ℝ) * (s : ℝ) ^ s) ^ K_M *
                ((b : ℝ) * (l : ℝ) + 1) ^ (s * (K_M + 1) * N_root))) :=
              Real.log_le_log hΦ_pos hcard_r
        _ = Real.log ((D : ℝ) * (s : ℝ)) +
              ((K_M : ℝ) * Real.log (1 + (l : ℝ) * (s : ℝ) ^ s) +
                ((s * (K_M + 1) * N_root : ℕ) : ℝ) * Real.log ((b : ℝ) * (l : ℝ) + 1)) := by
              rw [Real.log_mul (by positivity) (by positivity)]
              congr 1
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        _ = Real.log ((D : ℝ) * (s : ℝ)) +
              (K_M : ℝ) * Real.log (1 + (l : ℝ) * (s : ℝ) ^ s) +
              ((s : ℝ) * ((K_M : ℝ) + 1) * (N_root : ℝ)) * Real.log ((b : ℝ) * (l : ℝ) + 1) := by
              push_cast; ring
    have hlogDs : Real.log ((D : ℝ) * (s : ℝ)) ≤ Real.log ((D : ℝ) * (Smax : ℝ)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hs_le) (by positivity))
    have hpow_ge1 : (1 : ℝ) ≤ (1 + Real.log u) ^ Smax := one_le_pow₀ (by linarith)
    have hpow_ge1' : (1 : ℝ) ≤ (1 + Real.log u) ^ (Smax + 1) := one_le_pow₀ (by linarith)
    have hKM1_le : (K_M : ℝ) + 1 ≤ (C_K + 1) * (1 + Real.log u) ^ Smax := by linarith
    have hpow_succ : (1 + Real.log u) ^ Smax * (1 + Real.log u) = (1 + Real.log u) ^ (Smax + 1) := by
      rw [pow_succ]
    have hstep2 : Real.log (cardΦ : ℝ) ≤ C_tot * (1 + Real.log u) ^ (Smax + 1) := by
      have hterm1 : (K_M : ℝ) * Real.log (1 + (l : ℝ) * (s : ℝ) ^ s) ≤
          C_K * C_L * (1 + Real.log u) ^ (Smax + 1) := by
        have hnn_log1 : 0 ≤ Real.log (1 + (l : ℝ) * (s : ℝ) ^ s) :=
          Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (l : ℝ) * (s : ℝ) ^ s by positivity])
        calc
          (K_M : ℝ) * Real.log (1 + (l : ℝ) * (s : ℝ) ^ s)
              ≤ (C_K * (1 + Real.log u) ^ Smax) * (C_L * (1 + Real.log u)) :=
                mul_le_mul hKM_le hlog_fac1 hnn_log1 (by positivity)
          _ = C_K * C_L * ((1 + Real.log u) ^ Smax * (1 + Real.log u)) := by ring
          _ = C_K * C_L * (1 + Real.log u) ^ (Smax + 1) := by rw [hpow_succ]
      have hterm2 : ((s : ℝ) * ((K_M : ℝ) + 1) * (N_root : ℝ)) * Real.log ((b : ℝ) * (l : ℝ) + 1) ≤
          ((Smax : ℝ) * (C_K + 1) * (N_root : ℝ) * C_L) * (1 + Real.log u) ^ (Smax + 1) := by
        have hs_r : (s : ℝ) ≤ (Smax : ℝ) := by exact_mod_cast hs_le
        have hnn_log2 : 0 ≤ Real.log ((b : ℝ) * (l : ℝ) + 1) :=
          Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (b : ℝ) * (l : ℝ) by positivity])
        have hcoef : (s : ℝ) * ((K_M : ℝ) + 1) * (N_root : ℝ) ≤
            ((Smax : ℝ) * (C_K + 1) * (N_root : ℝ)) * (1 + Real.log u) ^ Smax := by
          have h1 : (s : ℝ) * ((K_M : ℝ) + 1) ≤ (Smax : ℝ) * ((C_K + 1) * (1 + Real.log u) ^ Smax) :=
            mul_le_mul hs_r hKM1_le (by positivity) (by positivity)
          calc
            (s : ℝ) * ((K_M : ℝ) + 1) * (N_root : ℝ)
                ≤ ((Smax : ℝ) * ((C_K + 1) * (1 + Real.log u) ^ Smax)) * (N_root : ℝ) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ((Smax : ℝ) * (C_K + 1) * (N_root : ℝ)) * (1 + Real.log u) ^ Smax := by ring
        calc
          ((s : ℝ) * ((K_M : ℝ) + 1) * (N_root : ℝ)) * Real.log ((b : ℝ) * (l : ℝ) + 1)
              ≤ (((Smax : ℝ) * (C_K + 1) * (N_root : ℝ)) * (1 + Real.log u) ^ Smax) * (C_L * (1 + Real.log u)) :=
                mul_le_mul hcoef hlog_fac2 hnn_log2 (by positivity)
          _ = ((Smax : ℝ) * (C_K + 1) * (N_root : ℝ) * C_L) * ((1 + Real.log u) ^ Smax * (1 + Real.log u)) := by ring
          _ = ((Smax : ℝ) * (C_K + 1) * (N_root : ℝ) * C_L) * (1 + Real.log u) ^ (Smax + 1) := by rw [hpow_succ]
      have hlogDs_le : Real.log ((D : ℝ) * (Smax : ℝ)) ≤
          (Real.log ((D : ℝ) * (Smax : ℝ)) + 1) * (1 + Real.log u) ^ (Smax + 1) := by
        nlinarith only [hlogDS_nn, hpow_ge1']
      rw [hCtot_eq]; linarith
    have hstep3 : C_tot * (1 + Real.log u) ^ (Smax + 1) ≤ C_fin * u ^ ((1 : ℝ) / 2) := by
      rw [hCfin_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (one_add_log_pow_le_rpow (Smax + 1) hu_ge1) hCtot_pos.le
    have hstep4 : C_fin * u ^ ((1 : ℝ) / 2) ≤ ε * Real.log (X : ℝ) := by
      have hu_le : u ≤ 2 * Real.log (X : ℝ) := by dsimp [u]; linarith
      have hsq : u ^ ((1 : ℝ) / 2) = Real.sqrt u := (Real.sqrt_eq_rpow u).symm
      rw [hsq]
      have hsq_le : Real.sqrt u ≤ Real.sqrt (2 * Real.log (X : ℝ)) := Real.sqrt_le_sqrt hu_le
      have hsq_bound : C_fin * Real.sqrt (2 * Real.log (X : ℝ)) ≤ ε * Real.log (X : ℝ) := by
        rw [← Real.sqrt_sq (mul_nonneg hε.le hlogX_pos.le)]
        have hcf : C_fin = Real.sqrt (C_fin ^ 2) := (Real.sqrt_sq hCfin_pos.le).symm
        rw [hcf, ← Real.sqrt_mul (sq_nonneg C_fin)]
        apply Real.sqrt_le_sqrt
        have hmul : 2 * C_fin ^ 2 ≤ ε ^ 2 * Real.log (X : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hlogX_big (sq_nonneg ε)
          have hsimp : ε ^ 2 * (2 * (C_fin / ε) ^ 2) = 2 * C_fin ^ 2 := by field_simp [hε.ne']
          linarith
        nlinarith only [hmul, hlogX_pos]
      exact le_trans (mul_le_mul_of_nonneg_left hsq_le hCfin_pos.le) hsq_bound
    exact le_trans hstep2 (le_trans hstep3 hstep4)
  calc
    (cardΦ : ℝ) = Real.exp (Real.log (cardΦ : ℝ)) := (Real.exp_log hΦ_pos).symm
    _ ≤ Real.exp (ε * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hlog_card
    _ = (X : ℝ) ^ ε := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]

/-- **Main Uniform Map Count Bound (§6, `curve_map_count_bound`):**
For fixed `b ≥ 2`, `D ≥ 1`, `A : ℕ`, and `ε > 0`, for all sufficiently large `X` (uniformly in
the curves `C_minus, C_plus` of degree `≤ D` with `C_plus` in its affine span, length
`1 ≤ l ≤ ⌈(log X)^A⌉`, fixed pole `v` of `f`, and fixed boundary lists), the number of affine
isomorphisms `φ : C_plus → C_minus` carrying at least one middle-word representation with
poles at `v` and `> 2 D²` integral samples bounded by `X^b` is at most `X^ε`. -/
theorem curve_map_count_bound (b D A : ℕ) (hb : 2 ≤ b) (hD : 1 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧
      ∀ {X r_minus r_plus l : ℕ}, X₀ ≤ X → 1 ≤ l → l ≤ Nat.ceil ((Real.log (X : ℝ)) ^ A) →
        ∀ (C_minus : AffineCurve r_minus D) (C_plus : AffineCurve r_plus D)
          (_hspan : C_plus.InAffineSpan)
          (v : CurveVal C_plus.FuncField)
          (f : MvPolynomial (Fin r_plus) ℂ)
          (_hf_deg : f.totalDegree ≤ 1)
          (_hf_nc : ∀ c : ℂ, Ideal.Quotient.mk C_plus.P f ≠ Ideal.Quotient.mk C_plus.P (MvPolynomial.C c))
          (_hf_pole : 0 < v.poleOrder (C_plus.toFunc f))
          (w_init : ℕ) (_hw_init : 1 ≤ w_init)
          (e_init : Fin w_init → ℕ) (_he_init_pos : ∀ i, 1 ≤ e_init i) (_he_init_sum : ∑ i, e_init i ≤ b)
          (poly_init : Fin w_init → MvPolynomial (Fin r_minus) ℂ)
          (_hpi_deg : ∀ i, (poly_init i).totalDegree ≤ 1)
          (_hpi_nc : ∀ i (c : ℂ), Ideal.Quotient.mk C_minus.P (poly_init i) ≠ Ideal.Quotient.mk C_minus.P (MvPolynomial.C c))
          (w_fin : ℕ) (_hw_fin : 1 ≤ w_fin)
          (e_fin : Fin w_fin → ℕ) (_he_fin_pos : ∀ j, 1 ≤ e_fin j) (_he_fin_sum : ∑ j, e_fin j ≤ b)
          (poly_fin : Fin w_fin → MvPolynomial (Fin r_plus) ℂ)
          (_hpf_deg : ∀ j, (poly_fin j).totalDegree ≤ 1)
          (_hpf_nc : ∀ j (c : ℂ), Ideal.Quotient.mk C_plus.P (poly_fin j) ≠ Ideal.Quotient.mk C_plus.P (MvPolynomial.C c))
          (_hpf_pole : ∀ j, 0 < v.poleOrder (C_plus.toFunc (poly_fin j)))
          (Φset : Finset (AffineIsoC r_plus r_minus)),
          (∀ φ ∈ Φset,
            C_minus.P = C_plus.P.comap φ.toFun.pullback.toRingHom ∧
            ∃ (W : OrderedWord b l) (R : CurveWordRep C_plus W)
              (hw0 : W.w 0 = w_init) (hwl : W.w (Fin.last l) = w_fin),
              (∀ i, W.e 0 i = e_init (Fin.cast hw0 i) ∧
                Ideal.Quotient.mk C_plus.P (R.poly 0 i) =
                  Ideal.Quotient.mk C_plus.P (φ.toFun.pullback (poly_init (Fin.cast hw0 i)))) ∧
              (∀ j, W.e (Fin.last l) j = e_fin (Fin.cast hwl j) ∧
                Ideal.Quotient.mk C_plus.P (R.poly (Fin.last l) j) =
                  Ideal.Quotient.mk C_plus.P (poly_fin (Fin.cast hwl j))) ∧
              (∀ t i, 0 < v.poleOrder (R.func t i)) ∧
              (∃ S : Finset (Fin r_plus → ℂ), 2 * D * D < S.card ∧
                ∀ x ∈ S, x ∈ MvPolynomial.zeroLocus ℂ C_plus.P ∧
                  (∃ nf : ℤ, MvPolynomial.eval x f = (nf : ℂ) ∧ |nf| ≤ (X : ℤ) ^ b) ∧
                  ∀ t i, ∃ nP : ℤ, MvPolynomial.eval x (R.poly t i) = (nP : ℂ) ∧ |nP| ≤ (X : ℤ) ^ b)) →
          (Φset.card : ℝ) ≤ (X : ℝ) ^ ε := by
  classical
  obtain ⟨c_gap, N_root, hc_gap_pos, _hN_root_pos, hJ_bound⟩ := card_J_values_explicit_bound b D hD
  set Smax : ℕ := max (b * D) 2
  have hSmax_pos : (0 : ℝ) < (Smax : ℝ) := by positivity
  set C_fac : ℝ := ((D + 1 : ℝ) * (((D + 1) ^ 2).factorial : ℝ))
  have hC_fac_ge1 : 1 ≤ C_fac := by
    have h1 : (1 : ℝ) ≤ (D + 1 : ℝ) := by exact_mod_cast (show 1 ≤ D + 1 by omega)
    have h2 : (1 : ℝ) ≤ ((((D + 1) ^ 2).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set C_H : ℝ := max 1 (Real.log C_fac / Real.log 2 + (b : ℝ) * (2 * (D : ℝ) * ((D : ℝ) + 1) ^ 2))
  have hC_H_ge1 : 1 ≤ C_H := le_max_left _ _
  set C_A : ℝ := max 1 (2 * (Smax : ℝ) ^ 2 * (C_H + 1) / c_gap + 2)
  have hC_A_ge1 : 1 ≤ C_A := le_max_left _ _
  set C_M : ℝ := 4 * (Smax : ℝ) ^ 3 * (Real.log C_A + 1) + 3
  have hC_M_pos : 0 < C_M := by
    have : 0 ≤ Real.log C_A := Real.log_nonneg hC_A_ge1
    positivity
  set C_K : ℝ := (2 * ((Smax : ℝ) + 1) * (C_M + 1)) ^ Smax
  have hC_K_ge1 : 1 ≤ C_K := one_le_pow₀ (by
    have h1 : (2 : ℝ) ≤ 2 * ((Smax : ℝ) + 1) := by linarith
    have h2 : (1 : ℝ) ≤ C_M + 1 := by linarith
    exact le_trans (by norm_num) (mul_le_mul h1 h2 zero_le_one (by positivity)))
  set C_L : ℝ := Real.log (2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3) + (A : ℝ) + 1
  have hC_L_pos : 0 < C_L := by
    have h1 : (1 : ℝ) ≤ 2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3 := by
      linarith [show (0 : ℝ) ≤ 2 * (Smax : ℝ) ^ Smax * (b : ℝ) by positivity]
    have h2 : 0 ≤ Real.log (2 * (Smax : ℝ) ^ Smax * (b : ℝ) + 3) := Real.log_nonneg h1
    positivity
  set C_tot : ℝ :=
    Real.log ((D : ℝ) * (Smax : ℝ)) + 1 +
      (C_K + (Smax : ℝ) * (C_K + 1) * (N_root : ℝ)) * C_L
  have hC_tot_pos : 0 < C_tot := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hS1 : (1 : ℝ) ≤ (Smax : ℝ) := by exact_mod_cast (show 1 ≤ Smax by omega)
    have h2 : 0 ≤ Real.log ((D : ℝ) * (Smax : ℝ)) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hD1 hS1)
    positivity
  set N_exp : ℕ := Smax + 1
  set C_fin : ℝ := C_tot * (4 * ((N_exp : ℝ) + 1)) ^ N_exp
  have hC_fin_pos : 0 < C_fin := by positivity
  set U₀ : ℝ := max 2 (2 * (C_fin / ε) ^ 2 + 1)
  set X₀ : ℕ := max 3 (Nat.ceil (Real.exp U₀) + 1)
  refine ⟨X₀, by omega, ?_⟩
  intro X r_minus r_plus l hX _hl_pos hl_le C_minus C_plus hspan v f hf_deg hf_nc hf_pole
    w_init hw_init e_init _he_init_pos _he_init_sum poly_init hpi_deg hpi_nc
    w_fin hw_fin e_fin he_fin_pos he_fin_sum poly_fin hpf_deg hpf_nc hpf_pole Φset hΦset
  have hX_ge3 : 3 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_ge_U0 : U₀ ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp U₀ ≤ (X : ℝ) := by
      have hceil : Real.exp U₀ ≤ (Nat.ceil (Real.exp U₀) : ℝ) := Nat.le_ceil _
      have hX2 : Nat.ceil (Real.exp U₀) + 1 ≤ X := le_trans (le_max_right _ _) hX
      have hX2r : (Nat.ceil (Real.exp U₀) : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith
    rw [← Real.log_exp U₀]
    exact Real.log_le_log (Real.exp_pos U₀) h1
  have hlogX_ge2 : 2 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge_U0
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  by_cases hΦ_emp : Φset = ∅
  · subst hΦ_emp; simp only [Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg X) ε
  set s : ℕ := ∑ j : Fin w_fin, e_fin j * v.poleOrder (C_plus.toFunc (poly_fin j))
  have hs_le_bD : s ≤ b * D := by
    calc
      s = ∑ j : Fin w_fin, e_fin j * v.poleOrder (C_plus.toFunc (poly_fin j)) := rfl
      _ ≤ ∑ j : Fin w_fin, e_fin j * D :=
            Finset.sum_le_sum fun j _ =>
              Nat.mul_le_mul_left _ ((C_plus.pole_card_le (poly_fin j) (hpf_deg j) (hpf_nc j)).1 v)
      _ = (∑ j : Fin w_fin, e_fin j) * D := (Finset.sum_mul _ _ _).symm
      _ ≤ b * D := Nat.mul_le_mul_right D he_fin_sum
  have hs_le_Smax : s ≤ Smax := le_trans hs_le_bD (le_max_left _ _)
  set B : ℕ := X ^ b
  have hB_pos : 1 ≤ B := Nat.one_le_pow b X (by omega)
  set H_bd : ℝ := max 0 (Real.log (C_fac * (B : ℝ) ^ (2 * D * (D + 1) ^ 2)))
  have hH_le : H_bd ≤ C_H * Real.log (X : ℝ) := by
    refine max_le (mul_nonneg (le_trans zero_le_one hC_H_ge1) hlogX_pos.le) ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hBr : (B : ℝ) = (X : ℝ) ^ b := by simp [B]
    rw [hBr, Real.log_pow]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le : Real.log 2 ≤ Real.log (X : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast (show 2 ≤ X by omega))
    have h1 : Real.log C_fac ≤ (Real.log C_fac / Real.log 2) * Real.log (X : ℝ) := by
      have hnn : 0 ≤ Real.log C_fac / Real.log 2 := div_nonneg (Real.log_nonneg hC_fac_ge1) hlog2_pos.le
      calc
        Real.log C_fac = (Real.log C_fac / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (Real.log C_fac / Real.log 2) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left hlog2_le hnn
    have h2 : (Real.log C_fac / Real.log 2 + (b : ℝ) * (2 * (D : ℝ) * ((D : ℝ) + 1) ^ 2)) ≤ C_H :=
      le_max_right _ _
    have hcast : ((2 * D * (D + 1) ^ 2 : ℕ) : ℝ) = 2 * (D : ℝ) * ((D : ℝ) + 1) ^ 2 := by push_cast; ring
    rw [hcast]
    calc
      Real.log C_fac + 2 * (D : ℝ) * ((D : ℝ) + 1) ^ 2 * ((b : ℝ) * Real.log (X : ℝ))
          ≤ (Real.log C_fac / Real.log 2) * Real.log (X : ℝ) +
              (b : ℝ) * (2 * (D : ℝ) * ((D : ℝ) + 1) ^ 2) * Real.log (X : ℝ) := by linarith
      _ = (Real.log C_fac / Real.log 2 + (b : ℝ) * (2 * (D : ℝ) * ((D : ℝ) + 1) ^ 2)) * Real.log (X : ℝ) := by ring
      _ ≤ C_H * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right h2 hlogX_pos.le
  set u : ℝ := 1 + Real.log (X : ℝ)
  have hu_ge1 : 1 ≤ u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  set M : ℕ := Nat.ceil (4 * (Smax : ℝ) ^ 3 * Real.log (C_A * u)) + 1
  have hM_cond : ∀ s' : ℕ, 2 ≤ s' → s' ≤ s →
      2 * (s' : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (s' : ℝ) ^ 3))) ^ M * H_bd < c_gap := by
    intro s' hs'2 hs'le
    have hs'_le_S : (s' : ℝ) ≤ (Smax : ℝ) := by exact_mod_cast le_trans hs'le hs_le_Smax
    have hs'_pos : (0 : ℝ) < (s' : ℝ) := by positivity
    have hbase_le : 1 - 1 / (2 * (s' : ℝ) ^ 3) ≤ Real.exp (-(1 / (2 * (Smax : ℝ) ^ 3))) := by
      have hpow : (s' : ℝ) ^ 3 ≤ (Smax : ℝ) ^ 3 := pow_le_pow_left₀ hs'_pos.le hs'_le_S 3
      have hinv : 1 / (2 * (Smax : ℝ) ^ 3) ≤ 1 / (2 * (s' : ℝ) ^ 3) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hexp := Real.add_one_le_exp (-(1 / (2 * (Smax : ℝ) ^ 3)))
      linarith
    have hsqrt_le : Real.sqrt (1 - 1 / (2 * (s' : ℝ) ^ 3)) ≤
        Real.exp (-(1 / (4 * (Smax : ℝ) ^ 3))) := by
      have hsq : Real.sqrt (Real.exp (-(1 / (2 * (Smax : ℝ) ^ 3)))) =
          Real.exp (-(1 / (4 * (Smax : ℝ) ^ 3))) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [← hsq]; exact Real.sqrt_le_sqrt hbase_le
    have hpow_le : (Real.sqrt (1 - 1 / (2 * (s' : ℝ) ^ 3))) ^ M ≤
        Real.exp (-((M : ℝ) / (4 * (Smax : ℝ) ^ 3))) := by
      calc
        (Real.sqrt (1 - 1 / (2 * (s' : ℝ) ^ 3))) ^ M
            ≤ (Real.exp (-(1 / (4 * (Smax : ℝ) ^ 3)))) ^ M :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le M
        _ = Real.exp (-((M : ℝ) / (4 * (Smax : ℝ) ^ 3))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
    have harg_pos : 0 < C_A * u := mul_pos (lt_of_lt_of_le zero_lt_one hC_A_ge1) hu_pos
    have hM_gt : 4 * (Smax : ℝ) ^ 3 * Real.log (C_A * u) < (M : ℝ) := by
      have hceil := Nat.le_ceil (4 * (Smax : ℝ) ^ 3 * Real.log (C_A * u))
      have hM_eq : (M : ℝ) = (Nat.ceil (4 * (Smax : ℝ) ^ 3 * Real.log (C_A * u)) : ℝ) + 1 := by
        simp [M]
      linarith
    have hexp_lt : Real.exp (-((M : ℝ) / (4 * (Smax : ℝ) ^ 3))) < (C_A * u)⁻¹ := by
      rw [← Real.exp_log harg_pos, ← Real.exp_neg]
      apply Real.exp_lt_exp.mpr
      rw [neg_lt_neg_iff, lt_div_iff₀ (by positivity)]
      linarith
    have hCA_gt : 2 * (Smax : ℝ) ^ 2 * (C_H + 1) / c_gap < C_A := by
      have := le_max_right (1 : ℝ) (2 * (Smax : ℝ) ^ 2 * (C_H + 1) / c_gap + 2)
      linarith
    have hH_le' : H_bd ≤ (C_H + 1) * u := by
      calc
        H_bd ≤ C_H * Real.log (X : ℝ) := hH_le
        _ ≤ (C_H + 1) * u := mul_le_mul (by linarith) (by dsimp [u]; linarith) hlogX_pos.le (by linarith)
    have h2s2 : 2 * (s' : ℝ) ^ 2 ≤ 2 * (Smax : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs'_pos.le hs'_le_S 2) zero_le_two
    have hnum_lt : 2 * (s' : ℝ) ^ 2 * H_bd < C_A * u * c_gap := by
      have h1 : 2 * (s' : ℝ) ^ 2 * H_bd ≤ 2 * (Smax : ℝ) ^ 2 * ((C_H + 1) * u) :=
        mul_le_mul h2s2 hH_le' (le_max_left _ _) (by positivity)
      have h2 : 2 * (Smax : ℝ) ^ 2 * (C_H + 1) < C_A * c_gap := (div_lt_iff₀ hc_gap_pos).mp hCA_gt
      have h3 : (2 * (Smax : ℝ) ^ 2 * (C_H + 1)) * u < (C_A * c_gap) * u :=
        mul_lt_mul_of_pos_right h2 hu_pos
      linarith
    calc
      2 * (s' : ℝ) ^ 2 * (Real.sqrt (1 - 1 / (2 * (s' : ℝ) ^ 3))) ^ M * H_bd
          = (2 * (s' : ℝ) ^ 2 * H_bd) * (Real.sqrt (1 - 1 / (2 * (s' : ℝ) ^ 3))) ^ M := by ring
      _ ≤ (2 * (s' : ℝ) ^ 2 * H_bd) * Real.exp (-((M : ℝ) / (4 * (Smax : ℝ) ^ 3))) :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by positivity) (le_max_left _ _))
      _ ≤ (C_A * u * c_gap) * Real.exp (-((M : ℝ) / (4 * (Smax : ℝ) ^ 3))) :=
            mul_le_mul_of_nonneg_right hnum_lt.le (Real.exp_pos _).le
      _ < (C_A * u * c_gap) * (C_A * u)⁻¹ :=
            mul_lt_mul_of_pos_left hexp_lt (mul_pos harg_pos hc_gap_pos)
      _ = c_gap := by field_simp [harg_pos.ne']
  have hcard_nat : Φset.card ≤
      D * s * ((1 + l * s ^ s) ^ (changingStepBound s M) *
        (b * l + 1) ^ (s * (changingStepBound s M + 1) * N_root)) :=
    card_affineIso_explicit_bound (b := b) (D := D) (M := M) (N_root := N_root) (c_gap := c_gap)
      hB_pos
      (fun C v Φ hΦ f hf_d hf_n hf_p hΦf wf ef pf he_p he_s hpf_d hpf_n hpf_p hM_c Js hJs =>
        hJ_bound hB_pos C v Φ hΦ f hf_d hf_n hf_p hΦf wf ef pf he_p he_s hpf_d hpf_n hpf_p M hM_c Js hJs)
      C_minus C_plus hspan v f hf_deg hf_nc hf_pole w_init hw_init e_init poly_init hpi_deg hpi_nc
      w_fin hw_fin e_fin he_fin_pos he_fin_sum poly_fin hpf_deg hpf_nc hpf_pole hM_cond Φset hΦset
  -- Step 4: Apply `map_count_asymptotic_bound`!
  have hs_pos : 1 ≤ s := by
    let j0 : Fin w_fin := ⟨0, by omega⟩
    have h1 : 1 ≤ e_fin j0 * v.poleOrder (C_plus.toFunc (poly_fin j0)) :=
      Nat.mul_pos (he_fin_pos j0) (hpf_pole j0)
    exact le_trans h1 (Finset.single_le_sum (f := fun j => e_fin j * v.poleOrder (C_plus.toFunc (poly_fin j)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0))
  have hcard_pos : 1 ≤ Φset.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hΦ_emp)
  have hlogX_big : 2 * (C_fin / ε) ^ 2 ≤ Real.log (X : ℝ) := by
    have := le_trans (le_max_right 2 (2 * (C_fin / ε) ^ 2 + 1)) hlogX_ge_U0
    linarith
  exact map_count_asymptotic_bound hb hD (le_max_right _ _) hs_pos hs_le_Smax hX_ge3 hε hcard_pos
    hC_A_ge1 rfl rfl rfl rfl rfl hlogX_ge2 hlogX_big hl_le rfl hcard_nat

end TelescopingAndMapCount

end Research410.CP238
