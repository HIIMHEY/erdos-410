module

public import Mathlib
public import Erdos410.CP238Transfers

@[expose] public section

/-!
# CP238 Shared Curve, Valuation, and Affine Representation Interfaces

Defines the shared types used across `CP238AlgGeom` (§§3–5), `CP238Heights` (§6),
`CP238RealCurve` (§7), and `CP238Words` (§8):
- `AffineMapC`, `AffineIsoC`: affine maps and isomorphisms `ℂ^r₁ → ℂ^r₂` with polynomial pullback.
- `CurveVal`: normalized discrete valuations on a `ℂ`-field trivial on `ℂ`, with `poleOrder`
  and its algebraic identities (including `poleOrder_U`).
- `AffineCurve`: irreducible affine complex curves of bounded degree `D`, exposing AG1, AG4,
  and §4 pole-count bounds, plus residue field `ℂ` (`CurveVal.exists_unique_residue_C`).
- `CurveWordRep`: an `OrderedWord` represented by nonconstant affine functions on an `AffineCurve`
  satisfying the transfer equations (1), with `IsExact` and integral sample matching.
-/

open scoped Multiplicative

namespace Research410.CP238

/-! ### 1. Affine Maps and Isomorphisms on `ℂ^r` -/

/-- An affine map `x ↦ const + lin *ᵥ x` from `ℂ^{r₁}` to `ℂ^{r₂}`. -/
structure AffineMapC (r₁ r₂ : ℕ) where
  const : Fin r₂ → ℂ
  lin : Matrix (Fin r₂) (Fin r₁) ℂ

namespace AffineMapC

/-- Pointwise evaluation of an affine map `ℂ^{r₁} → ℂ^{r₂}`. -/
def eval {r₁ r₂ : ℕ} (φ : AffineMapC r₁ r₂) (x : Fin r₁ → ℂ) : Fin r₂ → ℂ :=
  fun i => φ.const i + ∑ j : Fin r₁, φ.lin i j * x j

/-- Coordinate affine polynomial of the `i`-th output of `φ`. -/
noncomputable def coordPoly {r₁ r₂ : ℕ} (φ : AffineMapC r₁ r₂) (i : Fin r₂) :
    MvPolynomial (Fin r₁) ℂ :=
  MvPolynomial.C (φ.const i) + ∑ j : Fin r₁, MvPolynomial.C (φ.lin i j) * MvPolynomial.X j

lemma coordPoly_totalDegree_le {r₁ r₂ : ℕ} (φ : AffineMapC r₁ r₂) (i : Fin r₂) :
    (φ.coordPoly i).totalDegree ≤ 1 := by
  unfold coordPoly
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  simp [MvPolynomial.totalDegree_X]

/-- Pullback algebra homomorphism `MvPolynomial (Fin r₂) ℂ →ₐ[ℂ] MvPolynomial (Fin r₁) ℂ`. -/
noncomputable def pullback {r₁ r₂ : ℕ} (φ : AffineMapC r₁ r₂) :
    MvPolynomial (Fin r₂) ℂ →ₐ[ℂ] MvPolynomial (Fin r₁) ℂ :=
  MvPolynomial.aeval φ.coordPoly

lemma eval_coordPoly {r₁ r₂ : ℕ} (φ : AffineMapC r₁ r₂) (x : Fin r₁ → ℂ) (i : Fin r₂) :
    MvPolynomial.eval x (φ.coordPoly i) = φ.eval x i := by
  simp [coordPoly, eval, map_add, map_sum, map_mul]

lemma eval_pullback {r₁ r₂ : ℕ} (φ : AffineMapC r₁ r₂) (x : Fin r₁ → ℂ)
    (f : MvPolynomial (Fin r₂) ℂ) :
    MvPolynomial.eval x (φ.pullback f) = MvPolynomial.eval (φ.eval x) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pullback]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [pullback, MvPolynomial.aeval_X, eval_coordPoly, MvPolynomial.eval_X]

lemma totalDegree_pullback_le {r₁ r₂ : ℕ} (φ : AffineMapC r₁ r₂) (f : MvPolynomial (Fin r₂) ℂ) :
    (φ.pullback f).totalDegree ≤ f.totalDegree := by
  unfold pullback
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  have hprod : (∏ i : Fin r₂, φ.coordPoly i ^ m i).totalDegree ≤ ∑ i : Fin r₂, m i := by
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have h1 := φ.coordPoly_totalDegree_le i
    nlinarith only [h1]
  refine le_trans hprod ?_
  rw [← Finsupp.sum_fintype m (fun _ n => n) (fun _ => rfl)]
  exact MvPolynomial.le_totalDegree hm

/-- Identity affine map on `ℂ^r`. -/
def id (r : ℕ) : AffineMapC r r where
  const := 0
  lin := 1

/-- Composition of affine maps `ψ ∘ φ`. -/
def comp {r₁ r₂ r₃ : ℕ} (ψ : AffineMapC r₂ r₃) (φ : AffineMapC r₁ r₂) : AffineMapC r₁ r₃ where
  const i := ψ.const i + ∑ k : Fin r₂, ψ.lin i k * φ.const k
  lin := ψ.lin * φ.lin

lemma eval_id {r : ℕ} (x : Fin r → ℂ) : (AffineMapC.id r).eval x = x := by
  ext i
  simp [AffineMapC.id, eval, Matrix.one_apply]

lemma eval_comp {r₁ r₂ r₃ : ℕ} (ψ : AffineMapC r₂ r₃) (φ : AffineMapC r₁ r₂) (x : Fin r₁ → ℂ) :
    (ψ.comp φ).eval x = ψ.eval (φ.eval x) := by
  ext i
  simp only [comp, eval, Matrix.mul_apply, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  rw [add_assoc]
  congr 1
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma pullback_id {r : ℕ} : (AffineMapC.id r).pullback = AlgHom.id ℂ (MvPolynomial (Fin r) ℂ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [pullback, coordPoly, AffineMapC.id, Matrix.one_apply]

lemma pullback_comp {r₁ r₂ r₃ : ℕ} (ψ : AffineMapC r₂ r₃) (φ : AffineMapC r₁ r₂) :
    (ψ.comp φ).pullback = φ.pullback.comp ψ.pullback := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, pullback, MvPolynomial.aeval_X, coordPoly, comp,
    map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end AffineMapC

/-- An invertible affine map `ℂ^{r₁} ≃ ℂ^{r₂}`. -/
structure AffineIsoC (r₁ r₂ : ℕ) where
  toFun : AffineMapC r₁ r₂
  invFun : AffineMapC r₂ r₁
  left_inv : ∀ x, invFun.eval (toFun.eval x) = x
  right_inv : ∀ y, toFun.eval (invFun.eval y) = y

namespace AffineIsoC

lemma pullback_comp_inv {r₁ r₂ : ℕ} (φ : AffineIsoC r₁ r₂) (f : MvPolynomial (Fin r₁) ℂ) :
    φ.toFun.pullback (φ.invFun.pullback f) = f := by
  have heval : ∀ x : Fin r₁ → ℂ,
      MvPolynomial.eval x (φ.toFun.pullback (φ.invFun.pullback f)) = MvPolynomial.eval x f := by
    intro x
    rw [φ.toFun.eval_pullback, φ.invFun.eval_pullback, φ.left_inv]
  exact MvPolynomial.funext heval

lemma inv_pullback_comp {r₁ r₂ : ℕ} (φ : AffineIsoC r₁ r₂) (g : MvPolynomial (Fin r₂) ℂ) :
    φ.invFun.pullback (φ.toFun.pullback g) = g := by
  have heval : ∀ y : Fin r₂ → ℂ,
      MvPolynomial.eval y (φ.invFun.pullback (φ.toFun.pullback g)) = MvPolynomial.eval y g := by
    intro y
    rw [φ.invFun.eval_pullback, φ.toFun.eval_pullback, φ.right_inv]
  exact MvPolynomial.funext heval

/-- Pullback algebra equivalence `MvPolynomial (Fin r₂) ℂ ≃ₐ[ℂ] MvPolynomial (Fin r₁) ℂ`. -/
noncomputable def pullbackEquiv {r₁ r₂ : ℕ} (φ : AffineIsoC r₁ r₂) :
    MvPolynomial (Fin r₂) ℂ ≃ₐ[ℂ] MvPolynomial (Fin r₁) ℂ :=
  AlgEquiv.ofAlgHom φ.toFun.pullback φ.invFun.pullback
    (AlgHom.ext φ.pullback_comp_inv) (AlgHom.ext φ.inv_pullback_comp)

/-- Inverse affine isomorphism. -/
def symm {r₁ r₂ : ℕ} (φ : AffineIsoC r₁ r₂) : AffineIsoC r₂ r₁ where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv

/-- Composition of affine isomorphisms `ψ ∘ φ`. -/
def trans {r₁ r₂ r₃ : ℕ} (φ : AffineIsoC r₁ r₂) (ψ : AffineIsoC r₂ r₃) : AffineIsoC r₁ r₃ where
  toFun := ψ.toFun.comp φ.toFun
  invFun := φ.invFun.comp ψ.invFun
  left_inv x := by rw [AffineMapC.eval_comp, AffineMapC.eval_comp, ψ.left_inv, φ.left_inv]
  right_inv z := by rw [AffineMapC.eval_comp, AffineMapC.eval_comp, φ.right_inv, ψ.right_inv]

/-- Induce a `ℂ`-algebra equivalence on quotient coordinate rings when `φ` maps `V(P₁)` onto `V(P₂)`. -/
noncomputable def quotientEquiv {r₁ r₂ : ℕ} (φ : AffineIsoC r₁ r₂)
    (P₁ : Ideal (MvPolynomial (Fin r₁) ℂ)) (P₂ : Ideal (MvPolynomial (Fin r₂) ℂ))
    (hP : P₂ = P₁.comap φ.toFun.pullback.toRingHom) :
    (MvPolynomial (Fin r₂) ℂ ⧸ P₂) ≃ₐ[ℂ] (MvPolynomial (Fin r₁) ℂ ⧸ P₁) := by
  have hP' : P₁ = P₂.comap φ.invFun.pullback.toRingHom := by
    ext f
    simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hP]
    rw [φ.pullback_comp_inv]
  let fwd : (MvPolynomial (Fin r₂) ℂ ⧸ P₂) →ₐ[ℂ] (MvPolynomial (Fin r₁) ℂ ⧸ P₁) :=
    Ideal.Quotient.liftₐ P₂ ((Ideal.Quotient.mkₐ ℂ P₁).comp φ.toFun.pullback) fun g hg => by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [hP] at hg
      exact hg
  let bwd : (MvPolynomial (Fin r₁) ℂ ⧸ P₁) →ₐ[ℂ] (MvPolynomial (Fin r₂) ℂ ⧸ P₂) :=
    Ideal.Quotient.liftₐ P₁ ((Ideal.Quotient.mkₐ ℂ P₂).comp φ.invFun.pullback) fun f hf => by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [hP'] at hf
      exact hf
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk P₁ (φ.toFun.pullback (φ.invFun.pullback f)) = Ideal.Quotient.mk P₁ f
    rw [φ.pullback_comp_inv]
  · apply AlgHom.ext; intro y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk P₂ (φ.invFun.pullback (φ.toFun.pullback g)) = Ideal.Quotient.mk P₂ g
    rw [φ.inv_pullback_comp]

end AffineIsoC

/-! ### 2. Normalized Discrete Valuations Trivial on `ℂ` -/

/-- A normalized discrete valuation on a `ℂ`-field `E`, trivial on `ℂ`.
Uses Mathlib's multiplicative convention (`ℤᵐ⁰`): `val x = WithZero.exp k` with `k > 0`
denotes a pole of order `k`, and `val x = WithZero.exp (-1)` denotes a uniformizer (zero of order 1). -/
structure CurveVal (E : Type*) [Field E] [Algebra ℂ E] where
  val : Valuation E (WithZero (Multiplicative ℤ))
  trivial_C : ∀ c : ℂ, c ≠ 0 → val (algebraMap ℂ E c) = 1
  surj_int : ∀ n : ℤ, ∃ x : E, val x = WithZero.exp n

namespace CurveVal

variable {E : Type*} [Field E] [Algebra ℂ E]

/-- Pole order `ℓ_v(x) = max(0, log v(x))` for `x ≠ 0`, and `0` for `x = 0`. -/
noncomputable def poleOrder (v : CurveVal E) (x : E) : ℕ := by
  classical
  exact if x = 0 then 0 else (WithZero.log (v.val x)).toNat

@[simp]
lemma poleOrder_zero (v : CurveVal E) : v.poleOrder 0 = 0 := by
  simp [poleOrder]

@[simp]
lemma poleOrder_one (v : CurveVal E) : v.poleOrder 1 = 0 := by
  simp [poleOrder]

lemma poleOrder_algebraMap_C (v : CurveVal E) (c : ℂ) :
    v.poleOrder (algebraMap ℂ E c) = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · have hne : algebraMap ℂ E c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ E).injective).mpr hc
    simp [poleOrder, hne, v.trivial_C c hc]

lemma val_ne_zero_of_ne_zero (v : CurveVal E) {x : E} (hx : x ≠ 0) : v.val x ≠ 0 := by
  intro h0
  exact hx (v.val.zero_iff.mp h0)

lemma val_eq_exp_log (v : CurveVal E) {x : E} (hx : x ≠ 0) :
    v.val x = WithZero.exp (WithZero.log (v.val x)) :=
  (WithZero.exp_log (v.val_ne_zero_of_ne_zero hx)).symm

lemma poleOrder_eq_zero_iff (v : CurveVal E) (x : E) :
    v.poleOrder x = 0 ↔ v.val x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [poleOrder, hx, ↓reduceIte, Int.toNat_eq_zero]
    conv_rhs => rw [v.val_eq_exp_log hx, ← WithZero.exp_zero, WithZero.exp_le_exp]

lemma poleOrder_pos_iff (v : CurveVal E) (x : E) :
    0 < v.poleOrder x ↔ 1 < v.val x := by
  rw [Nat.pos_iff_ne_zero, ne_eq, v.poleOrder_eq_zero_iff, not_le]

lemma val_eq_exp_poleOrder (v : CurveVal E) {x : E} (hpos : 0 < v.poleOrder x) :
    v.val x = WithZero.exp (v.poleOrder x : ℤ) := by
  have hx : x ≠ 0 := by rintro rfl; simp at hpos
  have hlt : 1 < v.val x := (v.poleOrder_pos_iff x).mp hpos
  have hlog : 0 < WithZero.log (v.val x) := by
    rw [v.val_eq_exp_log hx, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
    exact hlt
  simp only [poleOrder, hx, ↓reduceIte]
  rw [Int.toNat_of_nonneg hlog.le, WithZero.exp_log (v.val_ne_zero_of_ne_zero hx)]

lemma poleOrder_mul_le (v : CurveVal E) (x y : E) :
    v.poleOrder (x * y) ≤ v.poleOrder x + v.poleOrder y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [poleOrder, hx, hy, hxy, ↓reduceIte, map_mul]
  rw [WithZero.log_mul (v.val_ne_zero_of_ne_zero hx) (v.val_ne_zero_of_ne_zero hy)]
  omega

lemma poleOrder_mul_of_ge_one (v : CurveVal E) {x y : E} (hx : 1 ≤ v.val x) (hy : 1 ≤ v.val y) :
    v.poleOrder (x * y) = v.poleOrder x + v.poleOrder y := by
  have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx; exact not_lt_of_ge hx (WithZero.zero_lt_coe 1)
  have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact not_lt_of_ge hy (WithZero.zero_lt_coe 1)
  have hxy : x * y ≠ 0 := mul_ne_zero hx0 hy0
  have hlogx : 0 ≤ WithZero.log (v.val x) := by
    rw [v.val_eq_exp_log hx0, ← WithZero.exp_zero, WithZero.exp_le_exp] at hx; exact hx
  have hlogy : 0 ≤ WithZero.log (v.val y) := by
    rw [v.val_eq_exp_log hy0, ← WithZero.exp_zero, WithZero.exp_le_exp] at hy; exact hy
  simp only [poleOrder, hx0, hy0, hxy, ↓reduceIte, map_mul]
  rw [WithZero.log_mul (v.val_ne_zero_of_ne_zero hx0) (v.val_ne_zero_of_ne_zero hy0)]
  omega

lemma poleOrder_pow (v : CurveVal E) (x : E) (n : ℕ) :
    v.poleOrder (x ^ n) = n * v.poleOrder x := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hx : x = 0
  · simp [hx, zero_pow hn]
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
  simp only [poleOrder, hx, hxn, ↓reduceIte, map_pow]
  have hlog : WithZero.log (v.val x ^ n) = (n : ℤ) * WithZero.log (v.val x) := by
    have h1 : v.val x ^ n = WithZero.exp ((n : ℤ) * WithZero.log (v.val x)) := by
      conv_lhs => rw [v.val_eq_exp_log hx]
      rw [← WithZero.exp_nsmul]
      simp
    rw [h1, WithZero.log_exp]
  rw [hlog]
  by_cases hnonneg : 0 ≤ WithZero.log (v.val x)
  · rw [Int.toNat_mul (Int.natCast_nonneg n) hnonneg, Int.toNat_natCast]
  · have hmul : (n : ℤ) * WithZero.log (v.val x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (le_of_not_ge hnonneg)
    rw [Int.toNat_of_nonpos hmul, Int.toNat_of_nonpos (le_of_not_ge hnonneg), mul_zero]

lemma poleOrder_add_le (v : CurveVal E) (x y : E) :
    v.poleOrder (x + y) ≤ max (v.poleOrder x) (v.poleOrder y) := by
  by_cases hxy : x + y = 0
  · simp [hxy]
  have hmax : v.val (x + y) ≤ max (v.val x) (v.val y) := v.val.map_add x y
  by_cases hle : v.val (x + y) ≤ 1
  · rw [(v.poleOrder_eq_zero_iff _).mpr hle]; exact Nat.zero_le _
  · push Not at hle
    have hpos : 0 < v.poleOrder (x + y) := (v.poleOrder_pos_iff _).mpr hle
    rcases le_max_iff.mp hmax with hx | hy
    · have hlt : 1 < v.val x := lt_of_lt_of_le hle hx
      have hpx := (v.poleOrder_pos_iff x).mpr hlt
      rw [v.val_eq_exp_poleOrder hpos, v.val_eq_exp_poleOrder hpx, WithZero.exp_le_exp] at hx
      exact le_trans (by exact_mod_cast hx) (le_max_left _ _)
    · have hlt : 1 < v.val y := lt_of_lt_of_le hle hy
      have hpy := (v.poleOrder_pos_iff y).mpr hlt
      rw [v.val_eq_exp_poleOrder hpos, v.val_eq_exp_poleOrder hpy, WithZero.exp_le_exp] at hy
      exact le_trans (by exact_mod_cast hy) (le_max_right _ _)

lemma poleOrder_prod_le {ι : Type*} (v : CurveVal E) (s : Finset ι) (f : ι → E) :
    v.poleOrder (∏ i ∈ s, f i) ≤ ∑ i ∈ s, v.poleOrder (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (v.poleOrder_mul_le _ _) (Nat.add_le_add_left ih _)

/-- Exact identity `ℓ_v(U_e(x)) = e * ℓ_v(x)` for every `x ∈ E` and `e ≥ 1`. -/
lemma poleOrder_U (v : CurveVal E) {e : ℕ} (he : 1 ≤ e) (x : E) :
    v.poleOrder (U e x) = e * v.poleOrder x := by
  by_cases hle : v.val x ≤ 1
  · have h0 : v.poleOrder x = 0 := (v.poleOrder_eq_zero_iff x).mpr hle
    rw [h0, mul_zero, v.poleOrder_eq_zero_iff]
    unfold U
    refine v.val.map_sum_le fun k _ => ?_
    rw [map_pow]
    exact pow_le_one' hle k
  · push Not at hle
    have hpos : 0 < v.poleOrder x := (v.poleOrder_pos_iff x).mpr hle
    have hsplit : U e x = (∑ k ∈ Finset.range e, x ^ k) + x ^ e := by
      unfold U; rw [Finset.sum_range_succ]
    have hlt_sum : v.val (∑ k ∈ Finset.range e, x ^ k) < v.val (x ^ e) := by
      have hle_max : v.val (∑ k ∈ Finset.range e, x ^ k) ≤ v.val (x ^ (e - 1)) := by
        refine v.val.map_sum_le fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [map_pow, map_pow]
        exact pow_le_pow_right' hle.le (by omega)
      refine lt_of_le_of_lt hle_max ?_
      rw [map_pow, map_pow, v.val_eq_exp_poleOrder hpos]
      rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
      simp only [nsmul_eq_mul]
      have hpos_z : (0 : ℤ) < (v.poleOrder x : ℤ) := Int.natCast_pos.mpr hpos
      have hlt_z : ((e - 1 : ℕ) : ℤ) < (e : ℤ) := by omega
      exact mul_lt_mul_of_pos_right hlt_z hpos_z
    have hval_U : v.val (U e x) = v.val (x ^ e) := by
      rw [hsplit]
      exact v.val.map_add_eq_of_lt_right hlt_sum
    have hxe_ne : x ^ e ≠ 0 := pow_ne_zero e fun hx0 => by
      rw [hx0, map_zero] at hle; exact not_lt_of_ge (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ 1) hle
    have hne_U : U e x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hval_U
      exact v.val_ne_zero_of_ne_zero hxe_ne hval_U.symm
    have heq : v.poleOrder (U e x) = v.poleOrder (x ^ e) := by
      simp only [poleOrder, hne_U, hxe_ne, ↓reduceIte, hval_U]
    rw [heq, v.poleOrder_pow]

/-- Pull back a `CurveVal` along a `ℂ`-algebra equivalence `e : E₁ ≃ₐ[ℂ] E₂`. -/
def comapEquiv {E₁ E₂ : Type*} [Field E₁] [Algebra ℂ E₁] [Field E₂] [Algebra ℂ E₂]
    (e : E₁ ≃ₐ[ℂ] E₂) (v : CurveVal E₂) : CurveVal E₁ where
  val := v.val.comap e.toRingHom
  trivial_C c hc := by
    change v.val (e (algebraMap ℂ E₁ c)) = 1
    rw [e.commutes]
    exact v.trivial_C c hc
  surj_int n := by
    obtain ⟨y, hy⟩ := v.surj_int n
    exact ⟨e.symm y, by change v.val (e (e.symm y)) = _; simpa using hy⟩

@[simp]
lemma poleOrder_comapEquiv {E₁ E₂ : Type*} [Field E₁] [Algebra ℂ E₁] [Field E₂] [Algebra ℂ E₂]
    (e : E₁ ≃ₐ[ℂ] E₂) (v : CurveVal E₂) (x : E₁) :
    (v.comapEquiv e).poleOrder x = v.poleOrder (e x) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hex : e x ≠ 0 := (map_ne_zero_iff _ e.injective).mpr hx
    simp [poleOrder, comapEquiv, hx, hex]

end CurveVal

/-! ### 3. Irreducible Affine Complex Curves of Bounded Degree -/

/-- An irreducible affine complex curve `V(P) ⊆ ℂ^r` of degree at most `D`,
exposing the algebraic-geometry properties from §§3–4 needed by §§6–8. -/
structure AffineCurve (r D : ℕ) where
  P : Ideal (MvPolynomial (Fin r) ℂ)
  isPrime : P.IsPrime
  D_pos : 1 ≤ D
  exists_nonconst : ∃ a : Fin r, ∀ c : ℂ,
    Ideal.Quotient.mk P (MvPolynomial.X a) ≠ Ideal.Quotient.mk P (MvPolynomial.C c)
  /-- AG1: Any polynomial of total degree `m` vanishing on `> m * D` points of `V(P)` lies in `P`. -/
  vanish_of_card_gt : ∀ (f : MvPolynomial (Fin r) ℂ) (S : Finset (Fin r → ℂ)),
    (∀ x ∈ S, x ∈ MvPolynomial.zeroLocus ℂ P ∧
      MvPolynomial.eval x f = 0) →
    f.totalDegree * D < S.card → f ∈ P
  /-- AG4 (curve case): For any nonconstant affine function `g`, `[ℂ(C) : ℂ(g)] ≤ D`. -/
  finrank_le : ∀ (g : MvPolynomial (Fin r) ℂ), g.totalDegree ≤ 1 →
    (∀ c : ℂ, Ideal.Quotient.mk P g ≠ Ideal.Quotient.mk P (MvPolynomial.C c)) →
    letI : P.IsPrime := isPrime
    let E := FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)
    let gE : E := algebraMap (MvPolynomial (Fin r) ℂ ⧸ P) E (Ideal.Quotient.mk P g)
    Module.Finite (IntermediateField.adjoin ℂ ({gE} : Set E)) E ∧
    Module.finrank (IntermediateField.adjoin ℂ ({gE} : Set E)) E ≤ D
  /-- §4 pole bound: Every nonconstant affine function `g` has at most `D` distinct poles,
  each of pole order at most `D`. -/
  pole_card_le : ∀ (g : MvPolynomial (Fin r) ℂ), g.totalDegree ≤ 1 →
    (∀ c : ℂ, Ideal.Quotient.mk P g ≠ Ideal.Quotient.mk P (MvPolynomial.C c)) →
    letI : P.IsPrime := isPrime
    let E := FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)
    let gE : E := algebraMap (MvPolynomial (Fin r) ℂ ⧸ P) E (Ideal.Quotient.mk P g)
    (∀ v : CurveVal E, v.poleOrder gE ≤ D) ∧
    ∃ (Vs : Finset (Valuation E (WithZero (Multiplicative ℤ)))), Vs.card ≤ D ∧
      ∀ v : CurveVal E, 0 < v.poleOrder gE → v.val ∈ Vs

namespace AffineCurve

variable {r D : ℕ}

/-- The affine coordinate ring `ℂ[C] = ℂ[X_0, ..., X_{r-1}] ⧸ P`. -/
abbrev CoordRing (C : AffineCurve r D) := MvPolynomial (Fin r) ℂ ⧸ C.P

instance coordRing_isDomain (C : AffineCurve r D) : IsDomain C.CoordRing := by
  have : C.P.IsPrime := C.isPrime
  exact Ideal.Quotient.isDomain C.P

/-- The rational function field `ℂ(C) = FractionRing ℂ[C]`. -/
abbrev FuncField (C : AffineCurve r D) := FractionRing C.CoordRing

/-- Evaluate a polynomial as an element of `ℂ(C)`. -/
noncomputable def toFunc (C : AffineCurve r D) (f : MvPolynomial (Fin r) ℂ) : C.FuncField :=
  algebraMap C.CoordRing C.FuncField (Ideal.Quotient.mk C.P f)

/-- A curve lies in its affine span if no nonzero polynomial of degree `≤ 1` lies in `P`. -/
def InAffineSpan (C : AffineCurve r D) : Prop :=
  ∀ f : MvPolynomial (Fin r) ℂ, f.totalDegree ≤ 1 → f ∈ C.P → f = 0

/-- The real locus `C(ℝ) ⊆ ℝ^r`. -/
def realLocus (C : AffineCurve r D) : Set (Fin r → ℝ) :=
  {x : Fin r → ℝ | (fun a => (x a : ℂ)) ∈ MvPolynomial.zeroLocus ℂ C.P}

private lemma transcendental_of_val_lt_one {E : Type*} [Field E] [Algebra ℂ E]
    (v : CurveVal E) {π : E} (hπ : v.val π = WithZero.exp (-1))
    (p : Polynomial ℂ) (hp : p ≠ 0) : Polynomial.aeval π p ≠ 0 := by
  have hsupp : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
  let k := p.support.min' hsupp
  have hk_mem : k ∈ p.support := Finset.min'_mem _ _
  have hk_ne : p.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk_mem
  have hval_k : v.val (algebraMap ℂ E (p.coeff k) * π ^ k) = WithZero.exp (-(k : ℤ)) := by
    rw [map_mul, v.trivial_C _ hk_ne, one_mul, map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have hval_rest : v.val (∑ j ∈ p.support.erase k, algebraMap ℂ E (p.coeff j) * π ^ j) <
      v.val (algebraMap ℂ E (p.coeff k) * π ^ k) := by
    rw [hval_k]
    by_cases hemp : (p.support.erase k).Nonempty
    · have hle : v.val (∑ j ∈ p.support.erase k, algebraMap ℂ E (p.coeff j) * π ^ j) ≤
          WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
        refine v.val.map_sum_le fun j hj => ?_
        have hj_ne : j ≠ k := (Finset.mem_erase.mp hj).1
        have hj_mem : j ∈ p.support := (Finset.mem_erase.mp hj).2
        have hj_ge : k ≤ j := Finset.min'_le _ _ hj_mem
        have hj_gt : k + 1 ≤ j := by omega
        have hcj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj_mem
        rw [map_mul, v.trivial_C _ hcj, one_mul, map_pow, hπ, ← WithZero.exp_nsmul, WithZero.exp_le_exp]
        simp only [nsmul_eq_mul, mul_neg, mul_one]
        omega
      refine lt_of_le_of_lt hle ?_
      rw [WithZero.exp_lt_exp]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, map_zero]
      exact WithZero.zero_lt_coe _
  have hsum : Polynomial.aeval π p =
      algebraMap ℂ E (p.coeff k) * π ^ k +
      ∑ j ∈ p.support.erase k, algebraMap ℂ E (p.coeff j) * π ^ j := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    exact (Finset.add_sum_erase _ _ hk_mem).symm
  intro hzero
  rw [hsum] at hzero
  have hv := v.val.map_add_eq_of_lt_left hval_rest
  rw [hzero, map_zero, hval_k] at hv
  exact WithZero.coe_ne_zero hv.symm

private lemma clear_adjoin_simple_rel {E : Type*} [Field E] [Algebra ℂ E] {g y : E}
    (h : IsAlgebraic (IntermediateField.adjoin ℂ ({g} : Set E)) y) :
    ∃ (n : ℕ) (p : Fin (n + 1) → Polynomial ℂ),
      (∃ i, p i ≠ 0) ∧ ∑ i : Fin (n + 1), Polynomial.aeval g (p i) * y ^ i.1 = 0 := by
  classical
  let Kg : IntermediateField ℂ E := IntermediateField.adjoin ℂ ({g} : Set E)
  obtain ⟨q, hq_ne, hq_root⟩ := h
  have hmem_coeff : ∀ i : Fin (q.natDegree + 1),
      ∃ (num den : Polynomial ℂ), Polynomial.aeval g den ≠ 0 ∧
        ((q.coeff i.1 : Kg) : E) = Polynomial.aeval g num / Polynomial.aeval g den := by
    intro i
    have hmem : ((q.coeff i.1 : Kg) : E) ∈ IntermediateField.adjoin ℂ ({g} : Set E) :=
      (q.coeff i.1).2
    rw [IntermediateField.mem_adjoin_simple_iff] at hmem
    obtain ⟨num, den, hden⟩ := hmem
    by_cases hd0 : Polynomial.aeval g den = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hden, hd0, div_zero, map_zero, zero_div]
    · exact ⟨num, den, hd0, hden⟩
  choose num den hden_ne hcoeff_eq using hmem_coeff
  let Dprod : Polynomial ℂ := ∏ j : Fin (q.natDegree + 1), den j
  let p : Fin (q.natDegree + 1) → Polynomial ℂ := fun i =>
    num i * ∏ j ∈ Finset.univ.erase i, den j
  refine ⟨q.natDegree, p, ?_, ?_⟩
  · have hlc_ne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    refine ⟨⟨q.natDegree, Nat.lt_succ_self _⟩, fun hp0 => hlc_ne ?_⟩
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, hcoeff_eq ⟨q.natDegree, Nat.lt_succ_self _⟩]
    have hprod0 : Polynomial.aeval g (p ⟨q.natDegree, Nat.lt_succ_self _⟩) = 0 := by rw [hp0, map_zero]
    simp only [p, map_mul, map_prod] at hprod0
    have hrest_ne : ∏ j ∈ Finset.univ.erase ⟨q.natDegree, Nat.lt_succ_self _⟩,
        Polynomial.aeval g (den j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
    rw [(mul_eq_zero.mp hprod0).resolve_right hrest_ne, zero_div]
  · have hsum_q : ∑ i : Fin (q.natDegree + 1), ((q.coeff i.1 : Kg) : E) * y ^ i.1 = 0 := by
      have := hq_root
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at this
      exact this
    have hmul : Polynomial.aeval g Dprod *
        ∑ i : Fin (q.natDegree + 1), ((q.coeff i.1 : Kg) : E) * y ^ i.1 = 0 := by
      rw [hsum_q, mul_zero]
    rw [Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoeff_eq i]
    have hD_split : Polynomial.aeval g Dprod =
        Polynomial.aeval g (den i) * ∏ j ∈ Finset.univ.erase i, Polynomial.aeval g (den j) := by
      simp only [Dprod, map_prod]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    simp only [p, map_mul, map_prod]
    rw [hD_split]
    have hdi := hden_ne i
    field_simp [hdi]

private lemma isAlgebraic_adjoin_of_finite_simple {E : Type*} [Field E] [Algebra ℂ E] {g π x : E}
    (hfin : Module.Finite (IntermediateField.adjoin ℂ ({g} : Set E)) E)
    (hπ_trans : ∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval π p ≠ 0) :
    IsAlgebraic (IntermediateField.adjoin ℂ ({π} : Set E)) x := by
  classical
  let Kg : IntermediateField ℂ E := IntermediateField.adjoin ℂ ({g} : Set E)
  let Kπ : IntermediateField ℂ E := IntermediateField.adjoin ℂ ({π} : Set E)
  have hπ_alg_Kg : IsAlgebraic Kg π := Algebra.IsAlgebraic.isAlgebraic π
  obtain ⟨n, p, ⟨i₀, hi₀⟩, hsum⟩ := clear_adjoin_simple_rel hπ_alg_Kg
  have hg_alg_Kπ : IsAlgebraic Kπ g := by
    let M : ℕ := Finset.univ.sup fun i : Fin (n + 1) => (p i).natDegree
    let coeffK : ℕ → Kπ := fun k =>
      ⟨∑ i : Fin (n + 1), algebraMap ℂ E ((p i).coeff k) * π ^ i.1,
        Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (algebraMap_mem _ _)
          (Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self ℂ π) _)⟩
    let Q : Polynomial Kπ := ∑ k ∈ Finset.range (M + 1), Polynomial.C (coeffK k) * Polynomial.X ^ k
    refine ⟨Q, ?_, ?_⟩
    · intro hQ0
      obtain ⟨k₀, hk₀⟩ := Polynomial.support_nonempty.mpr hi₀
      have hk₀_le : k₀ ≤ M := le_trans (Polynomial.le_natDegree_of_mem_supp k₀ hk₀)
        (Finset.le_sup (f := fun i : Fin (n + 1) => (p i).natDegree) (Finset.mem_univ i₀))
      have hcoeff_Q := congrArg (fun f => f.coeff k₀) hQ0
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
        show k₀ < M + 1 by omega, ↓reduceIte, Polynomial.coeff_zero] at hcoeff_Q
      have hval0 : ∑ i : Fin (n + 1), algebraMap ℂ E ((p i).coeff k₀) * π ^ i.1 = 0 :=
        congrArg Subtype.val hcoeff_Q
      let r_poly : Polynomial ℂ := ∑ i : Fin (n + 1), Polynomial.C ((p i).coeff k₀) * Polynomial.X ^ i.1
      have hr_ne : r_poly ≠ 0 := by
        intro hr0
        have hc := congrArg (fun f => f.coeff i₀.1) hr0
        simp only [r_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
        have hsum_i : ∑ i : Fin (n + 1), (if i₀.1 = i.1 then (p i).coeff k₀ else 0) = (p i₀).coeff k₀ := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hne; rw [if_neg fun h => hne (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [hsum_i] at hc
        exact Polynomial.mem_support_iff.mp hk₀ hc
      have hr_eval : Polynomial.aeval π r_poly = 0 := by
        simp only [r_poly, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        exact hval0
      exact hπ_trans r_poly hr_ne hr_eval
    · simp only [Q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      change ∑ k ∈ Finset.range (M + 1),
        (∑ i : Fin (n + 1), algebraMap ℂ E ((p i).coeff k) * π ^ i.1) * g ^ k = 0
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdeg_i : (p i).natDegree < M + 1 := Nat.lt_succ_of_le
        (Finset.le_sup (f := fun j : Fin (n + 1) => (p j).natDegree) (Finset.mem_univ i))
      rw [Polynomial.aeval_eq_sum_range' hdeg_i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def]; ring
  let L : IntermediateField Kπ E := IntermediateField.adjoin Kπ ({g} : Set E)
  have hfin_L : Module.Finite Kπ L := IntermediateField.adjoin.finiteDimensional hg_alg_Kπ.isIntegral
  have hKg_le : ∀ z : Kg, (z : E) ∈ L := by
    intro z
    have hz := z.2
    rw [IntermediateField.mem_adjoin_simple_iff] at hz
    obtain ⟨num, den, hz_eq⟩ := hz
    rw [hz_eq]
    have hpoly : ∀ f : Polynomial ℂ, Polynomial.aeval g f ∈ L := fun f => by
      rw [Polynomial.aeval_eq_sum_range]
      refine Subalgebra.sum_mem _ fun k _ => ?_
      rw [Algebra.smul_def]
      refine Subalgebra.mul_mem _ ?_
        (Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self Kπ g) _)
      exact L.algebraMap_mem (algebraMap ℂ Kπ (f.coeff k))
    exact div_mem (hpoly num) (hpoly den)
  have hx_alg_L : IsAlgebraic L x := by
    obtain ⟨q, hq_ne, hq_root⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Kg) x
    let f : Kg →+* L :=
      { toFun := fun z => ⟨z.1, hKg_le z⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hf_inj : Function.Injective f := fun a b h => Subtype.ext (congrArg (Subtype.val : L → E) h)
    refine ⟨q.map f, (Polynomial.map_ne_zero_iff hf_inj).mpr hq_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hq_root
  have : Algebra.IsIntegral Kπ L := Algebra.IsIntegral.of_finite Kπ L
  exact (isIntegral_trans (R := Kπ) (A := L) x hx_alg_L.isIntegral).isAlgebraic

private lemma exists_residue_of_bivariate_rel {E : Type*} [Field E] [Algebra ℂ E]
    (v : CurveVal E) {π x : E} (hπ : v.val π = WithZero.exp (-1)) (hx : v.val x ≤ 1)
    {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) (hp_ne : ∃ i, p i ≠ 0)
    (hp_sum : ∑ i : Fin (n + 1), Polynomial.aeval π (p i) * x ^ i.1 = 0) :
    ∃ c : ℂ, v.val (x - algebraMap ℂ E c) < 1 := by
  classical
  let nonz := Finset.univ.filter fun i : Fin (n + 1) => p i ≠ 0
  have hnonz : nonz.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hp_ne; exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let k := nonz.inf' hnonz fun i => (p i).natTrailingDegree
  have hlow_zero : ∀ (i : Fin (n + 1)) (m : ℕ), m < k → (p i).coeff m = 0 := by
    intro i m hm
    by_cases hpi : p i = 0
    · simp [hpi]
    · have hi_mem : i ∈ nonz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩
      have hk_le : k ≤ (p i).natTrailingDegree := Finset.inf'_le _ hi_mem
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hm hk_le)
  let F0 : Polynomial ℂ := ∑ i : Fin (n + 1), Polynomial.C ((p i).coeff k) * Polynomial.X ^ i.1
  have hF0_ne : F0 ≠ 0 := by
    obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hnonz (fun i => (p i).natTrailingDegree)
    have hi₀_ne : p i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hc_ne : (p i₀).coeff k ≠ 0 := by
      rw [show k = (p i₀).natTrailingDegree from hi₀_eq]
      exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hi₀_ne
    intro h0
    have hc := congrArg (fun f => f.coeff i₀.1) h0
    simp only [F0, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
    have hsum_i : ∑ i : Fin (n + 1), (if i₀.1 = i.1 then (p i).coeff k else 0) = (p i₀).coeff k := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; rw [if_neg fun h => hne (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum_i] at hc
    exact hc_ne hc
  have hval_F0 : v.val (Polynomial.aeval x F0) < 1 := by
    have hdecomp : ∀ i : Fin (n + 1),
        v.val (Polynomial.aeval π (p i) - algebraMap ℂ E ((p i).coeff k) * π ^ k) ≤
          WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
      intro i
      rw [Polynomial.aeval_eq_sum_range]
      let S := Finset.range ((p i).natDegree + 1)
      have hdiff : (∑ m ∈ S, algebraMap ℂ E ((p i).coeff m) * π ^ m) -
          algebraMap ℂ E ((p i).coeff k) * π ^ k =
          ∑ m ∈ S.filter (fun m => k + 1 ≤ m), algebraMap ℂ E ((p i).coeff m) * π ^ m := by
        rw [← Finset.sum_filter_add_sum_filter_not S (fun m => k + 1 ≤ m)]
        have hlow : ∑ m ∈ S.filter (fun m => ¬ k + 1 ≤ m),
            algebraMap ℂ E ((p i).coeff m) * π ^ m =
            algebraMap ℂ E ((p i).coeff k) * π ^ k := by
          by_cases hkS : k ∈ S
          · rw [Finset.sum_eq_single k]
            · intro m hm hmk
              have hmlt : m < k := by have := (Finset.mem_filter.mp hm).2; omega
              simp [hlow_zero i m hmlt]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨hkS, by omega⟩) hnot
          · have hck0 : (p i).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
              (by simp only [S, Finset.mem_range] at hkS; omega)
            rw [hck0, map_zero, zero_mul]
            refine Finset.sum_eq_zero fun m hm => ?_
            have hmlt : m < k := by
              have h1 := (Finset.mem_filter.mp hm).1
              have h2 := (Finset.mem_filter.mp hm).2
              simp only [S, Finset.mem_range] at h1
              by_cases hmk : m = k
              · exact absurd (hmk ▸ Finset.mem_range.mpr h1) hkS
              · omega
            simp [hlow_zero i m hmlt]
        rw [hlow, add_sub_cancel_right]
      have hsum_eq : ∑ m ∈ Finset.range ((p i).natDegree + 1), (p i).coeff m • π ^ m =
          ∑ m ∈ S, algebraMap ℂ E ((p i).coeff m) * π ^ m := by
        refine Finset.sum_congr rfl fun m _ => by rw [Algebra.smul_def]
      rw [hsum_eq, hdiff]
      refine v.val.map_sum_le fun m hm => ?_
      have hmk : k + 1 ≤ m := (Finset.mem_filter.mp hm).2
      by_cases hcm : (p i).coeff m = 0
      · simp [hcm]
      · rw [map_mul, v.trivial_C _ hcm, one_mul, map_pow, hπ, ← WithZero.exp_nsmul, WithZero.exp_le_exp]
        simp only [nsmul_eq_mul, mul_neg, mul_one]
        omega
    have heq_mul : π ^ k * Polynomial.aeval x F0 =
        - ∑ i : Fin (n + 1),
          (Polynomial.aeval π (p i) - algebraMap ℂ E ((p i).coeff k) * π ^ k) * x ^ i.1 := by
      simp only [F0, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Finset.mul_sum]
      have hsub_sum : ∑ i : Fin (n + 1),
          (Polynomial.aeval π (p i) - algebraMap ℂ E ((p i).coeff k) * π ^ k) * x ^ i.1 =
          (∑ i : Fin (n + 1), Polynomial.aeval π (p i) * x ^ i.1) -
          ∑ i : Fin (n + 1), π ^ k * (algebraMap ℂ E ((p i).coeff k) * x ^ i.1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub_sum, hp_sum, zero_sub, neg_neg]
    have hle_lhs : v.val (π ^ k * Polynomial.aeval x F0) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
      rw [heq_mul, v.val.map_neg]
      refine v.val.map_sum_le fun i _ => ?_
      rw [map_mul, map_pow]
      calc
        v.val (Polynomial.aeval π (p i) - algebraMap ℂ E ((p i).coeff k) * π ^ k) * v.val x ^ i.1
            ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) * 1 :=
              mul_le_mul' (hdecomp i) (pow_le_one' hx i.1)
        _ = WithZero.exp (-((k + 1 : ℕ) : ℤ)) := mul_one _
    rw [map_mul, map_pow, hπ, ← WithZero.exp_nsmul] at hle_lhs
    by_contra hge
    push Not at hge
    have hmul_ge : WithZero.exp (-(k : ℤ)) ≤ WithZero.exp (k • (-1 : ℤ)) * v.val (Polynomial.aeval x F0) := by
      calc
        WithZero.exp (-(k : ℤ)) = WithZero.exp (k • (-1 : ℤ)) * 1 := by simp
        _ ≤ WithZero.exp (k • (-1 : ℤ)) * v.val (Polynomial.aeval x F0) := mul_le_mul' le_rfl hge
    have hbad := le_trans hmul_ge hle_lhs
    rw [WithZero.exp_le_exp] at hbad
    omega
  have hsplit := IsAlgClosed.splits F0
  rw [hsplit.eq_prod_roots, map_mul, Polynomial.aeval_C, map_multiset_prod,
    map_mul, map_multiset_prod, Multiset.map_map] at hval_F0
  have hlc_ne : F0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF0_ne
  rw [v.trivial_C _ hlc_ne, one_mul] at hval_F0
  by_contra hnone
  push Not at hnone
  have hprod_ge : 1 ≤ (F0.roots.map fun a => v.val (Polynomial.aeval x (Polynomial.X - Polynomial.C a))).prod := by
    refine Multiset.one_le_prod_of_one_le fun y hy => ?_
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hy
    simpa [map_sub] using hnone c
  have hmap_eq : Multiset.map (⇑v.val ∘ ⇑(Polynomial.aeval x))
      (Multiset.map (fun x => Polynomial.X - Polynomial.C x) F0.roots) =
      F0.roots.map fun a => v.val (Polynomial.aeval x (Polynomial.X - Polynomial.C a)) := by
    rw [Multiset.map_map]; rfl
  rw [hmap_eq] at hval_F0
  exact not_lt_of_ge hprod_ge hval_F0

/-- Every `CurveVal` on `ℂ(C)` has residue field `ℂ`: every element with `v x ≤ 1`
is uniquely congruent to a complex constant modulo `v < 1`. -/
lemma exists_unique_residue_C (C : AffineCurve r D) (v : CurveVal C.FuncField)
    (x : C.FuncField) (hx : v.val x ≤ 1) :
    ∃! c : ℂ, v.val (x - algebraMap ℂ C.FuncField c) < 1 := by
  have huniq : ∀ c₁ c₂ : ℂ,
      v.val (x - algebraMap ℂ C.FuncField c₁) < 1 →
      v.val (x - algebraMap ℂ C.FuncField c₂) < 1 → c₁ = c₂ := by
    intro c₁ c₂ h1 h2
    by_contra hne
    have hsub : algebraMap ℂ C.FuncField (c₂ - c₁) =
        (x - algebraMap ℂ C.FuncField c₁) - (x - algebraMap ℂ C.FuncField c₂) := by
      rw [map_sub]; ring
    have hlt : v.val (algebraMap ℂ C.FuncField (c₂ - c₁)) < 1 := by
      rw [hsub, sub_eq_add_neg]
      refine lt_of_le_of_lt (v.val.map_add _ _) ?_
      rw [v.val.map_neg]
      exact max_lt h1 h2
    rw [v.trivial_C (c₂ - c₁) (sub_ne_zero.mpr (Ne.symm hne))] at hlt
    exact lt_irrefl 1 hlt
  obtain ⟨π, hπ⟩ := v.surj_int (-1)
  obtain ⟨a, ha_nc⟩ := C.exists_nonconst
  have ha_deg : (MvPolynomial.X a : MvPolynomial (Fin r) ℂ).totalDegree ≤ 1 := by
    simp [MvPolynomial.totalDegree_X]
  obtain ⟨hfin_a, _⟩ := C.finrank_le (MvPolynomial.X a) ha_deg ha_nc
  have hx_alg := isAlgebraic_adjoin_of_finite_simple (E := C.FuncField)
    (g := C.toFunc (MvPolynomial.X a)) (π := π) (x := x) hfin_a
    (transcendental_of_val_lt_one v hπ)
  obtain ⟨n, p, hp_ne, hp_sum⟩ := clear_adjoin_simple_rel hx_alg
  obtain ⟨c, hc⟩ := exists_residue_of_bivariate_rel v hπ hx p hp_ne hp_sum
  exact ⟨c, hc, fun c' hc' => huniq c' c hc' hc⟩

end AffineCurve

/-! ### 4. Representation of an Ordered Word on an Affine Curve -/

/-- A representation of an `OrderedWord b L` by nonconstant affine polynomials on an
`AffineCurve r D` satisfying all transfer equations (1) modulo `C.P`. -/
structure CurveWordRep {r D b L : ℕ} (C : AffineCurve r D) (W : OrderedWord b L) where
  poly : ∀ (t : Fin (L + 1)), Fin (W.w t) → MvPolynomial (Fin r) ℂ
  deg_le : ∀ t i, (poly t i).totalDegree ≤ 1
  nonconst : ∀ t i (c : ℂ), Ideal.Quotient.mk C.P (poly t i) ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c)
  transfer_eq : ∀ (t : Fin L) (i : Fin (W.w t.castSucc)),
    U (W.e t.castSucc i) (Ideal.Quotient.mk C.P (poly t.castSucc i)) =
      ∏ j : Fin (W.w t.succ), (Ideal.Quotient.mk C.P (poly t.succ j)) ^ W.m t i j

namespace CurveWordRep

variable {r D b L : ℕ} {C : AffineCurve r D} {W : OrderedWord b L}

/-- The prime function `P_{t,i}` in the function field `ℂ(C)`. -/
noncomputable def func (R : CurveWordRep C W) (t : Fin (L + 1)) (i : Fin (W.w t)) : C.FuncField :=
  C.toFunc (R.poly t i)

lemma func_ne_zero (R : CurveWordRep C W) (t : Fin (L + 1)) (i : Fin (W.w t)) :
    R.func t i ≠ 0 := by
  intro h0
  have hq : Ideal.Quotient.mk C.P (R.poly t i) = 0 :=
    IsFractionRing.injective C.CoordRing C.FuncField (by simpa [func, AffineCurve.toFunc] using h0)
  exact R.nonconst t i 0 (by simpa using hq)

lemma transfer_eq_func (R : CurveWordRep C W) (t : Fin L) (i : Fin (W.w t.castSucc)) :
    U (W.e t.castSucc i) (R.func t.castSucc i) =
      ∏ j : Fin (W.w t.succ), (R.func t.succ j) ^ W.m t i j := by
  have h := congrArg (algebraMap C.CoordRing C.FuncField) (R.transfer_eq t i)
  have hU : algebraMap C.CoordRing C.FuncField
      (U (W.e t.castSucc i) (Ideal.Quotient.mk C.P (R.poly t.castSucc i))) =
      U (W.e t.castSucc i) (R.func t.castSucc i) := by
    simp [U, func, AffineCurve.toFunc, map_sum, map_pow]
  rw [hU] at h
  simpa [func, AffineCurve.toFunc, map_prod, map_pow] using h

/-- Exactness (§4): every discrete valuation `v` of `ℂ(C)` trivial on `ℂ` has rowwise
pole-order equality at every transition of `W`. -/
def IsExact (R : CurveWordRep C W) : Prop :=
  ∀ (v : CurveVal C.FuncField) (t : Fin L) (i : Fin (W.w t.castSucc)),
    W.e t.castSucc i * v.poleOrder (R.func t.castSucc i) =
      ∑ j : Fin (W.w t.succ), W.m t i j * v.poleOrder (R.func t.succ j)

/-- A point `x : Fin r → ℂ` on `V(C.P)` matches a rough realization `s` of `W`. -/
def MatchesRealization (R : CurveWordRep C W) {X : ℕ} (x : Fin r → ℂ)
    (s : Realization X b L W) : Prop :=
  x ∈ MvPolynomial.zeroLocus ℂ C.P ∧
  ∀ t i, MvPolynomial.eval x (R.poly t i) = (s.P t i : ℂ)

/-- An integer point `z : Fin r → ℤ` whose complex cast lies on `V(C.P)` and matches `s`. -/
def MatchesIntRealization (R : CurveWordRep C W) {X : ℕ} (z : Fin r → ℤ)
    (s : Realization X b L W) : Prop :=
  R.MatchesRealization (fun a => (z a : ℂ)) s

end CurveWordRep

end Research410.CP238
