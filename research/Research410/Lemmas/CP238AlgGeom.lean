import Mathlib
import Research410.Lemmas.CP238Transfers
import Research410.Lemmas.CP238WeightedLen
import Research410.Lemmas.CP238Rank
import Research410.Lemmas.CP238CurveDef

/-!
# CP238 §3 (Part 2). Algebraic degree and projection

Formalizes the algebraic degree theory used in `SUPERPOLYNOMIAL.md`.
- §1–2: Multivariate polynomial combinatorics, finitely generated graded modules over
  `ℂ[X_0, ..., X_{m-1}]`, Hilbert polynomial existence, and graded prime filtrations.
- §3: Projective homogenization, Krull/transcendence dimension, graded Noether normalization,
  Hilbert-polynomial degree, Hypersurface Section Inequality (Bézout step), and AG1–AG4.

The discrete valuations and their extensions are developed separately.
-/

open scoped Multiplicative

namespace Research410.CP238

/-! ### Section 1: Polynomial Degree Spaces and Linear Avoidance over `ℂ` -/

section PolyCombinatorics

/-- Stars-and-bars count: tuples `d : Fin r → ℕ` with `∑ i, d i ≤ b` have cardinality
`Nat.choose (r + b) b`. -/
lemma card_fin_sum_le (r b : ℕ) :
    ((Finset.univ : Finset (Fin r → Fin (b + 1))).filter
      fun d => ∑ i : Fin r, (d i).1 ≤ b).card = Nat.choose (r + b) b := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    let S := (Finset.univ : Finset (Fin (r + 1) → Fin (b + 1))).filter
      fun d => ∑ i : Fin (r + 1), (d i).1 ≤ b
    let fib (k : Fin (b + 1)) := S.filter fun d => d 0 = k
    have hcard_fib : ∀ k : Fin (b + 1), (fib k).card = Nat.choose (r + (b - k.1)) (b - k.1) := by
      intro k
      let T := (Finset.univ : Finset (Fin r → Fin (b - k.1 + 1))).filter
        fun d' => ∑ i : Fin r, (d' i).1 ≤ b - k.1
      rw [← ih (b - k.1)]
      refine Finset.card_bij
        (fun d hd => fun i : Fin r =>
          ⟨(d i.succ).1, by
            have hdS := (Finset.mem_filter.mp hd).1
            have hdk := (Finset.mem_filter.mp hd).2
            have hsum := (Finset.mem_filter.mp hdS).2
            rw [Fin.sum_univ_succ, hdk] at hsum
            have hi : (d i.succ).1 ≤ ∑ j : Fin r, (d j.succ).1 :=
              Finset.single_le_sum (f := fun j : Fin r => (d j.succ).1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega⟩)
        ?_ ?_ ?_
      · intro d hd
        have hdS := (Finset.mem_filter.mp hd).1
        have hdk := (Finset.mem_filter.mp hd).2
        have hsum := (Finset.mem_filter.mp hdS).2
        rw [Fin.sum_univ_succ, hdk] at hsum
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only; omega
      · intro d₁ hd₁ d₂ hd₂ heq
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [(Finset.mem_filter.mp hd₁).2, (Finset.mem_filter.mp hd₂).2]
        · have hj := congrFun heq j
          exact Fin.ext (congrArg (Fin.val : Fin (b - k.1 + 1) → ℕ) hj)
      · intro d' hd'
        have hsum' := (Finset.mem_filter.mp hd').2
        let d : Fin (r + 1) → Fin (b + 1) :=
          Fin.cons k (fun i => ⟨(d' i).1, by have := (d' i).2; omega⟩)
        refine ⟨d, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [Fin.sum_univ_succ]
          simp only [d, Fin.cons_zero, Fin.cons_succ]
          have : k.1 ≤ b := by omega
          omega
        · funext i; ext; simp [d]
    have hsum_eq : S.card = ∑ k : Fin (b + 1), (fib k).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun d : Fin (r + 1) → Fin (b + 1) => d 0)
        (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hsum_eq]
    calc
      ∑ k : Fin (b + 1), (fib k).card
          = ∑ k : Fin (b + 1), Nat.choose (r + (b - k.1)) (b - k.1) :=
            Finset.sum_congr rfl fun k _ => hcard_fib k
      _ = ∑ j ∈ Finset.range (b + 1), Nat.choose (r + j) j := by
            refine Finset.sum_bij (fun k _ => b - k.1) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro k _; exact Finset.mem_range.mpr (by omega)
            · intro k₁ _ k₂ _ h; ext; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨⟨b - j, by omega⟩, Finset.mem_univ _, by simp; omega⟩
      _ = Nat.choose (r + 1 + b) b := by
            clear ih hcard_fib hsum_eq fib S
            induction b with
            | zero => simp
            | succ b ihb =>
              rw [Finset.sum_range_succ, ihb]
              have h1 : r + 1 + (b + 1) = (r + 1 + b) + 1 := by omega
              have h2 : r + (b + 1) = r + 1 + b := by omega
              rw [h1, h2, Nat.choose_succ_succ, add_comm]

/-- Bijection between `Finsupp` exponents `d : Fin r →₀ ℕ` of total degree `≤ b` and bounded
tuples `Fin r → Fin (b + 1)` with sum `≤ b`. -/
lemma card_finsupp_deg_le (r b : ℕ) :
    ∃ (S : Finset (Fin r →₀ ℕ)),
      (∀ d, d ∈ S ↔ d.sum (fun _ n => n) ≤ b) ∧ S.card = Nat.choose (r + b) b := by
  let T := (Finset.univ : Finset (Fin r → Fin (b + 1))).filter
    fun d => ∑ i : Fin r, (d i).1 ≤ b
  let toF (d : Fin r → Fin (b + 1)) : Fin r →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (d i).1)
  have htoF_inj : Function.Injective toF := by
    intro d₁ d₂ h
    funext i
    ext
    have hi := congrArg (fun f : Fin r →₀ ℕ => f i) h
    simpa [toF] using hi
  have htoF_sum : ∀ d, (toF d).sum (fun _ n => n) = ∑ i : Fin r, (d i).1 := fun d => by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [toF]
  refine ⟨T.image toF, fun f => ?_, ?_⟩
  · constructor
    · intro hf
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hf
      rw [htoF_sum]
      exact (Finset.mem_filter.mp hd).2
    · intro hf
      have hf' : ∑ i : Fin r, f i ≤ b := by
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hf
      let d : Fin r → Fin (b + 1) := fun i =>
        ⟨f i, Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (f := fun j => f j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hf')⟩
      refine Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'⟩, ?_⟩
      ext i; simp [toF, d]
  · rw [Finset.card_image_of_injective _ htoF_inj]
    exact card_fin_sum_le r b

/-- Bijection between `Finsupp` exponents `d : Fin (r + 1) →₀ ℕ` of exact degree `n` and those
in `Fin r →₀ ℕ` of degree `≤ n`. -/
lemma card_finsupp_deg_eq (r n : ℕ) :
    ∃ (S : Finset (Fin (r + 1) →₀ ℕ)),
      (∀ d, d ∈ S ↔ d.sum (fun _ k => k) = n) ∧ S.card = Nat.choose (r + n) n := by
  obtain ⟨S₀, hS₀_mem, hS₀_card⟩ := card_finsupp_deg_le r n
  let lift (d : Fin r →₀ ℕ) : Fin (r + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.cons (n - ∑ i : Fin r, d i) (fun i => d i))
  have hlift_inj : Set.InjOn lift S₀ := by
    intro d₁ _ d₂ _ heq
    ext i
    have hi := congrArg (fun f : Fin (r + 1) →₀ ℕ => f i.succ) heq
    simpa [lift] using hi
  refine ⟨S₀.image lift, fun f => ?_, ?_⟩
  · constructor
    · intro hf
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hf
      have hd_le : ∑ i : Fin r, d i ≤ n := by
        have := (hS₀_mem d).mp hd
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
      simp only [lift, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero, Fin.cons_succ]
      omega
    · intro hf
      have hf' : ∑ i : Fin (r + 1), f i = n := by
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hf
      rw [Fin.sum_univ_succ] at hf'
      let d : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => f i.succ)
      have hd_mem : d ∈ S₀ := by
        rw [hS₀_mem, Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp only [d, Finsupp.equivFunOnFinite_symm_apply_apply]
        omega
      refine Finset.mem_image.mpr ⟨d, hd_mem, ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [lift, d, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero]
        omega
      · simp [lift, d]
  · rw [Finset.card_image_of_injOn hlift_inj, hS₀_card]

/-- The `ℂ`-submodule of polynomials in `MvPolynomial (Fin r) ℂ` of `totalDegree ≤ b`. -/
def totalDegreeLeSubmodule (r b : ℕ) : Submodule ℂ (MvPolynomial (Fin r) ℂ) where
  carrier := {p | p.totalDegree ≤ b}
  zero_mem' := by simp
  add_mem' {p q} hp hq := le_trans (MvPolynomial.totalDegree_add p q) (max_le hp hq)
  smul_mem' c p hp := le_trans (MvPolynomial.totalDegree_smul_le c p) hp

lemma mem_totalDegreeLeSubmodule {r b : ℕ} {p : MvPolynomial (Fin r) ℂ} :
    p ∈ totalDegreeLeSubmodule r b ↔ p.totalDegree ≤ b := Iff.rfl

lemma finrank_totalDegreeLeSubmodule (r b : ℕ) :
    Module.Finite ℂ (totalDegreeLeSubmodule r b) ∧
    Module.finrank ℂ (totalDegreeLeSubmodule r b) = Nat.choose (r + b) b := by
  classical
  obtain ⟨S, hS_mem, hS_card⟩ := card_finsupp_deg_le r b
  have hmem_mon : ∀ d : S, MvPolynomial.monomial d.1 (1 : ℂ) ∈ totalDegreeLeSubmodule r b := fun d => by
    rw [mem_totalDegreeLeSubmodule, MvPolynomial.totalDegree_monomial _ one_ne_zero]
    exact (hS_mem d.1).mp d.2
  let bas : Module.Basis S ℂ (totalDegreeLeSubmodule r b) :=
    Module.Basis.mk (v := fun d : S => ⟨MvPolynomial.monomial d.1 (1 : ℂ), hmem_mon d⟩)
      (by
        rw [Fintype.linearIndependent_iff]
        intro g hg d
        have h0 := congrArg (fun x => MvPolynomial.coeff d.1 x.1) hg
        simp only [ZeroMemClass.coe_zero, MvPolynomial.coeff_zero,
          AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one,
          mul_zero] at h0
        have hsum : ∑ x : S, (if x.1 = d.1 then g x else 0) = g d := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro x _ hne; exact if_neg (fun h => hne (Subtype.ext h))
          · intro h; exact absurd (Finset.mem_univ d) h
        rwa [hsum] at h0)
      (by
        rw [top_le_iff]
        ext ⟨p, hp⟩
        simp only [Submodule.mem_top, iff_true]
        have hsupp : p.support ⊆ S := fun d hd => (hS_mem d).mpr (le_trans (MvPolynomial.le_totalDegree hd) hp)
        have hp_eq : (⟨p, hp⟩ : totalDegreeLeSubmodule r b) =
            ∑ d ∈ S.attach, MvPolynomial.coeff d.1 p • ⟨MvPolynomial.monomial d.1 (1 : ℂ), hmem_mon d⟩ := by
          apply Subtype.ext
          change p = _
          rw [AddSubmonoidClass.coe_finsetSum]
          conv_lhs => rw [MvPolynomial.as_sum p]
          rw [Finset.sum_subset hsupp (fun d _ hnd => by
            rw [MvPolynomial.notMem_support_iff.mp hnd, MvPolynomial.monomial_zero])]
          rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp [MvPolynomial.smul_monomial]
        rw [hp_eq]
        exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩))
  refine ⟨Module.Finite.of_basis bas, ?_⟩
  rw [Module.finrank_eq_card_basis bas, Fintype.card_coe, hS_card]

lemma finsupp_weight_one_eq_sum {σ : Type*} (d : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) d = d.sum (fun _ k => k) := by
  simp [Finsupp.weight_apply]

lemma finrank_homogeneousSubmodule (r n : ℕ) :
    Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ n) ∧
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ n) = Nat.choose (r + n) n := by
  classical
  obtain ⟨S, hS_mem, hS_card⟩ := card_finsupp_deg_eq r n
  have hmem_mon : ∀ d : S, MvPolynomial.monomial d.1 (1 : ℂ) ∈
      MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ n := fun d => by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_monomial 1 ((hS_mem d.1).mp d.2)
  let bas : Module.Basis S ℂ (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ n) :=
    Module.Basis.mk (v := fun d : S => ⟨MvPolynomial.monomial d.1 (1 : ℂ), hmem_mon d⟩)
      (by
        rw [Fintype.linearIndependent_iff]
        intro g hg d
        have h0 := congrArg (fun x => MvPolynomial.coeff d.1 x.1) hg
        simp only [ZeroMemClass.coe_zero, MvPolynomial.coeff_zero,
          AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one,
          mul_zero] at h0
        have hsum : ∑ x : S, (if x.1 = d.1 then g x else 0) = g d := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro x _ hne; exact if_neg (fun h => hne (Subtype.ext h))
          · intro h; exact absurd (Finset.mem_univ d) h
        rwa [hsum] at h0)
      (by
        rw [top_le_iff]
        ext ⟨p, hp⟩
        simp only [Submodule.mem_top, iff_true]
        have hp_hom : p.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n p).mp hp
        have hsupp : p.support ⊆ S := fun d hd => by
          rw [hS_mem, ← finsupp_weight_one_eq_sum]
          exact hp_hom (MvPolynomial.mem_support_iff.mp hd)
        have hp_eq : (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ n) =
            ∑ d ∈ S.attach, MvPolynomial.coeff d.1 p • ⟨MvPolynomial.monomial d.1 (1 : ℂ), hmem_mon d⟩ := by
          apply Subtype.ext
          change p = _
          rw [AddSubmonoidClass.coe_finsetSum]
          conv_lhs => rw [MvPolynomial.as_sum p]
          rw [Finset.sum_subset hsupp (fun d _ hnd => by
            rw [MvPolynomial.notMem_support_iff.mp hnd, MvPolynomial.monomial_zero])]
          rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp [MvPolynomial.smul_monomial]
        rw [hp_eq]
        exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩))
  refine ⟨Module.Finite.of_basis bas, ?_⟩
  rw [Module.finrank_eq_card_basis bas, Fintype.card_coe, hS_card]

lemma homogeneousSubmodule_finite (m n : ℕ) :
    Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ n) := by
  cases m with
  | zero =>
    let e : (MvPolynomial.homogeneousSubmodule (Fin 0) ℂ n) →ₗ[ℂ] ℂ :=
      { toFun := fun p => MvPolynomial.coeff 0 p.1
        map_add' := fun _ _ => MvPolynomial.coeff_add _ _ _
        map_smul' := fun c p => by simp }
    have he_inj : Function.Injective e := by
      intro p q h
      apply Subtype.ext
      ext d
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd
      exact h
    exact Module.Finite.of_injective e he_inj
  | succ r => exact (finrank_homogeneousSubmodule r n).1

/-- Any set of polynomials of `totalDegree ≤ b` in `MvPolynomial (Fin r) ℂ` has a finite subset
of size at most `Nat.choose (r + b) b` generating the exact same ideal. -/
lemma exists_finset_span_eq_of_totalDegree_le {r b : ℕ}
    (T : Set (MvPolynomial (Fin r) ℂ)) (hT : ∀ f ∈ T, f.totalDegree ≤ b) :
    ∃ s : Finset (MvPolynomial (Fin r) ℂ),
      (s : Set (MvPolynomial (Fin r) ℂ)) ⊆ T ∧
      s.card ≤ Nat.choose (r + b) b ∧
      Ideal.span (s : Set (MvPolynomial (Fin r) ℂ)) = Ideal.span T := by
  classical
  have : Module.Finite ℂ (totalDegreeLeSubmodule r b) := (finrank_totalDegreeLeSubmodule r b).1
  obtain ⟨B, hBT, hBspan, hBli⟩ := exists_linearIndependent ℂ
    ({x : totalDegreeLeSubmodule r b | x.1 ∈ T})
  have hBfin : B.Finite := by
    by_contra hinf
    have : Infinite B := Set.infinite_coe_iff.mpr hinf
    have hlt : (Module.finrank ℂ (totalDegreeLeSubmodule r b) : Cardinal) < Cardinal.aleph0 :=
      Cardinal.natCast_lt_aleph0
    have hle : Cardinal.mk B ≤ Module.rank ℂ (totalDegreeLeSubmodule r b) :=
      hBli.cardinal_le_rank
    rw [← Module.finrank_eq_rank] at hle
    exact not_le_of_gt hlt (le_trans (Cardinal.aleph0_le_mk B) hle)
  let s : Finset (MvPolynomial (Fin r) ℂ) := hBfin.toFinset.image Subtype.val
  have hs_sub : (s : Set (MvPolynomial (Fin r) ℂ)) ⊆ T := by
    intro f hf
    simp only [s, Finset.coe_image, Set.mem_image] at hf
    obtain ⟨x, hx, rfl⟩ := hf
    exact hBT (hBfin.mem_toFinset.mp hx)
  have hs_card : s.card ≤ Nat.choose (r + b) b := by
    have : Fintype B := hBfin.fintype
    have hle : Fintype.card B ≤ Module.finrank ℂ (totalDegreeLeSubmodule r b) :=
      hBli.fintype_card_le_finrank
    rw [(finrank_totalDegreeLeSubmodule r b).2] at hle
    calc
      s.card ≤ hBfin.toFinset.card := Finset.card_image_le
      _ = Fintype.card B := by simp
      _ ≤ Nat.choose (r + b) b := hle
  refine ⟨s, hs_sub, hs_card, le_antisymm (Ideal.span_mono hs_sub) ?_⟩
  rw [Ideal.span_le]
  intro f hf
  have hxW : (⟨f, hT f hf⟩ : totalDegreeLeSubmodule r b) ∈ Submodule.span ℂ B := by
    rw [hBspan]
    exact Submodule.subset_span hf
  rw [Submodule.mem_span_set] at hxW
  obtain ⟨c, hc_supp, hc_sum⟩ := hxW
  have hf_eq : f = ∑ x ∈ c.support, MvPolynomial.C (c x) * x.1 := by
    have hval := congrArg Subtype.val hc_sum
    dsimp only at hval
    rw [← hval, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [hf_eq]
  refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
  simp only [s, Finset.coe_image, Set.mem_image]
  exact ⟨x, hBfin.mem_toFinset.mpr (hc_supp hx), rfl⟩

/-- Over an infinite field `ℂ`, a finite union of proper subspaces cannot cover a vector space. -/
lemma exists_notMem_biUnion_proper_subspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} (S : Finset ι) (U : ι → Submodule ℂ V) (hproper : ∀ i ∈ S, U i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ S, v ∉ U i := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨v, hv⟩ := ih (fun i hi => hproper i (Finset.mem_insert_of_mem hi))
    by_cases hva : v ∉ U a
    · exact ⟨v, fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hva
        · exact hv i hi'⟩
    · push Not at hva
      have hex_w : ∃ w : V, w ∉ U a := by
        by_contra h
        push Not at h
        exact hproper a (Finset.mem_insert_self a S) (eq_top_iff.mpr fun w _ => h w)
      obtain ⟨w, hw⟩ := hex_w
      have huniq : ∀ i ∈ S, ∀ c₁ c₂ : ℂ, v + c₁ • w ∈ U i → v + c₂ • w ∈ U i → c₁ = c₂ := by
        intro i hi c₁ c₂ h1 h2
        by_contra hne
        have hsub : (c₁ - c₂) • w ∈ U i := by
          have := (U i).sub_mem h1 h2
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have hw_mem : w ∈ U i := by
          have := (U i).smul_mem (c₁ - c₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have hv_mem : v ∈ U i := by
          have := (U i).sub_mem h1 ((U i).smul_mem c₁ hw_mem)
          simpa using this
        exact hv i hi hv_mem
      let bad : Finset ℂ := S.biUnion fun i =>
        if h : ∃ c : ℂ, v + c • w ∈ U i then {Classical.choose h} else ∅
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) bad)
      have hc0 : c ≠ 0 := fun h => hc (Finset.mem_insert.mpr (Or.inl h))
      have hc_bad : c ∉ bad := fun h => hc (Finset.mem_insert.mpr (Or.inr h))
      refine ⟨v + c • w, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · intro hmem
        have hcw : c • w ∈ U i := by
          have := (U i).sub_mem hmem hva; simpa using this
        have hw_mem : w ∈ U i := by
          have := (U i).smul_mem c⁻¹ hcw
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
        exact hw hw_mem
      · intro hmem
        apply hc_bad
        refine Finset.mem_biUnion.mpr ⟨i, hi', ?_⟩
        have hex : ∃ c' : ℂ, v + c' • w ∈ U i := ⟨c, hmem⟩
        rw [dif_pos hex, Finset.mem_singleton]
        exact huniq i hi' c (Classical.choose hex) hmem (Classical.choose_spec hex)

end PolyCombinatorics

/-! ### Section 2: Graded Modules over `MvPolynomial (Fin m) ℂ`, Hilbert Polynomials, and Prime Filtrations -/

section GradedHilbert

/-- An ideal `I` of `MvPolynomial (Fin m) ℂ` is homogeneous if every homogeneous component of
every element of `I` lies in `I`. -/
def IsHomogIdeal {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ)) : Prop :=
  ∀ f ∈ I, ∀ n : ℕ, MvPolynomial.homogeneousComponent n f ∈ I

lemma isHomogIdeal_bot (m : ℕ) : IsHomogIdeal (⊥ : Ideal (MvPolynomial (Fin m) ℂ)) := by
  intro f hf n
  rw [Ideal.mem_bot] at hf ⊢
  simp [hf]

lemma isHomogIdeal_top (m : ℕ) : IsHomogIdeal (⊤ : Ideal (MvPolynomial (Fin m) ℂ)) :=
  fun _ _ _ => Submodule.mem_top

lemma isHomogIdeal_sup {m : ℕ} {I J : Ideal (MvPolynomial (Fin m) ℂ)}
    (hI : IsHomogIdeal I) (hJ : IsHomogIdeal J) : IsHomogIdeal (I ⊔ J) := by
  intro f hf n
  rw [Submodule.mem_sup] at hf
  obtain ⟨a, ha, b, hb, rfl⟩ := hf
  rw [map_add]
  exact Submodule.add_mem_sup (hI a ha n) (hJ b hb n)

lemma homogeneousComponent_of_isHomogeneous {m n k : ℕ} {f : MvPolynomial (Fin m) ℂ}
    (hf : f.IsHomogeneous k) :
    MvPolynomial.homogeneousComponent n f = if k = n then f else 0 := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hkn : k = n
  · subst hkn
    rw [if_pos rfl]
    by_cases hd : d.degree = k
    · rw [if_pos hd]
    · rw [if_neg hd]; exact (hf.coeff_eq_zero hd).symm
  · rw [if_neg hkn, MvPolynomial.coeff_zero]
    split_ifs with hd
    · exact hf.coeff_eq_zero (by omega)
    · rfl

/-- Product formula for homogeneous components of `a * b` indexed by `Finset.range (n + 1)`. -/
lemma homogeneousComponent_mul {m : ℕ} (n : ℕ) (a b : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.homogeneousComponent n (a * b) =
      ∑ i ∈ Finset.range (n + 1),
        MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent (n - i) b := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  by_cases hd : d.degree = n
  · rw [if_pos hd, MvPolynomial.coeff_mul]
    simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_sum : ab.1.degree + ab.2.degree = n := by
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have := congrArg Finsupp.degree hadd
      rw [map_add] at this
      exact this.trans hd
    rw [Finset.sum_eq_single ab.1.degree]
    · have hsub : n - ab.1.degree = ab.2.degree := by omega
      simp [hsub]
    · intro i _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hd]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hhom : (MvPolynomial.homogeneousComponent i a *
        MvPolynomial.homogeneousComponent (n - i) b).IsHomogeneous n := by
      have := (MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous (n - i) b)
      rwa [Nat.add_sub_of_le hi_le] at this
    exact hhom.coeff_eq_zero hd

lemma isHomogIdeal_span {m : ℕ} (S : Set (MvPolynomial (Fin m) ℂ))
    (hS : ∀ f ∈ S, ∃ d, f.IsHomogeneous d) : IsHomogIdeal (Ideal.span S) := by
  intro f hf
  refine Submodule.span_induction (p := fun x _ => ∀ n, MvPolynomial.homogeneousComponent n x ∈ Ideal.span S)
    ?_ ?_ ?_ ?_ hf
  · intro x hx n
    obtain ⟨d, hd⟩ := hS x hx
    rw [homogeneousComponent_of_isHomogeneous hd]
    split_ifs
    · exact Ideal.subset_span hx
    · exact Ideal.zero_mem _
  · intro n; simp
  · intro x y _ _ hx hy n
    rw [map_add]
    exact Ideal.add_mem _ (hx n) (hy n)
  · intro a x _ hx n
    rw [smul_eq_mul, homogeneousComponent_mul]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx (n - i))

/-- The largest homogeneous ideal contained in an ideal `I` of `MvPolynomial (Fin m) ℂ`. -/
def homogCore {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ)) : Ideal (MvPolynomial (Fin m) ℂ) where
  carrier := {f | ∀ n : ℕ, MvPolynomial.homogeneousComponent n f ∈ I}
  zero_mem' n := by simp
  add_mem' {a b} ha hb n := by rw [map_add]; exact I.add_mem (ha n) (hb n)
  smul_mem' a b hb n := by
    rw [smul_eq_mul, homogeneousComponent_mul]
    exact I.sum_mem fun i _ => I.mul_mem_left _ (hb (n - i))

lemma homogCore_isHomog {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ)) :
    IsHomogIdeal (homogCore I) := by
  intro f hf n k
  rw [homogeneousComponent_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous n f)]
  split_ifs
  · exact hf n
  · exact I.zero_mem

lemma homogCore_le {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ)) : homogCore I ≤ I := by
  intro f hf
  rw [← MvPolynomial.sum_homogeneousComponent f]
  exact I.sum_mem fun k _ => hf k

lemma le_homogCore_of_isHomog {m : ℕ} {I J : Ideal (MvPolynomial (Fin m) ℂ)}
    (hI : IsHomogIdeal I) (hIJ : I ≤ J) : I ≤ homogCore J :=
  fun f hf n => hIJ (hI f hf n)

/-- If `P` is prime, then `homogCore P` is a homogeneous prime ideal. -/
lemma homogCore_isPrime {m : ℕ} {P : Ideal (MvPolynomial (Fin m) ℂ)} (hP : P.IsPrime) :
    (homogCore P).IsPrime := by
  classical
  refine ⟨fun htop => hP.ne_top (eq_top_iff.mpr (htop ▸ homogCore_le P)), fun {a b} hab => ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha, hb⟩
  have hex_a : ∃ i, MvPolynomial.homogeneousComponent i a ∉ P := by
    by_contra h; push Not at h; exact ha h
  have hex_b : ∃ j, MvPolynomial.homogeneousComponent j b ∉ P := by
    by_contra h; push Not at h; exact hb h
  let i := Nat.find hex_a
  let j := Nat.find hex_b
  have hi : MvPolynomial.homogeneousComponent i a ∉ P := Nat.find_spec hex_a
  have hj : MvPolynomial.homogeneousComponent j b ∉ P := Nat.find_spec hex_b
  have hi_lt : ∀ k < i, MvPolynomial.homogeneousComponent k a ∈ P := fun k hk =>
    by_contra (Nat.find_min hex_a hk)
  have hj_lt : ∀ k < j, MvPolynomial.homogeneousComponent k b ∈ P := fun k hk =>
    by_contra (Nat.find_min hex_b hk)
  have hprod_mem : MvPolynomial.homogeneousComponent (i + j) (a * b) ∈ P := hab (i + j)
  rw [homogeneousComponent_mul] at hprod_mem
  have hi_mem : i ∈ Finset.range (i + j + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hi_mem, Nat.add_sub_cancel_left] at hprod_mem
  have hrest : ∑ k ∈ (Finset.range (i + j + 1)).erase i,
      MvPolynomial.homogeneousComponent k a * MvPolynomial.homogeneousComponent (i + j - k) b ∈ P := by
    refine P.sum_mem fun k hk => ?_
    have hne : k ≠ i := (Finset.mem_erase.mp hk).1
    have hk_lt : k < i + j + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    by_cases h1 : k < i
    · exact P.mul_mem_right _ (hi_lt k h1)
    · have h2 : i + j - k < j := by omega
      exact P.mul_mem_left _ (hj_lt (i + j - k) h2)
  have hterm : MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j b ∈ P := by
    have := P.sub_mem hprod_mem hrest
    simpa using this
  rcases hP.mem_or_mem hterm with h1 | h2
  · exact hi h1
  · exact hj h2

/-- Every minimal prime of a homogeneous ideal is homogeneous. -/
lemma isHomogIdeal_of_mem_minimalPrimes {m : ℕ} {I P : Ideal (MvPolynomial (Fin m) ℂ)}
    (hI : IsHomogIdeal I) (hP : P ∈ I.minimalPrimes) : IsHomogIdeal P := by
  have hcore_prime : (homogCore P).IsPrime := homogCore_isPrime hP.1.1
  have hI_le : I ≤ homogCore P := le_homogCore_of_isHomog hI hP.1.2
  have heq : homogCore P = P := le_antisymm (homogCore_le P) (hP.2 ⟨hcore_prime, hI_le⟩ (homogCore_le P))
  rw [← heq]
  exact homogCore_isHomog P

/-- Unbundled finitely generated `ℕ`-graded module data over `MvPolynomial (Fin m) ℂ` on a carrier `M`. -/
structure GradedData (m : ℕ) (M : Type) [AddCommGroup M] [Module (MvPolynomial (Fin m) ℂ) M]
    [Module ℂ M] [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) M] where
  piece : ℕ → Submodule ℂ M
  fin_piece : ∀ n, Module.Finite ℂ (piece n)
  fg : Module.Finite (MvPolynomial (Fin m) ℂ) M
  smul_piece : ∀ {i j} {f : MvPolynomial (Fin m) ℂ} {x : M},
    f.IsHomogeneous i → x ∈ piece j → f • x ∈ piece (i + j)
  decomp : ∀ x : M, ∃ s : Finset ℕ, ∃ c : ℕ → M,
    (∀ n, c n ∈ piece n) ∧ x = ∑ n ∈ s, c n
  indep : ∀ (s : Finset ℕ) (c : ℕ → M),
    (∀ n ∈ s, c n ∈ piece n) → (∑ n ∈ s, c n = 0) → ∀ n ∈ s, c n = 0

namespace GradedData

variable {m : ℕ} {M : Type} [AddCommGroup M] [Module (MvPolynomial (Fin m) ℂ) M]
  [Module ℂ M] [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) M]

/-- The Hilbert function `n ↦ dim_ℂ M_n`. -/
noncomputable def hilbertFn (G : GradedData m M) (n : ℕ) : ℕ :=
  Module.finrank ℂ (G.piece n)

/-- Canonical homogeneous component projection `M → M_n`. -/
noncomputable def homComp (G : GradedData m M) (n : ℕ) (x : M) : M := by
  classical
  let s := Classical.choose (G.decomp x)
  let c := Classical.choose (Classical.choose_spec (G.decomp x))
  exact if n ∈ s then c n else 0

lemma homComp_mem (G : GradedData m M) (n : ℕ) (x : M) :
    G.homComp n x ∈ G.piece n := by
  classical
  unfold homComp
  dsimp only
  split_ifs
  · exact (Classical.choose_spec (Classical.choose_spec (G.decomp x))).1 n
  · exact (G.piece n).zero_mem

lemma homComp_unique (G : GradedData m M) {x : M}
    {s : Finset ℕ} {c : ℕ → M} (hc : ∀ n ∈ s, c n ∈ G.piece n)
    (hx : x = ∑ n ∈ s, c n) (k : ℕ) :
    G.homComp k x = if k ∈ s then c k else 0 := by
  classical
  let s' := Classical.choose (G.decomp x)
  let c' := Classical.choose (Classical.choose_spec (G.decomp x))
  have hspec := Classical.choose_spec (Classical.choose_spec (G.decomp x))
  let U := insert k (s ∪ s')
  let diff : ℕ → M := fun n => (if n ∈ s' then c' n else 0) - (if n ∈ s then c n else 0)
  have hdiff_mem : ∀ n ∈ U, diff n ∈ G.piece n := fun n _ => by
    refine (G.piece n).sub_mem ?_ ?_
    · split_ifs; exact hspec.1 n; exact (G.piece n).zero_mem
    · split_ifs with hn; exact hc n hn; exact (G.piece n).zero_mem
  have hsum_zero : ∑ n ∈ U, diff n = 0 := by
    have h1 : ∑ n ∈ U, (if n ∈ s' then c' n else 0) = x := by
      rw [← Finset.sum_filter, hspec.2]
      have hfilt : U.filter (· ∈ s') = s' := by
        ext n; simp only [Finset.mem_filter, U, Finset.mem_insert, Finset.mem_union]; tauto
      rw [hfilt]
    have h2 : ∑ n ∈ U, (if n ∈ s then c n else 0) = x := by
      rw [← Finset.sum_filter, hx]
      have hfilt : U.filter (· ∈ s) = s := by
        ext n; simp only [Finset.mem_filter, U, Finset.mem_insert, Finset.mem_union]; tauto
      rw [hfilt]
    dsimp [diff]
    rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  have hk := G.indep U diff hdiff_mem hsum_zero k (Finset.mem_insert_self k _)
  dsimp [diff] at hk
  exact sub_eq_zero.mp hk

lemma homComp_of_mem (G : GradedData m M) {n : ℕ} {x : M} (hx : x ∈ G.piece n)
    (k : ℕ) : G.homComp k x = if k = n then x else 0 := by
  have h := G.homComp_unique (s := {n}) (c := fun _ => x)
    (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hx) (Finset.sum_singleton _ _).symm k
  simpa using h

lemma sum_homComp (G : GradedData m M) (x : M) :
    ∃ s : Finset ℕ, x = ∑ n ∈ s, G.homComp n x := by
  obtain ⟨s, c, hc, hx⟩ := G.decomp x
  refine ⟨s, ?_⟩
  conv_lhs => rw [hx]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [G.homComp_unique (fun i _ => hc i) hx n, if_pos hn]

lemma homComp_add (G : GradedData m M) (n : ℕ) (a b : M) :
    G.homComp n (a + b) = G.homComp n a + G.homComp n b := by
  classical
  obtain ⟨sa, hsa⟩ := G.sum_homComp a
  obtain ⟨sb, hsb⟩ := G.sum_homComp b
  let U := sa ∪ sb
  have hab : a + b = ∑ k ∈ U, ((if k ∈ sa then G.homComp k a else 0) +
      (if k ∈ sb then G.homComp k b else 0)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    have h1 : U.filter (· ∈ sa) = sa := by ext k; simp [U]
    have h2 : U.filter (· ∈ sb) = sb := by ext k; simp [U]
    rw [h1, h2, ← hsa, ← hsb]
  rw [G.homComp_unique (s := U) (fun k _ => (G.piece k).add_mem
    (by split_ifs; exact G.homComp_mem k a; exact (G.piece k).zero_mem)
    (by split_ifs; exact G.homComp_mem k b; exact (G.piece k).zero_mem)) hab n]
  have hca : G.homComp n a = if n ∈ sa then G.homComp n a else 0 :=
    G.homComp_unique (fun k _ => G.homComp_mem k a) hsa n
  have hcb : G.homComp n b = if n ∈ sb then G.homComp n b else 0 :=
    G.homComp_unique (fun k _ => G.homComp_mem k b) hsb n
  by_cases h1 : n ∈ sa <;> by_cases h2 : n ∈ sb <;>
    simp [U, h1, h2] at hca hcb ⊢ <;> simp [hca, hcb]

lemma homComp_smul (G : GradedData m M) (n : ℕ) (f : MvPolynomial (Fin m) ℂ) (x : M) :
    G.homComp n (f • x) =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.homogeneousComponent i f • G.homComp (n - i) x := by
  classical
  obtain ⟨s, c, hc, hx⟩ := G.decomp x
  let d := f.totalDegree
  let S_deg := Finset.range (d + 1)
  have hf_sum : f = ∑ i ∈ S_deg, MvPolynomial.homogeneousComponent i f :=
    (MvPolynomial.sum_homogeneousComponent f).symm
  have hfx : f • x = ∑ k ∈ (S_deg ×ˢ s).image (fun p => p.1 + p.2),
      ∑ p ∈ (S_deg ×ˢ s).filter (fun p => p.1 + p.2 = k),
        MvPolynomial.homogeneousComponent p.1 f • c p.2 := by
    rw [Finset.sum_fiberwise_of_maps_to (s := S_deg ×ˢ s)
      (g := fun p : ℕ × ℕ => p.1 + p.2) (t := (S_deg ×ˢ s).image (fun p => p.1 + p.2))
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    rw [Finset.sum_product]
    conv_lhs => rw [hf_sum, hx]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.smul_sum]
  have hpiece : ∀ k ∈ (S_deg ×ˢ s).image (fun p => p.1 + p.2),
      (∑ p ∈ (S_deg ×ˢ s).filter (fun p => p.1 + p.2 = k),
        MvPolynomial.homogeneousComponent p.1 f • c p.2) ∈ G.piece k := by
    intro k _
    refine (G.piece k).sum_mem fun p hp => ?_
    have hsum := (Finset.mem_filter.mp hp).2
    rw [← hsum]
    exact G.smul_piece (MvPolynomial.homogeneousComponent_isHomogeneous p.1 f) (hc p.2)
  rw [G.homComp_unique hpiece hfx n]
  have hc_eq : ∀ j : ℕ, G.homComp j x = if j ∈ s then c j else 0 :=
    fun j => G.homComp_unique (fun i _ => hc i) hx j
  simp_rw [hc_eq]
  by_cases hn : n ∈ (S_deg ×ˢ s).image (fun p => p.1 + p.2)
  · rw [if_pos hn]
    have hbij : ∑ p ∈ (S_deg ×ˢ s).filter (fun p => p.1 + p.2 = n),
        MvPolynomial.homogeneousComponent p.1 f • c p.2 =
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i ∈ S_deg ∧ n - i ∈ s),
          MvPolynomial.homogeneousComponent i f • c (n - i) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hsum := (Finset.mem_filter.mp hp).2
        have hsub : n - p.1 = p.2 := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp1, hsub ▸ hp2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (by omega)
      · intro i hi
        have hi_r := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hi_S := (Finset.mem_filter.mp hi).2.1
        have hi_s := (Finset.mem_filter.mp hi).2.2
        exact ⟨(i, n - i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi_S, hi_s⟩, by omega⟩, rfl⟩
      · intro p hp
        have hsum := (Finset.mem_filter.mp hp).2
        have hsub : n - p.1 = p.2 := by omega
        rw [hsub]
    rw [hbij]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => i ∈ S_deg ∧ n - i ∈ s)]
    have hrest : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬ (i ∈ S_deg ∧ n - i ∈ s)),
        MvPolynomial.homogeneousComponent i f • (if n - i ∈ s then c (n - i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot := (Finset.mem_filter.mp hi).2
      by_cases hs2 : n - i ∈ s
      · have hiS : i ∉ S_deg := fun h1 => hnot ⟨h1, hs2⟩
        have hgt : f.totalDegree < i := by simp only [S_deg, Finset.mem_range] at hiS; omega
        rw [MvPolynomial.homogeneousComponent_eq_zero i f hgt, zero_smul]
      · rw [if_neg hs2, smul_zero]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos (Finset.mem_filter.mp hi).2.2]
  · rw [if_neg hn]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hs2 : n - i ∈ s
    · rw [if_pos hs2]
      have hiS : i ∉ S_deg := fun h1 =>
        hn (Finset.mem_image.mpr ⟨(i, n - i), Finset.mem_product.mpr ⟨h1, hs2⟩, by omega⟩)
      have hgt : f.totalDegree < i := by simp only [S_deg, Finset.mem_range] at hiS; omega
      rw [MvPolynomial.homogeneousComponent_eq_zero i f hgt, zero_smul]
    · rw [if_neg hs2, smul_zero]

/-- Quotient `MvPolynomial (Fin m) ℂ ⧸ I` by a homogeneous ideal `I` carries `GradedData m`. -/
noncomputable def ofHomogIdeal (I : Ideal (MvPolynomial (Fin m) ℂ)) (hI : IsHomogIdeal I) :
    GradedData m (MvPolynomial (Fin m) ℂ ⧸ I) where
  piece n := (MvPolynomial.homogeneousSubmodule (Fin m) ℂ n).map (Submodule.mkQ (I.restrictScalars ℂ))
  fin_piece n := by
    have := homogeneousSubmodule_finite m n
    exact Module.Finite.map _ _
  fg := ⟨{Ideal.Quotient.mk I 1}, by
      rw [Submodule.eq_top_iff']
      intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Finset.coe_singleton, Submodule.mem_span_singleton]
      exact ⟨f, by change Ideal.Quotient.mk I (f * 1) = Ideal.Quotient.mk I f; rw [mul_one]⟩⟩
  smul_piece {i j f x} hf hx := by
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hx
    refine Submodule.mem_map.mpr ⟨f * g, ?_, rfl⟩
    rw [MvPolynomial.mem_homogeneousSubmodule] at hg ⊢
    exact hf.mul hg
  decomp x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨Finset.range (f.totalDegree + 1),
      fun n => Ideal.Quotient.mk I (MvPolynomial.homogeneousComponent n f),
      fun n => Submodule.mem_map.mpr ⟨MvPolynomial.homogeneousComponent n f,
        MvPolynomial.homogeneousComponent_mem n f, rfl⟩, ?_⟩
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent]
  indep s c hc hsum n hn := by
    have hex : ∀ k ∈ s, ∃ g : MvPolynomial (Fin m) ℂ, g.IsHomogeneous k ∧ Ideal.Quotient.mk I g = c k :=
      fun k hk => by
        obtain ⟨g, hg, heq⟩ := Submodule.mem_map.mp (hc k hk)
        exact ⟨g, (MvPolynomial.mem_homogeneousSubmodule k g).mp hg, heq⟩
    choose g hg_hom hg_eq using hex
    let F : MvPolynomial (Fin m) ℂ := ∑ k ∈ s.attach, g k.1 k.2
    have hF_mem : F ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      calc
        ∑ k ∈ s.attach, Ideal.Quotient.mk I (g k.1 k.2)
            = ∑ k ∈ s.attach, c k.1 := Finset.sum_congr rfl fun k _ => hg_eq k.1 k.2
        _ = ∑ k ∈ s, c k := Finset.sum_attach s c
        _ = 0 := hsum
    have hcomp_n : MvPolynomial.homogeneousComponent n F = g n hn := by
      simp only [F, map_sum]
      rw [Finset.sum_eq_single (⟨n, hn⟩ : s)]
      · exact MvPolynomial.homogeneousComponent_eq_self (hg_hom n hn)
      · intro k _ hne
        have hkn : k.1 ≠ n := fun h => hne (Subtype.ext h)
        rw [homogeneousComponent_of_isHomogeneous (hg_hom k.1 k.2), if_neg hkn]
      · intro h; exact absurd (Finset.mem_attach s ⟨n, hn⟩) h
    have hgn : g n hn ∈ I := hcomp_n ▸ hI F hF_mem n
    rw [← hg_eq n hn, Ideal.Quotient.eq_zero_iff_mem]
    exact hgn

/-- A submodule `N` of `M` is homogeneous if `x ∈ N → ∀ n, G.homComp n x ∈ N`. -/
def IsHomogSubmod (G : GradedData m M)
    (N : Submodule (MvPolynomial (Fin m) ℂ) M) : Prop :=
  ∀ x ∈ N, ∀ n : ℕ, G.homComp n x ∈ N

/-- A homogeneous submodule `N` inherits `GradedData m N`. -/
noncomputable def homogSubmod (G : GradedData m M)
    (N : Submodule (MvPolynomial (Fin m) ℂ) M) (hN : G.IsHomogSubmod N) :
    GradedData m N where
  piece n := (G.piece n).comap (N.restrictScalars ℂ).subtype
  fin_piece n := by
    have := G.fin_piece n
    let f : ((G.piece n).comap (N.restrictScalars ℂ).subtype) →ₗ[ℂ] G.piece n :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf : Function.Injective f := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : G.piece n => x.1) h))
    exact Module.Finite.of_injective f hf
  fg := by
    have := G.fg
    have : IsNoetherian (MvPolynomial (Fin m) ℂ) M :=
      isNoetherian_of_isNoetherianRing_of_finite (MvPolynomial (Fin m) ℂ) M
    exact Module.IsNoetherian.finite _ _
  smul_piece {i j f x} hf hx := G.smul_piece hf hx
  decomp x := by
    obtain ⟨s, hx⟩ := G.sum_homComp x.1
    refine ⟨s, fun n => ⟨G.homComp n x.1, hN x.1 x.2 n⟩, fun n => G.homComp_mem n x.1, ?_⟩
    apply Subtype.ext
    simpa [AddSubmonoidClass.coe_finsetSum] using hx
  indep s c hc hsum n hn := by
    apply Subtype.ext
    exact G.indep s (fun k => (c k).1) hc
      (by simpa [AddSubmonoidClass.coe_finsetSum] using congrArg Subtype.val hsum) n hn

/-- Quotient `M ⧸ N` by a homogeneous submodule `N` inherits `GradedData m (M ⧸ N)`. -/
noncomputable def homogQuot (G : GradedData m M)
    (N : Submodule (MvPolynomial (Fin m) ℂ) M) (hN : G.IsHomogSubmod N) :
    GradedData m (M ⧸ N) where
  piece n := (G.piece n).map (Submodule.mkQ (N.restrictScalars ℂ))
  fin_piece n := by
    have := G.fin_piece n
    exact Module.Finite.map _ _
  fg := by
    have := G.fg
    exact Module.Finite.of_surjective (Submodule.mkQ N) (Submodule.Quotient.mk_surjective N)
  smul_piece {i j f x} hf hx := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨f • y, G.smul_piece hf hy, rfl⟩
  decomp x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    obtain ⟨s, hy⟩ := G.sum_homComp y
    refine ⟨s, fun n => Submodule.Quotient.mk (G.homComp n y),
      fun n => Submodule.mem_map.mpr ⟨G.homComp n y, G.homComp_mem n y, rfl⟩, ?_⟩
    change Submodule.mkQ N y = ∑ n ∈ s, Submodule.mkQ N (G.homComp n y)
    rw [← map_sum, ← hy]
  indep s c hc hsum n hn := by
    have hex : ∀ k ∈ s, ∃ y : M, y ∈ G.piece k ∧ Submodule.Quotient.mk (p := N) y = c k :=
      fun k hk => Submodule.mem_map.mp (hc k hk)
    choose y hy_mem hy_eq using hex
    let Y : M := ∑ k ∈ s.attach, y k.1 k.2
    have hY_mem : Y ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change Submodule.mkQ N (∑ k ∈ s.attach, y k.1 k.2) = 0
      rw [map_sum]
      calc
        ∑ k ∈ s.attach, Submodule.mkQ N (y k.1 k.2)
            = ∑ k ∈ s.attach, c k.1 := Finset.sum_congr rfl fun k _ => hy_eq k.1 k.2
        _ = ∑ k ∈ s, c k := Finset.sum_attach s c
        _ = 0 := hsum
    have hcomp : G.homComp n Y = y n hn := by
      have hY_eq : Y = ∑ k ∈ s, (if hk : k ∈ s then y k hk else 0) := by
        dsimp [Y]
        rw [← Finset.sum_attach s]
        refine Finset.sum_congr rfl fun k _ => by simp [k.2]
      rw [G.homComp_unique (s := s) (c := fun k => if hk : k ∈ s then y k hk else 0)
        (fun k hk => by simp [hk, hy_mem k hk]) hY_eq n]
      simp [hn]
    have hyn : y n hn ∈ N := hcomp ▸ hN Y hY_mem n
    rw [← hy_eq n hn, Submodule.Quotient.mk_eq_zero]
    exact hyn

/-- Additivity of Hilbert functions along `0 → N → M → M/N → 0` for a homogeneous submodule `N`. -/
lemma hilbertFn_add_quot (G : GradedData m M)
    (N : Submodule (MvPolynomial (Fin m) ℂ) M) (hN : G.IsHomogSubmod N) (n : ℕ) :
    G.hilbertFn n = (G.homogSubmod N hN).hilbertFn n + (G.homogQuot N hN).hilbertFn n := by
  have := G.fin_piece n
  let f : G.piece n →ₗ[ℂ] (G.homogQuot N hN).piece n :=
    { toFun := fun x => ⟨Submodule.Quotient.mk x.1, Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf_surj
  have hker_eq : (LinearMap.ker f) ≃ₗ[ℂ] (G.homogSubmod N hN).piece n :=
    { toFun := fun x => ⟨⟨x.1.1, by
        have hx := LinearMap.mem_ker.mp x.2
        have h0 : Submodule.Quotient.mk (p := N) x.1.1 = 0 := congrArg Subtype.val hx
        exact (Submodule.Quotient.mk_eq_zero N).mp h0⟩, x.1.2⟩
      invFun := fun y => ⟨⟨y.1.1, y.2⟩, by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        exact (Submodule.Quotient.mk_eq_zero N).mpr y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker_eq.finrank_eq, add_comm] at hrk
  exact hrk.symm

/-- Wrapper type equipping an `MvPolynomial (Fin (m + 1)) ℂ`-module with the restricted
`MvPolynomial (Fin m) ℂ`-module structure along `MvPolynomial.rename Fin.castSucc`. -/
def RestrictLast (_m : ℕ) (N : Type) := N

instance restrictLast_addCommGroup {N : Type} [AddCommGroup N] : AddCommGroup (RestrictLast m N) :=
  inferInstanceAs (AddCommGroup N)

instance restrictLast_moduleC {N : Type} [AddCommGroup N] [Module ℂ N] : Module ℂ (RestrictLast m N) :=
  inferInstanceAs (Module ℂ N)

noncomputable instance restrictLast_moduleS {N : Type} [AddCommGroup N]
    [Module (MvPolynomial (Fin (m + 1)) ℂ) N] :
    Module (MvPolynomial (Fin m) ℂ) (RestrictLast m N) :=
  Module.compHom N (MvPolynomial.rename (R := ℂ) Fin.castSucc).toRingHom

instance restrictLast_isScalarTower {N : Type} [AddCommGroup N]
    [Module (MvPolynomial (Fin (m + 1)) ℂ) N] [Module ℂ N]
    [IsScalarTower ℂ (MvPolynomial (Fin (m + 1)) ℂ) N] :
    IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) (RestrictLast m N) where
  smul_assoc c f x := by
    let y : N := x
    show (MvPolynomial.rename (R := ℂ) Fin.castSucc (c • f)) • y =
      c • ((MvPolynomial.rename (R := ℂ) Fin.castSucc f) • y)
    rw [map_smul, smul_assoc]

/-- Restrict `GradedData (m + 1) N` annihilated by `X (Fin.last m)` to `GradedData m (RestrictLast m N)`
with the exact same Hilbert function. -/
noncomputable def restrictLast {N : Type} [AddCommGroup N]
    [Module (MvPolynomial (Fin (m + 1)) ℂ) N] [Module ℂ N]
    [IsScalarTower ℂ (MvPolynomial (Fin (m + 1)) ℂ) N]
    (G : GradedData (m + 1) N)
    (hann : ∀ x : N, (MvPolynomial.X (R := ℂ) (Fin.last m)) • x = 0) :
    GradedData m (RestrictLast m N) := by
  let ι : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
    MvPolynomial.rename Fin.castSucc
  let f0 : Fin (m + 1) → MvPolynomial (Fin m) ℂ :=
    fun i => if h : i.1 < m then MvPolynomial.X ⟨i.1, h⟩ else 0
  let π : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    MvPolynomial.aeval f0
  have hsmul_eq : ∀ (f : MvPolynomial (Fin (m + 1)) ℂ) (x : N),
      f • x = (ι (π f)) • x := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      intro x
      simp [ι, π, MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      intro x
      rw [add_smul, map_add, map_add, add_smul, hp, hq]
    | mul_X p i hp =>
      intro x
      rw [map_mul, map_mul]
      by_cases hi : i.1 < m
      · have hi_eq : (⟨i.1, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
        simp only [π, ι, f0, MvPolynomial.aeval_X, hi, ↓reduceDIte, MvPolynomial.rename_X, hi_eq]
        rw [mul_comm, mul_smul, hp, mul_comm, mul_smul]
      · have hi_last : i = Fin.last m := Fin.ext (by simp; omega)
        subst hi_last
        simp only [π, f0, MvPolynomial.aeval_X, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
          map_zero, mul_zero, zero_smul]
        rw [mul_comm, mul_smul, hann]
  let eRL : N ≃ RestrictLast m N := Equiv.refl N
  have hfg : Module.Finite (MvPolynomial (Fin m) ℂ) (RestrictLast m N) := by
    obtain ⟨s, hs⟩ := G.fg
    refine ⟨s.map eRL.toEmbedding, ?_⟩
    rw [Submodule.eq_top_iff']
    intro x
    have hx : eRL.symm x ∈ Submodule.span (MvPolynomial (Fin (m + 1)) ℂ) (s : Set N) := by
      rw [hs]; exact Submodule.mem_top
    have hmem : ∀ y : N, y ∈ Submodule.span (MvPolynomial (Fin (m + 1)) ℂ) (s : Set N) →
        eRL y ∈ Submodule.span (MvPolynomial (Fin m) ℂ) ((s.map eRL.toEmbedding : Finset (RestrictLast m N)) : Set (RestrictLast m N)) := by
      intro y hy
      refine Submodule.span_induction
        (p := fun z _ => eRL z ∈ Submodule.span (MvPolynomial (Fin m) ℂ) ((s.map eRL.toEmbedding : Finset (RestrictLast m N)) : Set (RestrictLast m N)))
        (fun z hz => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨z, hz, rfl⟩)))
        (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun f z _ hz => by
          have hsm : eRL (f • z) = (π f) • (eRL z) := hsmul_eq f z
          rw [hsm]
          exact Submodule.smul_mem _ (π f) hz)
        hy
    exact hmem (eRL.symm x) hx
  exact
    { piece := G.piece
      fin_piece := G.fin_piece
      fg := hfg
      smul_piece := fun {i j f x} hf hx =>
        G.smul_piece (MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.castSucc) hf) hx
      decomp := G.decomp
      indep := G.indep }

private lemma restrictLast_hilbertFn {N : Type} [AddCommGroup N]
    [Module (MvPolynomial (Fin (m + 1)) ℂ) N] [Module ℂ N]
    [IsScalarTower ℂ (MvPolynomial (Fin (m + 1)) ℂ) N]
    (G : GradedData (m + 1) N)
    (hann : ∀ x : N, (MvPolynomial.X (R := ℂ) (Fin.last m)) • x = 0) (n : ℕ) :
    (G.restrictLast hann).hilbertFn n = G.hilbertFn n := by
  let e : (G.restrictLast hann).piece n ≃ₗ[ℂ] G.piece n :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq

/-- Finite-difference antiderivative for polynomials over `ℚ`: every `q : Polynomial ℚ`
is `P(X + 1) - P(X)` for some `P : Polynomial ℚ`. -/
lemma exists_poly_shift_sub_eq (q : Polynomial ℚ) :
    ∃ P : Polynomial ℚ, P.comp (Polynomial.X + 1) - P = q := by
  have hpow : ∀ d : ℕ, ∃ P : Polynomial ℚ, P.comp (Polynomial.X + 1) - P = Polynomial.X ^ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      have hbin : (Polynomial.X + 1 : Polynomial ℚ) ^ (d + 1) - Polynomial.X ^ (d + 1) =
          Polynomial.C ((d + 1 : ℕ) : ℚ) * Polynomial.X ^ d +
          ∑ k ∈ Finset.range d, Polynomial.C (((d + 1).choose k : ℕ) : ℚ) * Polynomial.X ^ k := by
        rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
        rw [add_comm]
        congr 1
        · rw [Nat.choose_succ_self_right, mul_comm]; simp
        · refine Finset.sum_congr rfl fun k _ => by rw [mul_comm]; simp
      choose R hR using fun k : Fin d => ih k.1 k.2
      let P_low : Polynomial ℚ := ∑ k : Fin d, Polynomial.C (((d + 1).choose k.1 : ℕ) : ℚ) * R k
      let P : Polynomial ℚ := Polynomial.C (((d + 1 : ℕ) : ℚ)⁻¹) * (Polynomial.X ^ (d + 1) - P_low)
      refine ⟨P, ?_⟩
      have hcomp_low : P_low.comp (Polynomial.X + 1) - P_low =
          ∑ k ∈ Finset.range d, Polynomial.C (((d + 1).choose k : ℕ) : ℚ) * Polynomial.X ^ k := by
        dsimp [P_low]
        rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, hR k]
      have hd_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      dsimp [P]
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, ← mul_sub]
      have hdiff : ((Polynomial.X + 1 : Polynomial ℚ) ^ (d + 1) - P_low.comp (Polynomial.X + 1)) -
          (Polynomial.X ^ (d + 1) - P_low) =
          Polynomial.C ((d + 1 : ℕ) : ℚ) * Polynomial.X ^ d := by
        have hre : ((Polynomial.X + 1 : Polynomial ℚ) ^ (d + 1) - P_low.comp (Polynomial.X + 1)) -
            (Polynomial.X ^ (d + 1) - P_low) =
            ((Polynomial.X + 1 : Polynomial ℚ) ^ (d + 1) - Polynomial.X ^ (d + 1)) -
            (P_low.comp (Polynomial.X + 1) - P_low) := by ring
        rw [hre, hbin, hcomp_low, add_sub_cancel_right]
      rw [hdiff, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul]
  choose P hP using hpow
  refine ⟨∑ k ∈ q.support, Polynomial.C (q.coeff k) * P k, ?_⟩
  rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
  conv_rhs => rw [q.as_sum_support]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, hP k, Polynomial.C_mul_X_pow_eq_monomial]

/-- If `f : ℕ → ℚ` has polynomial first differences for all `n ≥ N₁`, then `f` agrees with a
polynomial for all `n ≥ N₁`. -/
lemma exists_poly_of_first_diff {f : ℕ → ℚ} {q : Polynomial ℚ} {N₁ : ℕ}
    (hdiff : ∀ n ≥ N₁, f (n + 1) - f n = q.eval (n : ℚ)) :
    ∃ p : Polynomial ℚ, ∀ n ≥ N₁, f n = p.eval (n : ℚ) := by
  obtain ⟨P, hP⟩ := exists_poly_shift_sub_eq q
  let c : ℚ := f N₁ - P.eval (N₁ : ℚ)
  refine ⟨P + Polynomial.C c, fun n hn => ?_⟩
  have hconst : ∀ d : ℕ, f (N₁ + d) - P.eval ((N₁ + d : ℕ) : ℚ) = c := by
    intro d
    induction d with
    | zero => simp [c]
    | succ d ih =>
      have h1 := hdiff (N₁ + d) (by omega)
      have h2 := congrArg (Polynomial.eval ((N₁ + d : ℕ) : ℚ)) hP
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one] at h2
      have hcast : ((N₁ + d + 1 : ℕ) : ℚ) = ((N₁ + d : ℕ) : ℚ) + 1 := by push_cast; ring
      have hstep : N₁ + (d + 1) = N₁ + d + 1 := by omega
      rw [hstep, hcast]
      linarith
  have := hconst (n - N₁)
  rw [Nat.add_sub_cancel' hn] at this
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  linarith

/-- Uniqueness of a polynomial agreeing with `f : ℕ → ℚ` for all sufficiently large `n`. -/
lemma poly_eq_of_eventually_eval_eq {p q : Polynomial ℚ} {N : ℕ}
    (heq : ∀ n ≥ N, p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let d := (p - q).natDegree
  have hroots : ∀ n ∈ Finset.Ico N (N + d + 1), (n : ℚ) ∈ (p - q).roots := fun n hn => by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub,
      heq n (Finset.mem_Ico.mp hn).1, sub_self]
  have hcard : d + 1 ≤ (p - q).roots.card := by
    have hinj : Function.Injective (Nat.cast : ℕ → ℚ) := Nat.cast_injective
    have hsub_fin : ((Finset.Ico N (N + d + 1)).image (Nat.cast : ℕ → ℚ)).val ≤ (p - q).roots := by
      rw [Finset.val_le_iff_val_subset]
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
      exact hroots n hn
    calc
      d + 1 = (Finset.Ico N (N + d + 1)).card := by simp; omega
      _ = ((Finset.Ico N (N + d + 1)).image (Nat.cast : ℕ → ℚ)).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (p - q).roots.card := Multiset.card_le_card hsub_fin
  have hle := Polynomial.card_roots' (p - q)
  omega

/-- **Hilbert's Theorem:** Every finitely generated `ℕ`-graded module over `MvPolynomial (Fin m) ℂ`
has a unique Hilbert polynomial `p ∈ ℚ[X]` agreeing with `n ↦ dim_ℂ M_n` for all `n ≫ 0`. -/
theorem existsUnique_hilbertPoly (G : GradedData m M) :
    ∃! p : Polynomial ℚ, ∃ N₀ : ℕ, ∀ n ≥ N₀, (G.hilbertFn n : ℚ) = p.eval (n : ℚ) := by
  suffices hex : ∀ (m : ℕ) (M : Type) [AddCommGroup M] [Module (MvPolynomial (Fin m) ℂ) M]
      [Module ℂ M] [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) M] (G : GradedData m M),
      ∃ p : Polynomial ℚ, ∃ N₀ : ℕ, ∀ n ≥ N₀, (G.hilbertFn n : ℚ) = p.eval (n : ℚ) by
    obtain ⟨p, hp⟩ := hex m M G
    refine ⟨p, hp, fun q hq => ?_⟩
    obtain ⟨N₁, hN₁⟩ := hp
    obtain ⟨N₂, hN₂⟩ := hq
    exact poly_eq_of_eventually_eval_eq (N := max N₁ N₂) fun n hn =>
      (hN₂ n (le_trans (le_max_right _ _) hn)).symm.trans (hN₁ n (le_trans (le_max_left _ _) hn))
  intro m
  induction m with
  | zero =>
    intro M _ _ _ _ G
    obtain ⟨Gens, hGens⟩ := G.fg
    have hdeg_g : ∀ g : M, ∃ D : ℕ, ∀ n > D, G.homComp n g = 0 := fun g => by
      obtain ⟨s, c, hc, hg⟩ := G.decomp g
      refine ⟨s.sup id, fun n hn => ?_⟩
      rw [G.homComp_unique (fun i _ => hc i) hg n, if_neg]
      intro hmem
      have hle : n ≤ s.sup id := Finset.le_sup (f := id) hmem
      omega
    choose Dg hDg using hdeg_g
    let N₀ : ℕ := Gens.sup Dg + 1
    refine ⟨0, N₀, fun n hn => ?_⟩
    have hzero : G.piece n = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      have hx_span : x ∈ Submodule.span (MvPolynomial (Fin 0) ℂ) (Gens : Set M) := by
        rw [hGens]; exact Submodule.mem_top
      have hcomp_zero : ∀ y ∈ Submodule.span (MvPolynomial (Fin 0) ℂ) (Gens : Set M),
          G.homComp n y = 0 := by
        intro y hy
        refine Submodule.span_induction (p := fun z _ => G.homComp n z = 0) ?_ ?_ ?_ ?_ hy
        · intro g hg
          apply hDg g
          have hle : Dg g ≤ Gens.sup Dg := Finset.le_sup hg
          omega
        · rw [G.homComp_of_mem (G.piece 0).zero_mem]; split_ifs <;> rfl
        · intro a b _ _ ha hb
          rw [G.homComp_add, ha, hb, add_zero]
        · intro f y _ hy
          rw [G.homComp_smul]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i = 0
          · subst hi; simp [hy]
          · have hdeg0 : f.totalDegree = 0 := by
              rw [MvPolynomial.totalDegree_eq_zero_iff]
              intro d _ x; exact x.elim0
            rw [MvPolynomial.homogeneousComponent_eq_zero i f (by omega), zero_smul]
      have hx0 := hcomp_zero x hx_span
      rw [G.homComp_of_mem hx, if_pos rfl] at hx0
      exact hx0
    rw [hilbertFn, hzero]; simp
  | succ m ih =>
    intro M _ _ _ _ G
    let xL : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.X (Fin.last m)
    let Ksub : Submodule (MvPolynomial (Fin (m + 1)) ℂ) M :=
      { carrier := {v | xL • v = 0}
        add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [smul_add, ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun f v hv => by
          simp only [Set.mem_ofPred_eq] at hv ⊢
          rw [smul_comm, hv, smul_zero] }
    have hK_hom : G.IsHomogSubmod Ksub := by
      intro v hv n
      show xL • G.homComp n v = 0
      obtain ⟨s, hsv⟩ := G.sum_homComp v
      have h0 : xL • v = 0 := hv
      rw [hsv, Finset.smul_sum] at h0
      have hpiece : ∀ k ∈ s.image (· + 1),
          (if hk : k - 1 ∈ s then xL • G.homComp (k - 1) v else 0) ∈ G.piece k := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        simp only [Nat.add_sub_cancel, hj, ↓reduceDIte]
        have := G.smul_piece (MvPolynomial.isHomogeneous_X (R := ℂ) (Fin.last m)) (G.homComp_mem j v)
        rwa [add_comm 1 j] at this
      have hsum0 : ∑ k ∈ s.image (· + 1), (if hk : k - 1 ∈ s then xL • G.homComp (k - 1) v else 0) = 0 := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        convert h0 using 2 with j hj
        simp [hj]
      by_cases hn : n ∈ s
      · have hres := G.indep (s.image (· + 1)) _ hpiece hsum0 (n + 1) (Finset.mem_image_of_mem _ hn)
        simpa [hn] using hres
      · have hcomp0 : G.homComp n v = 0 := by
          rw [G.homComp_unique (fun k _ => G.homComp_mem k v) hsv n, if_neg hn]
        rw [hcomp0, smul_zero]
    let ImSub : Submodule (MvPolynomial (Fin (m + 1)) ℂ) M :=
      { carrier := {y | ∃ v : M, xL • v = y}
        add_mem' := fun {a b} ⟨v₁, h1⟩ ⟨v₂, h2⟩ => ⟨v₁ + v₂, by rw [smul_add, h1, h2]⟩
        zero_mem' := ⟨0, smul_zero _⟩
        smul_mem' := fun f y ⟨v, hv⟩ => ⟨f • v, by rw [smul_comm, hv]⟩ }
    have hIm_hom : G.IsHomogSubmod ImSub := by
      intro y ⟨v, hv⟩ n
      rw [← hv, G.homComp_smul]
      cases n with
      | zero =>
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
        rw [homogeneousComponent_of_isHomogeneous (MvPolynomial.isHomogeneous_X (R := ℂ) (Fin.last m)),
          if_neg (by omega), zero_smul]
        exact ⟨0, smul_zero _⟩
      | succ n =>
        refine ⟨G.homComp n v, ?_⟩
        rw [Finset.sum_eq_single 1]
        · rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X (R := ℂ) (Fin.last m))]
          simp [xL]
        · intro i _ hne
          rw [homogeneousComponent_of_isHomogeneous (MvPolynomial.isHomogeneous_X (R := ℂ) (Fin.last m)),
            if_neg hne.symm, zero_smul]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    let GK : GradedData m (RestrictLast m Ksub) :=
      (G.homogSubmod Ksub hK_hom).restrictLast (fun v => Subtype.ext v.2)
    let GC : GradedData m (RestrictLast m (M ⧸ ImSub)) :=
      (G.homogQuot ImSub hIm_hom).restrictLast (fun y => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective ImSub y
        change Submodule.Quotient.mk (p := ImSub) (xL • v) = 0
        exact (Submodule.Quotient.mk_eq_zero ImSub).mpr ⟨v, rfl⟩)
    obtain ⟨pK, NK, hpK⟩ := ih (RestrictLast m Ksub) GK
    obtain ⟨pC, NC, hpC⟩ := ih (RestrictLast m (M ⧸ ImSub)) GC
    have hdiff_nat : ∀ n : ℕ,
        (G.hilbertFn (n + 1) : ℚ) - (G.hilbertFn n : ℚ) =
          (GC.hilbertFn (n + 1) : ℚ) - (GK.hilbertFn n : ℚ) := by
      intro n
      have := G.fin_piece n
      let μ : G.piece n →ₗ[ℂ] G.piece (n + 1) :=
        { toFun := fun v => ⟨xL • v.1, by
            have := G.smul_piece (MvPolynomial.isHomogeneous_X (R := ℂ) (Fin.last m)) v.2
            rwa [add_comm 1 n] at this⟩
          map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
          map_smul' := fun c v => Subtype.ext (smul_comm _ _ _).symm }
      have hker_eq : LinearMap.ker μ ≃ₗ[ℂ] (G.homogSubmod Ksub hK_hom).piece n :=
        { toFun := fun v => ⟨⟨v.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp v.2)⟩, v.1.2⟩
          invFun := fun v => ⟨⟨v.1.1, v.2⟩, Subtype.ext v.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hrange_eq : LinearMap.range μ ≃ₗ[ℂ] (G.homogSubmod ImSub hIm_hom).piece (n + 1) :=
        { toFun := fun y =>
            ⟨⟨y.1.1, by obtain ⟨v, hv⟩ := y.2; exact ⟨v.1, congrArg Subtype.val hv⟩⟩, y.1.2⟩
          invFun := fun y => ⟨⟨y.1.1, y.2⟩, by
            obtain ⟨v, hv⟩ := y.1.2
            refine ⟨⟨G.homComp n v, G.homComp_mem n v⟩, Subtype.ext ?_⟩
            change xL • G.homComp n v = y.1.1
            have hcomp : G.homComp (n + 1) (xL • v) = xL • G.homComp n v := by
              rw [G.homComp_smul, Finset.sum_eq_single 1]
              · rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X (R := ℂ) (Fin.last m))]
                simp [xL]
              · intro i _ hne
                rw [homogeneousComponent_of_isHomogeneous (MvPolynomial.isHomogeneous_X (R := ℂ) (Fin.last m)),
                  if_neg hne.symm, zero_smul]
              · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
            have hy2 : (y.1 : M) ∈ G.piece (n + 1) := y.2
            rw [← hcomp, hv, G.homComp_of_mem hy2, if_pos rfl]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hrk1 : (G.homogSubmod ImSub hIm_hom).hilbertFn (n + 1) +
          (G.homogSubmod Ksub hK_hom).hilbertFn n = G.hilbertFn n := by
        have h := LinearMap.finrank_range_add_finrank_ker μ
        rw [hker_eq.finrank_eq, hrange_eq.finrank_eq] at h
        exact h
      have hrk2 := G.hilbertFn_add_quot ImSub hIm_hom (n + 1)
      have hGK_eq : GK.hilbertFn n = (G.homogSubmod Ksub hK_hom).hilbertFn n :=
        restrictLast_hilbertFn _ _ n
      have hGC_eq : GC.hilbertFn (n + 1) = (G.homogQuot ImSub hIm_hom).hilbertFn (n + 1) :=
        restrictLast_hilbertFn _ _ (n + 1)
      rw [← hGK_eq] at hrk1
      rw [← hGC_eq] at hrk2
      have hrk1q : ((G.homogSubmod ImSub hIm_hom).hilbertFn (n + 1) : ℚ) + (GK.hilbertFn n : ℚ) =
          (G.hilbertFn n : ℚ) := by exact_mod_cast hrk1
      have hrk2q : (G.hilbertFn (n + 1) : ℚ) =
          ((G.homogSubmod ImSub hIm_hom).hilbertFn (n + 1) : ℚ) + (GC.hilbertFn (n + 1) : ℚ) := by
        exact_mod_cast hrk2
      linarith
    obtain ⟨p, hp⟩ := exists_poly_of_first_diff
      (f := fun n => (G.hilbertFn n : ℚ))
      (q := pC.comp (Polynomial.X + 1) - pK)
      (N₁ := max NK NC) (fun n hn => by
        rw [hdiff_nat n, hpC (n + 1) (by omega), hpK n (le_trans (le_max_left _ _) hn)]
        simp [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add])
    exact ⟨p, max NK NC, hp⟩

/-- The Hilbert polynomial of `G : GradedData m M`. -/
noncomputable def hilbertPoly (G : GradedData m M) : Polynomial ℚ :=
  Classical.choose (G.existsUnique_hilbertPoly)

lemma hilbertPoly_spec (G : GradedData m M) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (G.hilbertFn n : ℚ) = (G.hilbertPoly).eval (n : ℚ) :=
  (Classical.choose_spec (G.existsUnique_hilbertPoly)).1

lemma hilbertPoly_eq_of_eventually (G : GradedData m M) (p : Polynomial ℚ)
    (h : ∃ N₀ : ℕ, ∀ n ≥ N₀, (G.hilbertFn n : ℚ) = p.eval (n : ℚ)) :
    G.hilbertPoly = p :=
  ((Classical.choose_spec (G.existsUnique_hilbertPoly)).2 p h).symm

/-- Single step of Hilbert-function additivity when quotienting `M ⧸ N` by `S • y`
for a homogeneous element `y ∈ G.piece a`. -/
private lemma hilbertFn_quot_step (G : GradedData m M)
    (N : Submodule (MvPolynomial (Fin m) ℂ) M) (hN : G.IsHomogSubmod N)
    {a : ℕ} {y : M} (hy_mem : y ∈ G.piece a)
    (ann : Ideal (MvPolynomial (Fin m) ℂ))
    (hann_iff : ∀ f, f ∈ ann ↔ f • (Submodule.Quotient.mk (p := N) y) = 0)
    (hann_hom : IsHomogIdeal ann)
    (hN'_hom : G.IsHomogSubmod (N ⊔ Submodule.span (MvPolynomial (Fin m) ℂ) {y}))
    (n : ℕ) :
    (G.homogQuot N hN).hilbertFn n =
      (if a ≤ n then (ofHomogIdeal ann hann_hom).hilbertFn (n - a) else 0) +
      (G.homogQuot (N ⊔ Submodule.span (MvPolynomial (Fin m) ℂ) {y}) hN'_hom).hilbertFn n := by
  let S := MvPolynomial (Fin m) ℂ
  let Q := G.homogQuot N hN
  let N' : Submodule S M := N ⊔ Submodule.span S {y}
  let q : M ⧸ N := Submodule.Quotient.mk y
  have hqa : q ∈ Q.piece a := Submodule.mem_map.mpr ⟨y, hy_mem, rfl⟩
  have := Q.fin_piece n
  let proj : Q.piece n →ₗ[ℂ] (G.homogQuot N' hN'_hom).piece n :=
    { toFun := fun z =>
        ⟨Submodule.mapQ N N' LinearMap.id le_sup_left z.1, by
          obtain ⟨x, hx, heq⟩ := Submodule.mem_map.mp z.2
          rw [← heq]
          exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun c z => Subtype.ext (by
        obtain ⟨x, _, hx⟩ := Submodule.mem_map.mp z.2
        change Submodule.mapQ N N' LinearMap.id le_sup_left (c • z.1) =
          c • Submodule.mapQ N N' LinearMap.id le_sup_left z.1
        rw [← hx]; rfl) }
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact ⟨⟨Submodule.Quotient.mk x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩⟩, rfl⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker proj
  rw [LinearMap.range_eq_top.mpr hproj_surj, finrank_top] at hrk
  change (G.homogQuot N' hN'_hom).hilbertFn n + Module.finrank ℂ (LinearMap.ker proj) = Q.hilbertFn n at hrk
  rw [← hrk, add_comm]
  congr 1
  by_cases hna : a ≤ n
  · rw [if_pos hna]
    let liftQ : (S ⧸ ann) →ₗ[S] (M ⧸ N) :=
      Submodule.liftQ ann (LinearMap.toSpanSingleton S (M ⧸ N) q)
        (fun f hf => LinearMap.mem_ker.mpr ((hann_iff f).mp hf))
    have hliftQ_mk : ∀ f : S, liftQ (Submodule.mkQ ann f) = f • q := fun _ => rfl
    let ψ : (ofHomogIdeal ann hann_hom).piece (n - a) →ₗ[ℂ] LinearMap.ker proj :=
      { toFun := fun w =>
          ⟨⟨liftQ w.1, by
              obtain ⟨f, hf, heq⟩ := Submodule.mem_map.mp w.2
              have hmk : w.1 = Submodule.mkQ ann f := heq.symm
              rw [hmk, hliftQ_mk]
              have hhom : f.IsHomogeneous (n - a) := (MvPolynomial.mem_homogeneousSubmodule (n - a) f).mp hf
              have := Q.smul_piece hhom hqa
              rwa [Nat.sub_add_cancel hna] at this⟩, by
            rw [LinearMap.mem_ker]
            obtain ⟨f, _, heq⟩ := Submodule.mem_map.mp w.2
            apply Subtype.ext
            change Submodule.mapQ N N' LinearMap.id le_sup_left (liftQ w.1) = 0
            have hmk : w.1 = Submodule.mkQ ann f := heq.symm
            rw [hmk, hliftQ_mk]
            change Submodule.Quotient.mk (p := N') (f • y) = 0
            exact (Submodule.Quotient.mk_eq_zero N').mpr
              (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨f, rfl⟩))⟩
        map_add' := fun _ _ => Subtype.ext (Subtype.ext (map_add liftQ _ _))
        map_smul' := fun c w => by
          apply Subtype.ext; apply Subtype.ext
          change liftQ (c • w.1) = c • liftQ w.1
          rw [show c • w.1 = (MvPolynomial.C c : S) • w.1 from by
            rw [← MvPolynomial.algebraMap_eq, algebraMap_smul],
            liftQ.map_smul, ← MvPolynomial.algebraMap_eq, algebraMap_smul] }
    have hψ_inj : Function.Injective ψ := by
      intro w₁ w₂ heq
      obtain ⟨f₁, _, hf₁⟩ := Submodule.mem_map.mp w₁.2
      obtain ⟨f₂, _, hf₂⟩ := Submodule.mem_map.mp w₂.2
      have hmk1 : w₁.1 = Submodule.mkQ ann f₁ := hf₁.symm
      have hmk2 : w₂.1 = Submodule.mkQ ann f₂ := hf₂.symm
      have hq_eq : f₁ • q = f₂ • q := by
        have h := congrArg (fun z => z.1.1) heq
        change liftQ w₁.1 = liftQ w₂.1 at h
        rwa [hmk1, hmk2, hliftQ_mk, hliftQ_mk] at h
      apply Subtype.ext
      rw [hmk1, hmk2]
      change Submodule.Quotient.mk (p := ann) f₁ = Submodule.Quotient.mk (p := ann) f₂
      rw [Submodule.Quotient.eq, hann_iff, sub_smul, hq_eq, sub_self]
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨⟨z, hz⟩, hker⟩
      obtain ⟨x, hx_piece, rfl⟩ := Submodule.mem_map.mp hz
      have hxN' : x ∈ N' := (Submodule.Quotient.mk_eq_zero N').mp (congrArg Subtype.val hker)
      rw [Submodule.mem_sup] at hxN'
      obtain ⟨u, hu, v, hv, hx_eq⟩ := hxN'
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨f, rfl⟩ := hv
      have hfy_comp : G.homComp n (f • y) = MvPolynomial.homogeneousComponent (n - a) f • y := by
        rw [G.homComp_smul, Finset.sum_eq_single (n - a)]
        · have hsub : n - (n - a) = a := by omega
          rw [hsub, G.homComp_of_mem hy_mem, if_pos rfl]
        · intro i hi hne
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub : n - i ≠ a := by omega
          rw [G.homComp_of_mem hy_mem, if_neg hsub, smul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have hx_decomp : x = G.homComp n u + MvPolynomial.homogeneousComponent (n - a) f • y := by
        have h1 : G.homComp n x = x := by rw [G.homComp_of_mem hx_piece, if_pos rfl]
        rw [← h1, ← hx_eq, G.homComp_add, hfy_comp]
      refine ⟨⟨Submodule.mkQ ann (MvPolynomial.homogeneousComponent (n - a) f),
        Submodule.mem_map.mpr ⟨_, MvPolynomial.homogeneousComponent_mem (n - a) f, rfl⟩⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change liftQ (Submodule.mkQ ann (MvPolynomial.homogeneousComponent (n - a) f)) =
        Submodule.Quotient.mk (p := N) x
      rw [hliftQ_mk, hx_decomp]
      change Submodule.Quotient.mk (p := N) (MvPolynomial.homogeneousComponent (n - a) f • y) =
        Submodule.Quotient.mk (p := N) (G.homComp n u + MvPolynomial.homogeneousComponent (n - a) f • y)
      rw [Submodule.Quotient.eq]
      have : MvPolynomial.homogeneousComponent (n - a) f • y -
          (G.homComp n u + MvPolynomial.homogeneousComponent (n - a) f • y) = -G.homComp n u := by abel
      rw [this]
      exact N.neg_mem (hN u hu n)
    exact (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq.symm
  · rw [if_neg hna]
    have hker0 : LinearMap.ker proj = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨z, hz⟩ hker
      rw [Submodule.mem_bot]
      obtain ⟨x, hx_piece, rfl⟩ := Submodule.mem_map.mp hz
      have hxN' : x ∈ N' := (Submodule.Quotient.mk_eq_zero N').mp (congrArg Subtype.val hker)
      rw [Submodule.mem_sup] at hxN'
      obtain ⟨u, hu, v, hv, hx_eq⟩ := hxN'
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨f, rfl⟩ := hv
      have hfy0 : G.homComp n (f • y) = 0 := by
        rw [G.homComp_smul]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [G.homComp_of_mem hy_mem, if_neg (by omega), smul_zero]
      have hx_eq_u : x = G.homComp n u := by
        have h1 : G.homComp n x = x := by rw [G.homComp_of_mem hx_piece, if_pos rfl]
        rw [← h1, ← hx_eq, G.homComp_add, hfy0, add_zero]
      apply Subtype.ext
      change Submodule.Quotient.mk (p := N) x = 0
      rw [Submodule.Quotient.mk_eq_zero, hx_eq_u]
      exact hN u hu n
    simp [hker0]

/-- **Graded Prime Filtration:** Every finitely generated graded module `G : GradedData m M`
has a finite list of pairs `(𝔓, a)` where each `𝔓` is a homogeneous prime ideal containing
`annihilator S M`, their product is contained in `annihilator S M` (so every minimal prime
of `annihilator S M` occurs in the list!), and `G.hilbertFn n` is the sum of the shifted
Hilbert functions of `S ⧸ 𝔓`. -/
theorem exists_graded_prime_filtration (G : GradedData m M) :
    ∃ (L : List ({P : Ideal (MvPolynomial (Fin m) ℂ) // P.IsPrime ∧ IsHomogIdeal P} × ℕ)),
      (∀ pa ∈ L, Module.annihilator (MvPolynomial (Fin m) ℂ) M ≤ pa.1.1) ∧
      ((L.map fun pa => pa.1.1).prod ≤ Module.annihilator (MvPolynomial (Fin m) ℂ) M) ∧
      (∀ n : ℕ, G.hilbertFn n =
        (L.map fun pa => if pa.2 ≤ n then (ofHomogIdeal pa.1.1 pa.1.2.2).hilbertFn (n - pa.2) else 0).sum) := by
  classical
  let S := MvPolynomial (Fin m) ℂ
  have := G.fg
  have : IsNoetherian S M := isNoetherian_of_isNoetherianRing_of_finite S M
  suffices hgen : ∀ (N : Submodule S M) (hN : G.IsHomogSubmod N),
      ∃ (L : List ({P : Ideal S // P.IsPrime ∧ IsHomogIdeal P} × ℕ)),
        (∀ pa ∈ L, Module.annihilator S (M ⧸ N) ≤ pa.1.1) ∧
        ((L.map fun pa => pa.1.1).prod ≤ Module.annihilator S (M ⧸ N)) ∧
        (∀ n : ℕ, (G.homogQuot N hN).hilbertFn n =
          (L.map fun pa => if pa.2 ≤ n then (ofHomogIdeal pa.1.1 pa.1.2.2).hilbertFn (n - pa.2) else 0).sum) by
    have hbot : G.IsHomogSubmod ⊥ := fun x hx n => by
      rw [Submodule.mem_bot] at hx ⊢; subst hx
      rw [G.homComp_of_mem (G.piece 0).zero_mem]; split_ifs <;> rfl
    obtain ⟨L, hle, hprod, hhilb⟩ := hgen ⊥ hbot
    have hbot_ann : Module.annihilator S (M ⧸ (⊥ : Submodule S M)) = Module.annihilator S M := by
      ext f
      simp only [Module.mem_annihilator]
      constructor
      · intro h x
        exact (Submodule.Quotient.mk_eq_zero _).mp (h (Submodule.Quotient.mk x))
      · intro h q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact (Submodule.Quotient.mk_eq_zero _).mpr (h x)
    refine ⟨L, by rwa [hbot_ann] at hle, by rwa [hbot_ann] at hprod, fun n => ?_⟩
    rw [← hhilb n]
    have heq : G.piece n ≃ₗ[ℂ] (G.homogQuot ⊥ hbot).piece n :=
      { toFun := fun x => ⟨Submodule.Quotient.mk x.1, Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨(Submodule.quotEquivOfEqBot ⊥ rfl) y.1, by
          obtain ⟨x, hx, heq⟩ := Submodule.mem_map.mp y.2
          rw [← heq]; exact hx⟩
        left_inv := fun _ => rfl
        right_inv := fun y => by
          obtain ⟨x, hx, heq⟩ := Submodule.mem_map.mp y.2
          apply Subtype.ext
          change Submodule.Quotient.mk ((Submodule.quotEquivOfEqBot ⊥ rfl) y.1) = y.1
          rw [← heq]; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact heq.finrank_eq
  intro N
  induction N using WellFoundedGT.induction with
  | ind N ih =>
    intro hN
    let Q := G.homogQuot N hN
    by_cases htop : N = ⊤
    · subst htop
      refine ⟨[], by simp, ?_, fun n => ?_⟩
      · intro f _; rw [Module.mem_annihilator]; intro q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact (Submodule.Quotient.mk_eq_zero _).mpr trivial
      · have h0 : Q.piece n = ⊥ := by
          rw [eq_bot_iff]; intro q _; rw [Submodule.mem_bot]
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          exact (Submodule.Quotient.mk_eq_zero _).mpr trivial
        simp [hilbertFn, Q, h0]
    · have hex_nz : ∃ (a : ℕ) (q : M ⧸ N), q ∈ Q.piece a ∧ q ≠ 0 := by
        have hex_x : ∃ x : M, x ∉ N := by
          by_contra h; push Not at h; exact htop (eq_top_iff.mpr fun x _ => h x)
        obtain ⟨x, hx⟩ := hex_x
        obtain ⟨s, hs⟩ := G.sum_homComp x
        have hex_n : ∃ n ∈ s, G.homComp n x ∉ N := by
          by_contra h; push Not at h
          exact hx (hs ▸ N.sum_mem h)
        obtain ⟨a, _, ha⟩ := hex_n
        refine ⟨a, Submodule.Quotient.mk (G.homComp a x),
          Submodule.mem_map.mpr ⟨G.homComp a x, G.homComp_mem a x, rfl⟩, ?_⟩
        exact fun h0 => ha ((Submodule.Quotient.mk_eq_zero N).mp h0)
      let annOf (q : M ⧸ N) : Ideal S :=
        { carrier := {f | f • q = 0}
          zero_mem' := zero_smul _ _
          add_mem' := fun {f g} hf hg => by simp only [Set.mem_ofPred_eq] at hf hg ⊢; rw [add_smul, hf, hg, add_zero]
          smul_mem' := fun f g hg => by simp only [Set.mem_ofPred_eq] at hg ⊢; rw [smul_eq_mul, mul_smul, hg, smul_zero] }
      have hann_hom : ∀ (a : ℕ) (q : M ⧸ N), q ∈ Q.piece a → IsHomogIdeal (annOf q) := by
        intro a q hq f hf k
        show MvPolynomial.homogeneousComponent k f • q = 0
        have h0 : f • q = 0 := hf
        have hcomp := Q.homComp_smul (k + a) f q
        have hzero : Q.homComp (k + a) 0 = 0 := by
          rw [Q.homComp_of_mem (Q.piece 0).zero_mem]; split_ifs <;> rfl
        rw [h0, hzero] at hcomp
        symm at hcomp
        rw [Finset.sum_eq_single k] at hcomp
        · rw [Nat.add_sub_cancel_left, Q.homComp_of_mem hq, if_pos rfl] at hcomp
          exact hcomp
        · intro i hi hne
          have hi_le : i ≤ k + a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub : k + a - i ≠ a := by omega
          rw [Q.homComp_of_mem hq, if_neg hsub, smul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      let cand : Set (Ideal S) := {I | ∃ (a : ℕ) (q : M ⧸ N), q ∈ Q.piece a ∧ q ≠ 0 ∧ I = annOf q}
      have hcand_ne : cand.Nonempty := by
        obtain ⟨a, q, hqa, hq0⟩ := hex_nz
        exact ⟨annOf q, a, q, hqa, hq0, rfl⟩
      obtain ⟨P, ⟨a, q, hqa, hq0, rfl⟩, hPmax⟩ :=
        set_has_maximal_iff_noetherian.mpr inferInstance cand hcand_ne
      have hP_hom : IsHomogIdeal (annOf q) := hann_hom a q hqa
      have hP_prime : (annOf q).IsPrime := by
        refine ⟨fun htopP => hq0 (by have : (1 : S) ∈ annOf q := htopP ▸ Submodule.mem_top; simpa [annOf] using this),
          fun {f g} hfg => ?_⟩
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hf, hg⟩
        have hex_f : ∃ i, MvPolynomial.homogeneousComponent i f ∉ annOf q := by
          by_contra h; push Not at h
          exact hf (by rw [← MvPolynomial.sum_homogeneousComponent f]; exact (annOf q).sum_mem fun k _ => h k)
        have hex_g : ∃ j, MvPolynomial.homogeneousComponent j g ∉ annOf q := by
          by_contra h; push Not at h
          exact hg (by rw [← MvPolynomial.sum_homogeneousComponent g]; exact (annOf q).sum_mem fun k _ => h k)
        let i := Nat.find hex_f
        let j := Nat.find hex_g
        have hi : MvPolynomial.homogeneousComponent i f ∉ annOf q := Nat.find_spec hex_f
        have hj : MvPolynomial.homogeneousComponent j g ∉ annOf q := Nat.find_spec hex_g
        have hi_lt : ∀ k < i, MvPolynomial.homogeneousComponent k f ∈ annOf q := fun k hk =>
          by_contra (Nat.find_min hex_f hk)
        have hj_lt : ∀ k < j, MvPolynomial.homogeneousComponent k g ∈ annOf q := fun k hk =>
          by_contra (Nat.find_min hex_g hk)
        have hcomp_mem : MvPolynomial.homogeneousComponent (i + j) (f * g) ∈ annOf q := hP_hom (f * g) hfg (i + j)
        rw [homogeneousComponent_mul, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : i < i + j + 1)),
          Nat.add_sub_cancel_left] at hcomp_mem
        have hrest : ∑ k ∈ (Finset.range (i + j + 1)).erase i,
            MvPolynomial.homogeneousComponent k f * MvPolynomial.homogeneousComponent (i + j - k) g ∈ annOf q := by
          refine (annOf q).sum_mem fun k hk => ?_
          have hne : k ≠ i := (Finset.mem_erase.mp hk).1
          have hk_lt : k < i + j + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
          by_cases h1 : k < i
          · exact (annOf q).mul_mem_right _ (hi_lt k h1)
          · exact (annOf q).mul_mem_left _ (hj_lt (i + j - k) (by omega))
        have hterm : MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g ∈ annOf q := by
          have := (annOf q).sub_mem hcomp_mem hrest; simpa using this
        let q' : M ⧸ N := MvPolynomial.homogeneousComponent j g • q
        have hq'_mem : q' ∈ Q.piece (j + a) :=
          Q.smul_piece (MvPolynomial.homogeneousComponent_isHomogeneous j g) hqa
        have hq'_ne : q' ≠ 0 := hj
        have hle : annOf q ≤ annOf q' := fun r hr => by
          show r • (MvPolynomial.homogeneousComponent j g • q) = 0
          rw [smul_comm, hr, smul_zero]
        have heq : annOf q = annOf q' := by
          by_contra hne
          exact hPmax (annOf q') ⟨j + a, q', hq'_mem, hq'_ne, rfl⟩ (lt_of_le_of_ne hle hne)
        have hfi_mem : MvPolynomial.homogeneousComponent i f ∈ annOf q' := by
          show MvPolynomial.homogeneousComponent i f • (MvPolynomial.homogeneousComponent j g • q) = 0
          rw [← mul_smul]; exact hterm
        exact hi (heq ▸ hfi_mem)
      obtain ⟨y, hy_mem, hy_eq⟩ := Submodule.mem_map.mp hqa
      let N' : Submodule S M := N ⊔ Submodule.span S {y}
      have hN_lt : N < N' := by
        refine lt_of_le_of_ne le_sup_left fun heq => hq0 ?_
        rw [← hy_eq]
        exact (Submodule.Quotient.mk_eq_zero N).mpr
          (heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton y)))
      have hN'_hom : G.IsHomogSubmod N' := by
        intro z hz n
        rw [Submodule.mem_sup] at hz
        obtain ⟨u, hu, v, hv, rfl⟩ := hz
        rw [Submodule.mem_span_singleton] at hv
        obtain ⟨f, rfl⟩ := hv
        rw [G.homComp_add]
        refine Submodule.add_mem_sup (hN u hu n) ?_
        rw [G.homComp_smul]
        by_cases hna : a ≤ n
        · rw [Finset.sum_eq_single (n - a)]
          · have hsub : n - (n - a) = a := by omega
            rw [hsub, G.homComp_of_mem hy_mem, if_pos rfl]
            exact Submodule.mem_span_singleton.mpr ⟨MvPolynomial.homogeneousComponent (n - a) f, rfl⟩
          · intro i hi hne
            have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hsub : n - i ≠ a := by omega
            rw [G.homComp_of_mem hy_mem, if_neg hsub, smul_zero]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · have h0 : ∑ i ∈ Finset.range (n + 1),
              MvPolynomial.homogeneousComponent i f • G.homComp (n - i) y = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [G.homComp_of_mem hy_mem, if_neg (by omega), smul_zero]
          rw [h0]
          exact Submodule.zero_mem _
      obtain ⟨L', hL'_le, hL'_prod, hL'_hilb⟩ := ih N' hN_lt hN'_hom
      refine ⟨(⟨annOf q, hP_prime, hP_hom⟩, a) :: L', ?_, ?_, ?_⟩
      · intro pa hpa
        rcases List.mem_cons.mp hpa with rfl | hpa'
        · intro f hf
          exact Module.mem_annihilator.mp hf q
        · refine le_trans ?_ (hL'_le pa hpa')
          intro f hf
          rw [Module.mem_annihilator] at hf ⊢
          intro q'
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N' q'
          exact (Submodule.Quotient.mk_eq_zero N').mpr
            (Submodule.mem_sup_left ((Submodule.Quotient.mk_eq_zero N).mp (hf (Submodule.Quotient.mk x))))
      · rw [List.map_cons, List.prod_cons, Ideal.mul_le]
        intro f hf g hg
        rw [Module.mem_annihilator]
        intro z
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N z
        have hgx : g • x ∈ N' :=
          (Submodule.Quotient.mk_eq_zero N').mp (Module.mem_annihilator.mp (hL'_prod hg) (Submodule.Quotient.mk x))
        rw [Submodule.mem_sup] at hgx
        obtain ⟨u, hu, v, hv, hgx_eq⟩ := hgx
        rw [Submodule.mem_span_singleton] at hv
        obtain ⟨r, rfl⟩ := hv
        have hfy : f • y ∈ N := by
          have : f • q = 0 := hf
          rw [← hy_eq] at this
          exact (Submodule.Quotient.mk_eq_zero N).mp this
        change Submodule.Quotient.mk (p := N) ((f * g) • x) = 0
        rw [Submodule.Quotient.mk_eq_zero, mul_smul, ← hgx_eq, smul_add]
        refine N.add_mem (N.smul_mem f hu) ?_
        rw [smul_comm]
        exact N.smul_mem r hfy
      · intro n
        rw [List.map_cons, List.sum_cons, ← hL'_hilb n]
        exact G.hilbertFn_quot_step N hN hy_mem (annOf q)
          (fun f => by
            have hy' : Submodule.Quotient.mk (p := N) y = q := hy_eq
            change f • q = 0 ↔ f • Submodule.Quotient.mk (p := N) y = 0
            rw [hy'])
          hP_hom hN'_hom n

end GradedData

end GradedHilbert

/-! ### Section 3: Projective Homogenization, Dimension, Graded Noether Normalization, and Degree -/

section HomogAndDim

/-- Dehomogenization `ℂ[Z_0, X_0, ..., X_{r-1}] →ₐ[ℂ] ℂ[X_0, ..., X_{r-1}]` setting `Z_0 ↦ 1`,
`X_i ↦ X_i`. -/
noncomputable def dehomog (r : ℕ) :
    MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
  MvPolynomial.aeval fun i : Fin (r + 1) =>
    if h : i.1 = 0 then (1 : MvPolynomial (Fin r) ℂ) else MvPolynomial.X ⟨i.1 - 1, by omega⟩

@[simp]
lemma dehomog_X_zero (r : ℕ) : dehomog r (MvPolynomial.X 0) = 1 := by
  simp [dehomog]

@[simp]
lemma dehomog_X_succ {r : ℕ} (i : Fin r) :
    dehomog r (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [dehomog]

@[simp]
lemma dehomog_rename_succ {r : ℕ} (f : MvPolynomial (Fin r) ℂ) :
    dehomog r (MvPolynomial.rename Fin.succ f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

lemma dehomog_surjective (r : ℕ) : Function.Surjective (dehomog r) :=
  fun f => ⟨MvPolynomial.rename Fin.succ f, dehomog_rename_succ f⟩

/-- Homogenize `f ∈ ℂ[X_0, ..., X_{r-1}]` to degree `d` using variable `0` (`Z_0`). -/
noncomputable def homogPoly {r : ℕ} (d : ℕ) (f : MvPolynomial (Fin r) ℂ) :
    MvPolynomial (Fin (r + 1)) ℂ :=
  ∑ k ∈ Finset.range (d + 1),
    (MvPolynomial.X 0 : MvPolynomial (Fin (r + 1)) ℂ) ^ (d - k) *
      MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent k f)

lemma homogPoly_isHomogeneous {r : ℕ} (d : ℕ) (f : MvPolynomial (Fin r) ℂ) :
    (homogPoly d f).IsHomogeneous d := by
  unfold homogPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : ((MvPolynomial.X 0 : MvPolynomial (Fin (r + 1)) ℂ) ^ (d - k)).IsHomogeneous (d - k) := by
    simpa using (MvPolynomial.isHomogeneous_X (R := ℂ) (0 : Fin (r + 1))).pow (d - k)
  have h2 : (MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent k f)).IsHomogeneous k :=
    MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.succ)
      (MvPolynomial.homogeneousComponent_isHomogeneous k f)
  have hmul := h1.mul h2
  rwa [Nat.sub_add_cancel hk_le] at hmul

lemma dehomog_homogPoly {r : ℕ} {d : ℕ} {f : MvPolynomial (Fin r) ℂ}
    (hdeg : f.totalDegree ≤ d) : dehomog r (homogPoly d f) = f := by
  unfold homogPoly
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      dehomog r ((MvPolynomial.X 0 : MvPolynomial (Fin (r + 1)) ℂ) ^ (d - k) *
        MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent k f)) =
      MvPolynomial.homogeneousComponent k f := fun k _ => by
    rw [map_mul, map_pow, dehomog_X_zero, one_pow, one_mul, dehomog_rename_succ]
  rw [Finset.sum_congr rfl hterm]
  have hsub : Finset.range (f.totalDegree + 1) ⊆ Finset.range (d + 1) :=
    Finset.range_mono (Nat.succ_le_succ hdeg)
  rw [← Finset.sum_subset hsub]
  · exact MvPolynomial.sum_homogeneousComponent f
  · intro k _ hnot
    have hlt : f.totalDegree < k := by rw [Finset.mem_range] at hnot; omega
    exact MvPolynomial.homogeneousComponent_eq_zero k f hlt

lemma homogPoly_add_eq_X_pow_mul {r : ℕ} {d₁ d₂ : ℕ} {f : MvPolynomial (Fin r) ℂ}
    (hdeg : f.totalDegree ≤ d₁) :
    homogPoly (d₁ + d₂) f = (MvPolynomial.X 0 : MvPolynomial (Fin (r + 1)) ℂ) ^ d₂ * homogPoly d₁ f := by
  unfold homogPoly
  rw [Finset.mul_sum]
  have hsub : Finset.range (d₁ + 1) ⊆ Finset.range (d₁ + d₂ + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_assoc, ← pow_add]
    congr 2; omega
  · intro k _ hnot
    have hlt : f.totalDegree < k := by rw [Finset.mem_range] at hnot; omega
    rw [MvPolynomial.homogeneousComponent_eq_zero k f hlt, map_zero, mul_zero]

private lemma finsupp_degree_eq_sum {ι : Type*} [Fintype ι] (e : ι →₀ ℕ) :
    e.degree = ∑ i : ι, e i := by
  change ∑ i ∈ e.support, e i = ∑ i : ι, e i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    Finsupp.notMem_support_iff.mp hi

/-- Any homogeneous polynomial `g` of degree `d` in `r + 1` variables is recovered by
homogenizing `dehomog r g` to degree `d`. -/
lemma homogPoly_dehomog_eq_self {r d : ℕ} {g : MvPolynomial (Fin (r + 1)) ℂ}
    (hg : g.IsHomogeneous d) : homogPoly d (dehomog r g) = g := by
  have hmon : ∀ (e : Fin (r + 1) →₀ ℕ) (c : ℂ), e.degree = d →
      homogPoly d (dehomog r (MvPolynomial.monomial e c)) = MvPolynomial.monomial e c := by
    intro e c he
    have he_sum : e 0 + ∑ i : Fin r, e i.succ = d := by
      rw [← Fin.sum_univ_succ, ← finsupp_degree_eq_sum]; exact he
    let e' : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => e i.succ)
    have hde : dehomog r (MvPolynomial.monomial e c) = MvPolynomial.monomial e' c := by
      rw [MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_succ]
      simp only [dehomog, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        map_pow, MvPolynomial.aeval_X, Fin.val_zero, ↓reduceDIte, one_pow, one_mul,
        Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel, Fin.eta]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      congr 1
    have he'_deg : e'.degree = ∑ i : Fin r, e i.succ := by
      rw [finsupp_degree_eq_sum]
      simp [e']
    have hhom_e' : (MvPolynomial.monomial e' c).IsHomogeneous e'.degree :=
      MvPolynomial.isHomogeneous_monomial c rfl
    rw [hde, homogPoly]
    have hle : e'.degree ≤ d := by omega
    rw [Finset.sum_eq_single e'.degree]
    · rw [homogeneousComponent_of_isHomogeneous hhom_e', if_pos rfl]
      have hsub : d - e'.degree = e 0 := by omega
      rw [hsub, MvPolynomial.monomial_eq, map_mul, MvPolynomial.rename_C,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      simp only [map_pow, MvPolynomial.rename_X, e', Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
      ring
    · intro k _ hne
      rw [homogeneousComponent_of_isHomogeneous hhom_e', if_neg hne.symm, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hadd_hp : ∀ p q : MvPolynomial (Fin r) ℂ, homogPoly d (p + q) = homogPoly d p + homogPoly d q := by
    intro p q; unfold homogPoly
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [map_add, map_add, mul_add]
  have hsum_hp : ∀ (s : Finset (Fin (r + 1) →₀ ℕ)) (f : (Fin (r + 1) →₀ ℕ) → MvPolynomial (Fin r) ℂ),
      homogPoly d (∑ i ∈ s, f i) = ∑ i ∈ s, homogPoly d (f i) := by
    intro s f
    classical
    induction s using Finset.induction with
    | empty => simp [homogPoly]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd_hp, ih]
  conv_lhs => rw [MvPolynomial.as_sum g]
  rw [map_sum, hsum_hp]
  conv_rhs => rw [MvPolynomial.as_sum g]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_deg : e.degree = d := by
    have := hg (MvPolynomial.mem_support_iff.mp he)
    rw [finsupp_degree_eq_sum]
    rw [finsupp_weight_one_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this
  exact hmon e (MvPolynomial.coeff e g) he_deg

lemma dehomog_totalDegree_le_of_isHomogeneous {r d : ℕ} {g : MvPolynomial (Fin (r + 1)) ℂ}
    (hg : g.IsHomogeneous d) : (dehomog r g).totalDegree ≤ d := by
  have hdeg : (dehomog r g).totalDegree ≤ g.totalDegree := by
    unfold dehomog
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
    have hprod : (∏ i : Fin (r + 1), (if h : i.1 = 0 then (1 : MvPolynomial (Fin r) ℂ)
        else MvPolynomial.X ⟨i.1 - 1, by omega⟩) ^ m i).totalDegree ≤ ∑ i : Fin (r + 1), m i := by
      refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      split_ifs <;> simp [MvPolynomial.totalDegree_X]
    refine le_trans hprod ?_
    rw [← Finsupp.sum_fintype m (fun _ n => n) (fun _ => rfl)]
    exact MvPolynomial.le_totalDegree hm
  exact le_trans hdeg hg.totalDegree_le

/-- Projective homogenization of an ideal `I ⊆ ℂ[X_0, ..., X_{r-1}]` in `ℂ[Z_0, X_0, ..., X_{r-1}]`:
the set of polynomials every homogeneous component of which dehomogenizes into `I`. -/
def homogIdeal {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ)) :
    Ideal (MvPolynomial (Fin (r + 1)) ℂ) where
  carrier := {g | ∀ k : ℕ, dehomog r (MvPolynomial.homogeneousComponent k g) ∈ I}
  zero_mem' k := by simp
  add_mem' {a b} ha hb k := by rw [map_add, map_add]; exact I.add_mem (ha k) (hb k)
  smul_mem' a b hb k := by
    rw [smul_eq_mul, homogeneousComponent_mul, map_sum]
    refine I.sum_mem fun i _ => ?_
    rw [map_mul]
    exact I.mul_mem_left _ (hb (k - i))

lemma homogIdeal_isHomog {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ)) :
    IsHomogIdeal (homogIdeal I) := by
  intro g hg k j
  rw [homogeneousComponent_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k g)]
  split_ifs
  · exact hg k
  · simp

lemma homogPoly_mem_homogIdeal_iff {r : ℕ} {I : Ideal (MvPolynomial (Fin r) ℂ)}
    {d : ℕ} {f : MvPolynomial (Fin r) ℂ} (hdeg : f.totalDegree ≤ d) :
    homogPoly d f ∈ homogIdeal I ↔ f ∈ I := by
  constructor
  · intro h
    have hd := h d
    rw [homogeneousComponent_of_isHomogeneous (homogPoly_isHomogeneous d f), if_pos rfl,
      dehomog_homogPoly hdeg] at hd
    exact hd
  · intro hf k
    rw [homogeneousComponent_of_isHomogeneous (homogPoly_isHomogeneous d f)]
    split_ifs with hdk
    · subst hdk; rwa [dehomog_homogPoly hdeg]
    · simp

lemma X_zero_notMem_homogIdeal {r : ℕ} {I : Ideal (MvPolynomial (Fin r) ℂ)} (hI : I ≠ ⊤) :
    (MvPolynomial.X 0 : MvPolynomial (Fin (r + 1)) ℂ) ∉ homogIdeal I := by
  intro h
  have h1 := h 1
  rw [homogeneousComponent_of_isHomogeneous (MvPolynomial.isHomogeneous_X (R := ℂ) (0 : Fin (r + 1))),
    if_pos rfl, dehomog_X_zero] at h1
  exact hI (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)

lemma homogIdeal_isPrime {r : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)} (hP : P.IsPrime) :
    (homogIdeal P).IsPrime := by
  classical
  refine ⟨fun htop => X_zero_notMem_homogIdeal hP.ne_top (htop ▸ Submodule.mem_top), fun {a b} hab => ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha, hb⟩
  have hex_a : ∃ i, dehomog r (MvPolynomial.homogeneousComponent i a) ∉ P := by
    by_contra h; push Not at h; exact ha h
  have hex_b : ∃ j, dehomog r (MvPolynomial.homogeneousComponent j b) ∉ P := by
    by_contra h; push Not at h; exact hb h
  let i := Nat.find hex_a
  let j := Nat.find hex_b
  have hi : dehomog r (MvPolynomial.homogeneousComponent i a) ∉ P := Nat.find_spec hex_a
  have hj : dehomog r (MvPolynomial.homogeneousComponent j b) ∉ P := Nat.find_spec hex_b
  have hi_lt : ∀ k < i, dehomog r (MvPolynomial.homogeneousComponent k a) ∈ P := fun k hk =>
    by_contra (Nat.find_min hex_a hk)
  have hj_lt : ∀ k < j, dehomog r (MvPolynomial.homogeneousComponent k b) ∈ P := fun k hk =>
    by_contra (Nat.find_min hex_b hk)
  have hprod_mem : dehomog r (MvPolynomial.homogeneousComponent (i + j) (a * b)) ∈ P := hab (i + j)
  rw [homogeneousComponent_mul, map_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : i < i + j + 1)),
    Nat.add_sub_cancel_left, map_mul] at hprod_mem
  have hrest : ∑ k ∈ (Finset.range (i + j + 1)).erase i,
      dehomog r (MvPolynomial.homogeneousComponent k a *
        MvPolynomial.homogeneousComponent (i + j - k) b) ∈ P := by
    refine P.sum_mem fun k hk => ?_
    rw [map_mul]
    have hne : k ≠ i := (Finset.mem_erase.mp hk).1
    have hk_lt : k < i + j + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    by_cases h1 : k < i
    · exact P.mul_mem_right _ (hi_lt k h1)
    · exact P.mul_mem_left _ (hj_lt (i + j - k) (by omega))
  have hterm := P.sub_mem hprod_mem hrest
  simp only [add_sub_cancel_right] at hterm
  rcases hP.mem_or_mem hterm with h1 | h2
  · exact hi h1
  · exact hj h2

lemma map_dehomog_homogIdeal {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ)) :
    (homogIdeal I).map (dehomog r).toRingHom = I := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    change dehomog r g ∈ I
    rw [← MvPolynomial.sum_homogeneousComponent g, map_sum]
    exact I.sum_mem fun k _ => hg k
  · intro f hf
    have hmem : homogPoly f.totalDegree f ∈ homogIdeal I :=
      (homogPoly_mem_homogIdeal_iff le_rfl).mpr hf
    rw [← dehomog_homogPoly (d := f.totalDegree) le_rfl]
    exact Ideal.mem_map_of_mem _ hmem

lemma homogIdeal_map_dehomog_of_isHomog_isPrime {r : ℕ}
    {H : Ideal (MvPolynomial (Fin (r + 1)) ℂ)}
    (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime)
    (hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin (r + 1)) ℂ) ∉ H) :
    (H.map (dehomog r).toRingHom).IsPrime ∧ homogIdeal (H.map (dehomog r).toRingHom) = H := by
  have hmem_iff : ∀ f : MvPolynomial (Fin r) ℂ,
      f ∈ H.map (dehomog r).toRingHom ↔ homogPoly f.totalDegree f ∈ H := by
    intro f
    constructor
    · intro hf
      obtain ⟨g, hg, hgf⟩ := (Ideal.mem_map_iff_of_surjective _ (dehomog_surjective r)).mp hf
      -- Each homogeneous component `g_k` lies in `H`, hence `homogPoly D (dehomog r g_k) = X_0^(D - k) * g_k ∈ H`!
      let D := max g.totalDegree f.totalDegree
      have hsum_mem : homogPoly D f ∈ H := by
        have hfg : f = ∑ k ∈ Finset.range (g.totalDegree + 1),
            dehomog r (MvPolynomial.homogeneousComponent k g) := by
          rw [← hgf]
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g]
          rw [map_sum]
        have hadd_hp : ∀ p q : MvPolynomial (Fin r) ℂ, homogPoly D (p + q) = homogPoly D p + homogPoly D q := by
          intro p q; unfold homogPoly; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by rw [map_add, map_add, mul_add]
        have hsum_hp : ∀ (s : Finset ℕ) (u : ℕ → MvPolynomial (Fin r) ℂ),
            homogPoly D (∑ k ∈ s, u k) = ∑ k ∈ s, homogPoly D (u k) := by
          intro s u
          induction s using Finset.induction with
          | empty => simp [homogPoly]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd_hp, ih]
        rw [hfg, hsum_hp]
        refine H.sum_mem fun k hk => ?_
        have hk_le : k ≤ D := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (le_max_left _ _)
        have hcomp_hom := MvPolynomial.homogeneousComponent_isHomogeneous k g
        have hdeg_le := dehomog_totalDegree_le_of_isHomogeneous hcomp_hom
        have heq : homogPoly D (dehomog r (MvPolynomial.homogeneousComponent k g)) =
            (MvPolynomial.X 0 : MvPolynomial (Fin (r + 1)) ℂ) ^ (D - k) *
              MvPolynomial.homogeneousComponent k g := by
          have h1 : D = k + (D - k) := by omega
          conv_lhs => rw [h1, homogPoly_add_eq_X_pow_mul hdeg_le, homogPoly_dehomog_eq_self hcomp_hom]
        rw [heq]
        exact H.mul_mem_left _ (hH_hom g hg k)
      have hD_eq : D = f.totalDegree + (D - f.totalDegree) := by omega
      rw [hD_eq, homogPoly_add_eq_X_pow_mul le_rfl] at hsum_mem
      rcases hH_prime.mem_or_mem hsum_mem with hpow | hres
      · exact absurd (hH_prime.mem_of_pow_mem _ hpow) hX0
      · exact hres
    · intro h
      rw [← dehomog_homogPoly (d := f.totalDegree) le_rfl]
      exact Ideal.mem_map_of_mem _ h
  have hQ_prime : (H.map (dehomog r).toRingHom).IsPrime := by
    refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · have h1 : (1 : MvPolynomial (Fin r) ℂ) ∈ H.map (dehomog r).toRingHom := htop ▸ Submodule.mem_top
      rw [hmem_iff] at h1
      have hhp1 : homogPoly (r := r) (1 : MvPolynomial (Fin r) ℂ).totalDegree 1 =
          (1 : MvPolynomial (Fin (r + 1)) ℂ) := by
        simp [homogPoly]
      rw [hhp1] at h1
      exact hH_prime.ne_top (Ideal.eq_top_of_isUnit_mem H h1 isUnit_one)
    · rw [hmem_iff] at hab
      rw [hmem_iff, hmem_iff]
      let da := a.totalDegree
      let db := b.totalDegree
      let dab := (a * b).totalDegree
      have hdle : dab ≤ da + db := MvPolynomial.totalDegree_mul a b
      have heq : homogPoly da a * homogPoly db b =
          (MvPolynomial.X 0 : MvPolynomial (Fin (r + 1)) ℂ) ^ (da + db - dab) * homogPoly dab (a * b) := by
        have hhom_lhs := (homogPoly_isHomogeneous da a).mul (homogPoly_isHomogeneous db b)
        have hde_lhs : dehomog r (homogPoly da a * homogPoly db b) = a * b := by
          rw [map_mul, dehomog_homogPoly le_rfl, dehomog_homogPoly le_rfl]
        have h1 := homogPoly_dehomog_eq_self hhom_lhs
        rw [hde_lhs] at h1
        rw [← h1]
        have hsplit : da + db = dab + (da + db - dab) := by omega
        conv_lhs => rw [hsplit, homogPoly_add_eq_X_pow_mul (le_rfl : dab ≤ dab)]
      have hmul_mem : homogPoly da a * homogPoly db b ∈ H := by
        rw [heq]; exact H.mul_mem_left _ hab
      exact hH_prime.mem_or_mem hmul_mem
  refine ⟨hQ_prime, le_antisymm ?_ ?_⟩
  · intro g hg
    rw [← MvPolynomial.sum_homogeneousComponent g]
    refine H.sum_mem fun k _ => ?_
    have hk_mem := (hmem_iff _).mp (hg k)
    have hcomp_hom := MvPolynomial.homogeneousComponent_isHomogeneous k g
    have hdeg_le := dehomog_totalDegree_le_of_isHomogeneous hcomp_hom
    set fk := dehomog r (MvPolynomial.homogeneousComponent k g)
    have hrec : homogPoly k fk = MvPolynomial.homogeneousComponent k g :=
      homogPoly_dehomog_eq_self hcomp_hom
    have hpow_eq : homogPoly k fk =
        (MvPolynomial.X 0 : MvPolynomial (Fin (r + 1)) ℂ) ^ (k - fk.totalDegree) *
        homogPoly fk.totalDegree fk := by
      rw [← homogPoly_add_eq_X_pow_mul le_rfl, Nat.add_sub_cancel' hdeg_le]
    rw [← hrec, hpow_eq]
    exact H.mul_mem_left _ hk_mem
  · intro g hg k
    exact Ideal.mem_map_of_mem _ (hH_hom g hg k)

/-- Minimal primes of `P ⊔ (F)` homogenize to minimal primes of `homogIdeal P ⊔ (homogPoly d F)`. -/
lemma homogIdeal_mem_minimalPrimes {r : ℕ} {P Q : Ideal (MvPolynomial (Fin r) ℂ)}
    {F : MvPolynomial (Fin r) ℂ}
    (hQ : Q ∈ (P ⊔ Ideal.span {F}).minimalPrimes) :
    homogIdeal Q ∈ (homogIdeal P ⊔ Ideal.span {homogPoly F.totalDegree F}).minimalPrimes := by
  have hQ_prime : Q.IsPrime := hQ.1.1
  have hPQ : P ≤ Q := le_trans le_sup_left hQ.1.2
  have hFQ : F ∈ Q := (le_trans le_sup_right hQ.1.2) (Ideal.subset_span rfl)
  refine ⟨⟨homogIdeal_isPrime hQ_prime, sup_le (fun g hg k => hPQ (hg k)) ?_⟩, ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact (homogPoly_mem_homogIdeal_iff le_rfl).mpr hFQ
  · intro H ⟨hH_prime, hH_sup⟩ hHQ
    have hH_hom_core := homogCore_isHomog H
    have hH_prime_core := homogCore_isPrime hH_prime
    have hsup_hom : IsHomogIdeal (homogIdeal P ⊔ Ideal.span {homogPoly F.totalDegree F}) :=
      isHomogIdeal_sup (homogIdeal_isHomog P)
        (isHomogIdeal_span _ fun _ hf => ⟨F.totalDegree, hf ▸ homogPoly_isHomogeneous F.totalDegree F⟩)
    have hsup_core : homogIdeal P ⊔ Ideal.span {homogPoly F.totalDegree F} ≤ homogCore H :=
      le_homogCore_of_isHomog hsup_hom hH_sup
    have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin (r + 1)) ℂ) ∉ homogCore H := fun hx =>
      X_zero_notMem_homogIdeal hQ_prime.ne_top (hHQ (homogCore_le H hx))
    obtain ⟨hQ'_prime, hQ'_hom⟩ := homogIdeal_map_dehomog_of_isHomog_isPrime hH_hom_core hH_prime_core hX0
    let Q' := (homogCore H).map (dehomog r).toRingHom
    have hQ'_ge : P ⊔ Ideal.span {F} ≤ Q' := by
      refine sup_le ?_ ?_
      · rw [← map_dehomog_homogIdeal P]
        exact Ideal.map_mono (le_trans le_sup_left hsup_core)
      · rw [Ideal.span_singleton_le_iff_mem, ← dehomog_homogPoly (d := F.totalDegree) le_rfl]
        exact Ideal.mem_map_of_mem _ ((le_trans le_sup_right hsup_core) (Ideal.subset_span rfl))
    have hQ'_le : Q' ≤ Q := by
      rw [← map_dehomog_homogIdeal Q]
      exact Ideal.map_mono (le_trans (homogCore_le H) hHQ)
    have hQ'_eq : Q' = Q := le_antisymm hQ'_le (hQ.2 ⟨hQ'_prime, hQ'_ge⟩ hQ'_le)
    have hcore_eq : homogCore H = homogIdeal Q := by rw [← hQ'_eq, ← hQ'_hom]
    exact hcore_eq ▸ homogCore_le H

/-- Canonical graded embedding `ℂ[Z_0, X_0, ..., X_{r-1}] →ₐ[ℂ] Polynomial (ℂ(V))`
sending `Z_0 ↦ T` and `X_i ↦ (mk P X_i) * T`, whose kernel is `homogIdeal P`. -/
noncomputable def homogToPoly {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime] :
    MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ]
      Polynomial (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)) :=
  MvPolynomial.aeval fun i : Fin (r + 1) =>
    if h : i.1 = 0 then Polynomial.X
    else Polynomial.C (algebraMap (MvPolynomial (Fin r) ℂ ⧸ P)
      (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P))
      (Ideal.Quotient.mk P (MvPolynomial.X ⟨i.1 - 1, by omega⟩))) * Polynomial.X

lemma homogToPoly_of_isHomogeneous {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime]
    {k : ℕ} {g : MvPolynomial (Fin (r + 1)) ℂ} (hg : g.IsHomogeneous k) :
    homogToPoly P g =
      Polynomial.C (algebraMap (MvPolynomial (Fin r) ℂ ⧸ P)
        (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P))
        (Ideal.Quotient.mk P (dehomog r g))) * Polynomial.X ^ k := by
  let toE : MvPolynomial (Fin r) ℂ →ₐ[ℂ] FractionRing (MvPolynomial (Fin r) ℂ ⧸ P) :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r) ℂ ⧸ P)
      (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P))).comp (Ideal.Quotient.mkₐ ℂ P)
  have hmon : ∀ (e : Fin (r + 1) →₀ ℕ) (c : ℂ), e.degree = k →
      homogToPoly P (MvPolynomial.monomial e c) =
        Polynomial.C (toE (dehomog r (MvPolynomial.monomial e c))) * Polynomial.X ^ k := by
    intro e c he
    have he_sum : e 0 + ∑ i : Fin r, e i.succ = k := by
      rw [← Fin.sum_univ_succ, ← finsupp_degree_eq_sum]; exact he
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod, map_prod,
      Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [homogToPoly, dehomog, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      map_pow, MvPolynomial.aeval_X, Fin.val_zero, ↓reduceDIte, one_pow,
      Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel, Fin.eta]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
    have hC_eq : (algebraMap ℂ (Polynomial (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)))) c =
        Polynomial.C (toE (MvPolynomial.C c)) := by
      rw [IsScalarTower.algebraMap_apply ℂ (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P))
        (Polynomial (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P))), Polynomial.algebraMap_eq]
      congr 1
    rw [hC_eq, map_one, one_mul]
    have hpow_eq : Polynomial.X ^ e 0 * Polynomial.X ^ ∑ i : Fin r, e i.succ =
        (Polynomial.X : Polynomial (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P))) ^ k := by
      rw [← pow_add, he_sum]
    change Polynomial.C (toE (MvPolynomial.C c)) *
        (Polynomial.X ^ e 0 *
          (Polynomial.C (toE (∏ x : Fin r, MvPolynomial.X x ^ e x.succ)) *
            Polynomial.X ^ ∑ i : Fin r, e i.succ)) =
      Polynomial.C (toE (MvPolynomial.C c) * toE (∏ x : Fin r, MvPolynomial.X x ^ e x.succ)) *
        Polynomial.X ^ k
    rw [← mul_assoc, mul_mul_mul_comm, ← map_mul, hpow_eq]
  conv_lhs => rw [MvPolynomial.as_sum g]
  conv_rhs => rw [MvPolynomial.as_sum g]
  rw [map_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_deg : e.degree = k := by
    have := hg (MvPolynomial.mem_support_iff.mp he)
    rw [finsupp_degree_eq_sum]
    rw [finsupp_weight_one_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this
  exact hmon e (MvPolynomial.coeff e g) he_deg

lemma homogToPoly_coeff {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime]
    (g : MvPolynomial (Fin (r + 1)) ℂ) (k : ℕ) :
    (homogToPoly P g).coeff k =
      algebraMap (MvPolynomial (Fin r) ℂ ⧸ P) (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P))
        (Ideal.Quotient.mk P (dehomog r (MvPolynomial.homogeneousComponent k g))) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (g.totalDegree + 1),
      (homogToPoly P (MvPolynomial.homogeneousComponent j g)).coeff k =
      if k = j then algebraMap (MvPolynomial (Fin r) ℂ ⧸ P)
        (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P))
        (Ideal.Quotient.mk P (dehomog r (MvPolynomial.homogeneousComponent j g))) else 0 := fun j _ => by
    rw [homogToPoly_of_isHomogeneous P (MvPolynomial.homogeneousComponent_isHomogeneous j g),
      Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ Finset.range (g.totalDegree + 1)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; exact if_neg (Ne.symm hne)
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero (fun j hj => if_neg (fun h : k = j => hk (h ▸ hj)))]
    have hgt : g.totalDegree < k := by rw [Finset.mem_range] at hk; omega
    rw [MvPolynomial.homogeneousComponent_eq_zero k g hgt, map_zero, map_zero, map_zero]

lemma ker_homogToPoly {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime] :
    RingHom.ker (homogToPoly P).toRingHom = homogIdeal P := by
  ext g
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.ext_iff]
  simp only [homogToPoly_coeff, Polynomial.coeff_zero]
  constructor
  · intro h k
    have hk := h k
    have hq : Ideal.Quotient.mk P (dehomog r (MvPolynomial.homogeneousComponent k g)) = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin r) ℂ ⧸ P)
        (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)) (by simpa using hk)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  · intro h k
    have hk : Ideal.Quotient.mk P (dehomog r (MvPolynomial.homogeneousComponent k g)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (h k)
    rw [hk, map_zero]

private lemma exists_mem_support_totalDegree {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ m ∈ p.support, m.sum (fun _ n => n) = p.totalDegree := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup p.support hne (fun m => m.sum (fun _ n => n))
  exact ⟨m, hm, hm_eq.symm⟩

/-- Dimension of the irreducible affine variety `V(P) ⊆ ℂ^r`, defined as the transcendence
degree of its coordinate ring `ℂ[X_0, ..., X_{r-1}] ⧸ P` over `ℂ`. -/
noncomputable def varDim {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) : ℕ :=
  Cardinal.toNat (Algebra.trdeg ℂ (MvPolynomial (Fin r) ℂ ⧸ P))

lemma trdeg_quot_lt_aleph0 {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) :
    Algebra.trdeg ℂ (MvPolynomial (Fin r) ℂ ⧸ P) < Cardinal.aleph0 := by
  have : Algebra.FiniteType ℂ (MvPolynomial (Fin r) ℂ ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) Ideal.Quotient.mk_surjective
  exact trdeg_lt_aleph0_of_finiteType

lemma trdeg_quot_eq_natCast {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) :
    Algebra.trdeg ℂ (MvPolynomial (Fin r) ℂ ⧸ P) = (varDim P : Cardinal) :=
  (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_quot_lt_aleph0 P)).symm

lemma trdeg_fractionRing_eq {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A] :
    Algebra.trdeg ℂ (FractionRing A) = Algebra.trdeg ℂ A := by
  have halg : Algebra.IsAlgebraic A (FractionRing A) := by
    constructor
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p => p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hb) hc
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      have hbn : (algebraMap A (FractionRing A) b) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp hb)
      exact sub_eq_zero.mpr (mul_div_cancel₀ _ hbn)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ A
  have hcomp := hs.algebraMap_comp (A := FractionRing A)
  rw [← hs.cardinalMk_eq_trdeg, ← hcomp.cardinalMk_eq_trdeg]

lemma trdeg_funcField_eq_varDim {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime] :
    Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)) = (varDim P : Cardinal) := by
  rw [trdeg_fractionRing_eq, trdeg_quot_eq_natCast]

lemma varDim_le {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) : varDim P ≤ r := by
  have hle : Cardinal.lift.{0} (Algebra.trdeg ℂ (MvPolynomial (Fin r) ℂ ⧸ P)) ≤
      Cardinal.lift.{0} (Algebra.trdeg ℂ (MvPolynomial (Fin r) ℂ)) :=
    lift_trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ P) Ideal.Quotient.mk_surjective
  rw [Cardinal.lift_id, Cardinal.lift_id, trdeg_quot_eq_natCast, MvPolynomial.trdeg_of_isDomain,
    Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_fin] at hle
  exact_mod_cast hle

lemma varDim_eq_zero_iff_isMaximal {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime] :
    varDim P = 0 ↔ P.IsMaximal := by
  have h0 : varDim P = 0 ↔ Algebra.trdeg ℂ (MvPolynomial (Fin r) ℂ ⧸ P) = 0 := by
    rw [trdeg_quot_eq_natCast]; exact Nat.cast_eq_zero.symm
  have htr0 : Algebra.trdeg ℂ (MvPolynomial (Fin r) ℂ ⧸ P) = 0 ↔
      Algebra.IsAlgebraic ℂ (MvPolynomial (Fin r) ℂ ⧸ P) := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ (MvPolynomial (Fin r) ℂ ⧸ P)
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_eq_zero_iff, hs.isEmpty_iff_isAlgebraic]
  rw [h0, htr0]
  constructor
  · intro halg
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hint : Algebra.IsIntegral ℂ (MvPolynomial (Fin r) ℂ ⧸ P) :=
      Algebra.isAlgebraic_iff_isIntegral.mp halg
    -- An integral domain algebraic over a field `ℂ` is a field!
    exact Algebra.IsIntegral.isField_iff_isField (R := ℂ) (S := MvPolynomial (Fin r) ℂ ⧸ P)
      (FaithfulSMul.algebraMap_injective ℂ _) |>.mp (Field.toIsField ℂ)
  · intro hmax
    let _ : Field (MvPolynomial (Fin r) ℂ ⧸ P) := Ideal.Quotient.field P
    obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hmax
    -- Under `P = vanishingIdeal ℂ {x}`, `ℂ[X] ⧸ P ≃ₐ[ℂ] ℂ` via `eval x`!
    have hsurj : Function.Surjective (algebraMap ℂ (MvPolynomial (Fin r) ℂ ⧸ P)) := by
      intro q
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨MvPolynomial.eval x f, ?_⟩
      change Ideal.Quotient.mk P (MvPolynomial.C (MvPolynomial.eval x f)) = Ideal.Quotient.mk P f
      rw [Ideal.Quotient.eq, hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp [MvPolynomial.aeval_def]
    exact Algebra.isAlgebraic_iff_isIntegral.mpr (Algebra.isIntegral_of_surjective hsurj)

/-- Strictly larger prime ideals have strictly smaller dimension. -/
lemma varDim_lt_of_lt {r : ℕ} {P Q : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime] [Q.IsPrime]
    (hPQ : P < Q) : varDim Q < varDim P := by
  classical
  obtain ⟨x, hxQ, hxP⟩ := SetLike.exists_of_lt hPQ
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ (MvPolynomial (Fin r) ℂ ⧸ Q)
  have hs_fin : s.Finite := by
    have hcard : Cardinal.mk s = (varDim Q : Cardinal) := by
      rw [hs.cardinalMk_eq_trdeg, trdeg_quot_eq_natCast]
    exact Cardinal.lt_aleph0_iff_set_finite.mp (hcard ▸ Cardinal.natCast_lt_aleph0)
  have hlift : ∀ y : s, ∃ f : MvPolynomial (Fin r) ℂ, Ideal.Quotient.mk Q f = y.1 :=
    fun y => Ideal.Quotient.mk_surjective y.1
  choose lift hlift_eq using hlift
  let fam : Option s → MvPolynomial (Fin r) ℂ ⧸ P := fun o =>
    match o with
    | none => Ideal.Quotient.mk P x
    | some y => Ideal.Quotient.mk P (lift y)
  have hind : AlgebraicIndependent ℂ fam := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hp0
    -- Write `p` as a polynomial in `X none` with coefficients in `ℂ[s]`; take lowest degree term!
    -- Even cleaner: induct on the total degree of `p`!
    suffices ∀ (d : ℕ) (q : MvPolynomial (Option s) ℂ), q.totalDegree ≤ d →
        MvPolynomial.aeval fam q = 0 → q = 0 from hp0 (this p.totalDegree p le_rfl hp)
    intro d
    induction d with
    | zero =>
      intro q hqd hq0
      have hC : q = MvPolynomial.C (MvPolynomial.coeff 0 q) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hqd)
      rw [hC] at hq0 ⊢
      simp only [MvPolynomial.aeval_C] at hq0
      have hc0 : MvPolynomial.coeff 0 q = 0 :=
        (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective ℂ _)).mp hq0
      simp [hc0]
    | succ d ih =>
      intro q hqd hq0
      -- Evaluate `q` modulo `Q` (sending `none ↦ 0` and `some y ↦ y`): the `none`-free part vanishes!
      let q_const : MvPolynomial s ℂ :=
        MvPolynomial.aeval (fun o : Option s => match o with | none => 0 | some y => MvPolynomial.X y) q
      have hq_const_zero : q_const = 0 := by
        -- Evaluate `q_const` at `Subtype.val : s → ℂ[X] ⧸ Q`:
        let π : (MvPolynomial (Fin r) ℂ ⧸ P) →ₐ[ℂ] (MvPolynomial (Fin r) ℂ ⧸ Q) :=
          Ideal.Quotient.liftₐ P (Ideal.Quotient.mkₐ ℂ Q) fun f hf =>
            Ideal.Quotient.eq_zero_iff_mem.mpr (hPQ.le hf)
        have hπ_zero : π (MvPolynomial.aeval fam q) = 0 := by rw [hq0, map_zero]
        let ψ_ev : MvPolynomial (Option s) ℂ →ₐ[ℂ] MvPolynomial s ℂ :=
          MvPolynomial.aeval (fun o : Option s => match o with | none => 0 | some y => MvPolynomial.X y)
        have hcomp : π (MvPolynomial.aeval fam q) =
            MvPolynomial.aeval (Subtype.val : s → MvPolynomial (Fin r) ℂ ⧸ Q) q_const := by
          change (π.comp (MvPolynomial.aeval fam)) q =
            ((MvPolynomial.aeval (Subtype.val : s → MvPolynomial (Fin r) ℂ ⧸ Q)).comp ψ_ev) q
          have heq_hom : π.comp (MvPolynomial.aeval fam) =
              (MvPolynomial.aeval (Subtype.val : s → MvPolynomial (Fin r) ℂ ⧸ Q)).comp ψ_ev := by
            apply MvPolynomial.algHom_ext
            intro o
            cases o with
            | none =>
              simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ψ_ev, map_zero, fam, π]
              exact Ideal.Quotient.eq_zero_iff_mem.mpr hxQ
            | some y =>
              simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ψ_ev, fam, π]
              exact hlift_eq y
          rw [heq_hom]
        rw [hcomp] at hπ_zero
        exact (algebraicIndependent_iff.mp hs.1) q_const hπ_zero
      -- Since `q_const = 0`, every monomial in `q.support` has positive exponent on `none`, so `X none ∣ q`!
      have hdvd : MvPolynomial.X none ∣ q := by
        let e := MvPolynomial.optionEquivLeft ℂ s
        have hcoeff0 : ∀ u : MvPolynomial (Option s) ℂ,
            (e u).coeff 0 =
              MvPolynomial.aeval (fun o : Option s => match o with | none => 0 | some y => MvPolynomial.X y) u := by
          intro u
          induction u using MvPolynomial.induction_on with
          | C c => simp [e]
          | add a b ha hb => simp [map_add, ha, hb]
          | mul_X a o ha =>
            cases o with
            | none => simp [e]
            | some y => simp [e, ha]
        have hcoeff_q : (e q).coeff 0 = 0 := (hcoeff0 q).trans hq_const_zero
        obtain ⟨r_poly, hr_poly⟩ := Polynomial.X_dvd_iff.mpr hcoeff_q
        refine ⟨e.symm r_poly, ?_⟩
        apply e.injective
        rw [map_mul, e.apply_symm_apply]
        simpa [e] using hr_poly
      obtain ⟨q', hqq'⟩ := hdvd
      have hq'_zero : MvPolynomial.aeval fam q' = 0 := by
        rw [hqq', map_mul] at hq0
        have hX_ne : MvPolynomial.aeval fam (MvPolynomial.X none : MvPolynomial (Option s) ℂ) ≠ 0 := by
          simp only [MvPolynomial.aeval_X, fam]
          exact fun h => hxP (Ideal.Quotient.eq_zero_iff_mem.mp h)
        exact (mul_eq_zero.mp hq0).resolve_left hX_ne
      have hq'_deg : q'.totalDegree ≤ d := by
        by_cases hq'0 : q' = 0
        · simp [hq'0]
        · have htot : (MvPolynomial.X none * q').totalDegree = q'.totalDegree + 1 := by
            refine le_antisymm (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X, add_comm])) ?_
            obtain ⟨m, hm, hm_deg⟩ := exists_mem_support_totalDegree hq'0
            have hm' : m + Finsupp.single none 1 ∈ (MvPolynomial.X none * q').support := by
              rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul']
              have hmem_supp : none ∈ (m + Finsupp.single none 1).support :=
                Finsupp.mem_support_iff.mpr (by simp)
              rw [if_pos hmem_supp, add_tsub_cancel_right]
              exact MvPolynomial.mem_support_iff.mp hm
            have hle := MvPolynomial.le_totalDegree hm'
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl, hm_deg] at hle
            exact hle
          rw [← hqq'] at htot
          omega
      rw [hqq', ih q' hq'_deg hq'_zero, mul_zero]
  have hcard_le : Cardinal.mk (Option s) ≤ Algebra.trdeg ℂ (MvPolynomial (Fin r) ℂ ⧸ P) :=
    hind.cardinalMk_le_trdeg
  rw [trdeg_quot_eq_natCast] at hcard_le
  have : Fintype s := hs_fin.fintype
  have hs_card : (Fintype.card s : Cardinal) = (varDim Q : Cardinal) := by
    rw [← Cardinal.mk_fintype, hs.cardinalMk_eq_trdeg, trdeg_quot_eq_natCast]
  have hs_nat : Fintype.card s = varDim Q := by exact_mod_cast hs_card
  rw [Cardinal.mk_fintype, Fintype.card_option, hs_nat] at hcard_le
  have hle_nat : varDim Q + 1 ≤ varDim P := by exact_mod_cast hcard_le
  omega

/-- Dimension of `homogIdeal P` is `varDim P + 1`. -/
lemma varDim_homogIdeal {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime] :
    varDim (homogIdeal P) = varDim P + 1 := by
  classical
  have : (homogIdeal P).IsPrime := homogIdeal_isPrime inferInstance
  let E := FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)
  let A_hom := MvPolynomial (Fin (r + 1)) ℂ ⧸ homogIdeal P
  let lift_hom : A_hom →ₐ[ℂ] Polynomial E :=
    Ideal.Quotient.liftₐ (homogIdeal P) (homogToPoly P) fun g hg => by
      have : g ∈ RingHom.ker (homogToPoly P).toRingHom := (ker_homogToPoly P).symm ▸ hg
      exact this
  have hlift_inj : Function.Injective lift_hom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hg : g ∈ RingHom.ker (homogToPoly P).toRingHom := hx
    rw [ker_homogToPoly P] at hg
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hg
  have htrdeg_poly : Algebra.trdeg ℂ (Polynomial E) = ((varDim P + 1 : ℕ) : Cardinal) := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ E
    have hpoly_tb : IsTranscendenceBasis E (fun _ : Unit => (Polynomial.X : Polynomial E)) :=
      IsTranscendenceBasis.polynomial Unit E
    have hsum := IsTranscendenceBasis.sumElim_comp (R := ℂ) (S := E) (A := Polynomial E) hs hpoly_tb
    rw [← hsum.cardinalMk_eq_trdeg, Cardinal.mk_sum, Cardinal.mk_punit,
      hs.cardinalMk_eq_trdeg, trdeg_funcField_eq_varDim, Cardinal.lift_id, Cardinal.lift_id]
    push_cast; rw [add_comm]
  have hle : varDim (homogIdeal P) ≤ varDim P + 1 := by
    have h1 := trdeg_le_of_injective lift_hom hlift_inj
    rw [trdeg_quot_eq_natCast, htrdeg_poly] at h1
    exact_mod_cast h1
  have hge : varDim P + 1 ≤ varDim (homogIdeal P) := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ (MvPolynomial (Fin r) ℂ ⧸ P)
    have hs_fin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.mp
      (by rw [hs.cardinalMk_eq_trdeg, trdeg_quot_eq_natCast]; exact Cardinal.natCast_lt_aleph0)
    have : Fintype s := hs_fin.fintype
    have hs_card : Fintype.card s = varDim P := by
      have : (Fintype.card s : Cardinal) = (varDim P : Cardinal) := by
        rw [← Cardinal.mk_fintype, hs.cardinalMk_eq_trdeg, trdeg_quot_eq_natCast]
      exact_mod_cast this
    choose liftB hliftB using fun y : s => Ideal.Quotient.mk_surjective (I := P) y.1
    let fam : Option s → A_hom := fun o =>
      match o with
      | none => Ideal.Quotient.mk (homogIdeal P) (MvPolynomial.X 0)
      | some y => Ideal.Quotient.mk (homogIdeal P) (homogPoly (liftB y).totalDegree (liftB y))
    have hind : AlgebraicIndependent ℂ fam := by
      rw [algebraicIndependent_iff]
      intro p hp
      have hp' : MvPolynomial.aeval (lift_hom ∘ fam) p = 0 := by
        have hcomp_lift : lift_hom.comp (MvPolynomial.aeval fam) = MvPolynomial.aeval (lift_hom ∘ fam) :=
          MvPolynomial.algHom_ext fun o => by simp
        rw [← hcomp_lift, AlgHom.comp_apply, hp, map_zero]
      let φ_alg : MvPolynomial (Option s) ℂ →ₐ[ℂ] MvPolynomial (Option s) ℂ :=
        MvPolynomial.aeval (fun o : Option s =>
          match o with
          | none => MvPolynomial.X none
          | some y => MvPolynomial.X (some y) * (MvPolynomial.X none) ^ (liftB y).totalDegree)
      let q : MvPolynomial (Option s) ℂ := φ_alg p
      have hq_zero : q = 0 := by
        let fam2 : Option s → Polynomial E := fun o =>
          match o with
          | none => Polynomial.X
          | some y => Polynomial.C (algebraMap (MvPolynomial (Fin r) ℂ ⧸ P) E y.1)
        have hfam2_ind : AlgebraicIndependent ℂ fam2 := by
          have hsE : AlgebraicIndependent ℂ (fun y : s => algebraMap (MvPolynomial (Fin r) ℂ ⧸ P) E y.1) :=
            hs.1.map' (f := IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r) ℂ ⧸ P) E)
              (IsFractionRing.injective _ _)
          rw [algebraicIndependent_iff]
          intro f hf
          let e := MvPolynomial.optionEquivLeft ℂ s
          let ev_s : MvPolynomial s ℂ →ₐ[ℂ] E :=
            MvPolynomial.aeval (fun y : s => algebraMap (MvPolynomial (Fin r) ℂ ⧸ P) E y.1)
          have hfe : (e f).map ev_s.toRingHom = 0 := by
            have hconv : MvPolynomial.aeval fam2 = (Polynomial.mapAlgHom ev_s).comp e.toAlgHom := by
              apply MvPolynomial.algHom_ext
              intro o
              cases o with
              | none => simp [e, fam2]
              | some y => simp [e, fam2, ev_s]
            have h1 := AlgHom.congr_fun hconv f
            simpa [hf] using h1.symm
          apply e.injective
          rw [map_zero]
          refine Polynomial.ext fun k => ?_
          have hk := congrArg (fun g => g.coeff k) hfe
          simp only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coeff_zero] at hk
          rw [Polynomial.coeff_zero]
          exact (algebraicIndependent_iff.mp hsE) _ hk
        have hcomp : MvPolynomial.aeval fam2 q = MvPolynomial.aeval (lift_hom ∘ fam) p := by
          have hhom : (MvPolynomial.aeval fam2).comp φ_alg = MvPolynomial.aeval (lift_hom ∘ fam) := by
            apply MvPolynomial.algHom_ext
            intro o
            cases o with
            | none =>
              simp only [AlgHom.comp_apply, φ_alg, MvPolynomial.aeval_X, Function.comp_apply, fam, fam2]
              change Polynomial.X = homogToPoly P (MvPolynomial.X 0)
              simp [homogToPoly]
            | some y =>
              simp only [AlgHom.comp_apply, φ_alg, MvPolynomial.aeval_X, map_mul, map_pow,
                Function.comp_apply, fam, fam2]
              change Polynomial.C _ * Polynomial.X ^ (liftB y).totalDegree =
                homogToPoly P (homogPoly (liftB y).totalDegree (liftB y))
              rw [homogToPoly_of_isHomogeneous P (homogPoly_isHomogeneous _ _),
                dehomog_homogPoly le_rfl, hliftB y]
          exact AlgHom.congr_fun hhom p
        exact (algebraicIndependent_iff.mp hfam2_ind) q (hcomp.trans hp')
      by_contra hp0
      let σmap (e : Option s →₀ ℕ) : Option s →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun o =>
          match o with
          | none => e none + ∑ y : s, (liftB y).totalDegree * e (some y)
          | some y => e (some y)
      have hσ_inj : Function.Injective σmap := by
        intro e₁ e₂ heq
        ext o
        cases o with
        | some y =>
          have := congrArg (fun f : Option s →₀ ℕ => f (some y)) heq
          simpa [σmap] using this
        | none =>
          have hsome : ∀ y : s, e₁ (some y) = e₂ (some y) := fun y => by
            have := congrArg (fun f : Option s →₀ ℕ => f (some y)) heq
            simpa [σmap] using this
          have hnone := congrArg (fun f : Option s →₀ ℕ => f none) heq
          simp only [σmap, Finsupp.equivFunOnFinite_symm_apply_apply] at hnone
          have hsum_eq : ∑ y : s, (liftB y).totalDegree * e₁ (some y) =
              ∑ y : s, (liftB y).totalDegree * e₂ (some y) :=
            Finset.sum_congr rfl fun y _ => by rw [hsome y]
          omega
      have hq_mon : ∀ e : Option s →₀ ℕ,
          φ_alg (MvPolynomial.monomial e (MvPolynomial.coeff e p)) =
          MvPolynomial.monomial (σmap e) (MvPolynomial.coeff e p) := fun e => by
        dsimp only [φ_alg]
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fintype.prod_option]
        simp only [map_pow, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib,
          ← pow_mul, Finset.prod_pow_eq_pow_sum]
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
        simp only [σmap, Finsupp.equivFunOnFinite_symm_apply_apply, pow_add]
        have hcomm : ∑ y : s, (liftB y).totalDegree * e (some y) =
            ∑ y : s, e (some y) * (liftB y).totalDegree :=
          Finset.sum_congr rfl fun y _ => mul_comm _ _
        rw [hcomm]; ring
      obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hp0
      have hcoeff0 : MvPolynomial.coeff (σmap e₀) q = MvPolynomial.coeff e₀ p := by
        have hq_eq : q = ∑ e ∈ p.support, φ_alg (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
          dsimp only [q]
          conv_lhs => rw [MvPolynomial.as_sum p]
          rw [map_sum]
        rw [hq_eq, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single e₀]
        · rw [hq_mon e₀, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro e _ hne
          rw [hq_mon e, MvPolynomial.coeff_monomial, if_neg (fun h => hne (hσ_inj h))]
        · intro h; exact absurd he₀ h
      rw [hq_zero, MvPolynomial.coeff_zero] at hcoeff0
      exact MvPolynomial.mem_support_iff.mp he₀ hcoeff0.symm
    have hcard := hind.cardinalMk_le_trdeg
    rw [trdeg_quot_eq_natCast, Cardinal.mk_fintype, Fintype.card_option, hs_card] at hcard
    exact_mod_cast hcard
  exact le_antisymm hle hge

/-- **Krull Dimension Drop:** For a prime ideal `P ⊆ ℂ[X_0, ..., X_{r-1}]` and `F ∉ P`,
every minimal prime `Q` of `P ⊔ Ideal.span {F}` satisfies `varDim P = varDim Q + 1`. -/
theorem varDim_minimalPrime_sup_span {r : ℕ} {P Q : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
    {F : MvPolynomial (Fin r) ℂ} (hF : F ∉ P)
    (hQ : Q ∈ (P ⊔ Ideal.span {F}).minimalPrimes) :
    varDim P = varDim Q + 1 := by
  have : Q.IsPrime := hQ.1.1
  have hP_lt_Q : P < Q := lt_of_le_of_ne (le_trans le_sup_left hQ.1.2) fun heq =>
    hF (heq ▸ (le_trans le_sup_right hQ.1.2) (Ideal.subset_span rfl))
  have hlt : varDim Q < varDim P := varDim_lt_of_lt hP_lt_Q
  -- Noether normalization: `MvPolynomial (Fin s) ℂ ↪ ℂ[X] ⧸ P` injective & integral!
  obtain ⟨s, _, g, hg_inj, hg_int⟩ :=
    _root_.exists_integral_inj_algHom_of_quotient P (Ideal.IsPrime.ne_top inferInstance)
  let A := MvPolynomial (Fin r) ℂ ⧸ P
  let R := MvPolynomial (Fin s) ℂ
  algebraize [g.toRingHom]
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg_inj
  have : Algebra.IsIntegral R A := ⟨hg_int⟩
  have hs_eq : s = varDim P := by
    have hle1 : (s : Cardinal) ≤ (varDim P : Cardinal) := by
      have := trdeg_le_of_injective g hg_inj
      rwa [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
        Fintype.card_fin, trdeg_quot_eq_natCast] at this
    have hle2 : (varDim P : Cardinal) ≤ (s : Cardinal) := by
      have htb_R : IsTranscendenceBasis ℂ (MvPolynomial.X (R := ℂ) (σ := Fin s)) :=
        IsTranscendenceBasis.mvPolynomial (Fin s) ℂ
      have halg_RA : Algebra.IsAlgebraic R A := Algebra.IsIntegral.isAlgebraic
      have htb_A : IsTranscendenceBasis ℂ (algebraMap R A ∘ MvPolynomial.X) :=
        htb_R.algebraMap_comp
      have hcard := htb_A.cardinalMk_eq_trdeg
      rw [Cardinal.mk_fintype, Fintype.card_fin, trdeg_quot_eq_natCast] at hcard
      exact le_of_eq hcard.symm
    exact_mod_cast le_antisymm hle1 hle2
  -- Map `Q` into `A = ℂ[X] ⧸ P`: `q` is a minimal prime of `span {mk P F}`, so `q.height ≤ 1`!
  let q : Ideal A := Q.map (Ideal.Quotient.mk P)
  have hq_min : q ∈ (Ideal.span ({Ideal.Quotient.mk P F} : Set A)).minimalPrimes := by
    have hP_le_Q : P ≤ Q := hP_lt_Q.le
    have hq_prime : q.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hP_le_Q
    refine ⟨⟨hq_prime, ?_⟩, ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem _ ((le_trans le_sup_right hQ.1.2) (Ideal.subset_span rfl))
    · intro q' ⟨hq'_prime, hq'_span⟩ hq'_le
      let Q' : Ideal (MvPolynomial (Fin r) ℂ) := q'.comap (Ideal.Quotient.mk P)
      have hQ'_prime : Q'.IsPrime := hq'_prime.comap _
      have hQ'_ge : P ⊔ Ideal.span {F} ≤ Q' := sup_le
        (fun f hf => by change Ideal.Quotient.mk P f ∈ q'; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]; exact q'.zero_mem)
        (by rw [Ideal.span_singleton_le_iff_mem]; exact hq'_span (Ideal.subset_span rfl))
      have hQ'_le : Q' ≤ Q := by
        intro f hf
        have hmem : Ideal.Quotient.mk P f ∈ q := hq'_le hf
        obtain ⟨f', hf', heq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmem
        have hsub : f - f' ∈ P := Ideal.Quotient.eq.mp heq.symm
        have : f = (f - f') + f' := by ring
        rw [this]; exact Q.add_mem (hP_le_Q hsub) hf'
      have hQ'_eq : Q' = Q := le_antisymm hQ'_le (hQ.2 ⟨hQ'_prime, hQ'_ge⟩ hQ'_le)
      change Q.map (Ideal.Quotient.mk P) ≤ q'
      rw [← hQ'_eq]
      exact Ideal.map_comap_le
  have : q.IsPrime := hq_min.1.1
  have hq_ht : q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq_min
  -- Pull `q` back to `p₀` in the UFD `R = ℂ[T_0, ..., T_{s-1}]`: by Going-Down, `p₀.height ≤ 1`!
  let p₀ : Ideal R := q.comap (algebraMap R A)
  have : p₀.IsPrime := Ideal.IsPrime.comap _
  have : q.LiesOver p₀ := ⟨rfl⟩
  have hp₀_ht_le : p₀.height ≤ 1 := by
    have heq := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p₀ q
    exact le_trans (by rw [heq]; exact le_self_add) hq_ht
  -- Also `p₀ ≠ ⊥` since `mk P F ∈ q` is nonzero and integral over `R`!
  have hp₀_ne_bot : p₀ ≠ ⊥ := by
    let x : A := Ideal.Quotient.mk P F
    have hx_ne : x ≠ 0 := fun h => hF (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hx_q : x ∈ q := hq_min.1.2 (Ideal.subset_span rfl)
    have hx_int : IsIntegral R x := Algebra.IsIntegral.isIntegral x
    -- Take minimal degree nonzero polynomial in `R[X]` annihilating `x`: its constant term is nonzero and in `p₀`!
    have hex_deg : ∃ n : ℕ, ∃ f : Polynomial R, f.natDegree = n ∧ f ≠ 0 ∧ Polynomial.aeval x f = 0 := by
      obtain ⟨f, hf_mon, hf_eval⟩ := hx_int
      exact ⟨f.natDegree, f, rfl, hf_mon.ne_zero, hf_eval⟩
    classical
    let n₀ := Nat.find hex_deg
    obtain ⟨f, hf_deg, hf_ne, hf_eval⟩ := Nat.find_spec hex_deg
    have hc0_ne : f.coeff 0 ≠ 0 := by
      intro hc0
      obtain ⟨f', hf'⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hf'_ne : f' ≠ 0 := fun h => hf_ne (by rw [hf', h, mul_zero])
      have hf'_eval : Polynomial.aeval x f' = 0 := by
        rw [hf', map_mul, Polynomial.aeval_X] at hf_eval
        exact (mul_eq_zero.mp hf_eval).resolve_left hx_ne
      have hf'_deg : f'.natDegree < n₀ := by
        have h1 : f.natDegree = f'.natDegree + 1 := by
          rw [hf', Polynomial.natDegree_X_mul hf'_ne]
        omega
      exact Nat.find_min hex_deg hf'_deg ⟨f', rfl, hf'_ne, hf'_eval⟩
    have hc0_mem : f.coeff 0 ∈ p₀ := by
      change algebraMap R A (f.coeff 0) ∈ q
      have hdecomp : f = Polynomial.C (f.coeff 0) + Polynomial.X * Polynomial.divX f := by
        rw [add_comm]; exact (Polynomial.X_mul_divX_add f).symm
      have hev := hf_eval
      rw [hdecomp, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
      have hneg : algebraMap R A (f.coeff 0) = -(x * Polynomial.aeval x (Polynomial.divX f)) :=
        eq_neg_of_add_eq_zero_left hev
      rw [hneg]
      exact q.neg_mem (q.mul_mem_right _ hx_q)
    intro hbot
    rw [hbot, Ideal.mem_bot] at hc0_mem
    exact hc0_ne hc0_mem
  have hp₀_ht : p₀.height = 1 := le_antisymm hp₀_ht_le (by
    rw [Order.one_le_iff_ne_zero]
    intro h0
    have := Ideal.height_eq_zero_iff.mp (by exact_mod_cast h0 : p₀.height = 0)
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at this
    exact hp₀_ne_bot this)
  -- Since `R = MvPolynomial (Fin s) ℂ` is a UFD, `p₀` is principal: `p₀ = Ideal.span {f₀}`!
  obtain ⟨f₀, hf₀_eq⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp₀_ht
  have hf₀_ne : f₀ ≠ 0 := fun h => hp₀_ne_bot (by rw [hf₀_eq, h, Ideal.span_singleton_eq_bot])
  have hf₀_not_unit : ¬ IsUnit f₀ := fun hu =>
    Ideal.IsPrime.ne_top (inferInstance : p₀.IsPrime) (by rw [hf₀_eq, Ideal.span_singleton_eq_top]; exact hu)
  have hf₀_deg : 0 < f₀.totalDegree := by
    by_contra h0
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h0)
    have hc_ne : MvPolynomial.coeff 0 f₀ ≠ 0 := fun hc => hf₀_ne (by rw [hC, hc, map_zero])
    exact hf₀_not_unit (by rw [hC]; exact isUnit_iff_ne_zero.mpr hc_ne |>.map MvPolynomial.C)
  -- Some variable `i₀ : Fin s` appears in `f₀` (`0 < degreeOf i₀ f₀`).
  have hex_var : ∃ i₀ : Fin s, 0 < MvPolynomial.degreeOf i₀ f₀ := by
    obtain ⟨m, hm, hm_deg⟩ := exists_mem_support_totalDegree hf₀_ne
    have hsum_pos : 0 < ∑ i : Fin s, m i := by
      rw [← Finsupp.sum_fintype m (fun _ n => n) (fun _ => rfl), hm_deg]; exact hf₀_deg
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    refine ⟨i₀, ?_⟩
    have hle : m i₀ ≤ MvPolynomial.degreeOf i₀ f₀ := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun u : Fin s →₀ ℕ => u i₀) hm
    omega
  obtain ⟨i₀, hi₀⟩ := hex_var
  -- The `s - 1` other variables `{j : Fin s // j ≠ i₀}` are algebraically independent in `R ⧸ p₀ ↪ A ⧸ q ≃ ℂ[X] ⧸ Q`!
  let πPQ : (MvPolynomial (Fin r) ℂ ⧸ P) →ₐ[ℂ] (MvPolynomial (Fin r) ℂ ⧸ Q) :=
    Ideal.Quotient.liftₐ P (Ideal.Quotient.mkₐ ℂ Q) fun f hf =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hP_lt_Q.le hf)
  let emb : (R ⧸ p₀) →ₐ[ℂ] (MvPolynomial (Fin r) ℂ ⧸ Q) :=
    Ideal.Quotient.liftₐ p₀ (πPQ.comp g) fun f hf => by
      change πPQ (g f) = 0
      have hgf : g f ∈ q := hf
      obtain ⟨u, huQ, hu_eq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hgf
      rw [← hu_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr huQ
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change g f ∈ q
    obtain ⟨u, hu_eq⟩ := Ideal.Quotient.mk_surjective (I := P) (g f)
    have huQ : u ∈ Q := by
      have : Ideal.Quotient.mk Q u = 0 := by
        change πPQ (Ideal.Quotient.mk P u) = 0
        rw [hu_eq]; exact hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    rw [← hu_eq]
    exact Ideal.mem_map_of_mem _ huQ
  let rest : {j : Fin s // j ≠ i₀} → (R ⧸ p₀) := fun j => Ideal.Quotient.mk p₀ (MvPolynomial.X j.1)
  have hrest_ind : AlgebraicIndependent ℂ rest := by
    rw [algebraicIndependent_iff]
    intro h hh
    have hmem : MvPolynomial.rename (Subtype.val : {j : Fin s // j ≠ i₀} → Fin s) h ∈ p₀ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hhom : (Ideal.Quotient.mkₐ ℂ p₀).comp (MvPolynomial.rename (Subtype.val : {j : Fin s // j ≠ i₀} → Fin s)) =
          MvPolynomial.aeval rest := MvPolynomial.algHom_ext fun j => by
            simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X, rest]
            rw [MvPolynomial.rename_X]
      have heq := AlgHom.congr_fun hhom h
      change Ideal.Quotient.mk p₀ (MvPolynomial.rename Subtype.val h) = MvPolynomial.aeval rest h at heq
      rw [heq]; exact hh
    rw [hf₀_eq, Ideal.mem_span_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    by_contra hh0
    have hren_ne : MvPolynomial.rename (Subtype.val : {j : Fin s // j ≠ i₀} → Fin s) h ≠ 0 :=
      fun h0 => hh0 (MvPolynomial.rename_injective _ Subtype.val_injective (by simpa using h0))
    have hk_ne : k ≠ 0 := fun h0 => hren_ne (by rw [hk, h0, mul_zero])
    have hdeg_ren : MvPolynomial.degreeOf i₀ (MvPolynomial.rename Subtype.val h) = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      have hcoeff : MvPolynomial.coeff m (MvPolynomial.rename Subtype.val h) ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hm
      by_contra hmi0
      have hzero : MvPolynomial.coeff m (MvPolynomial.rename Subtype.val h) = 0 := by
        conv_lhs => rw [MvPolynomial.as_sum h, map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, if_neg]
        intro heq
        have hi := congrArg (fun u : Fin s →₀ ℕ => u i₀) heq
        have hmap0 : (Finsupp.mapDomain Subtype.val e) i₀ = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨⟨j, hj⟩, heqj⟩; exact hj heqj
        rw [hmap0] at hi
        omega
      exact hcoeff hzero
    -- Yet `degreeOf i₀ (f₀ * k) = degreeOf i₀ f₀ + degreeOf i₀ k ≥ degreeOf i₀ f₀ > 0`!
    have hdeg_mul : MvPolynomial.degreeOf i₀ (f₀ * k) =
        MvPolynomial.degreeOf i₀ f₀ + MvPolynomial.degreeOf i₀ k :=
      MvPolynomial.degreeOf_mul_eq hf₀_ne hk_ne
    have : MvPolynomial.degreeOf i₀ (f₀ * k) = 0 := hk ▸ hdeg_ren
    omega
  have hcard_rest : (s - 1 : ℕ) ≤ varDim Q := by
    have h1 := (hrest_ind.map' (f := emb) hemb_inj).cardinalMk_le_trdeg
    rw [trdeg_quot_eq_natCast, Cardinal.mk_fintype, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique] at h1
    exact_mod_cast h1
  omega

end HomogAndDim

/-! ### Section 3 (Part 2): Hilbert-Polynomial Degree, Hypersurface Section Inequality, and AG1–AG4 -/

section DegreeAndBezout

open Polynomial
open scoped IntermediateField

private lemma mul_prod_eq_mul_div {K : Type*} [Field K] {u v p x : K} (hv : v ≠ 0) :
    u * p * x = v * p * (u / v * x) := by
  calc
    u * p * x = (v * (u / v)) * (p * x) := by rw [mul_div_cancel₀ u hv, mul_assoc]
    _ = v * (p * (u / v * x)) := by rw [mul_assoc, mul_left_comm (u / v)]
    _ = v * p * (u / v * x) := by rw [← mul_assoc]

private lemma ring_mul_pow {R : Type*} [CommRing R] (a b c d : R) :
    a * b * (c * d) = a * c * (b * d) := by ring

private lemma ring_add_pow {R : Type*} [CommRing R] (a b c d : R) :
    (a + b) * (c * d) = a * c * d + b * d * c := by ring

private lemma ring_cross_mul {R : Type*} [CommRing R] (a b c : R) :
    a * b * c = a * c * b := by ring

private lemma ring_neg_mul4 {R : Type*} [CommRing R] (x a b y : R) :
    x * (-a * (b * y)) = (-a * b) * (x * y) := by ring

private lemma ring_mul_reorder4 {R : Type*} [CommRing R] (a b c d : R) :
    a * b * d * c = a * (b * c) * d := by ring

/-- Shifting a nonzero polynomial `p ∈ ℚ[X]` by `X - a` preserves `natDegree` and `leadingCoeff`. -/
lemma poly_comp_sub_spec (p : Polynomial ℚ) (a : ℕ) (hp : p ≠ 0) :
    p.comp (Polynomial.X - Polynomial.C (a : ℚ)) ≠ 0 ∧
    (p.comp (Polynomial.X - Polynomial.C (a : ℚ))).natDegree = p.natDegree ∧
    (p.comp (Polynomial.X - Polynomial.C (a : ℚ))).leadingCoeff = p.leadingCoeff := by
  let q : Polynomial ℚ := Polynomial.X - Polynomial.C (a : ℚ)
  have hq_mon : q.Monic := Polynomial.monic_X_sub_C (a : ℚ)
  have hq_deg : q.natDegree = 1 := Polynomial.natDegree_X_sub_C (a : ℚ)
  have hnd : (p.comp q).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, hq_deg, mul_one]
  have hlc : (p.comp q).leadingCoeff = p.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [hq_deg]; exact one_ne_zero), hq_mon.leadingCoeff,
      one_pow, mul_one]
  have hne : p.comp q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    exact Polynomial.leadingCoeff_ne_zero.mpr hp hlc.symm
  exact ⟨hne, hnd, hlc⟩

/-- Backward difference `p(X) - p(X - m)` for `m ≥ 1` and `p.natDegree ≥ 1` has degree
`p.natDegree - 1` and leading coefficient `m * p.natDegree * p.leadingCoeff`. -/
lemma poly_diff_shift_spec (p : Polynomial ℚ) (m : ℕ) (hm : 1 ≤ m) (hdeg : 1 ≤ p.natDegree) :
    let q := p - p.comp (Polynomial.X - Polynomial.C (m : ℚ))
    q ≠ 0 ∧ q.natDegree = p.natDegree - 1 ∧
    q.leadingCoeff = (m : ℚ) * (p.natDegree : ℚ) * p.leadingCoeff := by
  dsimp only
  let d := p.natDegree
  have hp_ne : p ≠ 0 := fun h => by simp [h] at hdeg
  have hpow_coeff : ∀ (j k : ℕ),
      ((Polynomial.X - Polynomial.C (m : ℚ)) ^ j).coeff k =
      if k ≤ j then (j.choose k : ℚ) * (-(m : ℚ)) ^ (j - k) else 0 := by
    intro j k
    have hsub : Polynomial.X - Polynomial.C (m : ℚ) = Polynomial.X + Polynomial.C (-(m : ℚ)) := by
      simp [sub_eq_add_neg]
    rw [hsub, add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (j + 1),
        (Polynomial.X ^ i * Polynomial.C (-(m : ℚ)) ^ (j - i) * (j.choose i : Polynomial ℚ)).coeff k =
        if i = k then (j.choose k : ℚ) * (-(m : ℚ)) ^ (j - k) else 0 := by
      intro i _
      rw [← map_pow, ← map_natCast Polynomial.C, mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ i),
        Polynomial.coeff_C_mul_X_pow]
      by_cases hik : i = k
      · subst hik; simp [mul_comm]
      · simp [hik, Ne.symm hik]
    rw [Finset.sum_congr rfl hterm]
    by_cases hkj : k ≤ j
    · rw [if_pos hkj, Finset.sum_eq_single k]
      · simp
      · intro i _ hne; exact if_neg hne
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hkj]
      exact Finset.sum_eq_zero fun i hi => if_neg (by rw [Finset.mem_range] at hi; omega)
  have hcomp_coeff : ∀ k : ℕ,
      (p.comp (Polynomial.X - Polynomial.C (m : ℚ))).coeff k =
      ∑ j ∈ Finset.range (d + 1), p.coeff j * (if k ≤ j then (j.choose k : ℚ) * (-(m : ℚ)) ^ (j - k) else 0) := by
    intro k
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    have hsub : p.support ⊆ Finset.range (d + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))
    rw [Finset.sum_subset hsub (fun j _ hnot => by
      simp [Polynomial.notMem_support_iff.mp hnot])]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul, hpow_coeff j k]
  let q := p - p.comp (Polynomial.X - Polynomial.C (m : ℚ))
  have hq_high : ∀ k ≥ d, q.coeff k = 0 := by
    intro k hk
    simp only [q, Polynomial.coeff_sub, hcomp_coeff k]
    by_cases hkd : k = d
    · subst hkd
      rw [Finset.sum_eq_single d]
      · simp [d]
      · intro j hj hne
        have hlt : j < d := by rw [Finset.mem_range] at hj; omega
        rw [if_neg (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
    · have hgt : d < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      have h0 : ∑ j ∈ Finset.range (d + 1),
          p.coeff j * (if k ≤ j then (j.choose k : ℚ) * (-(m : ℚ)) ^ (j - k) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [if_neg (by omega), mul_zero]
      rw [h0, sub_zero]
  have hq_top : q.coeff (d - 1) = (m : ℚ) * (d : ℚ) * p.leadingCoeff := by
    simp only [q, Polynomial.coeff_sub, hcomp_coeff (d - 1)]
    have hsplit : Finset.range (d + 1) = insert d (insert (d - 1) (Finset.range (d - 1))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    have hrest : ∑ j ∈ Finset.range (d - 1),
        p.coeff j * (if d - 1 ≤ j then (j.choose (d - 1) : ℚ) * (-(m : ℚ)) ^ (j - (d - 1)) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [Finset.mem_range] at hj; rw [if_neg (by omega), mul_zero]
    rw [hrest, add_zero, if_pos (by omega : d - 1 ≤ d), if_pos le_rfl]
    have hsub1 : d - (d - 1) = 1 := by omega
    have hch1 : d.choose (d - 1) = d := by
      have := Nat.choose_symm (by omega : d - 1 ≤ d)
      rw [hsub1, Nat.choose_one_right] at this
      exact this.symm
    rw [hsub1, hch1, pow_one, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one]
    have hlc : p.coeff d = p.leadingCoeff := rfl
    rw [hlc]; ring
  have hq_top_ne : q.coeff (d - 1) ≠ 0 := by
    rw [hq_top]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)))
      (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  have hq_ne : q ≠ 0 := fun h0 => hq_top_ne (by simp [h0])
  have hq_deg : q.natDegree = d - 1 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hq_top_ne)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact hq_high k (by omega)
  refine ⟨hq_ne, hq_deg, ?_⟩
  rw [Polynomial.leadingCoeff, hq_deg, hq_top]

/-- Exact Hilbert-function difference when cutting a homogeneous prime ideal `H` by a
homogeneous polynomial `F ∉ H` of degree `d`. -/
lemma hilbertFn_quot_sup_homog {m d : ℕ} {H : Ideal (MvPolynomial (Fin m) ℂ)}
    (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime)
    {F : MvPolynomial (Fin m) ℂ} (hF_hom : F.IsHomogeneous d) (hF_not : F ∉ H) :
    let H' := H ⊔ Ideal.span {F}
    let hH'_hom : IsHomogIdeal H' :=
      isHomogIdeal_sup hH_hom (isHomogIdeal_span _ fun _ hf => ⟨d, hf ▸ hF_hom⟩)
    ∀ n : ℕ, d ≤ n →
      (GradedData.ofHomogIdeal H hH_hom).hilbertFn n =
        (GradedData.ofHomogIdeal H hH_hom).hilbertFn (n - d) +
        (GradedData.ofHomogIdeal H' hH'_hom).hilbertFn n := by
  intro H' hH'_hom n hn
  let G := GradedData.ofHomogIdeal H hH_hom
  let G' := GradedData.ofHomogIdeal H' hH'_hom
  have := G.fin_piece n
  let π : (MvPolynomial (Fin m) ℂ ⧸ H) →ₗ[ℂ] (MvPolynomial (Fin m) ℂ ⧸ H') :=
    Submodule.mapQ (H.restrictScalars ℂ) (H'.restrictScalars ℂ) LinearMap.id
      (fun _ hx => (le_sup_left : H ≤ H') hx)
  let proj : G.piece n →ₗ[ℂ] G'.piece n :=
    { toFun := fun x => ⟨π x.1, by
        obtain ⟨g, hg, heq⟩ := Submodule.mem_map.mp x.2
        rw [← heq]
        exact Submodule.mem_map.mpr ⟨g, hg, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (map_add π _ _)
      map_smul' := fun c x => Subtype.ext (map_smul π c x.1) }
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨y, hy⟩
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨Ideal.Quotient.mk H g, Submodule.mem_map.mpr ⟨g, hg, rfl⟩⟩, rfl⟩
  let mulF : G.piece (n - d) →ₗ[ℂ] LinearMap.ker proj :=
    { toFun := fun x =>
        ⟨⟨F • x.1, by
            have := G.smul_piece hF_hom x.2
            rwa [add_comm, Nat.sub_add_cancel hn] at this⟩, by
          rw [LinearMap.mem_ker]
          apply Subtype.ext
          obtain ⟨g, _, heq⟩ := Submodule.mem_map.mp x.2
          have hx : x.1 = Ideal.Quotient.mk H g := heq.symm
          change π (F • x.1) = 0
          rw [hx]
          change Ideal.Quotient.mk H' (F * g) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact H'.mul_mem_right g (Ideal.mem_sup_right (Ideal.subset_span rfl))⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (smul_add F _ _))
      map_smul' := fun c x => Subtype.ext (Subtype.ext (by
        change F • (c • x.1) = c • (F • x.1); exact smul_comm F c x.1)) }
  have hmulF_inj : Function.Injective mulF := by
    intro x₁ x₂ h
    have heq : F • x₁.1 = F • x₂.1 := congrArg (fun z => z.1.1) h
    obtain ⟨g₁, _, hg₁⟩ := Submodule.mem_map.mp x₁.2
    obtain ⟨g₂, _, hg₂⟩ := Submodule.mem_map.mp x₂.2
    have h1 : x₁.1 = Ideal.Quotient.mk H g₁ := hg₁.symm
    have h2 : x₂.1 = Ideal.Quotient.mk H g₂ := hg₂.symm
    apply Subtype.ext
    rw [h1, h2, Ideal.Quotient.eq]
    rw [h1, h2] at heq
    have hFsub : F * (g₁ - g₂) ∈ H := by
      have : Ideal.Quotient.mk H (F * g₁) = Ideal.Quotient.mk H (F * g₂) := heq
      rw [Ideal.Quotient.eq, ← mul_sub] at this
      exact this
    exact (hH_prime.mem_or_mem hFsub).resolve_left hF_not
  have hmulF_surj : Function.Surjective mulF := by
    rintro ⟨⟨z, hz⟩, hker⟩
    obtain ⟨g, hg_mem, hg_eq⟩ := Submodule.mem_map.mp hz
    have hg_hom : g.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n g).mp hg_mem
    have hg_H' : g ∈ H' := by
      have h0 : π z = 0 := congrArg Subtype.val hker
      rw [← hg_eq] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Submodule.mem_sup] at hg_H'
    obtain ⟨a, ha, b, hb, hab⟩ := hg_H'
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨q, rfl⟩ := hb
    have hcomp := congrArg (MvPolynomial.homogeneousComponent n) hab
    rw [map_add, MvPolynomial.homogeneousComponent_eq_self hg_hom, homogeneousComponent_mul] at hcomp
    have hFq : ∑ i ∈ Finset.range (n + 1),
        MvPolynomial.homogeneousComponent i F * MvPolynomial.homogeneousComponent (n - i) q =
        F * MvPolynomial.homogeneousComponent (n - d) q := by
      rw [Finset.sum_eq_single d]
      · rw [MvPolynomial.homogeneousComponent_eq_self hF_hom]
      · intro i _ hne
        rw [homogeneousComponent_of_isHomogeneous hF_hom, if_neg hne.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hFq] at hcomp
    refine ⟨⟨Ideal.Quotient.mk H (MvPolynomial.homogeneousComponent (n - d) q),
      Submodule.mem_map.mpr ⟨_, MvPolynomial.homogeneousComponent_mem (n - d) q, rfl⟩⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    change Ideal.Quotient.mk H (F * MvPolynomial.homogeneousComponent (n - d) q) = z
    rw [← hg_eq]
    change Ideal.Quotient.mk H (F * MvPolynomial.homogeneousComponent (n - d) q) = Ideal.Quotient.mk H g
    rw [Ideal.Quotient.eq, ← hcomp]
    have : F * MvPolynomial.homogeneousComponent (n - d) q -
        (MvPolynomial.homogeneousComponent n a + F * MvPolynomial.homogeneousComponent (n - d) q) =
        -MvPolynomial.homogeneousComponent n a := by ring
    rw [this]
    exact H.neg_mem (hH_hom a ha n)
  have hrk := LinearMap.finrank_range_add_finrank_ker proj
  rw [LinearMap.range_eq_top.mpr hproj_surj, finrank_top,
    ← (LinearEquiv.ofBijective mulF ⟨hmulF_inj, hmulF_surj⟩).finrank_eq, add_comm] at hrk
  exact hrk.symm

lemma hilbertPoly_quot_sup_homog {m d : ℕ} {H : Ideal (MvPolynomial (Fin m) ℂ)}
    (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime)
    {F : MvPolynomial (Fin m) ℂ} (hF_hom : F.IsHomogeneous d) (hF_not : F ∉ H) :
    let H' := H ⊔ Ideal.span {F}
    let hH'_hom : IsHomogIdeal H' :=
      isHomogIdeal_sup hH_hom (isHomogIdeal_span _ fun _ hf => ⟨d, hf ▸ hF_hom⟩)
    (GradedData.ofHomogIdeal H' hH'_hom).hilbertPoly =
      (GradedData.ofHomogIdeal H hH_hom).hilbertPoly -
      (GradedData.ofHomogIdeal H hH_hom).hilbertPoly.comp (Polynomial.X - Polynomial.C (d : ℚ)) := by
  intro H' hH'_hom
  let G := GradedData.ofHomogIdeal H hH_hom
  let G' := GradedData.ofHomogIdeal H' hH'_hom
  obtain ⟨N₀, hN₀⟩ := G.hilbertPoly_spec
  refine G'.hilbertPoly_eq_of_eventually _ ⟨N₀ + d, fun n hn => ?_⟩
  have hfn := hilbertFn_quot_sup_homog hH_hom hH_prime hF_hom hF_not n (by omega)
  have hfn_q : (G.hilbertFn n : ℚ) = (G.hilbertFn (n - d) : ℚ) + (G'.hilbertFn n : ℚ) := by
    exact_mod_cast hfn
  have h1 := hN₀ n (by omega)
  have h2 := hN₀ (n - d) (by omega)
  have hcast : ((n - d : ℕ) : ℚ) = (n : ℚ) - (d : ℚ) := Nat.cast_sub (by omega)
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
  rw [← hcast, ← h2, ← h1]
  linarith

/-- If a homogeneous prime ideal `H ⊆ ℂ[X_0, ..., X_{m-1}]` has `varDim H = 0`, then every
variable `X i` lies in `H`, and its Hilbert polynomial is `0`. -/
lemma homogPrime_varDim_zero {m : ℕ} {H : Ideal (MvPolynomial (Fin m) ℂ)}
    (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime) (hdim : varDim H = 0) :
    (∀ i : Fin m, MvPolynomial.X i ∈ H) ∧
    (GradedData.ofHomogIdeal H hH_hom).hilbertPoly = 0 := by
  have hmax : H.IsMaximal := (varDim_eq_zero_iff_isMaximal H).mp hdim
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hmax
  have hX_mem : ∀ i : Fin m, MvPolynomial.X i ∈ H := fun i => by
    have hmem : MvPolynomial.X i - MvPolynomial.C (x i) ∈ H := by
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp [MvPolynomial.aeval_def]
    have h1 := hH_hom _ hmem 1
    rw [map_sub, MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X (R := ℂ) i),
      homogeneousComponent_of_isHomogeneous (MvPolynomial.isHomogeneous_C (Fin m) (x i)),
      if_neg (by omega), sub_zero] at h1
    exact h1
  refine ⟨hX_mem, (GradedData.ofHomogIdeal H hH_hom).hilbertPoly_eq_of_eventually 0 ⟨1, fun n hn => ?_⟩⟩
  have hbot : (GradedData.ofHomogIdeal H hH_hom).piece n = ⊥ := by
    rw [eq_bot_iff]
    rintro y hy
    rw [Submodule.mem_bot]
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
    change Ideal.Quotient.mk H g = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hg_hom : g.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n g).mp hg
    rw [MvPolynomial.as_sum g]
    refine H.sum_mem fun e he => ?_
    have he_deg : e.degree = n := by
      have := hg_hom (MvPolynomial.mem_support_iff.mp he)
      rwa [finsupp_weight_one_eq_sum] at this
    have hsum_pos : 0 < ∑ i : Fin m, e i := by rw [← finsupp_degree_eq_sum]; omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hpow : (MvPolynomial.X i₀ : MvPolynomial (Fin m) ℂ) ^ e i₀ ∈ H := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi₀
      rw [hk, pow_succ]
      exact H.mul_mem_left _ (hX_mem i₀)
    exact H.mul_mem_left _ (H.mul_mem_right _ hpow)
  rw [GradedData.hilbertFn, hbot]; simp

/-- If a homogeneous prime ideal `H ⊆ ℂ[X_0, ..., X_{m-1}]` has `varDim H = 1`, then its
Hilbert polynomial is the constant polynomial `1`. -/
lemma homogPrime_varDim_one {m : ℕ} {H : Ideal (MvPolynomial (Fin m) ℂ)}
    (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime) (hdim : varDim H = 1) :
    (GradedData.ofHomogIdeal H hH_hom).hilbertPoly = 1 := by
  classical
  have hex_i0 : ∃ i₀ : Fin m, MvPolynomial.X i₀ ∉ H := by
    by_contra h
    push Not at h
    have hmax : H = MvPolynomial.vanishingIdeal ℂ ({(0 : Fin m → ℂ)}) := by
      refine le_antisymm ?_ ?_
      · intro f hf
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
        have h0 : MvPolynomial.homogeneousComponent 0 f ∈ H := hH_hom f hf 0
        have h0_eq : MvPolynomial.homogeneousComponent 0 f = MvPolynomial.C (MvPolynomial.coeff 0 f) := by
          ext d
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
          by_cases hd : d = 0
          · subst hd; simp
          · have hdeg_ne : d.degree ≠ 0 := by
              intro hdeg0
              apply hd
              ext i
              have hle : d i ≤ ∑ j : Fin m, d j :=
                Finset.single_le_sum (f := fun j : Fin m => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              rw [← finsupp_degree_eq_sum] at hle
              rw [Finsupp.coe_zero, Pi.zero_apply]; omega
            rw [if_neg hdeg_ne, if_neg (Ne.symm hd)]
        rw [h0_eq] at h0
        have hc0 : MvPolynomial.coeff 0 f = 0 := by
          by_contra hc
          exact hH_prime.ne_top (Ideal.eq_top_of_isUnit_mem H h0 ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C))
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        have h0eval : ∑ d ∈ f.support, MvPolynomial.coeff d f * ∏ i : Fin m, (0 : ℂ) ^ d i =
            MvPolynomial.coeff 0 f := by
          by_cases h0s : (0 : Fin m →₀ ℕ) ∈ f.support
          · rw [Finset.sum_eq_single 0]
            · simp
            · intro d _ hd0
              have hex : ∃ i : Fin m, d i ≠ 0 := by
                by_contra hnone; push Not at hnone; exact hd0 (Finsupp.ext hnone)
              obtain ⟨i, hi⟩ := hex
              have hprod0 : ∏ j : Fin m, (0 : ℂ) ^ d j = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
              rw [hprod0, mul_zero]
            · intro hm0; exact absurd h0s hm0
          · rw [MvPolynomial.notMem_support_iff.mp h0s]
            refine Finset.sum_eq_zero fun d hd => ?_
            have hd0 : d ≠ 0 := fun h0' => h0s (h0' ▸ hd)
            have hex : ∃ i : Fin m, d i ≠ 0 := by
              by_contra hnone; push Not at hnone; exact hd0 (Finsupp.ext hnone)
            obtain ⟨i, hi⟩ := hex
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
        simpa [MvPolynomial.algebraMap_eq, hc0] using h0eval
      · intro f hf
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hf
        rw [MvPolynomial.as_sum f]
        refine H.sum_mem fun e he => ?_
        by_cases he0 : e = 0
        · subst he0
          have hc0 : MvPolynomial.coeff 0 f = 0 := by
            have h1 := hf
            rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h1
            have h0eval : ∑ d ∈ f.support, MvPolynomial.coeff d f * ∏ i : Fin m, (0 : ℂ) ^ d i =
                MvPolynomial.coeff 0 f := by
              rw [Finset.sum_eq_single 0]
              · simp
              · intro d _ hd0
                have hex : ∃ i : Fin m, d i ≠ 0 := by
                  by_contra hnone; push Not at hnone; exact hd0 (Finsupp.ext hnone)
                obtain ⟨i, hi⟩ := hex
                rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
              · intro hm0; exact absurd he hm0
            simpa [MvPolynomial.algebraMap_eq] using h0eval.symm.trans h1
          exact absurd hc0 (MvPolynomial.mem_support_iff.mp he)
        · have hex : ∃ i : Fin m, e i ≠ 0 := by
            by_contra hnone; push Not at hnone; exact he0 (Finsupp.ext hnone)
          obtain ⟨i, hi⟩ := hex
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
          rw [hk, pow_succ]
          exact H.mul_mem_left _ (H.mul_mem_right _ (H.mul_mem_left _ (h i)))
    have h0 := (varDim_eq_zero_iff_isMaximal H).mpr
      ((MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).mpr ⟨0, hmax⟩)
    omega
  obtain ⟨i₀, hi₀⟩ := hex_i0
  -- Every `X i` is a scalar multiple of `X i₀` modulo `H`!
  have hlin : ∀ i : Fin m, ∃ c : ℂ, MvPolynomial.X i - MvPolynomial.C c * MvPolynomial.X i₀ ∈ H := by
    intro i
    by_cases hii : i = i₀
    · subst hii; exact ⟨1, by simp⟩
    · -- Since `varDim H = 1`, `{mk H (X i₀), mk H (X i)}` is algebraically dependent over `ℂ`!
      let pair : Fin 2 → MvPolynomial (Fin m) ℂ ⧸ H :=
        fun k => if k = 0 then Ideal.Quotient.mk H (MvPolynomial.X i₀) else Ideal.Quotient.mk H (MvPolynomial.X i)
      have hdep : ¬ AlgebraicIndependent ℂ pair := by
        intro hind
        have hle := hind.cardinalMk_le_trdeg
        rw [trdeg_quot_eq_natCast, hdim, Cardinal.mk_fintype, Fintype.card_fin] at hle
        have h21 : (2 : ℕ) ≤ 1 := by exact_mod_cast hle
        omega
      rw [algebraicIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨P, hP_eval, hP_ne⟩ := hdep
      -- Take any degree `d` where `homogeneousComponent d P ≠ 0`.
      obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hP_ne
      let d := e₀.degree
      let Q := MvPolynomial.homogeneousComponent d P
      have hQ_ne : Q ≠ 0 := by
        intro h0
        have hc := congrArg (MvPolynomial.coeff e₀) h0
        rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at hc
        exact MvPolynomial.mem_support_iff.mp he₀ hc
      have hQ_hom : Q.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d P
      -- Map `P` to `MvPolynomial (Fin m) ℂ` sending `0 ↦ X i₀`, `1 ↦ X i`:
      let emb : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
        MvPolynomial.aeval fun k : Fin 2 => if k = 0 then MvPolynomial.X i₀ else MvPolynomial.X i
      have hemb_P : emb P ∈ H := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hcomp : (Ideal.Quotient.mkₐ ℂ H).comp emb = MvPolynomial.aeval pair :=
          MvPolynomial.algHom_ext fun k => by fin_cases k <;> simp [emb, pair]
        exact (AlgHom.congr_fun hcomp P).trans hP_eval
      have hemb_Q_eq : MvPolynomial.homogeneousComponent d (emb P) = emb Q := by
        have hhom_emb : ∀ (k : ℕ) (f : MvPolynomial (Fin 2) ℂ), f.IsHomogeneous k → (emb f).IsHomogeneous k := by
          intro k f hf
          rw [MvPolynomial.as_sum f, map_sum]
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
          have hed : e.degree = k := by
            have := hf (MvPolynomial.mem_support_iff.mp he)
            rwa [finsupp_weight_one_eq_sum] at this
          rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            map_prod, Fin.prod_univ_two]
          simp only [emb, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, MvPolynomial.aeval_X,
            ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one]
          have h1 : (MvPolynomial.C (MvPolynomial.coeff e f) : MvPolynomial (Fin m) ℂ).IsHomogeneous 0 :=
            MvPolynomial.isHomogeneous_C _ _
          have h2 : ((MvPolynomial.X i₀ : MvPolynomial (Fin m) ℂ) ^ e 0).IsHomogeneous (e 0) := by
            simpa using (MvPolynomial.isHomogeneous_X (R := ℂ) i₀).pow (e 0)
          have h3 : ((MvPolynomial.X i : MvPolynomial (Fin m) ℂ) ^ e 1).IsHomogeneous (e 1) := by
            simpa using (MvPolynomial.isHomogeneous_X (R := ℂ) i).pow (e 1)
          have hsum : 0 + (e 0 + e 1) = k := by
            rw [zero_add, ← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact hed
          simpa [hsum] using h1.mul (h2.mul h3)
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P, map_sum, map_sum]
        rw [Finset.sum_eq_single d]
        · exact MvPolynomial.homogeneousComponent_eq_self (hhom_emb d Q hQ_hom)
        · intro k _ hne
          rw [homogeneousComponent_of_isHomogeneous (hhom_emb k _ (MvPolynomial.homogeneousComponent_isHomogeneous k P)),
            if_neg hne]
        · intro hnot
          have hle : d ≤ P.totalDegree := MvPolynomial.le_totalDegree he₀
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
      have hemb_Q : emb Q ∈ H := hemb_Q_eq ▸ hH_hom (emb P) hemb_P d
      -- Write `Q` as a univariate polynomial `q_uni(T)` of degree ≤ d in `X 1` (setting `X 0 ↦ 1`)!
      let q_uni : Polynomial ℂ := MvPolynomial.aeval (fun k : Fin 2 => if k = 0 then (1 : Polynomial ℂ) else Polynomial.X) Q
      have hq_uni_ne : q_uni ≠ 0 := by
        intro h0
        apply hQ_ne
        ext e
        rw [MvPolynomial.coeff_zero]
        by_cases hed : e.degree = d
        · have he1 : e 1 ≤ d := by
            have : e 0 + e 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact hed
            omega
          have hc := congrArg (fun f : Polynomial ℂ => f.coeff (e 1)) h0
          rw [Polynomial.coeff_zero] at hc
          have hcoeff_q : q_uni.coeff (e 1) = MvPolynomial.coeff e Q := by
            dsimp [q_uni]
            conv_lhs => rw [MvPolynomial.as_sum Q, map_sum, Polynomial.finsetSum_coeff]
            by_cases hes : e ∈ Q.support
            · rw [Finset.sum_eq_single e]
              · rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                  map_prod, Fin.prod_univ_two]
                simp
              · intro e' he' hne
                have he'd : e'.degree = d := by
                  have := hQ_hom (MvPolynomial.mem_support_iff.mp he')
                  rwa [finsupp_weight_one_eq_sum] at this
                have hne1 : e' 1 ≠ e 1 := by
                  intro h1
                  have s1 : e 0 + e 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact hed
                  have s2 : e' 0 + e' 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact he'd
                  have h0eq : e' 0 = e 0 := by omega
                  apply hne; ext k; fin_cases k
                  · exact h0eq
                  · exact h1
                rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                  map_prod, Fin.prod_univ_two]
                simp [Ne.symm hne1]
              · intro h; exact absurd hes h
            · rw [MvPolynomial.notMem_support_iff.mp hes]
              refine Finset.sum_eq_zero fun e' he' => ?_
              have he'd : e'.degree = d := by
                have := hQ_hom (MvPolynomial.mem_support_iff.mp he')
                rwa [finsupp_weight_one_eq_sum] at this
              have hne1 : e' 1 ≠ e 1 := by
                intro h1
                have s1 : e 0 + e 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact hed
                have s2 : e' 0 + e' 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact he'd
                have h0eq : e' 0 = e 0 := by omega
                apply hes
                have heq : e' = e := by
                  ext k; fin_cases k
                  · exact h0eq
                  · exact h1
                exact heq ▸ he'
              rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                map_prod, Fin.prod_univ_two]
              simp [Ne.symm hne1]
          rwa [hcoeff_q] at hc
        · exact hQ_hom.coeff_eq_zero hed
      -- Homogenizing `q_uni` reproduces `emb Q`: `emb Q = X i₀^(d - q_uni.natDegree) * ∏ (X i - r * X i₀) * C lc`!
      have hq_deg_le : q_uni.natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        dsimp [q_uni]
        rw [MvPolynomial.as_sum Q, map_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun e he => ?_
        have hed : e.degree = d := by
          have := hQ_hom (MvPolynomial.mem_support_iff.mp he)
          rwa [finsupp_weight_one_eq_sum] at this
        have he1 : e 1 ≤ d := by
          have : e 0 + e 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact hed
          omega
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          map_prod, Fin.prod_univ_two]
        simp [show k ≠ e 1 by omega]
      -- Evaluate `emb Q` via the fraction field `ℂ(X i₀, X i)` or directly via homogenization of `q_uni.Splits`!
      have hsplit := IsAlgClosed.splits q_uni
      have hq_prod := hsplit.eq_prod_roots
      -- Homogenize any `f : Polynomial ℂ` of degree `≤ n` into `MvPolynomial (Fin m) ℂ` with `(X i₀, X i)`:
      let hom2 (n : ℕ) (f : Polynomial ℂ) : MvPolynomial (Fin m) ℂ :=
        ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (f.coeff k) *
          (MvPolynomial.X i₀) ^ (n - k) * (MvPolynomial.X i) ^ k
      have hhom2_eq : hom2 d q_uni = emb Q := by
        dsimp [hom2]
        rw [MvPolynomial.as_sum Q, map_sum]
        have hcoeff_q : ∀ k ∈ Finset.range (d + 1),
            q_uni.coeff k = MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun a : Fin 2 => if a = 0 then d - k else k)) Q := by
          intro k hk
          have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          let ek : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a : Fin 2 => if a = 0 then d - k else k)
          dsimp [q_uni]
          conv_lhs => rw [MvPolynomial.as_sum Q, map_sum, Polynomial.finsetSum_coeff]
          by_cases hmem : ek ∈ Q.support
          · rw [Finset.sum_eq_single ek]
            · rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                map_prod, Fin.prod_univ_two]
              simp [ek]
            · intro e' he' hne
              have he'd : e'.degree = d := by
                have := hQ_hom (MvPolynomial.mem_support_iff.mp he')
                rwa [finsupp_weight_one_eq_sum] at this
              have hne1 : e' 1 ≠ k := by
                intro h1
                have s2 : e' 0 + e' 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact he'd
                have h0eq : e' 0 = d - k := by omega
                apply hne; ext a; fin_cases a
                · simp [ek, h0eq]
                · simp [ek, h1]
              rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                map_prod, Fin.prod_univ_two]
              simp [Ne.symm hne1]
            · intro h; exact absurd hmem h
          · rw [MvPolynomial.notMem_support_iff.mp hmem]
            refine Finset.sum_eq_zero fun e' he' => ?_
            have he'd : e'.degree = d := by
              have := hQ_hom (MvPolynomial.mem_support_iff.mp he')
              rwa [finsupp_weight_one_eq_sum] at this
            have hne1 : e' 1 ≠ k := by
              intro h1
              have s2 : e' 0 + e' 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact he'd
              have h0eq : e' 0 = d - k := by omega
              apply hmem
              have heq : e' = ek := by
                ext a; fin_cases a
                · simp [ek, h0eq]
                · simp [ek, h1]
              exact heq ▸ he'
            rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              map_prod, Fin.prod_univ_two]
            simp [Ne.symm hne1]
        rw [Finset.sum_congr rfl fun k hk => by rw [hcoeff_q k hk]]
        symm
        refine Finset.sum_bij_ne_zero (fun e _ _ => e 1) ?_ ?_ ?_ ?_
        · intro e he _
          have hed : e.degree = d := by
            have := hQ_hom (MvPolynomial.mem_support_iff.mp he)
            rwa [finsupp_weight_one_eq_sum] at this
          have : e 0 + e 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact hed
          exact Finset.mem_range.mpr (by omega)
        · intro e₁ he₁ _ e₂ he₂ _ h1
          have h1d : e₁.degree = d := by have := hQ_hom (MvPolynomial.mem_support_iff.mp he₁); rwa [finsupp_weight_one_eq_sum] at this
          have h2d : e₂.degree = d := by have := hQ_hom (MvPolynomial.mem_support_iff.mp he₂); rwa [finsupp_weight_one_eq_sum] at this
          have s1 : e₁ 0 + e₁ 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact h1d
          have s2 : e₂ 0 + e₂ 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact h2d
          have h0eq : e₁ 0 = e₂ 0 := by omega
          ext a; fin_cases a
          · exact h0eq
          · exact h1
        · intro k hk hne
          have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          let ek : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a : Fin 2 => if a = 0 then d - k else k)
          have hcek : MvPolynomial.coeff ek Q ≠ 0 := fun hc => hne (by simp [ek, hc])
          refine ⟨ek, MvPolynomial.mem_support_iff.mpr hcek, ?_, by simp [ek]⟩
          rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            map_prod, Fin.prod_univ_two]
          simp only [emb, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, MvPolynomial.aeval_X,
            ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, ek, Finsupp.equivFunOnFinite_symm_apply_apply]
          intro h0; exact hne (by rw [mul_assoc]; exact h0)
        · intro e he _
          have hed : e.degree = d := by
            have := hQ_hom (MvPolynomial.mem_support_iff.mp he)
            rwa [finsupp_weight_one_eq_sum] at this
          have s1 : e 0 + e 1 = d := by rw [← Fin.sum_univ_two, ← finsupp_degree_eq_sum]; exact hed
          have h0eq : d - e 1 = e 0 := by omega
          have he_eq : Finsupp.equivFunOnFinite.symm (fun a : Fin 2 => if a = 0 then d - e 1 else e 1) = e := by
            ext a; fin_cases a
            · simp [h0eq]
            · simp
          rw [he_eq, MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            map_prod, Fin.prod_univ_two]
          simp only [emb, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, MvPolynomial.aeval_X,
            ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, h0eq, mul_assoc]
      have hhom2_mul : ∀ (n₁ n₂ : ℕ) (f₁ f₂ : Polynomial ℂ),
          f₁.natDegree ≤ n₁ → f₂.natDegree ≤ n₂ →
          hom2 (n₁ + n₂) (f₁ * f₂) = hom2 n₁ f₁ * hom2 n₂ f₂ := by
        intro n₁ n₂ f₁ f₂ hf₁ hf₂
        let F := FractionRing (MvPolynomial (Fin m) ℂ)
        let ι : MvPolynomial (Fin m) ℂ →ₐ[ℂ] F := IsScalarTower.toAlgHom ℂ _ F
        have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
        apply hι_inj
        have hxi0 : ι (MvPolynomial.X i₀) ≠ 0 :=
          (map_ne_zero_iff _ hι_inj).mpr (MvPolynomial.X_ne_zero i₀)
        have hhom_eval : ∀ (n : ℕ) (f : Polynomial ℂ), f.natDegree ≤ n →
            ι (hom2 n f) = ι (MvPolynomial.X i₀) ^ n * Polynomial.aeval (ι (MvPolynomial.X i) / ι (MvPolynomial.X i₀)) f := by
          intro n f hf
          dsimp [hom2]
          rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [map_mul, map_pow, Algebra.smul_def, div_pow]
          have hC : ι (MvPolynomial.C (f.coeff k)) = algebraMap ℂ F (f.coeff k) := by
            rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
          rw [hC]
          have hpow : ι (MvPolynomial.X i₀) ^ n = ι (MvPolynomial.X i₀) ^ (n - k) * ι (MvPolynomial.X i₀) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hkn]
          have hxk : ι (MvPolynomial.X i₀) ^ k ≠ 0 := pow_ne_zero k hxi0
          calc
            algebraMap ℂ F (f.coeff k) * ι (MvPolynomial.X i₀) ^ (n - k) * ι (MvPolynomial.X i) ^ k
                = ι (MvPolynomial.X i₀) ^ (n - k) * (algebraMap ℂ F (f.coeff k) *
                    (ι (MvPolynomial.X i₀) ^ k * (ι (MvPolynomial.X i) ^ k / ι (MvPolynomial.X i₀) ^ k))) := by
                  rw [mul_div_cancel₀ _ hxk, mul_left_comm, mul_assoc]
            _ = (ι (MvPolynomial.X i₀) ^ (n - k) * ι (MvPolynomial.X i₀) ^ k) *
                    (algebraMap ℂ F (f.coeff k) * (ι (MvPolynomial.X i) ^ k / ι (MvPolynomial.X i₀) ^ k)) := by
                  rw [mul_left_comm (algebraMap ℂ F (f.coeff k)), ← mul_assoc]
            _ = ι (MvPolynomial.X i₀) ^ n * (algebraMap ℂ F (f.coeff k) * (ι (MvPolynomial.X i) ^ k / ι (MvPolynomial.X i₀) ^ k)) := by
                  rw [← hpow]
        rw [map_mul, hhom_eval (n₁ + n₂) (f₁ * f₂) (le_trans Polynomial.natDegree_mul_le (add_le_add hf₁ hf₂)),
          hhom_eval n₁ f₁ hf₁, hhom_eval n₂ f₂ hf₂, map_mul, pow_add, mul_mul_mul_comm]
      have hhom2_prod : ∀ (s : Multiset ℂ),
          hom2 s.card (s.map fun r => Polynomial.X - Polynomial.C r).prod =
          (s.map fun r => MvPolynomial.X i - MvPolynomial.C r * MvPolynomial.X i₀).prod := by
        intro s
        induction s using Multiset.induction with
        | empty => simp [hom2]
        | cons r s ih =>
          rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
          have hdeg_s : (s.map fun a => Polynomial.X - Polynomial.C a).prod.natDegree ≤ s.card := by
            have := Polynomial.natDegree_multiset_prod_le (s.map fun a => Polynomial.X - Polynomial.C a)
            refine le_trans this ?_
            rw [Multiset.map_map]
            have : (s.map (fun a => (Polynomial.X - Polynomial.C a).natDegree)).sum = s.card := by
              have h1 : (s.map fun a => (Polynomial.X - Polynomial.C a).natDegree) = s.map (fun _ => 1) := by
                congr 1; ext a; exact Polynomial.natDegree_X_sub_C a
              rw [h1]; simp
            exact le_of_eq this
          have hlin_r : hom2 1 (Polynomial.X - Polynomial.C r) = MvPolynomial.X i - MvPolynomial.C r * MvPolynomial.X i₀ := by
            dsimp [hom2]
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            simp only [Nat.sub_zero, pow_one, pow_zero, mul_one, Nat.sub_self, one_mul,
              Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
              Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero, map_neg, map_one, neg_mul]
            rw [add_comm, sub_eq_add_neg]
          rw [add_comm, hhom2_mul 1 s.card (Polynomial.X - Polynomial.C r) _
            (le_of_eq (Polynomial.natDegree_X_sub_C r)) hdeg_s, hlin_r, ih]
      have hcard_roots : q_uni.roots.card = q_uni.natDegree :=
        hsplit.natDegree_eq_card_roots.symm
      have hfactor : emb Q = MvPolynomial.C q_uni.leadingCoeff * (MvPolynomial.X i₀) ^ (d - q_uni.natDegree) *
          (q_uni.roots.map fun r => MvPolynomial.X i - MvPolynomial.C r * MvPolynomial.X i₀).prod := by
        have hd_split : d = (d - q_uni.natDegree) + q_uni.roots.card := by omega
        have hq_eq : q_uni = Polynomial.C q_uni.leadingCoeff *
            (q_uni.roots.map fun r => Polynomial.X - Polynomial.C r).prod := hq_prod
        have hdeg_prod : (q_uni.roots.map fun r => Polynomial.X - Polynomial.C r).prod.natDegree ≤ q_uni.roots.card := by
          rw [hcard_roots]
          have h1 := congrArg Polynomial.natDegree hq_eq
          rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hq_uni_ne)] at h1
          exact le_of_eq h1.symm
        have h1 := hhom2_mul (d - q_uni.natDegree) q_uni.roots.card
          (Polynomial.C q_uni.leadingCoeff)
          (q_uni.roots.map fun r => Polynomial.X - Polynomial.C r).prod
          (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _) hdeg_prod
        have h2 : hom2 (d - q_uni.natDegree) (Polynomial.C q_uni.leadingCoeff) =
            MvPolynomial.C q_uni.leadingCoeff * (MvPolynomial.X i₀) ^ (d - q_uni.natDegree) := by
          dsimp [hom2]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro k _ hk0
            rw [Polynomial.coeff_C, if_neg hk0, map_zero, zero_mul, zero_mul]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
        calc
          emb Q = hom2 d q_uni := hhom2_eq.symm
          _ = hom2 ((d - q_uni.natDegree) + q_uni.roots.card)
                (Polynomial.C q_uni.leadingCoeff * (q_uni.roots.map fun r => Polynomial.X - Polynomial.C r).prod) := by
                rw [← hd_split, ← hq_eq]
          _ = hom2 (d - q_uni.natDegree) (Polynomial.C q_uni.leadingCoeff) *
                hom2 q_uni.roots.card (q_uni.roots.map fun r => Polynomial.X - Polynomial.C r).prod := h1
          _ = _ := by rw [h2, hhom2_prod]
      rw [hfactor] at hemb_Q
      have hlc_ne : (MvPolynomial.C q_uni.leadingCoeff : MvPolynomial (Fin m) ℂ) ∉ H := fun hmem =>
        hH_prime.ne_top (Ideal.eq_top_of_isUnit_mem H hmem
          ((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq_uni_ne)).map MvPolynomial.C))
      have hpow_ne : (MvPolynomial.X i₀ : MvPolynomial (Fin m) ℂ) ^ (d - q_uni.natDegree) ∉ H :=
        fun hmem => hi₀ (hH_prime.mem_of_pow_mem _ hmem)
      have hprod_mem : (q_uni.roots.map fun r => MvPolynomial.X i - MvPolynomial.C r * MvPolynomial.X i₀).prod ∈ H :=
        (hH_prime.mem_or_mem hemb_Q).resolve_left fun h1 =>
          (hH_prime.mem_or_mem h1).elim hlc_ne hpow_ne
      -- A prime ideal containing a multiset product contains one of its factors!
      have hmem_fac : ∀ s : Multiset (MvPolynomial (Fin m) ℂ), s.prod ∈ H → ∃ f ∈ s, f ∈ H := by
        intro s
        induction s using Multiset.induction with
        | empty =>
          intro h1
          exact absurd (Ideal.eq_top_of_isUnit_mem H h1 isUnit_one) hH_prime.ne_top
        | cons a s ih =>
          rw [Multiset.prod_cons]
          intro h
          rcases hH_prime.mem_or_mem h with ha | hs
          · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
          · obtain ⟨f, hf, hfH⟩ := ih hs
            exact ⟨f, Multiset.mem_cons_of_mem hf, hfH⟩
      obtain ⟨f, hf_mem, hfH⟩ := hmem_fac _ hprod_mem
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hf_mem
      exact ⟨r, hfH⟩
  choose c hc using hlin
  -- Therefore `(ofHomogIdeal H hH_hom).hilbertFn n = 1` for EVERY `n : ℕ`!
  refine (GradedData.ofHomogIdeal H hH_hom).hilbertPoly_eq_of_eventually 1 ⟨0, fun n _ => ?_⟩
  simp only [Polynomial.eval_one, Nat.cast_eq_one]
  let G := GradedData.ofHomogIdeal H hH_hom
  let x0n : G.piece n := ⟨Ideal.Quotient.mk H ((MvPolynomial.X i₀) ^ n),
    Submodule.mem_map.mpr ⟨_, by simpa using (MvPolynomial.isHomogeneous_X (R := ℂ) i₀).pow n, rfl⟩⟩
  have hx0n_ne : x0n ≠ 0 := by
    intro h0
    have hmem : (MvPolynomial.X i₀ : MvPolynomial (Fin m) ℂ) ^ n ∈ H :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0)
    exact hi₀ (hH_prime.mem_of_pow_mem n hmem)
  have hspan : ∀ y : G.piece n, ∃ α : ℂ, y = α • x0n := by
    rintro ⟨y, hy⟩
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
    have hg_hom : g.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n g).mp hg
    -- Evaluate `g` at `c`: `g - C (eval c g) * X i₀^n ∈ H`!
    refine ⟨MvPolynomial.eval c g, Subtype.ext ?_⟩
    change Ideal.Quotient.mk H g = (MvPolynomial.eval c g) • Ideal.Quotient.mkₐ ℂ H ((MvPolynomial.X i₀) ^ n)
    rw [← map_smul, MvPolynomial.smul_eq_C_mul]
    change Ideal.Quotient.mk H g = Ideal.Quotient.mk H (MvPolynomial.C (MvPolynomial.eval c g) * (MvPolynomial.X i₀) ^ n)
    rw [Ideal.Quotient.eq]
    have hmon_sub : ∀ e : Fin m →₀ ℕ, e.degree = n →
        MvPolynomial.monomial e (1 : ℂ) - MvPolynomial.C (∏ i : Fin m, (c i) ^ e i) * (MvPolynomial.X i₀) ^ n ∈ H := by
      intro e he
      have hprod_congr : Ideal.Quotient.mk H (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) ^ e i) =
          Ideal.Quotient.mk H (∏ i : Fin m, (MvPolynomial.C (c i) * MvPolynomial.X i₀) ^ e i) := by
        rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow, map_pow]
        congr 1
        exact Ideal.Quotient.eq.mpr (hc i)
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
        MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        hprod_congr]
      congr 1
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
      rw [← finsupp_degree_eq_sum, he]
    rw [MvPolynomial.as_sum g, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine H.sum_mem fun e he => ?_
    have hed : e.degree = n := by
      have := hg_hom (MvPolynomial.mem_support_iff.mp he)
      rwa [finsupp_weight_one_eq_sum] at this
    have hterm_eq : MvPolynomial.monomial e (MvPolynomial.coeff e g) -
        MvPolynomial.C (MvPolynomial.eval c (MvPolynomial.monomial e (MvPolynomial.coeff e g))) * (MvPolynomial.X i₀) ^ n =
        MvPolynomial.C (MvPolynomial.coeff e g) *
          (MvPolynomial.monomial e 1 - MvPolynomial.C (∏ i : Fin m, (c i) ^ e i) * (MvPolynomial.X i₀) ^ n) := by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul,
        mul_sub, ← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
    rw [hterm_eq]
    exact H.mul_mem_left _ (hmon_sub e hed)
  let bas : Module.Basis Unit ℂ (G.piece n) :=
    Module.Basis.mk (v := fun _ => x0n)
      (by
        rw [Fintype.linearIndependent_iff]
        intro f hf u
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hf
        exact (smul_eq_zero.mp hf).resolve_right hx0n_ne)
      (by
        rw [top_le_iff]; ext y; simp only [Submodule.mem_top, iff_true]
        obtain ⟨α, rfl⟩ := hspan y
        exact Submodule.smul_mem _ α (Submodule.subset_span ⟨(), rfl⟩))
  rw [GradedData.hilbertFn, Module.finrank_eq_card_basis bas, Fintype.card_unit]

/-- **Hilbert Polynomial of a Homogeneous Prime Ideal:**
For every homogeneous prime `H ⊆ ℂ[X_0, ..., X_{m-1}]` with `1 ≤ varDim H`, its Hilbert
polynomial `p` is nonzero of degree `varDim H - 1` with leading coefficient `d / (varDim H - 1)!`
for a positive integer `d ≥ 1`. -/
theorem homogPrime_hilbertPoly_spec {m : ℕ} {H : Ideal (MvPolynomial (Fin m) ℂ)}
    (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime) (hdim : 1 ≤ varDim H) :
    let p := (GradedData.ofHomogIdeal H hH_hom).hilbertPoly
    p ≠ 0 ∧ p.natDegree = varDim H - 1 ∧
    ∃ d : ℕ, 1 ≤ d ∧ p.leadingCoeff = (d : ℚ) / (((varDim H - 1).factorial : ℕ) : ℚ) := by
  classical
  -- Strong induction on `s = varDim H`.
  suffices ∀ (s : ℕ), 1 ≤ s → ∀ {H : Ideal (MvPolynomial (Fin m) ℂ)}
      (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime), varDim H = s →
      let p := (GradedData.ofHomogIdeal H hH_hom).hilbertPoly
      p ≠ 0 ∧ p.natDegree = s - 1 ∧
      ∃ d : ℕ, 1 ≤ d ∧ p.leadingCoeff = (d : ℚ) / (((s - 1).factorial : ℕ) : ℚ) from
    this (varDim H) hdim hH_hom hH_prime rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs H hH_hom hH_prime hdim
    by_cases hs1 : s = 1
    · subst hs1
      have hp := homogPrime_varDim_one hH_hom hH_prime hdim
      refine ⟨by rw [hp]; exact one_ne_zero, by rw [hp]; simp, 1, le_rfl, ?_⟩
      rw [hp]; simp
    · have hs2 : 2 ≤ s := by omega
      -- Find `X i₀ ∉ H` (otherwise `H` contains all `X i`, forcing `varDim H = 0`).
      have hex_i0 : ∃ i₀ : Fin m, MvPolynomial.X i₀ ∉ H := by
        by_contra h; push Not at h
        have hle : MvPolynomial.vanishingIdeal ℂ ({(0 : Fin m → ℂ)}) ≤ H := by
          intro f hf
          rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hf
          rw [MvPolynomial.as_sum f]
          refine H.sum_mem fun e he => ?_
          by_cases he0 : e = 0
          · subst he0
            have h1 := hf
            rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h1
            have h0eval : ∑ d ∈ f.support, MvPolynomial.coeff d f * ∏ i : Fin m, (0 : ℂ) ^ d i =
                MvPolynomial.coeff 0 f := by
              rw [Finset.sum_eq_single 0]
              · simp
              · intro d _ hd0
                obtain ⟨i, hi⟩ : ∃ i : Fin m, d i ≠ 0 := by
                  by_contra hnone; push Not at hnone; exact hd0 (Finsupp.ext hnone)
                rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
              · intro hm0; exact absurd he hm0
            have hc0 : MvPolynomial.coeff 0 f = 0 := by simpa [MvPolynomial.algebraMap_eq] using h0eval.symm.trans h1
            exact absurd hc0 (MvPolynomial.mem_support_iff.mp he)
          · obtain ⟨i, hi⟩ : ∃ i : Fin m, e i ≠ 0 := by
              by_contra hnone; push Not at hnone; exact he0 (Finsupp.ext hnone)
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
            rw [hk, pow_succ]
            exact H.mul_mem_left _ (H.mul_mem_right _ (H.mul_mem_left _ (h i)))
        have hmax : (MvPolynomial.vanishingIdeal ℂ ({0} : Set (Fin m → ℂ))).IsMaximal :=
          (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).mpr ⟨0, rfl⟩
        have heq : H = MvPolynomial.vanishingIdeal ℂ {0} := (hmax.eq_of_le hH_prime.ne_top hle).symm
        have h0 := (varDim_eq_zero_iff_isMaximal H).mpr (heq ▸ hmax)
        omega
      obtain ⟨i₀, hi₀⟩ := hex_i0
      let H' := H ⊔ Ideal.span {MvPolynomial.X i₀}
      have hH'_hom : IsHomogIdeal H' :=
        isHomogIdeal_sup hH_hom (isHomogIdeal_span _ fun _ hf =>
          ⟨1, hf ▸ MvPolynomial.isHomogeneous_X (R := ℂ) i₀⟩)
      -- `H' ≠ ⊤` because `1 ∉ H'` (degree-0 component of any element in `H'` lies in `H`).
      have hH'_ne_top : H' ≠ ⊤ := by
        intro htop
        have h1 : (1 : MvPolynomial (Fin m) ℂ) ∈ H' := htop ▸ Submodule.mem_top
        rw [Submodule.mem_sup] at h1
        obtain ⟨a, ha, b, hb, hab⟩ := h1
        rw [Ideal.mem_span_singleton] at hb
        obtain ⟨q, rfl⟩ := hb
        have hcomp := congrArg (MvPolynomial.homogeneousComponent 0) hab
        rw [map_add, homogeneousComponent_mul, Finset.range_one, Finset.sum_singleton,
          homogeneousComponent_of_isHomogeneous (MvPolynomial.isHomogeneous_X (R := ℂ) i₀),
          if_neg (by omega), zero_mul, add_zero,
          MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one _ _)] at hcomp
        exact hH_prime.ne_top (Ideal.eq_top_of_isUnit_mem H (hcomp ▸ hH_hom a ha 0) isUnit_one)
      -- Apply `exists_graded_prime_filtration` to `ofHomogIdeal H' hH'_hom`!
      let G' := GradedData.ofHomogIdeal H' hH'_hom
      obtain ⟨L, hL_le, hL_prod, hL_hilb⟩ := G'.exists_graded_prime_filtration
      have hann_eq : Module.annihilator (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ ⧸ H') = H' := by
        ext f
        simp only [Module.mem_annihilator]
        constructor
        · intro h
          have h1 := h (Ideal.Quotient.mk H' 1)
          change Ideal.Quotient.mk H' (f * 1) = 0 at h1
          rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h1
          exact h1
        · intro hf x
          obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk H' (f * g) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact H'.mul_mem_right g hf
      rw [hann_eq] at hL_le hL_prod
      -- Express `G'.hilbertPoly` as the sum of shifted Hilbert polynomials of `pa ∈ L`!
      let pOf (pa : {P : Ideal (MvPolynomial (Fin m) ℂ) // P.IsPrime ∧ IsHomogIdeal P} × ℕ) : Polynomial ℚ :=
        (GradedData.ofHomogIdeal pa.1.1 pa.1.2.2).hilbertPoly.comp (Polynomial.X - Polynomial.C (pa.2 : ℚ))
      have hp'_sum : G'.hilbertPoly = (L.map pOf).sum := by
        have hN_each : ∀ pa ∈ L, ∃ N : ℕ, ∀ n ≥ N,
            ((if pa.2 ≤ n then (GradedData.ofHomogIdeal pa.1.1 pa.1.2.2).hilbertFn (n - pa.2) else 0 : ℕ) : ℚ) =
            (pOf pa).eval (n : ℚ) := fun pa _ => by
          obtain ⟨N₁, hN₁⟩ := (GradedData.ofHomogIdeal pa.1.1 pa.1.2.2).hilbertPoly_spec
          refine ⟨N₁ + pa.2, fun n hn => ?_⟩
          rw [if_pos (by omega : pa.2 ≤ n), hN₁ (n - pa.2) (by omega)]
          simp only [pOf, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            Nat.cast_sub (by omega : pa.2 ≤ n)]
        choose Nof hNof using hN_each
        let Nmax : ℕ := (L.attach.map fun pa => Nof pa.1 pa.2).foldr max 0
        have hNmax_ge : ∀ pa (hpa : pa ∈ L), Nof pa hpa ≤ Nmax := by
          have hfold : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
            intro l x hx
            induction l with
            | nil => cases hx
            | cons a l ih =>
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_max_left _ _
              · exact le_trans (ih hx') (le_max_right _ _)
          intro pa hpa
          exact hfold _ _ (List.mem_map.mpr ⟨⟨pa, hpa⟩, List.mem_attach L _, rfl⟩)
        refine G'.hilbertPoly_eq_of_eventually _ ⟨Nmax, fun n hn => ?_⟩
        have heval_list : ∀ (l : List (Polynomial ℚ)) (x : ℚ),
            l.sum.eval x = (l.map fun q => q.eval x).sum := by
          intro l x; induction l with | nil => simp | cons a l ih_l => simp [ih_l]
        rw [hL_hilb n, heval_list, List.map_map]
        have hcast_sum : ∀ (l : List ℕ), (l.sum : ℚ) = (l.map (Nat.cast : ℕ → ℚ)).sum := by
          intro l; induction l with | nil => simp | cons a l ih => simp [ih]
        rw [hcast_sum, List.map_map]
        -- Compare term by term via `List.attach`:
        have heq_list : ∀ (l : List ({P : Ideal (MvPolynomial (Fin m) ℂ) // P.IsPrime ∧ IsHomogIdeal P} × ℕ)),
            (∀ pa ∈ l, pa ∈ L) →
            (l.map fun pa => ((if pa.2 ≤ n then (GradedData.ofHomogIdeal pa.1.1 pa.1.2.2).hilbertFn (n - pa.2) else 0 : ℕ) : ℚ)).sum =
            (l.map fun pa => (pOf pa).eval (n : ℚ)).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.sum_cons]
            have haL : a ∈ L := hl a (List.mem_cons_self ..)
            rw [hNof a haL n (le_trans (hNmax_ge a haL) hn), ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
        exact heq_list L (fun _ h => h)
      -- Analyze `coeff (s - 2)` and higher coefficients of each `pOf pa` using IH!
      have hpa_dim : ∀ pa ∈ L, varDim pa.1.1 ≤ s - 1 := by
        intro pa hpa
        have : pa.1.1.IsPrime := pa.1.2.1
        have hlt : H < pa.1.1 := lt_of_le_of_ne (le_trans le_sup_left (hL_le pa hpa)) fun heq =>
          hi₀ (heq ▸ (hL_le pa hpa) (Ideal.mem_sup_right (Ideal.subset_span rfl)))
        have hdim_lt := varDim_lt_of_lt hlt
        omega
      have hpa_deg_coeff : ∀ pa ∈ L,
          (∀ k > s - 2, (pOf pa).coeff k = 0) ∧
          (varDim pa.1.1 < s - 1 → (pOf pa).coeff (s - 2) = 0) ∧
          (varDim pa.1.1 = s - 1 → ∃ d : ℕ, 1 ≤ d ∧
            (pOf pa).coeff (s - 2) = (d : ℚ) / (((s - 2).factorial : ℕ) : ℚ)) := by
        intro pa hpa
        have : pa.1.1.IsPrime := pa.1.2.1
        by_cases h0 : varDim pa.1.1 = 0
        · have hp0 := (homogPrime_varDim_zero pa.1.2.2 pa.1.2.1 h0).2
          have hpo0 : pOf pa = 0 := by simp [pOf, hp0]
          refine ⟨fun k _ => by simp [hpo0], fun _ => by simp [hpo0], fun heq => by omega⟩
        · have hpos : 1 ≤ varDim pa.1.1 := by omega
          have hle := hpa_dim pa hpa
          obtain ⟨hp_ne, hp_nd, d, hd1, hp_lc⟩ := ih (varDim pa.1.1) (by omega) hpos pa.1.2.2 pa.1.2.1 rfl
          obtain ⟨_, hq_nd, hq_lc⟩ := poly_comp_sub_spec (GradedData.ofHomogIdeal pa.1.1 pa.1.2.2).hilbertPoly pa.2 hp_ne
          have hnd_pOf : (pOf pa).natDegree = varDim pa.1.1 - 1 := by
            dsimp only [pOf]; rw [hq_nd, hp_nd]
          have hlc_pOf : (pOf pa).leadingCoeff = (d : ℚ) / (((varDim pa.1.1 - 1).factorial : ℕ) : ℚ) := by
            dsimp only [pOf]; rw [hq_lc, hp_lc]
          refine ⟨fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), fun hlt => ?_, fun heq => ?_⟩
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          · refine ⟨d, hd1, ?_⟩
            have hnd_eq : (pOf pa).natDegree = s - 2 := by omega
            have hsub2 : varDim pa.1.1 - 1 = s - 2 := by omega
            rw [← hnd_eq, ← Polynomial.leadingCoeff, hlc_pOf, hsub2, hnd_eq]
      -- At least one minimal prime `Q` of `H'` exists, has `varDim Q = s - 1`, and appears in `L`!
      have hex_top : ∃ pa ∈ L, varDim pa.1.1 = s - 1 := by
        obtain ⟨Mmax, hM_max, hH'M⟩ := Ideal.exists_le_maximal H' hH'_ne_top
        obtain ⟨Q, hQ_min, _⟩ := Ideal.exists_minimalPrimes_le (I := H') (J := Mmax) hH'M
        have hQ_prime : Q.IsPrime := hQ_min.1.1
        have hQ_dim : varDim Q = s - 1 := by
          have := varDim_minimalPrime_sup_span hi₀ hQ_min
          omega
        -- Since `(L.map (·.1.1)).prod ≤ H' ≤ Q` and `Q` is prime, some `pa ∈ L` satisfies `pa.1.1 ≤ Q`!
        have hprod_le_Q : (L.map fun pa => pa.1.1).prod ≤ Q := le_trans hL_prod hQ_min.1.2
        have hex_le : ∀ (l : List ({P : Ideal (MvPolynomial (Fin m) ℂ) // P.IsPrime ∧ IsHomogIdeal P} × ℕ)),
            (l.map fun pa => pa.1.1).prod ≤ Q → ∃ pa ∈ l, pa.1.1 ≤ Q := by
          intro l
          induction l with
          | nil =>
            intro h1
            simp only [List.map_nil, List.prod_nil, Ideal.one_eq_top] at h1
            exact absurd (eq_top_iff.mpr h1) hQ_prime.ne_top
          | cons a l ih_l =>
            intro h
            rw [List.map_cons, List.prod_cons] at h
            rcases hQ_prime.mul_le.mp h with ha | hl
            · exact ⟨a, List.mem_cons_self .., ha⟩
            · obtain ⟨pa, hpa, hpaQ⟩ := ih_l hl
              exact ⟨pa, List.mem_cons_of_mem _ hpa, hpaQ⟩
        obtain ⟨pa, hpaL, hpaQ⟩ := hex_le L hprod_le_Q
        have hpa_eq : pa.1.1 = Q := le_antisymm hpaQ (hQ_min.2 ⟨pa.1.2.1, hL_le pa hpaL⟩ hpaQ)
        exact ⟨pa, hpaL, hpa_eq ▸ hQ_dim⟩
      -- Sum `coeff (s - 2)` over `L`: it is `D' / (s - 2)!` with `D' : ℕ, 1 ≤ D'`, and all higher coeffs are `0`!
      have hhigh_p' : ∀ k > s - 2, G'.hilbertPoly.coeff k = 0 := by
        intro k hk
        rw [hp'_sum]
        have hlist_coeff : ∀ (l : List (Polynomial ℚ)), (l.sum).coeff k = (l.map (fun q => q.coeff k)).sum := by
          intro l; induction l with | nil => simp | cons a l ih_l => simp [ih_l]
        rw [hlist_coeff, List.map_map]
        exact List.sum_eq_zero fun x hx => by
          obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hx
          exact (hpa_deg_coeff pa hpa).1 k hk
      have htop_p' : ∃ D' : ℕ, 1 ≤ D' ∧
          G'.hilbertPoly.coeff (s - 2) = (D' : ℚ) / (((s - 2).factorial : ℕ) : ℚ) := by
        have hlist_coeff : ∀ (l : List (Polynomial ℚ)),
            (l.sum).coeff (s - 2) = (l.map (fun q => q.coeff (s - 2))).sum := by
          intro l; induction l with | nil => simp | cons a l ih_l => simp [ih_l]
        rw [hp'_sum, hlist_coeff, List.map_map]
        -- Build integer sum over `L`:
        have hsum_nat : ∀ (l : List ({P : Ideal (MvPolynomial (Fin m) ℂ) // P.IsPrime ∧ IsHomogIdeal P} × ℕ)),
            (∀ pa ∈ l, pa ∈ L) →
            ∃ D : ℕ, ((∃ pa ∈ l, varDim pa.1.1 = s - 1) → 1 ≤ D) ∧
              (l.map fun pa => (pOf pa).coeff (s - 2)).sum = (D : ℚ) / (((s - 2).factorial : ℕ) : ℚ) := by
          intro l hl
          induction l with
          | nil =>
            refine ⟨0, fun h => ?_, by simp⟩
            rcases h with ⟨_, hmem, _⟩
            exact nomatch hmem
          | cons a l ih_l =>
            have haL : a ∈ L := hl a (List.mem_cons_self ..)
            obtain ⟨Dl, hDl_pos, hDl_eq⟩ := ih_l (fun b hb => hl b (List.mem_cons_of_mem _ hb))
            simp only [List.map_cons, List.sum_cons, hDl_eq]
            by_cases hdim_a : varDim a.1.1 = s - 1
            · obtain ⟨da, hda1, hda_eq⟩ := (hpa_deg_coeff a haL).2.2 hdim_a
              refine ⟨da + Dl, fun _ => by omega, ?_⟩
              rw [hda_eq, Nat.cast_add, add_div]
            · have hlt_a : varDim a.1.1 < s - 1 := lt_of_le_of_ne (hpa_dim a haL) hdim_a
              have h0_a := (hpa_deg_coeff a haL).2.1 hlt_a
              refine ⟨Dl, fun ⟨pa, hpa, hdim_pa⟩ => ?_, by rw [h0_a, zero_add]⟩
              rcases List.mem_cons.mp hpa with rfl | hpa'
              · exact absurd hdim_pa hdim_a
              · exact hDl_pos ⟨pa, hpa', hdim_pa⟩
        obtain ⟨D', hD'1, hD'_eq⟩ := hsum_nat L (fun _ h => h)
        exact ⟨D', hD'1 hex_top, hD'_eq⟩
      obtain ⟨D', hD'1, hD'_eq⟩ := htop_p'
      have hp'_ne : G'.hilbertPoly ≠ 0 := by
        intro h0
        have hc0 : G'.hilbertPoly.coeff (s - 2) = 0 := by simp [h0]
        rw [hD'_eq] at hc0
        have hpos : (0 : ℚ) < (D' : ℚ) / (((s - 2).factorial : ℕ) : ℚ) := by
          exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
        linarith
      have hp'_deg : G'.hilbertPoly.natDegree = s - 2 := by
        refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hhigh_p') ?_
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hD'_eq]
        exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hp'_lc : G'.hilbertPoly.leadingCoeff = (D' : ℚ) / (((s - 2).factorial : ℕ) : ℚ) := by
        rw [Polynomial.leadingCoeff, hp'_deg, hD'_eq]
      -- Relate `p = (ofHomogIdeal H).hilbertPoly` to `G'.hilbertPoly = p - p.comp (X - 1)`!
      let p := (GradedData.ofHomogIdeal H hH_hom).hilbertPoly
      have hdiff_eq : G'.hilbertPoly = p - p.comp (Polynomial.X - Polynomial.C (1 : ℚ)) := by
        simpa [G', p, H'] using hilbertPoly_quot_sup_homog hH_hom hH_prime
          (MvPolynomial.isHomogeneous_X (R := ℂ) i₀) hi₀
      have hp_deg1 : 1 ≤ p.natDegree := by
        by_contra h0
        have hp_c : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        rw [hp_c, Polynomial.C_comp, sub_self] at hdiff_eq
        exact hp'_ne hdiff_eq
      obtain ⟨_, hdiff_deg, hdiff_lc⟩ := poly_diff_shift_spec p 1 le_rfl hp_deg1
      simp only [Nat.cast_one] at hdiff_deg hdiff_lc
      rw [← hdiff_eq, hp'_deg] at hdiff_deg
      have hp_nd : p.natDegree = s - 1 := by omega
      have hp_ne : p ≠ 0 := fun h0 => by simp [h0] at hp_deg1
      rw [← hdiff_eq, hp'_lc, hp_nd, one_mul] at hdiff_lc
      refine ⟨hp_ne, hp_nd, D', hD'1, ?_⟩
      have hs1_ne : ((s - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : ((s - 1).factorial : ℚ) = ((s - 1 : ℕ) : ℚ) * (((s - 2).factorial : ℕ) : ℚ) := by
        have hnat : (s - 1).factorial = (s - 1) * (s - 2).factorial := by
          obtain ⟨k, hk⟩ : ∃ k, s - 1 = k + 1 := ⟨s - 2, by omega⟩
          have hk2 : s - 2 = k := by omega
          rw [hk, hk2, Nat.factorial_succ]
        exact_mod_cast hnat
      rw [hfac, div_mul_eq_div_div, div_right_comm, hdiff_lc, mul_div_cancel_left₀ _ hs1_ne]

/-- The projective Hilbert-polynomial degree of a homogeneous prime ideal `H` with `varDim H ≥ 1`. -/
noncomputable def homDeg {m : ℕ} (H : Ideal (MvPolynomial (Fin m) ℂ))
    (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime) : ℕ :=
  if h : 1 ≤ varDim H then
    Classical.choose (homogPrime_hilbertPoly_spec hH_hom hH_prime h).2.2
  else 0

lemma homDeg_pos {m : ℕ} {H : Ideal (MvPolynomial (Fin m) ℂ)}
    (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime) (hdim : 1 ≤ varDim H) :
    1 ≤ homDeg H hH_hom hH_prime := by
  unfold homDeg; rw [dif_pos hdim]
  exact (Classical.choose_spec (homogPrime_hilbertPoly_spec hH_hom hH_prime hdim).2.2).1

lemma homDeg_leadingCoeff {m : ℕ} {H : Ideal (MvPolynomial (Fin m) ℂ)}
    (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime) (hdim : 1 ≤ varDim H) :
    (GradedData.ofHomogIdeal H hH_hom).hilbertPoly.leadingCoeff =
      (homDeg H hH_hom hH_prime : ℚ) / (((varDim H - 1).factorial : ℕ) : ℚ) := by
  unfold homDeg; rw [dif_pos hdim]
  exact (Classical.choose_spec (homogPrime_hilbertPoly_spec hH_hom hH_prime hdim).2.2).2

lemma homDeg_eq_of_leadingCoeff {m : ℕ} {H : Ideal (MvPolynomial (Fin m) ℂ)}
    (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime) (hdim : 1 ≤ varDim H) {d : ℕ}
    (hlc : (GradedData.ofHomogIdeal H hH_hom).hilbertPoly.leadingCoeff =
      (d : ℚ) / (((varDim H - 1).factorial : ℕ) : ℚ)) :
    homDeg H hH_hom hH_prime = d := by
  have h1 := homDeg_leadingCoeff hH_hom hH_prime hdim
  rw [hlc] at h1
  have hfac_ne : (((varDim H - 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq : (homDeg H hH_hom hH_prime : ℚ) = (d : ℚ) := by
    field_simp [hfac_ne] at h1; exact h1.symm
  exact_mod_cast hq

/-- The degree `deg V(P)` of an irreducible affine complex variety `V(P) ⊆ ℂ^r`, defined as
the projective Hilbert-polynomial degree of its homogenization `homogIdeal P`. -/
noncomputable def varDeg {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime] : ℕ :=
  homDeg (homogIdeal P) (homogIdeal_isHomog P) (homogIdeal_isPrime inferInstance)

lemma varDeg_pos {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime] : 1 ≤ varDeg P := by
  unfold varDeg
  exact homDeg_pos _ _ (by rw [varDim_homogIdeal]; omega)

lemma varDeg_maximal_eq_one {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsMaximal] :
    varDeg P = 1 := by
  unfold varDeg
  have hdim0 : varDim P = 0 := (varDim_eq_zero_iff_isMaximal P).mpr inferInstance
  have hdim1 : varDim (homogIdeal P) = 1 := by rw [varDim_homogIdeal, hdim0]
  refine homDeg_eq_of_leadingCoeff _ _ (by omega) ?_
  rw [homogPrime_varDim_one (homogIdeal_isHomog P) (homogIdeal_isPrime inferInstance) hdim1, hdim1]
  simp

lemma varDeg_bot_eq_one (r : ℕ) :
    varDeg (⊥ : Ideal (MvPolynomial (Fin r) ℂ)) = 1 := by
  unfold varDeg
  have hbot : homogIdeal (⊥ : Ideal (MvPolynomial (Fin r) ℂ)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro g hg
    rw [Ideal.mem_bot]
    rw [← MvPolynomial.sum_homogeneousComponent g]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk0 : dehomog r (MvPolynomial.homogeneousComponent k g) = 0 := Ideal.mem_bot.mp (hg k)
    have hrec := homogPoly_dehomog_eq_self (MvPolynomial.homogeneousComponent_isHomogeneous k g)
    rw [hk0] at hrec
    simpa [homogPoly] using hrec.symm
  have hdim_bot : varDim (⊥ : Ideal (MvPolynomial (Fin r) ℂ)) = r := by
    have hle1 := varDim_le (⊥ : Ideal (MvPolynomial (Fin r) ℂ))
    have hle2 : (r : Cardinal) ≤ (varDim (⊥ : Ideal (MvPolynomial (Fin r) ℂ)) : Cardinal) := by
      have hinj : Function.Injective (Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (MvPolynomial (Fin r) ℂ))) := by
        rw [injective_iff_map_eq_zero]
        intro f hf
        exact Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf)
      have := trdeg_le_of_injective (Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (MvPolynomial (Fin r) ℂ))) hinj
      rwa [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_fin,
        trdeg_quot_eq_natCast] at this
    exact le_antisymm hle1 (by exact_mod_cast hle2)
  have hdim_h : varDim (homogIdeal (⊥ : Ideal (MvPolynomial (Fin r) ℂ))) = r + 1 := by
    rw [varDim_homogIdeal, hdim_bot]
  -- Compute `(ofHomogIdeal (homogIdeal ⊥)).hilbertPoly = ∏_{j=1}^r (X + j) / r!`:
  let poly_r : Polynomial ℚ :=
    Polynomial.C (((r.factorial : ℕ) : ℚ)⁻¹) *
      ∏ j ∈ Finset.range r, (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ))
  have hp_eq : (GradedData.ofHomogIdeal (homogIdeal (⊥ : Ideal (MvPolynomial (Fin r) ℂ)))
      (homogIdeal_isHomog ⊥)).hilbertPoly = poly_r := by
    refine GradedData.hilbertPoly_eq_of_eventually _ poly_r ⟨0, fun n _ => ?_⟩
    -- `hilbertFn n = Nat.choose (r + n) n = Nat.choose (n + r) r`!
    have hfn : (GradedData.ofHomogIdeal (homogIdeal (⊥ : Ideal (MvPolynomial (Fin r) ℂ)))
        (homogIdeal_isHomog ⊥)).hilbertFn n = Nat.choose (r + n) n := by
      let f : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ n →ₗ[ℂ]
          (GradedData.ofHomogIdeal (homogIdeal (⊥ : Ideal (MvPolynomial (Fin r) ℂ)))
            (homogIdeal_isHomog ⊥)).piece n :=
        { toFun := fun x => ⟨Ideal.Quotient.mk _ x.1, Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hf_inj : Function.Injective f := by
        intro a b h
        apply Subtype.ext
        have hsub : a.1 - b.1 ∈ homogIdeal (⊥ : Ideal (MvPolynomial (Fin r) ℂ)) :=
          Ideal.Quotient.eq.mp (congrArg Subtype.val h)
        rw [hbot, Ideal.mem_bot] at hsub
        exact sub_eq_zero.mp hsub
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, hy⟩
        obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
        exact ⟨⟨g, hg⟩, rfl⟩
      rw [GradedData.hilbertFn, ← (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).finrank_eq,
        (finrank_homogeneousSubmodule r n).2]
    rw [hfn]
    simp only [poly_r, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_X]
    have hchoose : ((Nat.choose (r + n) n : ℕ) : ℚ) * ((r.factorial : ℕ) : ℚ) =
        ∏ j ∈ Finset.range r, ((n : ℚ) + ((j + 1 : ℕ) : ℚ)) := by
      have hnat_gen : ∀ (k : ℕ), Nat.choose (k + n) n * k.factorial = ∏ j ∈ Finset.range k, (n + (j + 1)) := by
        intro k
        induction k with
        | zero => simp
        | succ r' ih =>
          rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
          have h1 : (r' + 1 + n).choose n * (r' + 1) = (r' + n).choose n * (n + (r' + 1)) := by
            have hfac1 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ r' + 1 + n)
            have hfac2 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ r' + n)
            have hsub1 : r' + 1 + n - n = r' + 1 := by omega
            have hsub2 : r' + n - n = r' := by omega
            rw [hsub1, Nat.factorial_succ] at hfac1
            rw [hsub2] at hfac2
            have hadd1 : (r' + 1 + n).factorial = (r' + 1 + n) * (r' + n).factorial := by
              rw [show r' + 1 + n = (r' + n) + 1 by omega, Nat.factorial_succ]
            rw [hadd1, ← hfac2] at hfac1
            have hpos : 0 < n.factorial * r'.factorial := Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos r')
            have heq : ((r' + 1 + n).choose n * (r' + 1)) * (n.factorial * r'.factorial) =
                ((r' + n).choose n * (n + (r' + 1))) * (n.factorial * r'.factorial) := by
              calc
                ((r' + 1 + n).choose n * (r' + 1)) * (n.factorial * r'.factorial)
                    = (r' + 1 + n).choose n * n.factorial * ((r' + 1) * r'.factorial) := by ring
                _ = (r' + 1 + n) * ((r' + n).choose n * n.factorial * r'.factorial) := hfac1
                _ = ((r' + n).choose n * (n + (r' + 1))) * (n.factorial * r'.factorial) := by ring
            exact Nat.eq_of_mul_eq_mul_right hpos heq
          calc
            (r' + 1 + n).choose n * ((r' + 1) * r'.factorial)
                = ((r' + 1 + n).choose n * (r' + 1)) * r'.factorial := by ring
            _ = ((r' + n).choose n * (n + (r' + 1))) * r'.factorial := by rw [h1]
            _ = (r' + n).choose n * r'.factorial * (n + (r' + 1)) := by ring
      exact_mod_cast hnat_gen r
    have hfac_ne : ((r.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [← hchoose]; field_simp [hfac_ne]
  refine homDeg_eq_of_leadingCoeff _ _ (by omega) ?_
  rw [hp_eq, hdim_h, Nat.add_sub_cancel]
  have hmon : (∏ j ∈ Finset.range r, (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _
  dsimp only [poly_r]
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one, Nat.cast_one, one_div]

/-- **Homogeneous Hypersurface Section Inequality (Bézout step):**
For a homogeneous prime `H` with `varDim H ≥ 2` and a homogeneous `F ∉ H` of degree `d ≥ 1`,
the minimal primes of `H ⊔ (F)` are finite, homogeneous, of dimension `varDim H - 1`, and have
sum of degrees at most `d * homDeg H`. -/
theorem bezout_homog_step {m d : ℕ} {H : Ideal (MvPolynomial (Fin m) ℂ)}
    (hH_hom : IsHomogIdeal H) (hH_prime : H.IsPrime) (hdim : 2 ≤ varDim H)
    {F : MvPolynomial (Fin m) ℂ} (hF_hom : F.IsHomogeneous d) (hd : 1 ≤ d) (hF_not : F ∉ H) :
    let H' := H ⊔ Ideal.span {F}
    ∀ (M : Finset (Ideal (MvPolynomial (Fin m) ℂ)))
      (hM : ∀ Q ∈ M, Q ∈ H'.minimalPrimes),
      ∑ Q ∈ M.attach,
        homDeg Q.1 (isHomogIdeal_of_mem_minimalPrimes
          (isHomogIdeal_sup hH_hom (isHomogIdeal_span _ fun _ hf => ⟨d, (Set.mem_singleton_iff.mp hf) ▸ hF_hom⟩))
          (hM Q.1 Q.2))
          (hM Q.1 Q.2).1.1
        ≤ d * homDeg H hH_hom hH_prime := by
  classical
  intro H' M hM
  have hH'_hom : IsHomogIdeal H' :=
    isHomogIdeal_sup hH_hom (isHomogIdeal_span _ fun _ hf => ⟨d, (Set.mem_singleton_iff.mp hf) ▸ hF_hom⟩)
  let G := GradedData.ofHomogIdeal H hH_hom
  let G' := GradedData.ofHomogIdeal H' hH'_hom
  have hs1 : 1 ≤ varDim H := by omega
  obtain ⟨hp_ne, hp_nd, _⟩ := homogPrime_hilbertPoly_spec hH_hom hH_prime hs1
  have hp_lc := homDeg_leadingCoeff hH_hom hH_prime hs1
  have hp'_eq : G'.hilbertPoly = G.hilbertPoly - G.hilbertPoly.comp (Polynomial.X - Polynomial.C (d : ℚ)) :=
    hilbertPoly_quot_sup_homog hH_hom hH_prime hF_hom hF_not
  have hG_deg : G.hilbertPoly.natDegree = varDim H - 1 := hp_nd
  have hG_lc : G.hilbertPoly.leadingCoeff =
      (homDeg H hH_hom hH_prime : ℚ) / (((varDim H - 1).factorial : ℕ) : ℚ) := hp_lc
  obtain ⟨_, hdiff_deg, hdiff_lc⟩ := poly_diff_shift_spec G.hilbertPoly d hd (by omega)
  rw [← hp'_eq, hG_deg] at hdiff_deg
  rw [← hp'_eq, hG_deg, hG_lc] at hdiff_lc
  have hfac_rel : (((varDim H - 1).factorial : ℕ) : ℚ) =
      ((varDim H - 1 : ℕ) : ℚ) * (((varDim H - 2).factorial : ℕ) : ℚ) := by
    have hnat : (varDim H - 1).factorial = (varDim H - 1) * (varDim H - 2).factorial := by
      obtain ⟨k, hk⟩ : ∃ k, varDim H - 1 = k + 1 := ⟨varDim H - 2, by omega⟩
      have hk2 : varDim H - 2 = k := by omega
      rw [hk, hk2, Nat.factorial_succ]
    exact_mod_cast hnat
  have hp'_coeff : G'.hilbertPoly.coeff (varDim H - 2) =
      ((d * homDeg H hH_hom hH_prime : ℕ) : ℚ) / (((varDim H - 2).factorial : ℕ) : ℚ) := by
    have hnd_eq : G'.hilbertPoly.natDegree = varDim H - 2 := by omega
    rw [← hnd_eq, ← Polynomial.leadingCoeff, hdiff_lc, hfac_rel, hnd_eq]
    have hne1 : ((varDim H - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : (((varDim H - 2).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hne1, hne2]
  -- Graded prime filtration of `G' = ofHomogIdeal H'`:
  obtain ⟨L, hL_le, hL_prod, hL_hilb⟩ := G'.exists_graded_prime_filtration
  have hann_eq : Module.annihilator (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin m) ℂ ⧸ H') = H' := by
    ext f
    simp only [Module.mem_annihilator]
    constructor
    · intro h
      have h1 := h (Ideal.Quotient.mk H' 1)
      change Ideal.Quotient.mk H' (f * 1) = 0 at h1
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h1; exact h1
    · intro hf x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk H' (f * g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact H'.mul_mem_right g hf
  rw [hann_eq] at hL_le hL_prod
  let pOf (pa : {P : Ideal (MvPolynomial (Fin m) ℂ) // P.IsPrime ∧ IsHomogIdeal P} × ℕ) : Polynomial ℚ :=
    (GradedData.ofHomogIdeal pa.1.1 pa.1.2.2).hilbertPoly.comp (Polynomial.X - Polynomial.C (pa.2 : ℚ))
  have hp'_sum : G'.hilbertPoly = (L.map pOf).sum := by
    have hN_each : ∀ pa ∈ L, ∃ N : ℕ, ∀ n ≥ N,
        ((if pa.2 ≤ n then (GradedData.ofHomogIdeal pa.1.1 pa.1.2.2).hilbertFn (n - pa.2) else 0 : ℕ) : ℚ) =
        (pOf pa).eval (n : ℚ) := fun pa _ => by
      obtain ⟨N₁, hN₁⟩ := (GradedData.ofHomogIdeal pa.1.1 pa.1.2.2).hilbertPoly_spec
      refine ⟨N₁ + pa.2, fun n hn => ?_⟩
      rw [if_pos (by omega : pa.2 ≤ n), hN₁ (n - pa.2) (by omega)]
      simp only [pOf, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Nat.cast_sub (by omega : pa.2 ≤ n)]
    choose Nof hNof using hN_each
    let Nmax : ℕ := (L.attach.map fun pa => Nof pa.1 pa.2).foldr max 0
    have hNmax_ge : ∀ pa (hpa : pa ∈ L), Nof pa hpa ≤ Nmax := by
      have hfold : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
        intro l x hx
        induction l with
        | nil => cases hx
        | cons a l ih =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_max_left _ _
          · exact le_trans (ih hx') (le_max_right _ _)
      intro pa hpa
      exact hfold _ _ (List.mem_map.mpr ⟨⟨pa, hpa⟩, List.mem_attach L _, rfl⟩)
    refine G'.hilbertPoly_eq_of_eventually _ ⟨Nmax, fun n hn => ?_⟩
    have heval_list : ∀ (l : List (Polynomial ℚ)) (x : ℚ),
        l.sum.eval x = (l.map fun q => q.eval x).sum := by
      intro l x; induction l with | nil => simp | cons a l ih_l => simp [ih_l]
    rw [hL_hilb n, heval_list, List.map_map]
    have hcast_sum : ∀ (l : List ℕ), (l.sum : ℚ) = (l.map (Nat.cast : ℕ → ℚ)).sum := by
      intro l; induction l with | nil => simp | cons a l ih => simp [ih]
    rw [hcast_sum, List.map_map]
    have heq_list : ∀ (l : List ({P : Ideal (MvPolynomial (Fin m) ℂ) // P.IsPrime ∧ IsHomogIdeal P} × ℕ)),
        (∀ pa ∈ l, pa ∈ L) →
        (l.map fun pa => ((if pa.2 ≤ n then (GradedData.ofHomogIdeal pa.1.1 pa.1.2.2).hilbertFn (n - pa.2) else 0 : ℕ) : ℚ)).sum =
        (l.map fun pa => (pOf pa).eval (n : ℚ)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        have haL : a ∈ L := hl a (List.mem_cons_self ..)
        rw [hNof a haL n (le_trans (hNmax_ge a haL) hn), ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
    exact heq_list L (fun _ h => h)
  -- Each `Q ∈ M` occurs in `L`, and every term of `L` contributes `≥ 0` to `coeff (varDim H - 2)`!
  have hterm_val : ∀ pa ∈ L,
      (pOf pa).coeff (varDim H - 2) =
        if varDim pa.1.1 = varDim H - 1 then
          (homDeg pa.1.1 pa.1.2.2 pa.1.2.1 : ℚ) / (((varDim H - 2).factorial : ℕ) : ℚ)
        else 0 := by
    intro pa hpa
    have : pa.1.1.IsPrime := pa.1.2.1
    have hlt : H < pa.1.1 := lt_of_le_of_ne (le_trans le_sup_left (hL_le pa hpa)) fun heq =>
      hF_not (heq ▸ (hL_le pa hpa) (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    have hdim_lt := varDim_lt_of_lt hlt
    by_cases htop : varDim pa.1.1 = varDim H - 1
    · rw [if_pos htop]
      obtain ⟨hp_ne, hp_nd, _⟩ := homogPrime_hilbertPoly_spec pa.1.2.2 pa.1.2.1 (by omega)
      obtain ⟨_, hq_nd, hq_lc⟩ := poly_comp_sub_spec (GradedData.ofHomogIdeal pa.1.1 pa.1.2.2).hilbertPoly pa.2 hp_ne
      have hnd_eq : (pOf pa).natDegree = varDim H - 2 := by
        dsimp only [pOf]; rw [hq_nd, hp_nd]; omega
      have hlc_eq : (pOf pa).leadingCoeff =
          (homDeg pa.1.1 pa.1.2.2 pa.1.2.1 : ℚ) / (((varDim H - 2).factorial : ℕ) : ℚ) := by
        dsimp only [pOf]; rw [hq_lc, homDeg_leadingCoeff pa.1.2.2 pa.1.2.1 (by omega), htop]
        have hsub2 : varDim H - 1 - 1 = varDim H - 2 := by omega
        rw [hsub2]
      rw [← hnd_eq, ← Polynomial.leadingCoeff, hlc_eq, hnd_eq]
    · rw [if_neg htop]
      by_cases h0 : varDim pa.1.1 = 0
      · have hp0 := (homogPrime_varDim_zero pa.1.2.2 pa.1.2.1 h0).2
        simp [pOf, hp0]
      · obtain ⟨hp_ne, hp_nd, _⟩ := homogPrime_hilbertPoly_spec pa.1.2.2 pa.1.2.1 (by omega)
        obtain ⟨_, hq_nd, _⟩ := poly_comp_sub_spec (GradedData.ofHomogIdeal pa.1.1 pa.1.2.2).hilbertPoly pa.2 hp_ne
        have hnd_lt : (pOf pa).natDegree < varDim H - 2 := by
          dsimp only [pOf]; rw [hq_nd, hp_nd]; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hnd_lt
  have hQ_in_L : ∀ Q ∈ M, ∃ pa ∈ L, pa.1.1 = Q := by
    intro Q hQM
    have hQ_min := hM Q hQM
    have hQ_prime : Q.IsPrime := hQ_min.1.1
    have hprod_le_Q : (L.map fun pa => pa.1.1).prod ≤ Q := le_trans hL_prod hQ_min.1.2
    have hex_le : ∀ (l : List ({P : Ideal (MvPolynomial (Fin m) ℂ) // P.IsPrime ∧ IsHomogIdeal P} × ℕ)),
        (l.map fun pa => pa.1.1).prod ≤ Q → ∃ pa ∈ l, pa.1.1 ≤ Q := by
      intro l
      induction l with
      | nil =>
        intro h1; simp only [List.map_nil, List.prod_nil, Ideal.one_eq_top] at h1
        exact absurd (eq_top_iff.mpr h1) hQ_prime.ne_top
      | cons a l ih_l =>
        intro h; rw [List.map_cons, List.prod_cons] at h
        rcases hQ_prime.mul_le.mp h with ha | hl
        · exact ⟨a, List.mem_cons_self .., ha⟩
        · obtain ⟨pa, hpa, hpaQ⟩ := ih_l hl
          exact ⟨pa, List.mem_cons_of_mem _ hpa, hpaQ⟩
    obtain ⟨pa, hpaL, hpaQ⟩ := hex_le L hprod_le_Q
    exact ⟨pa, hpaL, le_antisymm hpaQ (hQ_min.2 ⟨pa.1.2.1, hL_le pa hpaL⟩ hpaQ)⟩
  -- Compare sums over `M` and `L`:
  let degOf (pa : {P : Ideal (MvPolynomial (Fin m) ℂ) // P.IsPrime ∧ IsHomogIdeal P} × ℕ) : ℕ :=
    if varDim pa.1.1 = varDim H - 1 then homDeg pa.1.1 pa.1.2.2 pa.1.2.1 else 0
  have hL_sum_eq : (L.map degOf).sum = d * homDeg H hH_hom hH_prime := by
    have hlist_coeff : ∀ (l : List (Polynomial ℚ)),
        (l.sum).coeff (varDim H - 2) = (l.map (fun q => q.coeff (varDim H - 2))).sum := by
      intro l; induction l with | nil => simp | cons a l ih_l => simp [ih_l]
    have h1 := hp'_coeff
    rw [hp'_sum, hlist_coeff, List.map_map] at h1
    have h2 : (L.map fun pa => (pOf pa).coeff (varDim H - 2)).sum =
        ((L.map degOf).sum : ℚ) / (((varDim H - 2).factorial : ℕ) : ℚ) := by
      have hgen : ∀ (l : List ({P : Ideal (MvPolynomial (Fin m) ℂ) // P.IsPrime ∧ IsHomogIdeal P} × ℕ)),
          (∀ pa ∈ l, pa ∈ L) →
          (l.map fun pa => (pOf pa).coeff (varDim H - 2)).sum =
            ((l.map degOf).sum : ℚ) / (((varDim H - 2).factorial : ℕ) : ℚ) := by
        intro l hl
        induction l with
        | nil => simp
        | cons a l ih_l =>
          simp only [List.map_cons, List.sum_cons, ih_l (fun b hb => hl b (List.mem_cons_of_mem _ hb)),
            hterm_val a (hl a (List.mem_cons_self ..)), degOf]
          split_ifs
          · rw [Nat.cast_add, add_div]
          · simp
      exact hgen L (fun _ h => h)
    change (L.map fun pa => (pOf pa).coeff (varDim H - 2)).sum = _ at h1
    rw [h2] at h1
    have hfac_ne : (((varDim H - 2).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hq : ((L.map degOf).sum : ℚ) = ((d * homDeg H hH_hom hH_prime : ℕ) : ℚ) := by
      field_simp [hfac_ne] at h1; exact h1
    exact_mod_cast hq
  rw [← hL_sum_eq]
  -- Embed `M.attach` into `Fin L.length` via `pa_idx`!
  have hex_idx : ∀ Q ∈ M, ∃ k : Fin L.length, (L.get k).1.1 = Q := by
    intro Q hQM
    obtain ⟨pa, hpaL, hpaQ⟩ := hQ_in_L Q hQM
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hpaL
    exact ⟨k, hpaQ⟩
  choose idx hidx using hex_idx
  have hidx_inj : ∀ (q₁ q₂ : M), idx q₁.1 q₁.2 = idx q₂.1 q₂.2 → q₁ = q₂ := fun q₁ q₂ heq => by
    apply Subtype.ext
    rw [← hidx q₁.1 q₁.2, ← hidx q₂.1 q₂.2, heq]
  have hsum_L : (L.map degOf).sum = ∑ k : Fin L.length, degOf (L.get k) := by
    have hgen : ∀ (l : List ({P : Ideal (MvPolynomial (Fin m) ℂ) // P.IsPrime ∧ IsHomogIdeal P} × ℕ)),
        (l.map degOf).sum = ∑ k : Fin l.length, degOf (l.get k) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih_l =>
        rw [List.map_cons, List.sum_cons, ih_l]
        symm
        exact Fin.sum_univ_succ fun k : Fin (l.length + 1) => degOf ((a :: l).get k)
    exact hgen L
  rw [hsum_L]
  calc
    ∑ Q ∈ M.attach,
        homDeg Q.1 (isHomogIdeal_of_mem_minimalPrimes hH'_hom (hM Q.1 Q.2)) (hM Q.1 Q.2).1.1
        = ∑ Q ∈ M.attach, degOf (L.get (idx Q.1 Q.2)) := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          have hdimQ : varDim Q.1 = varDim H - 1 := by
            have := varDim_minimalPrime_sup_span hF_not (hM Q.1 Q.2); omega
          have heqQ : (L.get (idx Q.1 Q.2)).1.1 = Q.1 := hidx Q.1 Q.2
          dsimp [degOf]
          rw [if_pos (heqQ.symm ▸ hdimQ)]
          congr 1; exact heqQ.symm
    _ = ∑ k ∈ M.attach.image (fun Q => idx Q.1 Q.2), degOf (L.get k) :=
          (Finset.sum_image (f := fun k => degOf (L.get k)) (fun q₁ _ q₂ _ h => hidx_inj q₁ q₂ h)).symm
    _ ≤ ∑ k : Fin L.length, degOf (L.get k) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- **Affine Hypersurface Section Inequality:**
For a prime `P ⊆ ℂ[X_0, ..., X_{r-1}]` and `F ∉ P`, the sum of `varDeg Q` over all minimal
primes `Q` of `P ⊔ Ideal.span {F}` is at most `F.totalDegree * varDeg P`. -/
theorem affine_hypersurface_section_le {r : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
    {F : MvPolynomial (Fin r) ℂ} (hF : F ∉ P) :
    ∀ (M : Finset (Ideal (MvPolynomial (Fin r) ℂ)))
      (hM : ∀ Q ∈ M, Q ∈ (P ⊔ Ideal.span {F}).minimalPrimes),
      ∑ Q ∈ M.attach, @varDeg r Q.1 (hM Q.1 Q.2).1.1
        ≤ F.totalDegree * varDeg P := by
  classical
  intro M hM
  by_cases hM0 : M = ∅
  · subst hM0; simp
  have hexQ : ∃ Q ∈ M, True := by
    obtain ⟨Q, hQ⟩ := Finset.nonempty_iff_ne_empty.mpr hM0; exact ⟨Q, hQ, trivial⟩
  obtain ⟨Q₀, hQ₀M, _⟩ := hexQ
  have hQ₀ := hM Q₀ hQ₀M
  have : Q₀.IsPrime := hQ₀.1.1
  have hdim_P : 1 ≤ varDim P := by
    have := varDim_minimalPrime_sup_span hF hQ₀; omega
  have hdeg_F : 1 ≤ F.totalDegree := by
    by_contra h0
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h0)
    have hc_ne : MvPolynomial.coeff 0 F ≠ 0 := fun hc => hF (by rw [hC, hc, map_zero]; exact P.zero_mem)
    have htop : P ⊔ Ideal.span {F} = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_sup_right (Ideal.subset_span rfl))
        (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C)
    exact hQ₀.1.1.ne_top (eq_top_iff.mpr (htop ▸ hQ₀.1.2))
  have hH_dim : 2 ≤ varDim (homogIdeal P) := by rw [varDim_homogIdeal]; omega
  have hFh_not : homogPoly F.totalDegree F ∉ homogIdeal P :=
    fun h => hF ((homogPoly_mem_homogIdeal_iff le_rfl).mp h)
  have hM_hom : ∀ H ∈ M.image homogIdeal,
      H ∈ (homogIdeal P ⊔ Ideal.span {homogPoly F.totalDegree F}).minimalPrimes := by
    intro H hH
    obtain ⟨Q, hQM, rfl⟩ := Finset.mem_image.mp hH
    exact homogIdeal_mem_minimalPrimes (hM Q hQM)
  have hstep := bezout_homog_step (homogIdeal_isHomog P) (homogIdeal_isPrime inferInstance)
    hH_dim (homogPoly_isHomogeneous F.totalDegree F) hdeg_F hFh_not (M.image homogIdeal) hM_hom
  have hinj : Set.InjOn homogIdeal (M : Set (Ideal (MvPolynomial (Fin r) ℂ))) := by
    intro Q₁ _ Q₂ _ heq
    have := congrArg (fun I => I.map (dehomog r).toRingHom) heq
    rwa [map_dehomog_homogIdeal, map_dehomog_homogIdeal] at this
  have hsum_eq : ∑ Q ∈ M.attach, @varDeg r Q.1 (hM Q.1 Q.2).1.1 =
      ∑ H ∈ (M.image homogIdeal).attach,
        homDeg H.1 (isHomogIdeal_of_mem_minimalPrimes
          (isHomogIdeal_sup (homogIdeal_isHomog P) (isHomogIdeal_span _ fun _ hf =>
            ⟨F.totalDegree, (Set.mem_singleton_iff.mp hf) ▸ homogPoly_isHomogeneous F.totalDegree F⟩)) (hM_hom H.1 H.2))
          (hM_hom H.1 H.2).1.1 := by
    refine Finset.sum_bij (fun Q _ => ⟨homogIdeal Q.1, Finset.mem_image_of_mem _ Q.2⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun q₁ _ q₂ _ h => Subtype.ext (hinj q₁.2 q₂.2 (congrArg Subtype.val h)))
      (fun H _ => by
        obtain ⟨Q, hQM, hQH⟩ := Finset.mem_image.mp H.2
        exact ⟨⟨Q, hQM⟩, Finset.mem_attach _ _, Subtype.ext hQH⟩)
      (fun Q _ => rfl)
  rw [hsum_eq]
  exact hstep

/-- Unified Bézout step handling both `F ∈ P` and `F ∉ P` for `F.totalDegree ≤ d` (`1 ≤ d`). -/
lemma affine_sup_span_le {r d : ℕ} (hd : 1 ≤ d) {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
    {F : MvPolynomial (Fin r) ℂ} (hFd : F.totalDegree ≤ d) :
    let M := (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ) (P ⊔ Ideal.span {F})).toFinset
    ∑ Q ∈ M.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 ≤ d * varDeg P := by
  classical
  intro M
  by_cases hFP : F ∈ P
  · have hsup : P ⊔ Ideal.span {F} = P := sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hFP)
    have hM_eq : M = {P} := by
      ext Q
      simp only [M, Set.Finite.mem_toFinset, hsup, Finset.mem_singleton]
      exact ⟨fun h => le_antisymm (h.2 ⟨inferInstance, le_rfl⟩ h.1.2) h.1.2,
        by rintro rfl; exact ⟨⟨inferInstance, le_rfl⟩, fun _ h _ => h.2⟩⟩
    have hsum : ∑ Q ∈ M.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 = varDeg P := by
      have hP_mem : P ∈ M := by rw [hM_eq]; exact Finset.mem_singleton_self P
      rw [Finset.sum_eq_single ⟨P, hP_mem⟩]
      · intro Q _ hne
        have hQP : Q.1 = P := Finset.mem_singleton.mp (hM_eq ▸ Q.2)
        exact absurd (Subtype.ext hQP) hne
      · intro h; exact absurd (Finset.mem_attach _ _) h
    rw [hsum]
    exact Nat.le_mul_of_pos_left (varDeg P) hd
  · refine le_trans (affine_hypersurface_section_le hFP M (fun Q hQ => (Set.Finite.mem_toFinset _).mp hQ)) ?_
    exact Nat.mul_le_mul_right (varDeg P) hFd

/-- **AG2 (Component Decomposition and Bézout Degree Bound):**
For any set `T` of polynomials of total degree `≤ b` (`1 ≤ b`) in `MvPolynomial (Fin r) ℂ`,
the sum of degrees of all minimal primes of `Ideal.span T` is at most `b ^ Nat.choose (r + b) b`. -/
theorem ag2_component_decomposition {r b : ℕ} (hb : 1 ≤ b)
    (T : Set (MvPolynomial (Fin r) ℂ)) (hT : ∀ f ∈ T, f.totalDegree ≤ b) :
    let M := (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ) (Ideal.span T)).toFinset
    (∑ Q ∈ M.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1) ≤
      b ^ Nat.choose (r + b) b := by
  classical
  obtain ⟨s, hs_sub, hs_card, hs_span⟩ := exists_finset_span_eq_of_totalDegree_le T hT
  rw [← hs_span]
  have hfin_bound : ∀ (S : Finset (MvPolynomial (Fin r) ℂ)), (∀ f ∈ S, f.totalDegree ≤ b) →
      let M := (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ) (Ideal.span (S : Set _))).toFinset
      (∑ Q ∈ M.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1) ≤ b ^ S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _ M
      have hM : M = {⊥} := by
        ext Q
        simp only [M, Set.Finite.mem_toFinset, Finset.coe_empty, Ideal.span_empty,
          IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff, Finset.mem_singleton]
      have hbot_mem : (⊥ : Ideal (MvPolynomial (Fin r) ℂ)) ∈ M := by rw [hM]; exact Finset.mem_singleton_self _
      rw [Finset.sum_eq_single ⟨⊥, hbot_mem⟩]
      · simp [varDeg_bot_eq_one]
      · intro Q _ hne
        exact absurd (Subtype.ext (Finset.mem_singleton.mp (hM ▸ Q.2))) hne
      · intro h; exact absurd (Finset.mem_attach _ _) h
    | @insert f S hfS ih =>
      intro hdeg M
      have hIH := ih fun g hg => hdeg g (Finset.mem_insert_of_mem hg)
      let M_S := (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ) (Ideal.span (S : Set _))).toFinset
      -- Every `Q ∈ M` contains some `P ∈ M_S`, and is then a minimal prime of `P ⊔ Ideal.span {f}`!
      have hparent : ∀ Q ∈ M, ∃ P ∈ M_S, Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes := by
        intro Q hQM
        have hQ_min : Q ∈ (Ideal.span (insert f (S : Set _))).minimalPrimes := by
          simpa [M] using (Set.Finite.mem_toFinset _).mp hQM
        have : Q.IsPrime := hQ_min.1.1
        have hS_le_Q : Ideal.span (S : Set _) ≤ Q :=
          le_trans (Ideal.span_mono (Set.subset_insert f _)) hQ_min.1.2
        obtain ⟨P, hP_min, hPQ⟩ := Ideal.exists_minimalPrimes_le hS_le_Q
        refine ⟨P, (Set.Finite.mem_toFinset _).mpr hP_min, ⟨⟨hQ_min.1.1, sup_le hPQ ?_⟩, ?_⟩⟩
        · rw [Ideal.span_singleton_le_iff_mem]
          exact hQ_min.1.2 (Ideal.subset_span (Set.mem_insert f _))
        · intro R ⟨hR_prime, hR_sup⟩ hRQ
          have hR_ge : Ideal.span (insert f (S : Set _)) ≤ R := by
            rw [Ideal.span_insert]
            exact sup_le (le_trans le_sup_right hR_sup) (le_trans hP_min.1.2 (le_trans le_sup_left hR_sup))
          exact hQ_min.2 ⟨hR_prime, hR_ge⟩ hRQ
      choose par hpar_mem hpar_min using hparent
      let degQ (Q : Ideal (MvPolynomial (Fin r) ℂ)) : ℕ :=
        if h : Q.IsPrime then @varDeg r Q h else 0
      have hM_sum : ∑ Q ∈ M.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 =
          ∑ Q ∈ M, degQ Q := by
        rw [← Finset.sum_attach M degQ]
        refine Finset.sum_congr rfl fun Q _ => by
          dsimp [degQ]; rw [dif_pos ((Set.Finite.mem_toFinset _).mp Q.2).1.1]
      rw [hM_sum, Finset.card_insert_of_notMem hfS, pow_succ, mul_comm _ b]
      calc
        ∑ Q ∈ M, degQ Q
            = ∑ P ∈ M_S, ∑ Q ∈ M.filter (fun Q => if h : Q ∈ M then par Q h = P else False), degQ Q := by
              rw [← Finset.sum_biUnion]
              · congr 1
                ext Q
                simp only [Finset.mem_biUnion, Finset.mem_filter]
                exact ⟨fun hQ => ⟨par Q hQ, hpar_mem Q hQ, hQ, by simp [hQ]⟩,
                  fun ⟨_, _, hQ, _⟩ => hQ⟩
              · intro P₁ _ P₂ _ hne
                show Disjoint _ _
                rw [Finset.disjoint_left]
                intro Q h1 h2
                have hQ := (Finset.mem_filter.mp h1).1
                have e1 : par Q hQ = P₁ := by simpa [hQ] using (Finset.mem_filter.mp h1).2
                have e2 : par Q hQ = P₂ := by simpa [hQ] using (Finset.mem_filter.mp h2).2
                exact hne (e1.symm.trans e2)
        _ ≤ ∑ P ∈ M_S.attach, b * @varDeg r P.1 ((Set.Finite.mem_toFinset _).mp P.2).1.1 := by
              rw [← Finset.sum_attach M_S]
              refine Finset.sum_le_sum fun P _ => ?_
              have : P.1.IsPrime := ((Set.Finite.mem_toFinset _).mp P.2).1.1
              let M_Pf := (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ) (P.1 ⊔ Ideal.span {f})).toFinset
              have hsub : M.filter (fun Q => if h : Q ∈ M then par Q h = P.1 else False) ⊆ M_Pf := by
                intro Q hQ
                have hQM := (Finset.mem_filter.mp hQ).1
                have hpar_eq : par Q hQM = P.1 := by simpa [hQM] using (Finset.mem_filter.mp hQ).2
                exact (Set.Finite.mem_toFinset _).mpr (hpar_eq ▸ hpar_min Q hQM)
              have hle1 : ∑ Q ∈ M.filter (fun Q => if h : Q ∈ M then par Q h = P.1 else False), degQ Q ≤
                  ∑ Q ∈ M_Pf, degQ Q := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
              have hEq2 : ∑ Q ∈ M_Pf, degQ Q =
                  ∑ Q ∈ M_Pf.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 := by
                rw [← Finset.sum_attach M_Pf degQ]
                refine Finset.sum_congr rfl fun Q _ => by
                  dsimp [degQ]; rw [dif_pos ((Set.Finite.mem_toFinset _).mp Q.2).1.1]
              rw [hEq2] at hle1
              exact le_trans hle1 (affine_sup_span_le hb (hdeg f (Finset.mem_insert_self f S)))
        _ = b * ∑ P ∈ M_S.attach, @varDeg r P.1 ((Set.Finite.mem_toFinset _).mp P.2).1.1 :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ b * b ^ S.card := Nat.mul_le_mul_left b hIH
  exact le_trans (hfin_bound s fun f hf => hT f (hs_sub hf)) (Nat.pow_le_pow_right hb hs_card)

/-- **AG1 (Vanishing on Curves):**
On an irreducible affine curve `V(P)` (`varDim P = 1`), any polynomial `f` vanishing on more than
`f.totalDegree * varDeg P` points of `V(P)` belongs to `P`. -/
theorem ag1_vanish_of_card_gt {r : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
    (hdim : varDim P = 1) (f : MvPolynomial (Fin r) ℂ) (S : Finset (Fin r → ℂ))
    (hS : ∀ x ∈ S, x ∈ MvPolynomial.zeroLocus ℂ P ∧ MvPolynomial.eval x f = 0)
    (hcard : f.totalDegree * varDeg P < S.card) : f ∈ P := by
  classical
  by_contra hfP
  let mx (x : Fin r → ℂ) : Ideal (MvPolynomial (Fin r) ℂ) := MvPolynomial.vanishingIdeal ℂ {x}
  have hmx_max : ∀ x, (mx x).IsMaximal := fun x =>
    (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).mpr ⟨x, rfl⟩
  have hmx_inj : Function.Injective mx := by
    intro x y hxy
    funext i
    have hmem : MvPolynomial.X i - MvPolynomial.C (x i) ∈ mx y := by
      rw [← hxy, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp [MvPolynomial.aeval_def]
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
    exact (sub_eq_zero.mp (by simpa [MvPolynomial.aeval_def] using hmem)).symm
  have hmx_min : ∀ x ∈ S, mx x ∈ (P ⊔ Ideal.span {f}).minimalPrimes := by
    intro x hx
    have : (mx x).IsMaximal := hmx_max x
    have hle : P ⊔ Ideal.span {f} ≤ mx x := sup_le
      (fun g hg => (MvPolynomial.mem_vanishingIdeal_singleton_iff x g).mpr ((hS x hx).1 g hg))
      ((Ideal.span_singleton_le_iff_mem (mx x)).mpr
        ((MvPolynomial.mem_vanishingIdeal_singleton_iff x f).mpr (by simpa [MvPolynomial.aeval_def] using (hS x hx).2)))
    refine ⟨⟨inferInstance, hle⟩, fun Q ⟨hQ_prime, hQ_sup⟩ hQ_le => ?_⟩
    have : Q.IsPrime := hQ_prime
    have hP_lt_Q : P < Q := lt_of_le_of_ne (le_trans le_sup_left hQ_sup) fun heq =>
      hfP (heq ▸ (le_trans le_sup_right hQ_sup) (Ideal.subset_span rfl))
    have hdimQ : varDim Q = 0 := by have := varDim_lt_of_lt hP_lt_Q; omega
    have hQ_max : Q.IsMaximal := (varDim_eq_zero_iff_isMaximal Q).mp hdimQ
    exact (hQ_max.eq_of_le (hmx_max x).ne_top hQ_le).symm.le
  let M := S.image mx
  have hM : ∀ Q ∈ M, Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes := by
    intro Q hQM
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hQM
    exact hmx_min x hxS
  have hbez := affine_hypersurface_section_le hfP M hM
  have hsum : ∑ Q ∈ M.attach, @varDeg r Q.1 (hM Q.1 Q.2).1.1 = S.card := by
    have h1 : ∑ Q ∈ M.attach, @varDeg r Q.1 (hM Q.1 Q.2).1.1 = ∑ _Q ∈ M.attach, 1 := by
      refine Finset.sum_congr rfl fun Q _ => ?_
      obtain ⟨x, _, hxQ⟩ := Finset.mem_image.mp Q.2
      have : Q.1.IsMaximal := hxQ ▸ hmx_max x
      exact varDeg_maximal_eq_one Q.1
    rw [h1, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one,
      Finset.card_image_of_injective _ hmx_inj]
  omega

/-- Helper: If `gE : Fin d → E` is algebraically independent over `ℂ` and `trdeg ℂ E = d`,
then every `x ∈ E` is algebraic over `IntermediateField.adjoin ℂ (Set.range gE)`. -/
lemma isAlgebraic_adjoin_of_trdeg_eq {E : Type} [Field E] [Algebra ℂ E] {d : ℕ}
    (htr : Algebra.trdeg ℂ E = (d : Cardinal)) {gE : Fin d → E}
    (hg : AlgebraicIndependent ℂ gE) (x : E) :
    IsAlgebraic (IntermediateField.adjoin ℂ (Set.range gE)) x := by
  classical
  let K := IntermediateField.adjoin ℂ (Set.range gE)
  by_contra htrans
  let fam : Option (Fin d) → E := Option.elim' x gE
  have hind : AlgebraicIndependent ℂ fam := by
    rw [algebraicIndependent_iff]
    intro p hp
    let e := MvPolynomial.optionEquivLeft ℂ (Fin d)
    let evK : MvPolynomial (Fin d) ℂ →ₐ[ℂ] K :=
      MvPolynomial.aeval fun i : Fin d => (⟨gE i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : K)
    let q : Polynomial K := (e p).map evK.toRingHom
    have hq_eval : Polynomial.aeval x q = 0 := by
      have hhom : MvPolynomial.aeval fam = ((Polynomial.aeval x).restrictScalars ℂ).comp
          ((Polynomial.mapAlgHom evK).comp e.toAlgHom) := by
        apply MvPolynomial.algHom_ext
        intro o
        cases o with
        | none => simp [fam, e]
        | some i => simp [fam, e, evK]
      exact (AlgHom.congr_fun hhom p).symm.trans hp
    have hq0 : q = 0 := by
      by_contra hne
      exact htrans ⟨q, hne, hq_eval⟩
    apply e.injective
    rw [map_zero]
    refine Polynomial.ext fun k => ?_
    have hk := congrArg (fun f => f.coeff k) hq0
    simp only [q, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.coeff_zero] at hk
    rw [Polynomial.coeff_zero]
    have hval : MvPolynomial.aeval gE ((e p).coeff k) = 0 := by
      have hcomp : (Subalgebra.val K.toSubalgebra).comp evK = MvPolynomial.aeval gE :=
        MvPolynomial.algHom_ext fun i => by simp [evK]; rfl
      have h1 := congrArg Subtype.val hk
      change ((Subalgebra.val K.toSubalgebra).comp evK) ((e p).coeff k) = 0 at h1
      rwa [hcomp] at h1
    exact (algebraicIndependent_iff.mp hg) _ hval
  have hle := hind.cardinalMk_le_trdeg
  rw [htr, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at hle
  have hbad : d + 1 ≤ d := by exact_mod_cast hle
  omega

/-- Helper: For a finite extension `E / K` (`K = ℂ(g_0, ..., g_{d-1})`) inside
`E = FractionRing (ℂ[X] ⧸ P)`, there is a primitive element of `E / K` coming from an
actual polynomial `θ_poly : MvPolynomial (Fin r) ℂ` (no denominator!). -/
lemma exists_primitive_poly {r d : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
    {gE : Fin d → FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)}
    (hfin : Module.Finite (IntermediateField.adjoin ℂ (Set.range gE))
      (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P))) :
    let E := FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)
    let K := IntermediateField.adjoin ℂ (Set.range gE)
    ∃ θ_poly : MvPolynomial (Fin r) ℂ,
      K⟮algebraMap (MvPolynomial (Fin r) ℂ ⧸ P) E (Ideal.Quotient.mk P θ_poly)⟯ = ⊤ := by
  classical
  let E := FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)
  let K := IntermediateField.adjoin ℂ (Set.range gE)
  have : Module.Finite K E := hfin
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  have : Algebra.IsIntegral K E := Algebra.IsIntegral.of_finite K E
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have : Algebra.IsSeparable K E :=
    ⟨fun x => (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) x)).separable⟩
  obtain ⟨θ_raw, hθ_raw⟩ := Field.exists_primitive_element K E
  let toE : MvPolynomial (Fin r) ℂ →ₐ[ℂ] E :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r) ℂ ⧸ P) E).comp (Ideal.Quotient.mkₐ ℂ P)
  have hfin_int : Finite (IntermediateField K E) :=
    Field.finite_intermediateField_of_exists_primitive_element K E ⟨θ_raw, hθ_raw⟩
  let proper : Finset (IntermediateField K E) :=
    (Set.toFinite {M : IntermediateField K E | M ≠ ⊤}).toFinset
  let U (M : IntermediateField K E) : Submodule ℂ (Fin r → ℂ) :=
    { carrier := {c | ∑ a : Fin r, c a • toE (MvPolynomial.X a) ∈ M}
      add_mem' := fun {c₁ c₂} h1 h2 => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib] at h1 h2 ⊢
        exact M.add_mem h1 h2
      zero_mem' := by simp [M.zero_mem]
      smul_mem' := fun α c hc => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] at hc ⊢
        rw [Algebra.smul_def]
        exact M.mul_mem (M.algebraMap_mem (algebraMap ℂ K α)) hc }
  have hU_proper : ∀ M ∈ proper, U M ≠ ⊤ := by
    intro M hM htop
    have hM_ne : M ≠ ⊤ := by simpa [proper] using hM
    have hX_mem : ∀ a : Fin r, toE (MvPolynomial.X a) ∈ M := fun a => by
      have he : (Pi.single (M := fun _ => ℂ) a (1 : ℂ) : Fin r → ℂ) ∈ U M := htop ▸ Submodule.mem_top
      change ∑ j : Fin r, Pi.single (M := fun _ => ℂ) a (1 : ℂ) j • toE (MvPolynomial.X j) ∈ M at he
      simpa using he
    have hA_mem : ∀ f : MvPolynomial (Fin r) ℂ, toE f ∈ M := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c =>
        have : toE (MvPolynomial.C c) = algebraMap K E (algebraMap ℂ K c) := by
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
        rw [this]; exact M.algebraMap_mem _
      | add p q hp hq => rw [map_add]; exact M.add_mem hp hq
      | mul_X p a hp => rw [map_mul]; exact M.mul_mem hp (hX_mem a)
    apply hM_ne
    rw [eq_top_iff]
    intro y _
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin r) ℂ ⧸ P) y
    obtain ⟨fu, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨fv, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact M.div_mem (hA_mem fu) (hA_mem fv)
  obtain ⟨c, hc⟩ := exists_notMem_biUnion_proper_subspace proper U hU_proper
  refine ⟨∑ a : Fin r, MvPolynomial.C (c a) * MvPolynomial.X a, ?_⟩
  by_contra hne
  let M : IntermediateField K E := K⟮toE (∑ a : Fin r, MvPolynomial.C (c a) * MvPolynomial.X a)⟯
  have hM_mem : M ∈ proper := by
    dsimp only [proper]; rw [Set.Finite.mem_toFinset]; exact hne
  apply hc M hM_mem
  change ∑ a : Fin r, c a • toE (MvPolynomial.X a) ∈ M
  have heq : ∑ a : Fin r, c a • toE (MvPolynomial.X a) =
      toE (∑ a : Fin r, MvPolynomial.C (c a) * MvPolynomial.X a) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => by
      rw [map_mul, Algebra.smul_def, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [heq]
  exact IntermediateField.mem_adjoin_simple_self K _

private lemma affine_sup_linear_finset_le {r : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
    (S : Finset (MvPolynomial (Fin r) ℂ)) (hdeg : ∀ f ∈ S, f.totalDegree ≤ 1) :
    let M := (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ) (P ⊔ Ideal.span (S : Set _))).toFinset
    (∑ Q ∈ M.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1) ≤ varDeg P := by
  classical
  revert hdeg
  induction S using Finset.induction with
  | empty =>
    intro _ M
    have hM : M = {P} := by
      ext Q
      simp only [M, Finset.mem_singleton, Set.Finite.mem_toFinset, Finset.coe_empty,
        Ideal.span_empty, sup_bot_eq]
      exact ⟨fun h => le_antisymm (h.2 ⟨inferInstance, le_rfl⟩ h.1.2) h.1.2,
        by rintro rfl; exact ⟨⟨inferInstance, le_rfl⟩, fun _ h _ => h.2⟩⟩
    have hsum : ∑ Q ∈ M.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 = varDeg P := by
      have hPm : P ∈ M := by rw [hM]; exact Finset.mem_singleton_self P
      rw [Finset.sum_eq_single ⟨P, hPm⟩]
      · intro Q _ hne
        exact absurd (Subtype.ext (Finset.mem_singleton.mp (hM ▸ Q.2))) hne
      · intro h; exact absurd (Finset.mem_attach _ _) h
    rw [hsum]
  | @insert f S hfS ih =>
    intro hdeg M
    have hIH := ih fun h hh => hdeg h (Finset.mem_insert_of_mem hh)
    let M_S := (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ) (P ⊔ Ideal.span (S : Set _))).toFinset
    have hparent : ∀ Q ∈ M, ∃ R ∈ M_S, Q ∈ (R ⊔ Ideal.span {f}).minimalPrimes := by
      intro Q hQM
      have hQ_min : Q ∈ (P ⊔ Ideal.span (insert f (S : Set _))).minimalPrimes := by
        simpa [M] using (Set.Finite.mem_toFinset _).mp hQM
      have : Q.IsPrime := hQ_min.1.1
      have hS_le : P ⊔ Ideal.span (S : Set _) ≤ Q :=
        sup_le (le_trans le_sup_left hQ_min.1.2)
          (le_trans (Ideal.span_mono (Set.subset_insert f _)) (le_trans le_sup_right hQ_min.1.2))
      obtain ⟨R, hR_min, hRQ⟩ := Ideal.exists_minimalPrimes_le hS_le
      refine ⟨R, (Set.Finite.mem_toFinset _).mpr hR_min, ⟨⟨hQ_min.1.1, sup_le hRQ ?_⟩, ?_⟩⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        exact (le_trans le_sup_right hQ_min.1.2) (Ideal.subset_span (Set.mem_insert f _))
      · intro W ⟨hW_prime, hW_sup⟩ hWQ
        have hW_ge : P ⊔ Ideal.span (insert f (S : Set _)) ≤ W := by
          rw [Ideal.span_insert]
          exact sup_le (le_trans le_sup_left (le_trans hR_min.1.2 (le_trans le_sup_left hW_sup)))
            (sup_le (le_trans le_sup_right hW_sup)
              (le_trans le_sup_right (le_trans hR_min.1.2 (le_trans le_sup_left hW_sup))))
        exact hQ_min.2 ⟨hW_prime, hW_ge⟩ hWQ
    choose par hpar_mem hpar_min using hparent
    let degQ (Q : Ideal (MvPolynomial (Fin r) ℂ)) : ℕ :=
      if h : Q.IsPrime then @varDeg r Q h else 0
    have hM_sum : ∑ Q ∈ M.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 =
        ∑ Q ∈ M, degQ Q := by
      rw [← Finset.sum_attach M degQ]
      refine Finset.sum_congr rfl fun Q _ => by dsimp [degQ]; rw [dif_pos ((Set.Finite.mem_toFinset _).mp Q.2).1.1]
    rw [hM_sum]
    calc
      ∑ Q ∈ M, degQ Q
          = ∑ R ∈ M_S, ∑ Q ∈ M.filter (fun Q => if h : Q ∈ M then par Q h = R else False), degQ Q := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext Q; simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun hQ => ⟨par Q hQ, hpar_mem Q hQ, hQ, by simp [hQ]⟩, fun ⟨_, _, hQ, _⟩ => hQ⟩
            · intro R₁ _ R₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro Q h1 h2
              have hQ := (Finset.mem_filter.mp h1).1
              have e1 : par Q hQ = R₁ := by simpa [hQ] using (Finset.mem_filter.mp h1).2
              have e2 : par Q hQ = R₂ := by simpa [hQ] using (Finset.mem_filter.mp h2).2
              exact hne (e1.symm.trans e2)
      _ ≤ ∑ R ∈ M_S.attach, @varDeg r R.1 ((Set.Finite.mem_toFinset _).mp R.2).1.1 := by
            rw [← Finset.sum_attach M_S]
            refine Finset.sum_le_sum fun R _ => ?_
            have : R.1.IsPrime := ((Set.Finite.mem_toFinset _).mp R.2).1.1
            let M_Rf := (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ) (R.1 ⊔ Ideal.span {f})).toFinset
            have hsub : M.filter (fun Q => if h : Q ∈ M then par Q h = R.1 else False) ⊆ M_Rf := by
              intro Q hQ
              have hQM := (Finset.mem_filter.mp hQ).1
              have hpar_eq : par Q hQM = R.1 := by simpa [hQM] using (Finset.mem_filter.mp hQ).2
              exact (Set.Finite.mem_toFinset _).mpr (hpar_eq ▸ hpar_min Q hQM)
            have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := degQ) (fun _ _ _ => Nat.zero_le _)
            have hEq2 : ∑ Q ∈ M_Rf, degQ Q =
                ∑ Q ∈ M_Rf.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 := by
              rw [← Finset.sum_attach M_Rf degQ]
              refine Finset.sum_congr rfl fun Q _ => by dsimp [degQ]; rw [dif_pos ((Set.Finite.mem_toFinset _).mp Q.2).1.1]
            rw [hEq2] at hle1
            simpa [one_mul] using le_trans hle1 (affine_sup_span_le le_rfl (hdeg f (Finset.mem_insert_self f S)))
      _ ≤ varDeg P := hIH

private lemma adjoin_simple_eq_sum_pow {E : Type*} [Field E] [Algebra ℂ E]
    (K : IntermediateField ℂ E) {θ : E} (hθ : IsIntegral K θ) (y : K⟮θ⟯) :
    ∃ c : Fin (minpoly K θ).natDegree → K,
      (y : E) = ∑ k : Fin (minpoly K θ).natDegree, (c k : E) * θ ^ k.1 := by
  let pb := IntermediateField.adjoin.powerBasis hθ
  have hdim : pb.dim = (minpoly K θ).natDegree := IntermediateField.adjoin.powerBasis_dim hθ
  refine ⟨fun k => pb.basis.repr y ⟨k.1, by omega⟩, ?_⟩
  have hval := congrArg Subtype.val (pb.basis.sum_repr y).symm
  rw [AddSubmonoidClass.coe_finsetSum] at hval
  rw [hval]
  refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun j _ => ?_)
  have hmul : ∀ (a : K) (b : K⟮θ⟯), ((a • b : K⟮θ⟯) : E) = (a : E) * (b : E) := fun a b => by
    rw [Algebra.smul_def (R := K) (A := K⟮θ⟯), IntermediateField.coe_mul]; rfl
  have hjk : (⟨(⟨j.1, by omega⟩ : Fin (minpoly K θ).natDegree).1, by omega⟩ : Fin pb.dim) = j := Fin.ext rfl
  dsimp only
  rw [hmul, hjk, PowerBasis.coe_basis, SubmonoidClass.coe_pow, IntermediateField.adjoin.powerBasis_gen]
  rfl

set_option maxHeartbeats 1200000 in
/-- **AG4 (Degree Bounds Function-Field Degree):**
On an irreducible affine variety `V(P)` of dimension `d = varDim P`, any `d` algebraically
independent affine functions `g : Fin d → ℂ[X]` generate a rational subfield `K = ℂ(g)`
with `[ℂ(V) : K] ≤ varDeg P`. -/
theorem ag4_field_degree_le {r : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
    (g : Fin (varDim P) → MvPolynomial (Fin r) ℂ) (hg_deg : ∀ i, (g i).totalDegree ≤ 1)
    (hg_ind : AlgebraicIndependent ℂ fun i =>
      algebraMap (MvPolynomial (Fin r) ℂ ⧸ P)
        (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)) (Ideal.Quotient.mk P (g i))) :
    let E := FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)
    let K := IntermediateField.adjoin ℂ
      (Set.range fun i : Fin (varDim P) =>
        algebraMap (MvPolynomial (Fin r) ℂ ⧸ P) E (Ideal.Quotient.mk P (g i)))
    Module.Finite K E ∧ Module.finrank K E ≤ varDeg P := by
  classical
  let d := varDim P
  let E := FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)
  let toE : MvPolynomial (Fin r) ℂ →ₐ[ℂ] E :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r) ℂ ⧸ P) E).comp (Ideal.Quotient.mkₐ ℂ P)
  let gE : Fin d → E := fun i => toE (g i)
  let K := IntermediateField.adjoin ℂ (Set.range gE)
  have htr : Algebra.trdeg ℂ E = (d : Cardinal) := trdeg_funcField_eq_varDim P
  have halg_E : ∀ x : E, IsAlgebraic K x := isAlgebraic_adjoin_of_trdeg_eq htr hg_ind
  -- `E = K(toE (X 0), ..., toE (X (r - 1)))`, so `Module.Finite K E`!
  have hfin : Module.Finite K E := by
    let S : Set E := Set.range fun a : Fin r => toE (MvPolynomial.X a)
    have hS_fin : S.Finite := Set.finite_range _
    have htop : IntermediateField.adjoin K S = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin r) ℂ ⧸ P) y
      obtain ⟨fu, rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨fv, rfl⟩ := Ideal.Quotient.mk_surjective v
      have hmem_poly : ∀ f : MvPolynomial (Fin r) ℂ, toE f ∈ IntermediateField.adjoin K S := fun f => by
        induction f using MvPolynomial.induction_on with
        | C c =>
          have : toE (MvPolynomial.C c) = algebraMap K E (algebraMap ℂ K c) := by
            rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
          rw [this]; exact IntermediateField.algebraMap_mem _ _
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | mul_X p a hp =>
          rw [map_mul]
          exact mul_mem hp (IntermediateField.subset_adjoin K S ⟨a, rfl⟩)
      exact div_mem (hmem_poly fu) (hmem_poly fv)
    have hfin_adj : FiniteDimensional K (IntermediateField.adjoin K S) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => (halg_E x).isIntegral
    have : Module.Finite K (IntermediateField.adjoin K S) := hfin_adj
    let e : (IntermediateField.adjoin K S) ≃ₗ[K] E :=
      (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv |>.toLinearEquiv
    exact Module.Finite.equiv e
  refine ⟨hfin, ?_⟩
  have : Module.Finite K E := hfin
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  have : Algebra.IsIntegral K E := Algebra.IsIntegral.of_finite K E
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have : Algebra.IsSeparable K E :=
    ⟨fun x => (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) x)).separable⟩
  obtain ⟨θ_poly, hθ_top⟩ := exists_primitive_poly (P := P) (gE := gE) hfin
  let θ : E := toE θ_poly
  let q : Polynomial K := minpoly K θ
  have hq_mon : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral θ)
  have hq_sep : q.Separable := (minpoly.irreducible (Algebra.IsIntegral.isIntegral θ)).separable
  obtain ⟨a_q, b_q, hab_q⟩ := hq_sep
  let n : ℕ := q.natDegree
  have hn_eq : Module.finrank K E = n := by
    let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) θ)
    have he : K⟮θ⟯ ≃ₗ[K] E :=
      ((IntermediateField.equivOfEq hθ_top).trans IntermediateField.topEquiv).toLinearEquiv
    rw [← he.finrank_eq, pb.finrank, IntermediateField.adjoin.powerBasis_dim]
  change Module.finrank K E ≤ varDeg P
  rw [hn_eq]
  -- Represent every `z ∈ K` as `ψ u / ψ v` over `B = MvPolynomial (Fin d) ℂ`:
  let B := MvPolynomial (Fin d) ℂ
  let φ_g : B →ₐ[ℂ] MvPolynomial (Fin r) ℂ := MvPolynomial.aeval g
  let ψ_g : B →ₐ[ℂ] E := MvPolynomial.aeval gE
  have hψ_inj : Function.Injective ψ_g := (algebraicIndependent_iff_injective_aeval.mp hg_ind)
  have hψ_comp : toE.comp φ_g = ψ_g := MvPolynomial.algHom_ext fun i => by simp [φ_g, ψ_g, gE]
  have hK_frac : ∀ z : K, ∃ u v : B, v ≠ 0 ∧ (z : E) = ψ_g u / ψ_g v := by
    let Fsub : IntermediateField ℂ E :=
      { carrier := {y : E | ∃ u v : B, v ≠ 0 ∧ y = ψ_g u / ψ_g v}
        add_mem' := by
          rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
          have h1 : ψ_g v₁ ≠ 0 := (map_ne_zero_iff _ hψ_inj).mpr hv₁
          have h2 : ψ_g v₂ ≠ 0 := (map_ne_zero_iff _ hψ_inj).mpr hv₂
          refine ⟨u₁ * v₂ + v₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
          rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
          exact ⟨u₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, by simp [div_mul_div_comm]⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, one_ne_zero, by
          dsimp [ψ_g]; rw [MvPolynomial.aeval_C, map_one, div_one]⟩
        inv_mem' := by
          rintro _ ⟨u, v, hv, rfl⟩
          by_cases hu : u = 0
          · exact ⟨0, 1, one_ne_zero, by simp [hu]⟩
          · exact ⟨v, u, hu, by simp [inv_div]⟩ }
    have hK_le : K ≤ Fsub := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, 1, one_ne_zero, by
        dsimp [ψ_g]; rw [MvPolynomial.aeval_X, map_one, div_one]⟩)
    intro z; exact hK_le z.2
  -- Express each `toE (X a)` in the power basis `1, θ, ..., θ^(n - 1)`:
  have hex_coord : ∀ a : Fin r, ∃ c : Fin n → K, toE (MvPolynomial.X a) = ∑ k : Fin n, (c k : E) * θ ^ k.1 := fun a =>
    adjoin_simple_eq_sum_pow K (Algebra.IsIntegral.isIntegral (R := K) θ)
      ⟨toE (MvPolynomial.X a), hθ_top ▸ IntermediateField.mem_top⟩
  choose coordK hcoordK using hex_coord
  -- Collect a single common nonzero denominator `H_bad ∈ B` for all coefficients of `q, a_q, b_q, coordK`:
  let allK : Finset K :=
    (Finset.range (q.natDegree + 1)).image q.coeff ∪
    ((Finset.range (a_q.natDegree + 1)).image a_q.coeff ∪
    ((Finset.range (b_q.natDegree + 1)).image b_q.coeff ∪
    (Finset.univ ×ˢ Finset.univ).image fun p : Fin r × Fin n => coordK p.1 p.2))
  choose uOf vOf hv_ne hfracOf using fun z : K => hK_frac z
  let H_bad : B := ∏ z ∈ allK, vOf z
  have hH_ne : H_bad ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ => hv_ne z
  have hH_E : ψ_g H_bad ≠ 0 := (map_ne_zero_iff _ hψ_inj).mpr hH_ne
  -- Subalgebra `S_loc := {z : K | ∃ u ∈ B, ∃ m : ℕ, (z : E) * (ψ_g H_bad)^m = ψ_g u}`:
  let S_loc : Subalgebra ℂ K :=
    { carrier := {z : K | ∃ (u : B) (m : ℕ), (z : E) * (ψ_g H_bad) ^ m = ψ_g u}
      mul_mem' := by
        rintro _ _ ⟨u₁, m₁, h1⟩ ⟨u₂, m₂, h2⟩
        refine ⟨u₁ * u₂, m₁ + m₂, ?_⟩
        rw [IntermediateField.coe_mul, pow_add, map_mul, ← h1, ← h2]
        exact ring_mul_pow _ _ _ _
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u₁, m₁, h1⟩ ⟨u₂, m₂, h2⟩
        refine ⟨u₁ * H_bad ^ m₂ + u₂ * H_bad ^ m₁, m₁ + m₂, ?_⟩
        rw [IntermediateField.coe_add, pow_add, map_add, map_mul, map_mul, map_pow, map_pow, ← h1, ← h2]
        exact ring_add_pow _ _ _ _
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 0, by
        dsimp [ψ_g]; rw [pow_zero, mul_one, MvPolynomial.aeval_C]⟩ }
  have hallK_mem : ∀ z ∈ allK, z ∈ S_loc := fun z hz => by
    refine ⟨uOf z * ∏ w ∈ allK.erase z, vOf w, 1, ?_⟩
    rw [pow_one, hfracOf z]
    have hH_split : ψ_g H_bad = ψ_g (vOf z) * ∏ w ∈ allK.erase z, ψ_g (vOf w) := by
      simp only [H_bad, map_prod]; exact (Finset.mul_prod_erase _ _ hz).symm
    rw [hH_split, map_mul, map_prod]
    have hvz : ψ_g (vOf z) ≠ 0 := (map_ne_zero_iff _ hψ_inj).mpr (hv_ne z)
    rw [← mul_assoc, div_mul_cancel₀ _ hvz]
  -- Lift `q, a_q, b_q` and `coordK` into `Polynomial S_loc`!
  let liftPoly (f : Polynomial K) (hf : ∀ k ≤ f.natDegree, f.coeff k ∈ S_loc) : Polynomial S_loc :=
    ∑ k ∈ Finset.range (f.natDegree + 1),
      Polynomial.C (⟨f.coeff k, if h : k ≤ f.natDegree then hf k h else
        (Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp h)).symm ▸ S_loc.zero_mem⟩ : S_loc) *
        Polynomial.X ^ k
  have hlift_map : ∀ (f : Polynomial K) (hf : ∀ k ≤ f.natDegree, f.coeff k ∈ S_loc),
      (liftPoly f hf).map S_loc.val.toRingHom = f := by
    intro f hf
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_map]
    dsimp [liftPoly]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k ≤ f.natDegree
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
      have h0 : ∑ x ∈ Finset.range (f.natDegree + 1),
          (Polynomial.C (⟨f.coeff x, if h : x ≤ f.natDegree then hf x h else
            (Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp h)).symm ▸ S_loc.zero_mem⟩ : S_loc) *
            Polynomial.X ^ x).coeff k = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (by rw [Finset.mem_range] at hj; omega)]
      rw [h0]
      rfl
  have lift : ∀ f : Polynomial K, (∀ k ≤ f.natDegree, f.coeff k ∈ S_loc) →
      ∃ F : Polynomial S_loc, F.map S_loc.val.toRingHom = f := fun f h =>
    ⟨liftPoly f h, hlift_map f h⟩
  obtain ⟨Q_S, hQS_map⟩ := lift q fun k hk => hallK_mem _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  obtain ⟨A_S, hAS_map⟩ := lift a_q fun k hk => hallK_mem _
    (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))))
  obtain ⟨B_S, hBS_map⟩ := lift b_q fun k hk => hallK_mem _
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))))
  have hS_inj : Function.Injective S_loc.val.toRingHom := Subtype.val_injective
  have hQS_mon : Q_S.Monic := by
    have hdeg : Q_S.natDegree = q.natDegree := by
      rw [← hQS_map, Polynomial.natDegree_map_eq_of_injective hS_inj]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply hS_inj
    have := congrArg (fun f => f.coeff q.natDegree) hQS_map
    rw [Polynomial.coeff_map] at this
    exact this.trans hq_mon.leadingCoeff
  have hQS_sep : A_S * Q_S + B_S * Q_S.derivative = 1 := by
    apply Polynomial.map_injective S_loc.val.toRingHom hS_inj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, Polynomial.map_one, hQS_map, hAS_map, hBS_map]
    exact hab_q
  let x_S (a : Fin r) : Polynomial S_loc :=
    ∑ k : Fin n, Polynomial.C (⟨coordK a k, hallK_mem _
      (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a, k), Finset.mem_univ _, rfl⟩))))⟩ : S_loc) * Polynomial.X ^ k.1
  let ev_S : MvPolynomial (Fin r) ℂ →ₐ[ℂ] Polynomial S_loc := MvPolynomial.aeval x_S
  -- Every polynomial `f ∈ MvPolynomial (Fin r) ℂ` satisfies `(ev_S f).map val` evaluated at `θ` equals `toE f`!
  have hev_S_θ : ∀ f : MvPolynomial (Fin r) ℂ,
      Polynomial.aeval θ ((ev_S f).map S_loc.val.toRingHom) = toE f := by
    have hhom : ((Polynomial.aeval θ).restrictScalars ℂ).comp
        ((Polynomial.mapAlgHom S_loc.val).comp ev_S) = toE := by
      apply MvPolynomial.algHom_ext
      intro a
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', ev_S, MvPolynomial.aeval_X,
        x_S, map_sum, map_mul, map_pow, Polynomial.coe_mapAlgHom, Polynomial.map_C,
        Polynomial.map_X, Polynomial.aeval_C, Polynomial.aeval_X]
      exact (hcoordK a).symm
    exact fun f => AlgHom.congr_fun hhom f
  -- Key property of `ev_S`: if `Polynomial.aeval θ (F.map val) = 0`, then `Q_S ∣ F` in `Polynomial S_loc`!
  have hdvd_QS : ∀ F : Polynomial S_loc, Polynomial.aeval θ (F.map S_loc.val.toRingHom) = 0 → Q_S ∣ F := by
    intro F hF0
    have hrem_div := (Polynomial.modByMonic_add_div F Q_S).symm
    have hrem0 : F %ₘ Q_S = 0 := by
      apply Polynomial.map_injective S_loc.val.toRingHom hS_inj
      rw [Polynomial.map_zero]
      have hdiv_K : q ∣ (F %ₘ Q_S).map S_loc.val.toRingHom := by
        refine minpoly.dvd K θ ?_
        have h1 := congrArg (fun G => Polynomial.aeval θ (G.map S_loc.val.toRingHom)) hrem_div
        simp only [Polynomial.map_add, Polynomial.map_mul, hF0, map_add, map_mul, hQS_map, show Polynomial.aeval θ q = 0 from minpoly.aeval K θ, zero_mul, add_zero] at h1
        exact h1.symm
      by_contra hne
      have hdeg_lt : ((F %ₘ Q_S).map S_loc.val.toRingHom).degree < q.degree := by
        rw [Polynomial.degree_map_eq_of_injective hS_inj, ← hQS_map,
          Polynomial.degree_map_eq_of_injective hS_inj]
        exact Polynomial.degree_modByMonic_lt F hQS_mon
      exact not_le_of_gt hdeg_lt (Polynomial.degree_le_of_dvd hdiv_K hne)
    rw [hrem0, zero_add] at hrem_div
    exact ⟨F /ₘ Q_S, hrem_div⟩
  -- Pick `α : Fin d → ℂ` with `MvPolynomial.eval α H_bad ≠ 0`!
  have hex_α : ∃ α : Fin d → ℂ, MvPolynomial.eval α H_bad ≠ 0 := by
    by_contra h; push Not at h
    exact hH_ne (MvPolynomial.funext fun α => by rw [h α, map_zero])
  obtain ⟨α, hα⟩ := hex_α
  -- Define specialization `sp_α : S_loc →ₐ[ℂ] ℂ` sending `u / H_bad^m ↦ eval α u / (eval α H_bad)^m`!
  have hsp_ex : ∀ z : S_loc, ∃ (u : B) (m : ℕ), ((z : K) : E) * (ψ_g H_bad) ^ m = ψ_g u := fun z => z.2
  choose uSp mSp hSp using hsp_ex
  let spFun (z : S_loc) : ℂ := MvPolynomial.eval α (uSp z) / (MvPolynomial.eval α H_bad) ^ mSp z
  have hsp_eq : ∀ (z : S_loc) (u : B) (m : ℕ), ((z : K) : E) * (ψ_g H_bad) ^ m = ψ_g u →
      spFun z = MvPolynomial.eval α u / (MvPolynomial.eval α H_bad) ^ m := by
    intro z u m h
    have hcross : ψ_g (uSp z * H_bad ^ m) = ψ_g (u * H_bad ^ mSp z) := by
      simp only [map_mul, map_pow, ← hSp z, ← h]
      exact ring_cross_mul _ _ _
    have heqB : uSp z * H_bad ^ m = u * H_bad ^ mSp z := hψ_inj hcross
    have hev := congrArg (MvPolynomial.eval α) heqB
    simp only [map_mul, map_pow] at hev
    have h1 : (MvPolynomial.eval α H_bad) ^ mSp z ≠ 0 := pow_ne_zero _ hα
    have h2 : (MvPolynomial.eval α H_bad) ^ m ≠ 0 := pow_ne_zero _ hα
    dsimp [spFun]; field_simp [h1, h2]; exact hev.trans (mul_comm _ _)
  let sp_α : S_loc →ₐ[ℂ] ℂ :=
    { toFun := spFun
      map_one' := by rw [hsp_eq 1 1 0 (by simp)]; simp
      map_mul' := fun z₁ z₂ => by
        rw [hsp_eq (z₁ * z₂) (uSp z₁ * uSp z₂) (mSp z₁ + mSp z₂) (by
          change ((z₁ : K) : E) * ((z₂ : K) : E) * (ψ_g H_bad) ^ (mSp z₁ + mSp z₂) = _
          rw [pow_add, map_mul, ← hSp z₁, ← hSp z₂]
          exact ring_mul_pow _ _ _ _)]
        simp only [spFun, map_mul, pow_add]; ring
      map_zero' := by rw [hsp_eq 0 0 0 (by simp)]; simp
      map_add' := fun z₁ z₂ => by
        rw [hsp_eq (z₁ + z₂) (uSp z₁ * H_bad ^ mSp z₂ + uSp z₂ * H_bad ^ mSp z₁) (mSp z₁ + mSp z₂) (by
          change (((z₁ : K) : E) + ((z₂ : K) : E)) * (ψ_g H_bad) ^ (mSp z₁ + mSp z₂) = _
          rw [pow_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hSp z₁, ← hSp z₂]
          exact ring_add_pow _ _ _ _)]
        simp only [spFun, map_add, map_mul, map_pow, pow_add]
        have h1 : (MvPolynomial.eval α H_bad) ^ mSp z₁ ≠ 0 := pow_ne_zero _ hα
        have h2 : (MvPolynomial.eval α H_bad) ^ mSp z₂ ≠ 0 := pow_ne_zero _ hα
        field_simp [h1, h2]
      commutes' := fun c => by
        rw [hsp_eq (algebraMap ℂ S_loc c) (MvPolynomial.C c) 0 (by
          dsimp [ψ_g]; rw [pow_zero, mul_one, MvPolynomial.aeval_C])]
        simp }
  -- Specialize `Q_S` via `sp_α`: `q_α` is monic of degree `n` and separable, hence has `n` distinct roots in `ℂ`!
  let q_α : Polynomial ℂ := Q_S.map sp_α.toRingHom
  have hqα_mon : q_α.Monic := hQS_mon.map sp_α.toRingHom
  have hqα_deg : q_α.natDegree = n := by
    change (Q_S.map sp_α.toRingHom).natDegree = q.natDegree
    rw [hQS_mon.natDegree_map, ← hQS_map, Polynomial.natDegree_map_eq_of_injective hS_inj]
  have hqα_sep : q_α.Separable := by
    rw [Polynomial.separable_def']
    refine ⟨A_S.map sp_α.toRingHom, B_S.map sp_α.toRingHom, ?_⟩
    have := congrArg (Polynomial.map sp_α.toRingHom) hQS_sep
    simpa [q_α, Polynomial.derivative_map] using this
  have hroots_card : q_α.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hqα_sep), ← (IsAlgClosed.splits q_α).natDegree_eq_card_roots, hqα_deg]
  -- For each root `β ∈ q_α.roots.toFinset`, define point `x_β : Fin r → ℂ`:
  let ev_β (β : ℂ) : Polynomial S_loc →ₐ[ℂ] ℂ :=
    (Polynomial.aeval β).comp (Polynomial.mapAlgHom sp_α)
  let x_β (β : ℂ) : Fin r → ℂ := fun a => ev_β β (x_S a)
  have hβ_eval : ∀ (β : ℂ) (f : MvPolynomial (Fin r) ℂ),
      MvPolynomial.eval (x_β β) f = ev_β β (ev_S f) := by
    intro β
    have hhom : MvPolynomial.aeval (x_β β) = (ev_β β).comp ev_S :=
      MvPolynomial.algHom_ext fun a => by simp [x_β, ev_S]
    exact fun f => AlgHom.congr_fun hhom f
  have hβ_Q0 : ∀ β ∈ q_α.roots.toFinset, ev_β β Q_S = 0 := fun β hβ => by
    have hr := (Polynomial.mem_roots hqα_mon.ne_zero).mp (Multiset.mem_toFinset.mp hβ)
    simpa [ev_β, q_α, Polynomial.IsRoot.def] using hr
  have hβ_vanish : ∀ β ∈ q_α.roots.toFinset, ∀ f ∈ P, MvPolynomial.eval (x_β β) f = 0 := by
    intro β hβ f hf
    rw [hβ_eval β f]
    have h0 : Polynomial.aeval θ ((ev_S f).map S_loc.val.toRingHom) = 0 := by
      rw [hev_S_θ f]
      change algebraMap _ E (Ideal.Quotient.mk P f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    obtain ⟨U, hU⟩ := hdvd_QS (ev_S f) h0
    rw [hU, map_mul, hβ_Q0 β hβ, zero_mul]
  have hβ_g : ∀ β ∈ q_α.roots.toFinset, ∀ i : Fin d, MvPolynomial.eval (x_β β) (g i) = α i := by
    intro β hβ i
    rw [hβ_eval β (g i)]
    let gi_S : S_loc := ⟨⟨gE i, IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩⟩,
      ⟨MvPolynomial.X i, 0, by dsimp [ψ_g]; rw [pow_zero, mul_one, MvPolynomial.aeval_X]⟩⟩
    have h0 : Polynomial.aeval θ ((ev_S (g i) - Polynomial.C gi_S).map S_loc.val.toRingHom) = 0 := by
      rw [Polynomial.map_sub, map_sub, hev_S_θ (g i), Polynomial.map_C, Polynomial.aeval_C]
      exact sub_self (gE i)
    obtain ⟨U, hU⟩ := hdvd_QS _ h0
    have hdiff0 : ev_β β (ev_S (g i) - Polynomial.C gi_S) = 0 := by
      rw [hU, map_mul, hβ_Q0 β hβ, zero_mul]
    rw [map_sub, sub_eq_zero] at hdiff0
    rw [hdiff0]
    have hsp_gi : sp_α gi_S = α i := by
      change spFun gi_S = α i
      rw [hsp_eq gi_S (MvPolynomial.X i) 0 (by
        dsimp [gi_S, ψ_g]; rw [pow_zero, mul_one, MvPolynomial.aeval_X])]
      simp
    simpa [ev_β] using hsp_gi
  have hβ_θ : ∀ β ∈ q_α.roots.toFinset, MvPolynomial.eval (x_β β) θ_poly = β := by
    intro β hβ
    rw [hβ_eval β θ_poly]
    have h0 : Polynomial.aeval θ ((ev_S θ_poly - Polynomial.X).map S_loc.val.toRingHom) = 0 := by
      rw [Polynomial.map_sub, map_sub, hev_S_θ θ_poly, Polynomial.map_X, Polynomial.aeval_X]
      exact sub_self θ
    obtain ⟨U, hU⟩ := hdvd_QS _ h0
    have hdiff0 : ev_β β (ev_S θ_poly - Polynomial.X) = 0 := by
      rw [hU, map_mul, hβ_Q0 β hβ, zero_mul]
    rw [map_sub, sub_eq_zero] at hdiff0
    simpa [ev_β] using hdiff0
  -- Define `I_α := P ⊔ Ideal.span (Set.range fun i => g i - MvPolynomial.C (α i))` and prove every `m_{x_β}` is a minimal prime!
  let I_α : Ideal (MvPolynomial (Fin r) ℂ) :=
    P ⊔ Ideal.span (Set.range fun i : Fin d => g i - MvPolynomial.C (α i))
  -- Clear `H_bad` in `q(θ) = 0` and `toE (X a) = ∑ coordK a k * θ^k` to produce polynomials in `P`!
  have hFq_P : (∑ k ∈ Finset.range (n + 1),
      φ_g (uOf (q.coeff k) * ∏ w ∈ allK.erase (q.coeff k), vOf w) * θ_poly ^ k) ∈ P := by
    have hzero : toE (∑ k ∈ Finset.range (n + 1),
        φ_g (uOf (q.coeff k) * ∏ w ∈ allK.erase (q.coeff k), vOf w) * θ_poly ^ k) = 0 := by
      rw [map_sum]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          toE (φ_g (uOf (q.coeff k) * ∏ w ∈ allK.erase (q.coeff k), vOf w) * θ_poly ^ k) =
          ψ_g H_bad * (((q.coeff k : K) : E) * θ ^ k) := fun k hk => by
        rw [map_mul, map_pow, ← AlgHom.comp_apply, hψ_comp]
        have hz : q.coeff k ∈ allK :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)
        have hH_split : ψ_g H_bad = ψ_g (vOf (q.coeff k)) * ∏ w ∈ allK.erase (q.coeff k), ψ_g (vOf w) := by
          simp only [H_bad, map_prod]; exact (Finset.mul_prod_erase _ _ hz).symm
        rw [hfracOf (q.coeff k), hH_split, map_mul, map_prod]
        have hvz : ψ_g (vOf (q.coeff k)) ≠ 0 := (map_ne_zero_iff _ hψ_inj).mpr (hv_ne _)
        exact mul_prod_eq_mul_div hvz
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum0 : ∑ k ∈ Finset.range (n + 1), ((q.coeff k : K) : E) * θ ^ k = 0 := by
        have h := minpoly.aeval K θ
        rw [Polynomial.aeval_eq_sum_range] at h
        simpa [q, n, Algebra.smul_def] using h
      rw [hsum0, mul_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (MvPolynomial (Fin r) ℂ ⧸ P) E (by rw [map_zero]; exact hzero))
  have hFa_P : ∀ a : Fin r,
      (φ_g H_bad * MvPolynomial.X a - ∑ k : Fin n,
        φ_g (uOf (coordK a k) * ∏ w ∈ allK.erase (coordK a k), vOf w) * θ_poly ^ k.1) ∈ P := by
    intro a
    have hzero : toE (φ_g H_bad * MvPolynomial.X a - ∑ k : Fin n,
        φ_g (uOf (coordK a k) * ∏ w ∈ allK.erase (coordK a k), vOf w) * θ_poly ^ k.1) = 0 := by
      rw [map_sub, map_mul, map_sum, ← AlgHom.comp_apply, hψ_comp]
      have hterm : ∀ k : Fin n,
          toE (φ_g (uOf (coordK a k) * ∏ w ∈ allK.erase (coordK a k), vOf w) * θ_poly ^ k.1) =
          ψ_g H_bad * (((coordK a k : K) : E) * θ ^ k.1) := fun k => by
        rw [map_mul, map_pow, ← AlgHom.comp_apply, hψ_comp]
        have hz : coordK a k ∈ allK :=
          Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(a, k), Finset.mem_univ _, rfl⟩)))
        have hH_split : ψ_g H_bad = ψ_g (vOf (coordK a k)) * ∏ w ∈ allK.erase (coordK a k), ψ_g (vOf w) := by
          simp only [H_bad, map_prod]; exact (Finset.mul_prod_erase _ _ hz).symm
        rw [hfracOf (coordK a k), hH_split, map_mul, map_prod]
        have hvz : ψ_g (vOf (coordK a k)) ≠ 0 := (map_ne_zero_iff _ hψ_inj).mpr (hv_ne _)
        exact mul_prod_eq_mul_div hvz
      rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum, ← hcoordK a, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (MvPolynomial (Fin r) ℂ ⧸ P) E (by rw [map_zero]; exact hzero))
  -- Now prove every `m_{x_β}` (`β ∈ q_α.roots.toFinset`) is a minimal prime of `I_α`!
  let mx (x : Fin r → ℂ) : Ideal (MvPolynomial (Fin r) ℂ) := MvPolynomial.vanishingIdeal ℂ {x}
  have hmx_min : ∀ β ∈ q_α.roots.toFinset, mx (x_β β) ∈ I_α.minimalPrimes := by
    intro β hβ
    have hmax_β : (mx (x_β β)).IsMaximal :=
      (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).mpr ⟨x_β β, rfl⟩
    have hI_le : I_α ≤ mx (x_β β) := sup_le
      (fun f hf => (MvPolynomial.mem_vanishingIdeal_singleton_iff _ f).mpr
        (by simpa [MvPolynomial.aeval_def] using hβ_vanish β hβ f hf))
      (Ideal.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        change g i - MvPolynomial.C (α i) ∈ MvPolynomial.vanishingIdeal ℂ {x_β β}
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, map_sub]
        simp [MvPolynomial.aeval_def, hβ_g β hβ i]))
    refine ⟨⟨hmax_β.isPrime, hI_le⟩, fun Q ⟨hQ_prime, hQ_I⟩ hQ_le => ?_⟩
    have : Q.IsPrime := hQ_prime
    -- Show `varDim Q = 0`, so `Q` is maximal, hence `Q = mx (x_β β)`!
    let A_Q := MvPolynomial (Fin r) ℂ ⧸ Q
    let πQ : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A_Q := Ideal.Quotient.mkₐ ℂ Q
    have hπQ_φ : ∀ b : B, πQ (φ_g b) = algebraMap ℂ A_Q (MvPolynomial.eval α b) := by
      have hhom : πQ.comp φ_g = (Algebra.ofId ℂ A_Q).comp (MvPolynomial.aeval α) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, φ_g, MvPolynomial.aeval_X, Algebra.ofId_apply, πQ]
        change Ideal.Quotient.mk Q (g i) = Ideal.Quotient.mk Q (MvPolynomial.C (α i))
        rw [Ideal.Quotient.eq]
        exact (le_trans le_sup_right hQ_I) (Ideal.subset_span ⟨i, rfl⟩)
      exact fun b => AlgHom.congr_fun hhom b
    -- Show `πQ θ_poly` is integral over `ℂ` using `hFq_P`:
    let polyQ : Polynomial ℂ := ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (MvPolynomial.eval α (uOf (q.coeff k) * ∏ w ∈ allK.erase (q.coeff k), vOf w)) *
        Polynomial.X ^ k
    have hpolyQ_ne : polyQ ≠ 0 := by
      intro h0
      have hcn := congrArg (fun f => f.coeff n) h0
      simp only [polyQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcn
      rw [Finset.sum_eq_single n] at hcn
      · rw [if_pos rfl] at hcn
        have hqn1 : q.coeff n = 1 := hq_mon.leadingCoeff
        have hz : (1 : K) ∈ allK := hqn1 ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n)))
        have hEq1 : uOf 1 * ∏ w ∈ allK.erase 1, vOf w = H_bad := by
          apply hψ_inj
          have h1 := hfracOf 1
          have hH_split : ψ_g H_bad = ψ_g (vOf 1) * ∏ w ∈ allK.erase 1, ψ_g (vOf w) := by
            simp only [H_bad, map_prod]; exact (Finset.mul_prod_erase _ _ hz).symm
          have hv1 : ψ_g (vOf 1) ≠ 0 := (map_ne_zero_iff _ hψ_inj).mpr (hv_ne 1)
          rw [IntermediateField.coe_one, eq_div_iff hv1, one_mul] at h1
          rw [map_mul, map_prod, ← h1, hH_split]
        rw [hqn1, hEq1] at hcn
        exact hα hcn
      · intro k _ hne; exact if_neg (Ne.symm hne)
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
    have hθ_int : IsIntegral ℂ (πQ θ_poly) := by
      have hev : Polynomial.aeval (πQ θ_poly) polyQ = 0 := by
        simp only [polyQ, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        have h1 : πQ (∑ k ∈ Finset.range (n + 1),
            φ_g (uOf (q.coeff k) * ∏ w ∈ allK.erase (q.coeff k), vOf w) * θ_poly ^ k) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr ((le_trans le_sup_left hQ_I) hFq_P)
        rw [map_sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow, hπQ_φ]; simp only [map_mul]
      exact (isAlgebraic_iff_isIntegral.mp ⟨polyQ, hpolyQ_ne, hev⟩)
    -- Show every `πQ (X a)` is integral over `ℂ` using `hFa_P`:
    have hX_int : ∀ a : Fin r, IsIntegral ℂ (πQ (MvPolynomial.X a)) := fun a => by
      have h1 : πQ (φ_g H_bad * MvPolynomial.X a - ∑ k : Fin n,
          φ_g (uOf (coordK a k) * ∏ w ∈ allK.erase (coordK a k), vOf w) * θ_poly ^ k.1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ((le_trans le_sup_left hQ_I) (hFa_P a))
      rw [map_sub, map_mul, map_sum, hπQ_φ, sub_eq_zero] at h1
      have hXa_eq : πQ (MvPolynomial.X a) =
          algebraMap ℂ A_Q (MvPolynomial.eval α H_bad)⁻¹ *
            ∑ k : Fin n, algebraMap ℂ A_Q (MvPolynomial.eval α (uOf (coordK a k) * ∏ w ∈ allK.erase (coordK a k), vOf w)) *
              (πQ θ_poly) ^ k.1 := by
        have hmul := congrArg (algebraMap ℂ A_Q (MvPolynomial.eval α H_bad)⁻¹ * ·) h1
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hα, map_one, one_mul] at hmul
        rw [hmul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow, hπQ_φ]
      rw [hXa_eq]
      exact IsIntegral.mul isIntegral_algebraMap
        (IsIntegral.sum _ fun k _ => IsIntegral.mul isIntegral_algebraMap (IsIntegral.pow hθ_int k.1))
    -- Therefore `A_Q` is integral over `ℂ`, so `varDim Q = 0`, so `Q` is maximal, hence `Q = mx (x_β β)`!
    have hall_int : Algebra.IsIntegral ℂ A_Q := ⟨fun x => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      change IsIntegral ℂ (πQ f)
      induction f using MvPolynomial.induction_on with
      | C c =>
        have : πQ (MvPolynomial.C c) = algebraMap ℂ A_Q c := by rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        rw [this]; exact isIntegral_algebraMap
      | add p q hp hq => rw [map_add]; exact hp.add hq
      | mul_X p a hp => rw [map_mul]; exact hp.mul (hX_int a)⟩
    have hQ_max : Q.IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      exact (Algebra.IsIntegral.isField_iff_isField (R := ℂ) (S := A_Q)
        (FaithfulSMul.algebraMap_injective ℂ A_Q)).mp (Field.toIsField ℂ)
    exact (hQ_max.eq_of_le hmax_β.ne_top hQ_le).symm.le
  -- Finally, bound `∑ Q ∈ I_α.minimalPrimes, varDeg Q ≤ 1^d * varDeg P = varDeg P` using `affine_sup_linear_finset_le`!
  let S_lin : Finset (MvPolynomial (Fin r) ℂ) := Finset.univ.image fun i : Fin d => g i - MvPolynomial.C (α i)
  have hS_lin_eq : P ⊔ Ideal.span (S_lin : Set _) = I_α := by
    simp [S_lin, I_α]
  have hS_lin_deg : ∀ f ∈ S_lin, f.totalDegree ≤ 1 := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (hg_deg i) (by simp))
  let M_Iα := (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ) I_α).toFinset
  have hM_bound : ∑ Q ∈ M_Iα.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 ≤ varDeg P := by
    have h1 := affine_sup_linear_finset_le (P := P) S_lin hS_lin_deg
    dsimp only at h1
    let degQ (Q : Ideal (MvPolynomial (Fin r) ℂ)) : ℕ := if h : Q.IsPrime then @varDeg r Q h else 0
    have hEq1 : ∑ Q ∈ M_Iα.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 =
        ∑ Q ∈ M_Iα, degQ Q := by
      rw [← Finset.sum_attach M_Iα degQ]
      refine Finset.sum_congr rfl fun Q _ => by dsimp [degQ]; rw [dif_pos ((Set.Finite.mem_toFinset _).mp Q.2).1.1]
    have hEq2 : ∑ Q ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ)
          (P ⊔ Ideal.span (S_lin : Set _))).toFinset.attach,
          @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 =
        ∑ Q ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ)
          (P ⊔ Ideal.span (S_lin : Set _))).toFinset, degQ Q := by
      rw [← Finset.sum_attach _ degQ]
      refine Finset.sum_congr rfl fun Q _ => by dsimp [degQ]; rw [dif_pos ((Set.Finite.mem_toFinset _).mp Q.2).1.1]
    have hM_eq : M_Iα = (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin r) ℂ)
        (P ⊔ Ideal.span (S_lin : Set _))).toFinset := by
      ext Q; simp [M_Iα, hS_lin_eq]
    rw [hEq1, hM_eq, ← hEq2]
    exact h1
  -- Embed `q_α.roots.toFinset` injectively into `M_Iα` via `β ↦ mx (x_β β)`!
  have hinj_β : Set.InjOn (fun β => mx (x_β β)) (q_α.roots.toFinset : Set ℂ) := by
    intro β₁ h₁ β₂ h₂ heq
    have h1 := hβ_θ β₁ h₁
    have h2 := hβ_θ β₂ h₂
    have hmem : θ_poly - MvPolynomial.C β₁ ∈ mx (x_β β₂) := by
      change mx (x_β β₁) = mx (x_β β₂) at heq
      rw [← heq, MvPolynomial.mem_vanishingIdeal_singleton_iff, map_sub]
      simp [MvPolynomial.aeval_def, h1]
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, map_sub] at hmem
    symm
    simpa [MvPolynomial.aeval_def, h2, sub_eq_zero] using hmem
  have hsub_M : q_α.roots.toFinset.image (fun β => mx (x_β β)) ⊆ M_Iα := by
    intro Q hQ
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hQ
    exact (Set.Finite.mem_toFinset _).mpr (hmx_min β hβ)
  have hcard_le : n ≤ M_Iα.card := by
    rw [← hroots_card, ← Finset.card_image_of_injOn hinj_β]
    exact Finset.card_le_card hsub_M
  have hcard_le_sum : M_Iα.card ≤ ∑ Q ∈ M_Iα.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 := by
    calc
      M_Iα.card = ∑ _Q ∈ M_Iα.attach, 1 := by simp
      _ ≤ ∑ Q ∈ M_Iα.attach, @varDeg r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1 :=
            Finset.sum_le_sum fun Q _ => @varDeg_pos r Q.1 ((Set.Finite.mem_toFinset _).mp Q.2).1.1
  exact le_trans hcard_le (le_trans hcard_le_sum hM_bound)

/-- Helper: If `F ⊆ L ⊆ E` with `L` algebraic over `F` and `u : Fin m → E` is algebraically
independent over `F`, then `u` remains algebraically independent over `L`. -/
lemma algebraicIndependent_of_isAlgebraic_base {F L E : Type} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [Algebra L E] [IsScalarTower F L E]
    (hFL : Algebra.IsAlgebraic F L) {m : ℕ} {u : Fin m → E}
    (hu : AlgebraicIndependent F u) : AlgebraicIndependent L u := by
  classical
  induction m with
  | zero =>
    rw [algebraicIndependent_iff]
    intro p hp
    have hC := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := p)).mp (by
      rw [MvPolynomial.totalDegree_eq_zero_iff]; intro d _ x; exact x.elim0)
    rw [hC] at hp ⊢
    simp only [MvPolynomial.aeval_C] at hp
    have hc0 : MvPolynomial.coeff 0 p = 0 := (map_eq_zero_iff _ (algebraMap L E).injective).mp hp
    simp [hc0]
  | succ m ih =>
    have hu_tail : AlgebraicIndependent F (fun j : Fin m => u j.succ) :=
      hu.comp Fin.succ (Fin.succ_injective m)
    have hL_tail : AlgebraicIndependent L (fun j : Fin m => u j.succ) := ih hu_tail
    rw [algebraicIndependent_iff]
    intro p hp
    let optEq : Option (Fin m) ≃ Fin (m + 1) :=
      { toFun := Option.elim' 0 Fin.succ
        invFun := Fin.cases none some
        left_inv := fun o => by cases o <;> rfl
        right_inv := fun i => by refine Fin.cases rfl (fun _ => rfl) i }
    let e' : MvPolynomial (Fin (m + 1)) L ≃ₐ[L] Polynomial (MvPolynomial (Fin m) L) :=
      (MvPolynomial.renameEquiv L optEq.symm).trans (MvPolynomial.optionEquivLeft L (Fin m))
    let evTail : MvPolynomial (Fin m) L →ₐ[L] IntermediateField.adjoin L (Set.range fun j : Fin m => u j.succ) :=
      MvPolynomial.aeval fun j : Fin m => ⟨u j.succ, IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
    let q : Polynomial (IntermediateField.adjoin L (Set.range fun j : Fin m => u j.succ)) :=
      (e' p).map evTail.toRingHom
    have hq_eval : Polynomial.aeval (u 0) q = 0 := by
      have hhom : MvPolynomial.aeval u = ((Polynomial.aeval (u 0)).restrictScalars L).comp
          ((Polynomial.mapAlgHom evTail).comp e'.toAlgHom) := by
        apply MvPolynomial.algHom_ext
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [e', optEq, MvPolynomial.optionEquivLeft_X_none]
        · simp [e', optEq, evTail, MvPolynomial.optionEquivLeft_X_some]
      exact (AlgHom.congr_fun hhom p).symm.trans hp
    have hnot_alg : ¬ IsAlgebraic (IntermediateField.adjoin L (Set.range fun j : Fin m => u j.succ)) (u 0) := by
      intro halg
      let Ftail := IntermediateField.adjoin F (Set.range fun j : Fin m => u j.succ)
      let Ltail := IntermediateField.adjoin L (Set.range fun j : Fin m => u j.succ)
      have hLtail_alg : ∀ y : Ltail, IsAlgebraic Ftail (y : E) := by
        let A_sub : IntermediateField Ftail E :=
          { carrier := {y : E | IsAlgebraic Ftail y}
            add_mem' := fun {a b} ha hb => (ha.isIntegral.add hb.isIntegral).isAlgebraic
            zero_mem' := isAlgebraic_zero
            mul_mem' := fun {a b} ha hb => (ha.isIntegral.mul hb.isIntegral).isAlgebraic
            one_mem' := isAlgebraic_one
            algebraMap_mem' := fun c => isAlgebraic_algebraMap c
            inv_mem' := fun {a} ha => by
              by_cases ha0 : a = 0
              · subst ha0; simp [isAlgebraic_zero]
              · exact (IsAlgebraic.inv ha).isIntegral.isAlgebraic }
        have hL_in : ∀ c : L, algebraMap L E c ∈ A_sub := fun c => by
          obtain ⟨f, hf_ne, hf_ev⟩ := hFL.isAlgebraic c
          refine ⟨f.map (algebraMap F Ftail), (Polynomial.map_ne_zero_iff (algebraMap F Ftail).injective).mpr hf_ne, ?_⟩
          rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          have hcomp : (algebraMap Ftail E).comp (algebraMap F Ftail) = algebraMap F E :=
            (IsScalarTower.algebraMap_eq F Ftail E).symm
          rw [hcomp]
          change Polynomial.aeval (IsScalarTower.toAlgHom F L E c) f = 0
          rw [Polynomial.aeval_algHom_apply, hf_ev, map_zero]
        have hLtail_le : (Ltail : Set E) ⊆ (A_sub : Set E) := by
          let Lsub : IntermediateField L E :=
            { carrier := (A_sub : Set E)
              add_mem' := A_sub.add_mem'
              zero_mem' := A_sub.zero_mem'
              mul_mem' := A_sub.mul_mem'
              one_mem' := A_sub.one_mem'
              algebraMap_mem' := hL_in
              inv_mem' := A_sub.inv_mem' }
          show Ltail ≤ Lsub
          refine IntermediateField.adjoin_le_iff.mpr fun x hx => ?_
          obtain ⟨j, rfl⟩ := hx
          change IsAlgebraic Ftail (u j.succ)
          have : u j.succ = algebraMap Ftail E ⟨u j.succ, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ := rfl
          rw [this]; exact isAlgebraic_algebraMap _
        intro y; exact hLtail_le y.2
      have hu0_alg : IsAlgebraic Ftail (u 0) := by
        obtain ⟨r, hr_ne, hr_ev⟩ := halg
        let S_c : Set E := (Finset.range (r.natDegree + 1)).image (fun k => ((r.coeff k : Ltail) : E))
        let M_mid := IntermediateField.adjoin Ftail S_c
        have hfin_mid : Module.Finite Ftail M_mid :=
          IntermediateField.finiteDimensional_adjoin fun y hy => by
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
            exact (hLtail_alg (r.coeff k)).isIntegral
        have : Algebra.IsIntegral Ftail M_mid := Algebra.IsIntegral.of_finite Ftail M_mid
        let r_m : Polynomial M_mid := ∑ k ∈ (Finset.range (r.natDegree + 1)).attach,
          Polynomial.C (⟨((r.coeff k.1 : Ltail) : E),
            IntermediateField.subset_adjoin Ftail S_c (Finset.mem_image_of_mem _ k.2)⟩ : M_mid) *
          Polynomial.X ^ k.1
        have hrm_ne : r_m ≠ 0 := by
          intro h0
          have hc := congrArg (fun f => f.coeff r.natDegree) h0
          simp only [r_m, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
          rw [Finset.sum_eq_single ⟨r.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩] at hc
          · rw [if_pos rfl] at hc
            have hval := congrArg Subtype.val hc
            exact Polynomial.leadingCoeff_ne_zero.mpr hr_ne (Subtype.ext hval)
          · intro k _ hne; exact if_neg fun h => hne (Subtype.ext h.symm)
          · intro h; exact absurd (Finset.mem_attach _ _) h
        have hrm_ev : Polynomial.aeval (u 0) r_m = 0 := by
          simp only [r_m, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
          rw [← hr_ev, Polynomial.aeval_eq_sum_range, ← Finset.sum_attach (Finset.range (r.natDegree + 1))]
          refine Finset.sum_congr rfl fun k _ => by simp [Algebra.smul_def]
        have hu0_int_mid : IsIntegral M_mid (u 0) := isAlgebraic_iff_isIntegral.mp ⟨r_m, hrm_ne, hrm_ev⟩
        exact (isIntegral_trans (R := Ftail) (A := M_mid) (u 0) hu0_int_mid).isAlgebraic
      obtain ⟨r, hr_ne, hr_ev⟩ := hu0_alg
      let Bf := MvPolynomial (Fin m) F
      let ψf : Bf →ₐ[F] E := MvPolynomial.aeval fun j : Fin m => u j.succ
      have hψf_inj : Function.Injective ψf := algebraicIndependent_iff_injective_aeval.mp hu_tail
      have hFtail_frac : ∀ z : Ftail, ∃ a b : Bf, b ≠ 0 ∧ (z : E) = ψf a / ψf b := by
        let Fsub : IntermediateField F E :=
          { carrier := {y : E | ∃ a b : Bf, b ≠ 0 ∧ y = ψf a / ψf b}
            add_mem' := by
              rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
              have h1 : ψf b₁ ≠ 0 := (map_ne_zero_iff _ hψf_inj).mpr hb₁
              have h2 : ψf b₂ ≠ 0 := (map_ne_zero_iff _ hψf_inj).mpr hb₂
              exact ⟨a₁ * b₂ + b₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
                rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]⟩
            zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
            mul_mem' := by rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩; exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by simp [div_mul_div_comm]⟩
            one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
            algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, one_ne_zero, by
              dsimp [ψf]; rw [MvPolynomial.aeval_C, map_one, div_one]⟩
            inv_mem' := by
              rintro _ ⟨a, b, hb, rfl⟩
              by_cases ha : a = 0
              · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
              · exact ⟨b, a, ha, by simp [inv_div]⟩ }
        have hle : Ftail ≤ Fsub := IntermediateField.adjoin_le_iff.mpr (by
          rintro _ ⟨j, rfl⟩; exact ⟨MvPolynomial.X j, 1, one_ne_zero, by
            dsimp [ψf]; rw [MvPolynomial.aeval_X, map_one, div_one]⟩)
        intro z; exact hle z.2
      choose af bf hbf hfracf using fun k : Fin (r.natDegree + 1) => hFtail_frac (r.coeff k.1)
      let Dprod : Bf := ∏ k : Fin (r.natDegree + 1), bf k
      let P_rel : MvPolynomial (Fin (m + 1)) F :=
        ∑ k : Fin (r.natDegree + 1),
          MvPolynomial.rename Fin.succ (af k * ∏ j ∈ Finset.univ.erase k, bf j) * (MvPolynomial.X 0) ^ k.1
      have hP_eval : MvPolynomial.aeval u P_rel = 0 := by
        dsimp only [P_rel]
        rw [map_sum]
        have hren : ∀ f : Bf, MvPolynomial.aeval u (MvPolynomial.rename Fin.succ f) = ψf f := by
          have hhom : (MvPolynomial.aeval u).comp (MvPolynomial.rename Fin.succ) = ψf :=
            MvPolynomial.algHom_ext fun j => by simp [ψf]
          exact fun f => AlgHom.congr_fun hhom f
        have hterm : ∀ k : Fin (r.natDegree + 1),
            MvPolynomial.aeval u (MvPolynomial.rename Fin.succ (af k * ∏ j ∈ Finset.univ.erase k, bf j) * (MvPolynomial.X 0) ^ k.1) =
            ψf Dprod * (((r.coeff k.1 : Ftail) : E) * u 0 ^ k.1) := fun k => by
          rw [map_mul, map_pow, MvPolynomial.aeval_X, hren, hfracf k]
          have hD_split : ψf Dprod = ψf (bf k) * ∏ j ∈ Finset.univ.erase k, ψf (bf j) := by
            simp only [Dprod, map_prod]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
          rw [hD_split, map_mul, map_prod]
          have hbk : ψf (bf k) ≠ 0 := (map_ne_zero_iff _ hψf_inj).mpr (hbf k)
          exact mul_prod_eq_mul_div hbk
        rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum]
        have hsum0 : ∑ k : Fin (r.natDegree + 1), ((r.coeff k.1 : Ftail) : E) * u 0 ^ k.1 = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => ((r.coeff k : Ftail) : E) * u 0 ^ k)]
          simpa [Polynomial.aeval_eq_sum_range, Algebra.smul_def] using hr_ev
        rw [hsum0, mul_zero]
      have hP_zero : P_rel = 0 := (algebraicIndependent_iff.mp hu) P_rel hP_eval
      let eF : MvPolynomial (Fin (m + 1)) F ≃ₐ[F] Polynomial Bf :=
        (MvPolynomial.renameEquiv F optEq.symm).trans (MvPolynomial.optionEquivLeft F (Fin m))
      have heF_ren : ∀ f : Bf, eF (MvPolynomial.rename Fin.succ f) = Polynomial.C f := by
        have hhom : eF.toAlgHom.comp (MvPolynomial.rename Fin.succ) = Polynomial.CAlgHom := by
          apply MvPolynomial.algHom_ext; intro j
          simp [eF, optEq]
          exact MvPolynomial.optionEquivLeft_X_some (R := F) (S₁ := Fin m) j
        exact fun f => AlgHom.congr_fun hhom f
      have heF_X0 : eF (MvPolynomial.X 0) = Polynomial.X := by
        simp [eF, optEq]
        exact MvPolynomial.optionEquivLeft_X_none (R := F) (S₁ := Fin m)
      have heF_P : eF P_rel = ∑ k : Fin (r.natDegree + 1),
          Polynomial.C (af k * ∏ j ∈ Finset.univ.erase k, bf j) * Polynomial.X ^ k.1 := by
        dsimp only [P_rel]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow, heF_ren, heF_X0]
      have htop_c := congrArg (fun f => (eF f).coeff r.natDegree) hP_zero
      rw [map_zero, Polynomial.coeff_zero, heF_P, Polynomial.finsetSum_coeff] at htop_c
      let ktop : Fin (r.natDegree + 1) := ⟨r.natDegree, Nat.lt_succ_self _⟩
      rw [Finset.sum_eq_single ktop] at htop_c
      · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl] at htop_c
        have hprod_ne : (∏ j ∈ Finset.univ.erase ktop, bf j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => hbf j
        have haf0 : af ktop = 0 := (mul_eq_zero.mp htop_c).resolve_right hprod_ne
        have hlc0 : ((r.coeff r.natDegree : Ftail) : E) = 0 := by
          change ((r.coeff ktop.1 : Ftail) : E) = 0
          rw [hfracf ktop, haf0, map_zero, zero_div]
        exact Polynomial.leadingCoeff_ne_zero.mpr hr_ne (Subtype.ext hlc0)
      · intro k _ hne
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (show r.natDegree ≠ k.1 from fun h => hne (Fin.ext h.symm))]
      · intro h; exact absurd (Finset.mem_univ ktop) h
    have hq0 : q = 0 := by
      by_contra hne; exact hnot_alg ⟨q, hne, hq_eval⟩
    apply e'.injective
    rw [map_zero]
    refine Polynomial.ext fun k => ?_
    have hk := congrArg (fun f => f.coeff k) hq0
    simp only [q, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Polynomial.coeff_zero] at hk
    rw [Polynomial.coeff_zero]
    have hval : MvPolynomial.aeval (fun j : Fin m => u j.succ) ((e' p).coeff k) = 0 := by
      have hcomp : (Subalgebra.val _).comp evTail = MvPolynomial.aeval (fun j : Fin m => u j.succ) :=
        MvPolynomial.algHom_ext fun j => by simp [evTail]; rfl
      have h1 := congrArg Subtype.val hk
      change ((Subalgebra.val _).comp evTail) ((e' p).coeff k) = 0 at h1
      rwa [hcomp] at h1
    exact (algebraicIndependent_iff.mp hL_tail) _ hval

private lemma algebraicIndependent_of_intermediate_alg {E : Type} [Field E] [Algebra ℂ E]
    (F₀ L₀ : IntermediateField ℂ E) (hle : F₀ ≤ L₀)
    (halg : ∀ y : L₀, IsAlgebraic F₀ (y : E))
    {m : ℕ} {u : Fin m → E} (hu : AlgebraicIndependent F₀ u) :
    AlgebraicIndependent L₀ u := by
  let incFL : F₀ →+* L₀ :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra F₀ L₀ := RingHom.toAlgebra incFL
  have : IsScalarTower F₀ L₀ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hFL : Algebra.IsAlgebraic F₀ L₀ := ⟨fun y => by
    obtain ⟨p, hp_ne, hp_ev⟩ := halg y
    refine ⟨p, hp_ne, Subtype.ext ?_⟩
    change ((Polynomial.aeval y p : L₀) : E) = 0
    rw [← hp_ev]
    have hhom : (IsScalarTower.toAlgHom F₀ L₀ E).comp (Polynomial.aeval y) = Polynomial.aeval (y : E) :=
      Polynomial.algHom_ext (by simp)
    exact AlgHom.congr_fun hhom p⟩
  exact algebraicIndependent_of_isAlgebraic_base hFL hu

/-- Step 1 of AG3: Choose a good linear form `L_h = ∑ c_j X_{j+1}` avoiding `homogIdeal Q`
and all minimal primes of `homogIdeal Q ⊔ (X 0)`. -/
private lemma ag3_choose_good_linear {r₂ : ℕ} {Q : Ideal (MvPolynomial (Fin r₂) ℂ)} [Q.IsPrime]
    (hQ_dim : varDim Q = 1) :
    let E_Q := FractionRing (MvPolynomial (Fin r₂) ℂ ⧸ Q)
    let toEQ : MvPolynomial (Fin r₂) ℂ →ₐ[ℂ] E_Q :=
      (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r₂) ℂ ⧸ Q) E_Q).comp (Ideal.Quotient.mkₐ ℂ Q)
    ∃ c : Fin r₂ → ℂ,
      let L_h : MvPolynomial (Fin (r₂ + 1)) ℂ := ∑ j : Fin r₂, MvPolynomial.C (c j) * MvPolynomial.X j.succ
      let L : MvPolynomial (Fin r₂) ℂ := ∑ j : Fin r₂, MvPolynomial.C (c j) * MvPolynomial.X j
      L_h ∉ homogIdeal Q ∧
      (∀ 𝔔 ∈ (homogIdeal Q ⊔ Ideal.span {MvPolynomial.X 0}).minimalPrimes, L_h ∉ 𝔔) ∧
      (∀ α : ℂ, L - MvPolynomial.C α ∉ Q) ∧
      AlgebraicIndependent ℂ (fun _ : Fin 1 => toEQ L) := by
  classical
  -- Step 1: Choose a linear form `L_h = ∑ c_j X_{j+1}` avoiding `homogIdeal Q` and all minimal primes of `homogIdeal Q ⊔ (X 0)`.
  let H := homogIdeal Q
  have hH_hom : IsHomogIdeal H := homogIdeal_isHomog Q
  have hH_prime : H.IsPrime := homogIdeal_isPrime inferInstance
  have hH_dim : varDim H = 2 := by rw [varDim_homogIdeal, hQ_dim]
  have hX0_not : (MvPolynomial.X 0 : MvPolynomial (Fin (r₂ + 1)) ℂ) ∉ H :=
    X_zero_notMem_homogIdeal (Ideal.IsPrime.ne_top inferInstance)
  let H_inf := H ⊔ Ideal.span {MvPolynomial.X 0}
  have hHinf_hom : IsHomogIdeal H_inf :=
    isHomogIdeal_sup hH_hom (isHomogIdeal_span _ fun _ hf =>
      ⟨1, (Set.mem_singleton_iff.mp hf) ▸ MvPolynomial.isHomogeneous_X (R := ℂ) 0⟩)
  let M_inf := (Ideal.finite_minimalPrimes_of_isNoetherianRing (R := MvPolynomial (Fin (r₂ + 1)) ℂ) H_inf).toFinset
  let linForm (c : Fin r₂ → ℂ) : MvPolynomial (Fin (r₂ + 1)) ℂ :=
    ∑ j : Fin r₂, MvPolynomial.C (c j) * MvPolynomial.X j.succ
  let U_of (I : Ideal (MvPolynomial (Fin (r₂ + 1)) ℂ)) : Submodule ℂ (Fin r₂ → ℂ) :=
    { carrier := {c | linForm c ∈ I}
      add_mem' := fun {c₁ c₂} h1 h2 => by
        simp only [Set.mem_ofPred_eq, linForm, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] at h1 h2 ⊢
        exact I.add_mem h1 h2
      zero_mem' := by simp [linForm, I.zero_mem]
      smul_mem' := fun α c hc => by
        simp only [Set.mem_ofPred_eq, linForm, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum] at hc ⊢
        exact I.mul_mem_left _ hc }
  have hproper : ∀ I ∈ insert H M_inf, U_of I ≠ ⊤ := by
    intro I hI htop
    have hXsucc : ∀ j : Fin r₂, MvPolynomial.X j.succ ∈ I := fun j => by
      have he : (Pi.single (M := fun _ => ℂ) j (1 : ℂ) : Fin r₂ → ℂ) ∈ U_of I := htop ▸ Submodule.mem_top
      change linForm (Pi.single (M := fun _ => ℂ) j (1 : ℂ)) ∈ I at he
      have hlin_eq : linForm (Pi.single (M := fun _ => ℂ) j (1 : ℂ)) = MvPolynomial.X j.succ := by
        dsimp only [linForm]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      rwa [hlin_eq] at he
    rcases Finset.mem_insert.mp hI with rfl | hI_inf
    · -- Every `X j ∈ Q` → `varDim Q = 0`, contradicting `varDim Q = 1`!
      have hXQ : ∀ j : Fin r₂, MvPolynomial.X j ∈ Q := fun j => by
        have h := hXsucc j 1
        rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X (R := ℂ) j.succ),
          dehomog_X_succ] at h
        exact h
      have hle : MvPolynomial.vanishingIdeal ℂ ({(0 : Fin r₂ → ℂ)}) ≤ Q := by
        intro f hf
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hf
        rw [MvPolynomial.as_sum f]
        refine Q.sum_mem fun e he => ?_
        by_cases he0 : e = 0
        · subst he0
          have h1 := hf
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h1
          have h0eval : ∑ d ∈ f.support, MvPolynomial.coeff d f * ∏ i : Fin r₂, (0 : ℂ) ^ d i =
              MvPolynomial.coeff 0 f := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro d _ hd0
              obtain ⟨i, hi⟩ : ∃ i : Fin r₂, d i ≠ 0 := by
                by_contra hnone; push Not at hnone; exact hd0 (Finsupp.ext hnone)
              rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
            · intro hm0; exact absurd he hm0
          have hc0 : MvPolynomial.coeff 0 f = 0 := by simpa [MvPolynomial.algebraMap_eq] using h0eval.symm.trans h1
          exact absurd hc0 (MvPolynomial.mem_support_iff.mp he)
        · obtain ⟨i, hi⟩ : ∃ i : Fin r₂, e i ≠ 0 := by
            by_contra hnone; push Not at hnone; exact he0 (Finsupp.ext hnone)
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
          rw [hk, pow_succ]
          exact Q.mul_mem_left _ (Q.mul_mem_right _ (Q.mul_mem_left _ (hXQ i)))
      have hmax0 : (MvPolynomial.vanishingIdeal ℂ ({0} : Set (Fin r₂ → ℂ))).IsMaximal :=
        (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).mpr ⟨0, rfl⟩
      have heq := (hmax0.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
      have h0 := (varDim_eq_zero_iff_isMaximal Q).mpr (heq ▸ hmax0)
      omega
    · have hI_min := (Set.Finite.mem_toFinset _).mp hI_inf
      have : I.IsPrime := hI_min.1.1
      have hI_dim : varDim I = 1 := by
        have := varDim_minimalPrime_sup_span hX0_not hI_min; omega
      have hXall : ∀ i : Fin (r₂ + 1), MvPolynomial.X i ∈ I := fun i =>
        Fin.cases ((le_trans le_sup_right hI_min.1.2) (Ideal.subset_span rfl)) hXsucc i
      have hle : MvPolynomial.vanishingIdeal ℂ ({(0 : Fin (r₂ + 1) → ℂ)}) ≤ I := by
        intro f hf
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hf
        rw [MvPolynomial.as_sum f]
        refine I.sum_mem fun e he => ?_
        by_cases he0 : e = 0
        · subst he0
          have h1 := hf
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h1
          have h0eval : ∑ d ∈ f.support, MvPolynomial.coeff d f * ∏ i : Fin (r₂ + 1), (0 : ℂ) ^ d i =
              MvPolynomial.coeff 0 f := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro d _ hd0
              obtain ⟨i, hi⟩ : ∃ i : Fin (r₂ + 1), d i ≠ 0 := by
                by_contra hnone; push Not at hnone; exact hd0 (Finsupp.ext hnone)
              rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
            · intro hm0; exact absurd he hm0
          have hc0 : MvPolynomial.coeff 0 f = 0 := by simpa [MvPolynomial.algebraMap_eq] using h0eval.symm.trans h1
          exact absurd hc0 (MvPolynomial.mem_support_iff.mp he)
        · obtain ⟨i, hi⟩ : ∃ i : Fin (r₂ + 1), e i ≠ 0 := by
            by_contra hnone; push Not at hnone; exact he0 (Finsupp.ext hnone)
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
          rw [hk, pow_succ]
          exact I.mul_mem_left _ (I.mul_mem_right _ (I.mul_mem_left _ (hXall i)))
      have hmax0 : (MvPolynomial.vanishingIdeal ℂ ({0} : Set (Fin (r₂ + 1) → ℂ))).IsMaximal :=
        (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).mpr ⟨0, rfl⟩
      have heq := (hmax0.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
      have h0 := (varDim_eq_zero_iff_isMaximal I).mpr (heq ▸ hmax0)
      omega
  obtain ⟨c, hc⟩ := exists_notMem_biUnion_proper_subspace (insert H M_inf) U_of hproper
  let L_h : MvPolynomial (Fin (r₂ + 1)) ℂ := linForm c
  let L : MvPolynomial (Fin r₂) ℂ := ∑ j : Fin r₂, MvPolynomial.C (c j) * MvPolynomial.X j
  have hLh_hom : L_h.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin (r₂ + 1)) (c j)).mul
        (MvPolynomial.isHomogeneous_X (R := ℂ) j.succ)
  have hde_Lh : dehomog r₂ L_h = L := by
    simp [L_h, linForm, L, map_sum, map_mul]
  have hL_deg : L.totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_X]
  -- Check `L` is nonconstant mod `Q` (in fact transcendental over `ℂ` in `E_Q`):
  let E_Q := FractionRing (MvPolynomial (Fin r₂) ℂ ⧸ Q)
  let toEQ : MvPolynomial (Fin r₂) ℂ →ₐ[ℂ] E_Q :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r₂) ℂ ⧸ Q) E_Q).comp (Ideal.Quotient.mkₐ ℂ Q)
  have hL_nonconst : ∀ α : ℂ, L - MvPolynomial.C α ∉ Q := by
    intro α hmem
    have hHinf_ne_top : H_inf ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (Fin (r₂ + 1)) ℂ) ∈ H_inf := htop ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨a, ha, b, hb, hab⟩ := h1
      rw [Ideal.mem_span_singleton] at hb
      obtain ⟨q, rfl⟩ := hb
      have hcomp := congrArg (MvPolynomial.homogeneousComponent 0) hab
      rw [map_add, homogeneousComponent_mul, Finset.range_one, Finset.sum_singleton,
        homogeneousComponent_of_isHomogeneous (MvPolynomial.isHomogeneous_X (R := ℂ) (0 : Fin (r₂ + 1))),
        if_neg (by omega), zero_mul, add_zero,
        MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one _ _)] at hcomp
      exact hH_prime.ne_top (Ideal.eq_top_of_isUnit_mem H (hcomp ▸ hH_hom a ha 0) isUnit_one)
    obtain ⟨Mmax, hMmax, hHinfM⟩ := Ideal.exists_le_maximal H_inf hHinf_ne_top
    obtain ⟨𝔔, h𝔔_min, _⟩ := Ideal.exists_minimalPrimes_le (I := H_inf) (J := Mmax) hHinfM
    have hLα_hom : (L_h - MvPolynomial.C α * MvPolynomial.X 0).IsHomogeneous 1 := by
      refine hLh_hom.sub ?_
      simpa using (MvPolynomial.isHomogeneous_C (Fin (r₂ + 1)) α).mul
        (MvPolynomial.isHomogeneous_X (R := ℂ) (0 : Fin (r₂ + 1)))
    have hLα_H : L_h - MvPolynomial.C α * MvPolynomial.X 0 ∈ H := by
      intro k
      rw [homogeneousComponent_of_isHomogeneous hLα_hom]
      split_ifs
      · simpa [map_sub, map_mul, hde_Lh] using hmem
      · exact Q.zero_mem
    have hLh_in : L_h ∈ 𝔔 := by
      have h1 : L_h - MvPolynomial.C α * MvPolynomial.X 0 ∈ 𝔔 := (le_trans le_sup_left h𝔔_min.1.2) hLα_H
      have h2 : MvPolynomial.C α * MvPolynomial.X 0 ∈ 𝔔 :=
        𝔔.mul_mem_left _ ((le_trans le_sup_right h𝔔_min.1.2) (Ideal.subset_span rfl))
      have := 𝔔.add_mem h1 h2; simpa using this
    exact hc 𝔔 (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr h𝔔_min)) hLh_in
  have hL_trans : AlgebraicIndependent ℂ (fun _ : Fin 1 => toEQ L) := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hp0
    exact hp0 (by
      let toPoly : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval fun _ => Polynomial.X
      let fromPoly : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := Polynomial.aeval (MvPolynomial.X 0)
      have hlr : fromPoly.comp toPoly = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i => by
        fin_cases i; simp [toPoly, fromPoly]
      have hrl : toPoly.comp fromPoly = AlgHom.id ℂ _ := Polynomial.algHom_ext (by simp [toPoly, fromPoly])
      have hq_ne : toPoly p ≠ 0 := fun h0 => hp0 (by
        have := congrArg fromPoly h0; rwa [← AlgHom.comp_apply, hlr, map_zero] at this)
      have hq_eval : Polynomial.aeval (toEQ L) (toPoly p) = 0 := by
        have hcomp : (Polynomial.aeval (toEQ L)).comp toPoly = MvPolynomial.aeval (fun _ : Fin 1 => toEQ L) :=
          MvPolynomial.algHom_ext fun i => by fin_cases i; simp [toPoly]
        exact (AlgHom.congr_fun hcomp p).trans hp
      have hsplit := IsAlgClosed.splits (toPoly p)
      rw [hsplit.eq_prod_roots, map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map] at hq_eval
      have hlc_ne : algebraMap ℂ E_Q (toPoly p).leadingCoeff ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap ℂ E_Q).injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
      have hprod0 := (mul_eq_zero.mp hq_eval).resolve_left hlc_ne
      obtain ⟨r, _, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
      simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hr0
      have hsub0 : toEQ (L - MvPolynomial.C r) = 0 := by
        rw [map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact hr0
      exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp
        (IsFractionRing.injective (MvPolynomial (Fin r₂) ℂ ⧸ Q) E_Q (by rw [map_zero]; exact hsub0))) (hL_nonconst r))
  refine ⟨c, hc H (Finset.mem_insert_self H M_inf), fun 𝔔 h𝔔 =>
    hc 𝔔 (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr h𝔔)), hL_nonconst, hL_trans⟩

set_option maxHeartbeats 600000 in
/-- Step 2a of AG3: For some `α ∈ ℂ`, `ℂ[X] ⧸ (Q ⊔ span {L - C α})` is finite-dimensional over `ℂ`
of dimension at most `Module.finrank K_Q E_Q`. -/
private lemma ag3_exists_alpha_finrank_le {r₂ : ℕ} {Q : Ideal (MvPolynomial (Fin r₂) ℂ)} [Q.IsPrime]
    (L : MvPolynomial (Fin r₂) ℂ)
    (hL_trans : AlgebraicIndependent ℂ (fun _ : Fin 1 =>
      algebraMap (MvPolynomial (Fin r₂) ℂ ⧸ Q) (FractionRing (MvPolynomial (Fin r₂) ℂ ⧸ Q))
        (Ideal.Quotient.mk Q L)))
    (hQ_fin : Module.Finite
      (IntermediateField.adjoin ℂ (Set.range fun _ : Fin 1 =>
        algebraMap (MvPolynomial (Fin r₂) ℂ ⧸ Q) (FractionRing (MvPolynomial (Fin r₂) ℂ ⧸ Q))
          (Ideal.Quotient.mk Q L)))
      (FractionRing (MvPolynomial (Fin r₂) ℂ ⧸ Q))) :
    let E_Q := FractionRing (MvPolynomial (Fin r₂) ℂ ⧸ Q)
    let K_Q := IntermediateField.adjoin ℂ (Set.range fun _ : Fin 1 =>
      algebraMap (MvPolynomial (Fin r₂) ℂ ⧸ Q) E_Q (Ideal.Quotient.mk Q L))
    ∃ α : ℂ,
      Module.Finite ℂ (MvPolynomial (Fin r₂) ℂ ⧸ (Q ⊔ Ideal.span {L - MvPolynomial.C α})) ∧
      Module.finrank ℂ (MvPolynomial (Fin r₂) ℂ ⧸ (Q ⊔ Ideal.span {L - MvPolynomial.C α})) ≤
        Module.finrank K_Q E_Q := by
  classical
  let E_Q := FractionRing (MvPolynomial (Fin r₂) ℂ ⧸ Q)
  let toEQ : MvPolynomial (Fin r₂) ℂ →ₐ[ℂ] E_Q :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r₂) ℂ ⧸ Q) E_Q).comp (Ideal.Quotient.mkₐ ℂ Q)
  let K_Q := IntermediateField.adjoin ℂ (Set.range fun _ : Fin 1 => toEQ L)
  have : Module.Finite K_Q E_Q := hQ_fin
  have : Algebra.IsAlgebraic K_Q E_Q := Algebra.IsAlgebraic.of_finite K_Q E_Q
  have : Algebra.IsIntegral K_Q E_Q := Algebra.IsIntegral.of_finite K_Q E_Q
  let k := Module.finrank K_Q E_Q
  suffices hres : ∃ α : ℂ,
      Module.Finite ℂ (MvPolynomial (Fin r₂) ℂ ⧸ (Q ⊔ Ideal.span {L - MvPolynomial.C α})) ∧
      Module.finrank ℂ (MvPolynomial (Fin r₂) ℂ ⧸ (Q ⊔ Ideal.span {L - MvPolynomial.C α})) ≤ k by
    exact hres
  · obtain ⟨θ_poly, hθ_top⟩ := exists_primitive_poly (P := Q) (gE := fun _ : Fin 1 => toEQ L) hQ_fin
    let θ : E_Q := toEQ θ_poly
    let q := minpoly K_Q θ
    have hq_mon : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral θ)
    have hk_eq : k = q.natDegree := by
      let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K_Q) θ)
      have he : K_Q⟮θ⟯ ≃ₗ[K_Q] E_Q :=
        ((IntermediateField.equivOfEq hθ_top).trans IntermediateField.topEquiv).toLinearEquiv
      rw [show k = Module.finrank K_Q E_Q from rfl, ← he.finrank_eq, pb.finrank,
        IntermediateField.adjoin.powerBasis_dim]
    -- Write coefficients of `q` and coordinates of `toEQ (X a)` as rational functions of `toEQ L`!
    let ψL : Polynomial ℂ →ₐ[ℂ] E_Q := Polynomial.aeval (toEQ L)
    let φL : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin r₂) ℂ := Polynomial.aeval L
    have hψL_inj : Function.Injective ψL := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      let fromP : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := Polynomial.aeval (MvPolynomial.X 0)
      have hcomp : (MvPolynomial.aeval (fun _ : Fin 1 => toEQ L)).comp fromP = ψL :=
        Polynomial.algHom_ext (by simp [fromP, ψL])
      have h0 := (algebraicIndependent_iff.mp hL_trans) (fromP f) ((AlgHom.congr_fun hcomp f).trans hf)
      have hto : (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))).comp fromP = AlgHom.id ℂ _ :=
        Polynomial.algHom_ext (by simp [fromP])
      have := congrArg (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))) h0
      rwa [← AlgHom.comp_apply, hto, map_zero] at this
    have hψL_comp : toEQ.comp φL = ψL := Polynomial.algHom_ext (by simp [φL, ψL])
    have hKQ_frac : ∀ z : K_Q, ∃ u v : Polynomial ℂ, v ≠ 0 ∧ (z : E_Q) = ψL u / ψL v := by
      let Fsub : IntermediateField ℂ E_Q :=
        { carrier := {y : E_Q | ∃ u v : Polynomial ℂ, v ≠ 0 ∧ y = ψL u / ψL v}
          add_mem' := by
            rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
            have h1 : ψL v₁ ≠ 0 := (map_ne_zero_iff _ hψL_inj).mpr hv₁
            have h2 : ψL v₂ ≠ 0 := (map_ne_zero_iff _ hψL_inj).mpr hv₂
            exact ⟨u₁ * v₂ + v₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, by
              rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]⟩
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          mul_mem' := by rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩; exact ⟨u₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, by simp [div_mul_div_comm]⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp [ψL]⟩
          inv_mem' := by
            rintro _ ⟨u, v, hv, rfl⟩
            by_cases hu : u = 0
            · exact ⟨0, 1, one_ne_zero, by simp [hu]⟩
            · exact ⟨v, u, hu, by simp [inv_div]⟩ }
      have hle : K_Q ≤ Fsub := IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨_, rfl⟩; exact ⟨Polynomial.X, 1, one_ne_zero, by simp [ψL]⟩)
      intro z; exact hle z.2
    have hex_coord : ∀ a : Fin r₂, ∃ c : Fin k → K_Q, toEQ (MvPolynomial.X a) = ∑ j : Fin k, (c j : E_Q) * θ ^ j.1 := by
      intro a
      obtain ⟨c, hc⟩ := adjoin_simple_eq_sum_pow K_Q (Algebra.IsIntegral.isIntegral (R := K_Q) θ)
        ⟨toEQ (MvPolynomial.X a), hθ_top ▸ IntermediateField.mem_top⟩
      dsimp only at hc
      refine ⟨fun j => c (Fin.cast hk_eq j), ?_⟩
      rw [hc]
      exact Finset.sum_equiv (finCongr hk_eq.symm) (s := Finset.univ) (t := Finset.univ)
        (fun _ => by simp) (fun i _ => by simp)
    choose coordK hcoordK using hex_coord
    choose uOf vOf hv_ne hfracOf using fun z : K_Q => hKQ_frac z
    let allK : Finset K_Q :=
      (Finset.range (k + 1)).image q.coeff ∪
      (Finset.univ ×ˢ Finset.univ).image fun p : Fin r₂ × Fin k => coordK p.1 p.2
    let H_bad : Polynomial ℂ := ∏ z ∈ allK, vOf z
    have hH_ne : H_bad ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ => hv_ne z
    -- Pick `α : ℂ` with `H_bad.eval α ≠ 0`!
    obtain ⟨α, hα⟩ : ∃ α : ℂ, H_bad.eval α ≠ 0 := by
      obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset H_bad.roots.toFinset
      exact ⟨α, fun h0 => hα (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH_ne).mpr h0))⟩
    -- Build `Q ⊔ Ideal.span {L - C α}` and show `Module.finrank ℂ (ℂ[X] ⧸ (Q ⊔ span {L - C α})) ≤ k`!
    let I_aff := Q ⊔ Ideal.span {L - MvPolynomial.C α}
    let A_aff := MvPolynomial (Fin r₂) ℂ ⧸ I_aff
    let πaff : MvPolynomial (Fin r₂) ℂ →ₐ[ℂ] A_aff := Ideal.Quotient.mkₐ ℂ I_aff
    have hπ_φL : ∀ f : Polynomial ℂ, πaff (φL f) = algebraMap ℂ A_aff (f.eval α) := by
      have hhom : πaff.comp φL = (Algebra.ofId ℂ A_aff).comp (Polynomial.aeval α) :=
        Polynomial.algHom_ext (by
          simp only [AlgHom.comp_apply, φL, Polynomial.aeval_X, Algebra.ofId_apply, πaff]
          change Ideal.Quotient.mk I_aff L = Ideal.Quotient.mk I_aff (MvPolynomial.C α)
          rw [Ideal.Quotient.eq]
          exact Ideal.mem_sup_right (Ideal.subset_span rfl))
      exact fun f => AlgHom.congr_fun hhom f
    -- The `k` powers `1, πaff θ_poly, ..., (πaff θ_poly)^(k - 1)` SPAN `A_aff` over `ℂ`!
    have hFq_Q : (∑ j ∈ Finset.range (k + 1),
        φL (uOf (q.coeff j) * ∏ w ∈ allK.erase (q.coeff j), vOf w) * θ_poly ^ j) ∈ Q := by
      have hzero : toEQ (∑ j ∈ Finset.range (k + 1),
          φL (uOf (q.coeff j) * ∏ w ∈ allK.erase (q.coeff j), vOf w) * θ_poly ^ j) = 0 := by
        rw [map_sum]
        have hterm : ∀ j ∈ Finset.range (k + 1),
            toEQ (φL (uOf (q.coeff j) * ∏ w ∈ allK.erase (q.coeff j), vOf w) * θ_poly ^ j) =
            ψL H_bad * (((q.coeff j : K_Q) : E_Q) * θ ^ j) := fun j hj => by
          rw [map_mul, map_pow, ← AlgHom.comp_apply, hψL_comp]
          have hz : q.coeff j ∈ allK := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)
          have hH_split : ψL H_bad = ψL (vOf (q.coeff j)) * ∏ w ∈ allK.erase (q.coeff j), ψL (vOf w) := by
            simp only [H_bad, map_prod]; exact (Finset.mul_prod_erase _ _ hz).symm
          rw [hfracOf (q.coeff j), hH_split, map_mul, map_prod]
          have hvz : ψL (vOf (q.coeff j)) ≠ 0 := (map_ne_zero_iff _ hψL_inj).mpr (hv_ne _)
          exact mul_prod_eq_mul_div hvz
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hsum0 : ∑ j ∈ Finset.range (k + 1), ((q.coeff j : K_Q) : E_Q) * θ ^ j = 0 := by
          have h := minpoly.aeval K_Q θ
          rw [Polynomial.aeval_eq_sum_range] at h
          simpa [q, ← hk_eq, Algebra.smul_def] using h
        rw [hsum0, mul_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (MvPolynomial (Fin r₂) ℂ ⧸ Q) E_Q (by rw [map_zero]; exact hzero))
    have hFa_Q : ∀ a : Fin r₂,
        (φL H_bad * MvPolynomial.X a - ∑ j : Fin k,
          φL (uOf (coordK a j) * ∏ w ∈ allK.erase (coordK a j), vOf w) * θ_poly ^ j.1) ∈ Q := by
      intro a
      have hzero : toEQ (φL H_bad * MvPolynomial.X a - ∑ j : Fin k,
          φL (uOf (coordK a j) * ∏ w ∈ allK.erase (coordK a j), vOf w) * θ_poly ^ j.1) = 0 := by
        rw [map_sub, map_mul, map_sum, ← AlgHom.comp_apply, hψL_comp]
        have hterm : ∀ j : Fin k,
            toEQ (φL (uOf (coordK a j) * ∏ w ∈ allK.erase (coordK a j), vOf w) * θ_poly ^ j.1) =
            ψL H_bad * (((coordK a j : K_Q) : E_Q) * θ ^ j.1) := fun j => by
          rw [map_mul, map_pow, ← AlgHom.comp_apply, hψL_comp]
          have hz : coordK a j ∈ allK :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, j), Finset.mem_univ _, rfl⟩)
          have hH_split : ψL H_bad = ψL (vOf (coordK a j)) * ∏ w ∈ allK.erase (coordK a j), ψL (vOf w) := by
            simp only [H_bad, map_prod]; exact (Finset.mul_prod_erase _ _ hz).symm
          rw [hfracOf (coordK a j), hH_split, map_mul, map_prod]
          have hvz : ψL (vOf (coordK a j)) ≠ 0 := (map_ne_zero_iff _ hψL_inj).mpr (hv_ne _)
          exact mul_prod_eq_mul_div hvz
        rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum, ← hcoordK a, sub_self]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective (MvPolynomial (Fin r₂) ℂ ⧸ Q) E_Q (by rw [map_zero]; exact hzero))
    -- Construct a surjective `ℂ`-linear map `(Fin k → ℂ) →ₗ[ℂ] A_aff` via `c ↦ ∑ j, c j • (πaff θ_poly)^j`!
    let spanSub : Submodule ℂ A_aff := Submodule.span ℂ (Set.range fun j : Fin k => (πaff θ_poly) ^ j.1)
    have hpow_mem : ∀ m : ℕ, (πaff θ_poly) ^ m ∈ spanSub := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hm : m < k
        · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
        · -- Express `(πaff θ_poly)^k` in terms of smaller powers using `hFq_Q`!
          have hrel : πaff (∑ j ∈ Finset.range (k + 1),
              φL (uOf (q.coeff j) * ∏ w ∈ allK.erase (q.coeff j), vOf w) * θ_poly ^ j) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hFq_Q)
          rw [map_sum, Finset.sum_range_succ] at hrel
          have htop_eq : uOf (q.coeff k) * ∏ w ∈ allK.erase (q.coeff k), vOf w = H_bad := by
            have hqk1 : q.coeff k = 1 := by rw [hk_eq]; exact hq_mon.leadingCoeff
            have hz : (1 : K_Q) ∈ allK := hqk1 ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self k)))
            rw [hqk1]
            apply hψL_inj
            have h1 := hfracOf 1
            have hH_split : ψL H_bad = ψL (vOf 1) * ∏ w ∈ allK.erase 1, ψL (vOf w) := by
              simp only [H_bad, map_prod]; exact (Finset.mul_prod_erase _ _ hz).symm
            have hv1 : ψL (vOf 1) ≠ 0 := (map_ne_zero_iff _ hψL_inj).mpr (hv_ne 1)
            rw [IntermediateField.coe_one, eq_div_iff hv1, one_mul] at h1
            rw [map_mul, map_prod, ← h1, hH_split]
          rw [htop_eq, map_mul, map_pow, hπ_φL] at hrel
          have hθk : (πaff θ_poly) ^ k = - algebraMap ℂ A_aff (H_bad.eval α)⁻¹ *
              ∑ j ∈ Finset.range k, algebraMap ℂ A_aff ((uOf (q.coeff j) * ∏ w ∈ allK.erase (q.coeff j), vOf w).eval α) *
                (πaff θ_poly) ^ j := by
            have h1 : algebraMap ℂ A_aff (H_bad.eval α) * (πaff θ_poly) ^ k =
                - ∑ j ∈ Finset.range k, πaff (φL (uOf (q.coeff j) * ∏ w ∈ allK.erase (q.coeff j), vOf w) * θ_poly ^ j) :=
              eq_neg_of_add_eq_zero_right hrel
            have hmul := congrArg (algebraMap ℂ A_aff (H_bad.eval α)⁻¹ * ·) h1
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hα, map_one, one_mul] at hmul
            rw [hmul, mul_neg, neg_mul]
            have hsum_eq : ∑ j ∈ Finset.range k, πaff (φL (uOf (q.coeff j) * ∏ w ∈ allK.erase (q.coeff j), vOf w) * θ_poly ^ j) =
                ∑ j ∈ Finset.range k, algebraMap ℂ A_aff ((uOf (q.coeff j) * ∏ w ∈ allK.erase (q.coeff j), vOf w).eval α) *
                  (πaff θ_poly) ^ j :=
              Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, hπ_φL]
            rw [hsum_eq]
          have hsplit_pow : (πaff θ_poly) ^ m = (πaff θ_poly) ^ (m - k) * (πaff θ_poly) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hsplit_pow, hθk]
          rw [show (πaff θ_poly) ^ (m - k) * (-algebraMap ℂ A_aff (H_bad.eval α)⁻¹ *
              ∑ j ∈ Finset.range k, algebraMap ℂ A_aff ((uOf (q.coeff j) * ∏ w ∈ allK.erase (q.coeff j), vOf w).eval α) *
                (πaff θ_poly) ^ j) =
              ∑ j ∈ Finset.range k, (-(H_bad.eval α)⁻¹ * (uOf (q.coeff j) * ∏ w ∈ allK.erase (q.coeff j), vOf w).eval α) •
                ((πaff θ_poly) ^ (m - k + j)) by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Algebra.smul_def, map_mul, map_neg, pow_add]
            exact ring_neg_mul4 _ _ _ _]
          exact spanSub.sum_mem fun j hj => spanSub.smul_mem _ (ih (m - k + j) (by rw [Finset.mem_range] at hj; omega))
    have hmul_span : ∀ x y : A_aff, x ∈ spanSub → y ∈ spanSub → x * y ∈ spanSub := by
      intro x y hx hy
      refine Submodule.span_induction (p := fun a _ => a * y ∈ spanSub) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j₁, rfl⟩
        refine Submodule.span_induction (p := fun b _ => (πaff θ_poly) ^ j₁.1 * b ∈ spanSub) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j₂, rfl⟩; rw [← pow_add]; exact hpow_mem (j₁.1 + j₂.1)
        · rw [mul_zero]; exact spanSub.zero_mem
        · intro a b _ _ ha hb; rw [mul_add]; exact spanSub.add_mem ha hb
        · intro c a _ ha; rw [mul_smul_comm]; exact spanSub.smul_mem c ha
      · rw [zero_mul]; exact spanSub.zero_mem
      · intro a b _ _ ha hb; rw [add_mul]; exact spanSub.add_mem ha hb
      · intro c a _ ha; rw [smul_mul_assoc]; exact spanSub.smul_mem c ha
    have hspan_top : spanSub = ⊤ := by
      have hpi_mem : ∀ f : MvPolynomial (Fin r₂) ℂ, πaff f ∈ spanSub := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c =>
          have : πaff (MvPolynomial.C c) = c • (πaff θ_poly) ^ 0 := by
            rw [pow_zero, Algebra.smul_def, mul_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
          rw [this]; exact spanSub.smul_mem c (hpow_mem 0)
        | add p q hp hq => rw [map_add]; exact spanSub.add_mem hp hq
        | mul_X p a hp =>
          rw [map_mul]
          refine hmul_span _ _ hp ?_
          have h1 : πaff (φL H_bad * MvPolynomial.X a - ∑ j : Fin k,
              φL (uOf (coordK a j) * ∏ w ∈ allK.erase (coordK a j), vOf w) * θ_poly ^ j.1) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (hFa_Q a))
          rw [map_sub, map_mul, map_sum, hπ_φL, sub_eq_zero] at h1
          have hXa : πaff (MvPolynomial.X a) =
              ∑ j : Fin k, ((H_bad.eval α)⁻¹ * (uOf (coordK a j) * ∏ w ∈ allK.erase (coordK a j), vOf w).eval α) •
                (πaff θ_poly) ^ j.1 := by
            have hmul := congrArg (algebraMap ℂ A_aff (H_bad.eval α)⁻¹ * ·) h1
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hα, map_one, one_mul, Finset.mul_sum] at hmul
            rw [hmul]
            refine Finset.sum_congr rfl fun j _ => by
              rw [map_mul, map_pow, hπ_φL, Algebra.smul_def, map_mul, mul_assoc]
          rw [hXa]
          exact spanSub.sum_mem fun j _ => spanSub.smul_mem _ (hpow_mem j.1)
      rw [eq_top_iff]
      intro x _
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact hpi_mem f
    have hfin_Aaff : Module.Finite ℂ A_aff := by
      have : Module.Finite ℂ spanSub := Module.Finite.span_of_finite ℂ (Set.finite_range _)
      exact Module.Finite.equiv (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ spanSub hspan_top.symm)).symm
    have hfinrank_Aaff : Module.finrank ℂ A_aff ≤ k := by
      let f_span : (Fin k → ℂ) →ₗ[ℂ] A_aff :=
        { toFun := fun v => ∑ j : Fin k, v j • (πaff θ_poly) ^ j.1
          map_add' := fun u v => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c v => by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul, RingHom.id_apply] }
      have hf_surj : Function.Surjective f_span := by
        intro y
        have hy : y ∈ spanSub := hspan_top ▸ Submodule.mem_top
        rw [Submodule.mem_span_range_iff_exists_fun] at hy
        exact hy
      have := LinearMap.finrank_le_finrank_of_surjective hf_surj
      simpa [Module.finrank_fin_fun] using this
    exact ⟨α, hfin_Aaff, hfinrank_Aaff⟩

/-- Step 2b of AG3: Compare `varDeg Q = hilbertFn (H ⊔ span {L_h - C α * X 0}) n` (for `n ≫ 0`)
with `Module.finrank ℂ (ℂ[X] ⧸ (Q ⊔ span {L - C α}))`. -/
private lemma ag3_varDeg_le_finrank_quot {r₂ : ℕ} {Q : Ideal (MvPolynomial (Fin r₂) ℂ)} [Q.IsPrime]
    (hQ_dim : varDim Q = 1) (c : Fin r₂ → ℂ)
    (hc_inf : ∀ 𝔔 ∈ (homogIdeal Q ⊔ Ideal.span {MvPolynomial.X 0}).minimalPrimes,
      (∑ j : Fin r₂, MvPolynomial.C (c j) * MvPolynomial.X j.succ) ∉ 𝔔)
    (hL_nonconst : ∀ α : ℂ, (∑ j : Fin r₂, MvPolynomial.C (c j) * MvPolynomial.X j) - MvPolynomial.C α ∉ Q)
    (α : ℂ)
    (hfin_Aaff : Module.Finite ℂ
      (MvPolynomial (Fin r₂) ℂ ⧸ (Q ⊔ Ideal.span {(∑ j : Fin r₂, MvPolynomial.C (c j) * MvPolynomial.X j) - MvPolynomial.C α}))) :
    varDeg Q ≤ Module.finrank ℂ
      (MvPolynomial (Fin r₂) ℂ ⧸ (Q ⊔ Ideal.span {(∑ j : Fin r₂, MvPolynomial.C (c j) * MvPolynomial.X j) - MvPolynomial.C α})) := by
  classical
  let H := homogIdeal Q
  have hH_hom : IsHomogIdeal H := homogIdeal_isHomog Q
  have hH_prime : H.IsPrime := homogIdeal_isPrime inferInstance
  have hH_dim : varDim H = 2 := by rw [varDim_homogIdeal, hQ_dim]
  have hX0_not : (MvPolynomial.X 0 : MvPolynomial (Fin (r₂ + 1)) ℂ) ∉ H :=
    X_zero_notMem_homogIdeal (Ideal.IsPrime.ne_top inferInstance)
  let H_inf := H ⊔ Ideal.span {MvPolynomial.X 0}
  let L_h : MvPolynomial (Fin (r₂ + 1)) ℂ := ∑ j : Fin r₂, MvPolynomial.C (c j) * MvPolynomial.X j.succ
  let L : MvPolynomial (Fin r₂) ℂ := ∑ j : Fin r₂, MvPolynomial.C (c j) * MvPolynomial.X j
  have hLh_hom : L_h.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin (r₂ + 1)) (c j)).mul
        (MvPolynomial.isHomogeneous_X (R := ℂ) j.succ)
  have hde_Lh : dehomog r₂ L_h = L := by simp [L_h, L, map_sum, map_mul]
  let I_aff := Q ⊔ Ideal.span {L - MvPolynomial.C α}
  let A_aff := MvPolynomial (Fin r₂) ℂ ⧸ I_aff
  let πaff : MvPolynomial (Fin r₂) ℂ →ₐ[ℂ] A_aff := Ideal.Quotient.mkₐ ℂ I_aff
  have : Module.Finite ℂ A_aff := hfin_Aaff
  suffices hres : varDeg Q ≤ Module.finrank ℂ A_aff by exact hres
  · -- Now compare `varDeg Q = hilbertFn (H ⊔ span {L_h - C α * X 0}) n` (for `n ≫ 0`) with `finrank ℂ A_aff`!
    let L_α : MvPolynomial (Fin (r₂ + 1)) ℂ := L_h - MvPolynomial.C α * MvPolynomial.X 0
    have hLα_hom : L_α.IsHomogeneous 1 := by
      refine hLh_hom.sub ?_
      simpa using (MvPolynomial.isHomogeneous_C (Fin (r₂ + 1)) α).mul
        (MvPolynomial.isHomogeneous_X (R := ℂ) (0 : Fin (r₂ + 1)))
    have hLα_not : L_α ∉ H := by
      intro hmem
      have h1 := hmem 1
      rw [MvPolynomial.homogeneousComponent_eq_self hLα_hom] at h1
      have hde : dehomog r₂ L_α = L - MvPolynomial.C α := by simp [L_α, map_sub, map_mul, hde_Lh]
      rw [hde] at h1
      exact hL_nonconst α h1
    let J := H ⊔ Ideal.span {L_α}
    have hJ_hom : IsHomogIdeal J :=
      isHomogIdeal_sup hH_hom (isHomogIdeal_span _ fun _ hf => ⟨1, (Set.mem_singleton_iff.mp hf) ▸ hLα_hom⟩)
    -- Step 2a: For `n ≫ 0`, `(ofHomogIdeal J).hilbertFn n = varDeg Q`!
    have hJ_hilb : ∃ N₁ : ℕ, ∀ n ≥ N₁, (GradedData.ofHomogIdeal J hJ_hom).hilbertFn n = varDeg Q := by
      have hpJ := hilbertPoly_quot_sup_homog hH_hom hH_prime hLα_hom hLα_not
      obtain ⟨hpH_ne, hpH_nd, _⟩ := homogPrime_hilbertPoly_spec hH_hom hH_prime (by rw [hH_dim]; omega)
      obtain ⟨_, hdiff_nd, hdiff_lc⟩ := poly_diff_shift_spec (GradedData.ofHomogIdeal H hH_hom).hilbertPoly 1 le_rfl (by rw [hpH_nd, hH_dim])
      rw [← hpJ] at hdiff_nd hdiff_lc
      have hpJ_nd0 : (GradedData.ofHomogIdeal J hJ_hom).hilbertPoly.natDegree = 0 := by
        rw [hdiff_nd, hpH_nd, hH_dim]
      have hpJ_C : (GradedData.ofHomogIdeal J hJ_hom).hilbertPoly =
          Polynomial.C ((varDeg Q : ℕ) : ℚ) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hpJ_nd0]
        congr 1
        have hlc : (GradedData.ofHomogIdeal J hJ_hom).hilbertPoly.coeff 0 =
            (GradedData.ofHomogIdeal J hJ_hom).hilbertPoly.leadingCoeff := by
          rw [Polynomial.leadingCoeff, hpJ_nd0]
        rw [hlc, hdiff_lc, hpH_nd, hH_dim, homDeg_leadingCoeff hH_hom hH_prime (by rw [hH_dim]; omega), hH_dim]
        simp [varDeg, H]
      obtain ⟨N₁, hN₁⟩ := (GradedData.ofHomogIdeal J hJ_hom).hilbertPoly_spec
      refine ⟨N₁, fun n hn => ?_⟩
      have hq := hN₁ n hn
      rw [hpJ_C, Polynomial.eval_C] at hq
      exact_mod_cast hq
    -- Step 2b: The `X 0`-torsion submodule `K_∞` of `S ⧸ J` vanishes in all high degrees `n ≥ N₂`!
    let S := MvPolynomial (Fin (r₂ + 1)) ℂ
    let GJ := GradedData.ofHomogIdeal J hJ_hom
    let K_inf : Submodule S (S ⧸ J) :=
      { carrier := {y | ∃ N : ℕ, (MvPolynomial.X 0 : S) ^ N • y = 0}
        add_mem' := fun {a b} ⟨N₁, h1⟩ ⟨N₂, h2⟩ => ⟨N₁ + N₂, by
          rw [smul_add, pow_add, mul_smul, mul_smul, h2, smul_zero, add_zero,
            ← mul_smul, mul_comm, mul_smul, h1, smul_zero]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun f a ⟨N, hN⟩ => ⟨N, by rw [smul_comm, hN, smul_zero]⟩ }
    have hKinf_hom : GJ.IsHomogSubmod K_inf := by
      intro y ⟨N, hN⟩ n
      refine ⟨N, ?_⟩
      have hhom_XN : ((MvPolynomial.X 0 : S) ^ N).IsHomogeneous N := by
        simpa using (MvPolynomial.isHomogeneous_X (R := ℂ) (0 : Fin (r₂ + 1))).pow N
      have hcomp := GJ.homComp_smul (N + n) ((MvPolynomial.X 0 : S) ^ N) y
      have h0 : GJ.homComp (N + n) 0 = 0 := by
        rw [GJ.homComp_of_mem (GJ.piece 0).zero_mem]; split_ifs <;> rfl
      rw [hN, h0] at hcomp
      symm at hcomp
      rw [Finset.sum_eq_single N] at hcomp
      · rwa [MvPolynomial.homogeneousComponent_eq_self hhom_XN, Nat.add_sub_cancel_left] at hcomp
      · intro i _ hne
        rw [homogeneousComponent_of_isHomogeneous hhom_XN, if_neg hne.symm, zero_smul]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hKinf_fg : Module.Finite S K_inf := (GJ.homogSubmod K_inf hKinf_hom).fg
    obtain ⟨Gset, hGset⟩ := hKinf_fg
    -- Replace each generator in `Gset` by its homogeneous components!
    have hex_deg_K : ∀ y : K_inf, ∃ s : Finset ℕ, y.1 = ∑ k ∈ s, GJ.homComp k y.1 := fun y => GJ.sum_homComp y.1
    choose sOf hsOf using hex_deg_K
    let Hgens : Finset (Σ d : ℕ, K_inf) := Gset.biUnion fun y => (sOf y).image fun d =>
      ⟨d, ⟨GJ.homComp d y.1, hKinf_hom y.1 y.2 d⟩⟩
    have hHgens_piece : ∀ p ∈ Hgens, p.2.1 ∈ GJ.piece p.1 := by
      intro p hp
      obtain ⟨y, _, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hp'
      exact GJ.homComp_mem d y.1
    have hHgens_span : Submodule.span S ((Hgens.image Sigma.snd : Finset K_inf) : Set K_inf) = ⊤ := by
      rw [eq_top_iff, ← hGset, Submodule.span_le]
      intro y hy
      have hy_eq : y = ∑ d ∈ sOf y, (⟨GJ.homComp d y.1, hKinf_hom y.1 y.2 d⟩ : K_inf) := by
        apply Subtype.ext; simpa [AddSubmonoidClass.coe_finsetSum] using hsOf y
      rw [hy_eq]
      refine Submodule.sum_mem _ fun d hd => Submodule.subset_span ?_
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨⟨d, ⟨GJ.homComp d y.1, hKinf_hom y.1 y.2 d⟩⟩,
        Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image_of_mem _ hd⟩, rfl⟩
    choose Nof hNof using fun p : Σ d : ℕ, K_inf => p.2.2
    let N0 : ℕ := Hgens.sup Nof
    let DK : ℕ := Hgens.sup Sigma.fst
    let IK : Ideal S := Module.annihilator S K_inf
    have hJ_le_IK : J ≤ IK := by
      intro f hf
      rw [Module.mem_annihilator]
      intro y
      apply Subtype.ext
      obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective y.1
      change f • y.1 = 0
      rw [← hg]
      change Ideal.Quotient.mk J (f * g) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right g hf)
    have hXN0_IK : (MvPolynomial.X 0 : S) ^ N0 ∈ IK := by
      rw [Module.mem_annihilator]
      intro y
      have hy : y ∈ Submodule.span S ((Hgens.image Sigma.snd : Finset K_inf) : Set K_inf) :=
        hHgens_span ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun z _ => (MvPolynomial.X 0 : S) ^ N0 • z = 0) ?_ (smul_zero _)
        (fun a b _ _ ha hb => by rw [smul_add, ha, hb, add_zero])
        (fun f z _ hz => by rw [smul_comm, hz, smul_zero]) hy
      intro z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      have hle : Nof p ≤ N0 := Finset.le_sup hp
      apply Subtype.ext
      change (MvPolynomial.X 0 : S) ^ N0 • p.2.1 = 0
      rw [show N0 = (N0 - Nof p) + Nof p by omega, pow_add, mul_smul, hNof p, smul_zero]
    have hIK_hom : IsHomogIdeal IK := by
      intro f hf k
      rw [Module.mem_annihilator] at hf ⊢
      intro y
      apply Subtype.ext
      change MvPolynomial.homogeneousComponent k f • y.1 = 0
      obtain ⟨s, hs⟩ := GJ.sum_homComp y.1
      rw [hs, Finset.smul_sum]
      refine Finset.sum_eq_zero fun d _ => ?_
      have hy_d : GJ.homComp d y.1 ∈ K_inf := hKinf_hom y.1 y.2 d
      have h0 : f • GJ.homComp d y.1 = 0 := congrArg Subtype.val (hf ⟨GJ.homComp d y.1, hy_d⟩)
      have hcomp := GJ.homComp_smul (k + d) f (GJ.homComp d y.1)
      have hzero : GJ.homComp (k + d) 0 = 0 := by
        rw [GJ.homComp_of_mem (GJ.piece 0).zero_mem]; split_ifs <;> rfl
      rw [h0, hzero] at hcomp
      symm at hcomp
      rw [Finset.sum_eq_single k] at hcomp
      · rwa [Nat.add_sub_cancel_left, GJ.homComp_of_mem (GJ.homComp_mem d y.1), if_pos rfl] at hcomp
      · intro i hi hne
        have hi_le : i ≤ k + d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [GJ.homComp_of_mem (GJ.homComp_mem d y.1), if_neg (by omega), smul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    -- Every variable `X i` (`i : Fin (r₂ + 1)`) lies in `IK.radical`!
    have hXi_rad : ∀ i : Fin (r₂ + 1), MvPolynomial.X i ∈ IK.radical := by
      intro i
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro 𝔓 ⟨hIK_𝔓, h𝔓_prime⟩
      have : 𝔓.IsPrime := h𝔓_prime
      obtain ⟨𝔓₀, h𝔓₀_min, h𝔓₀_le⟩ := Ideal.exists_minimalPrimes_le hIK_𝔓
      have h𝔓₀_prime : 𝔓₀.IsPrime := h𝔓₀_min.1.1
      have : 𝔓₀.IsPrime := h𝔓₀_prime
      have h𝔓₀_hom : IsHomogIdeal 𝔓₀ := isHomogIdeal_of_mem_minimalPrimes hIK_hom h𝔓₀_min
      -- Show `varDim 𝔓₀ = 0`, hence every `X i ∈ 𝔓₀ ≤ 𝔓`!
      have hX0_in : (MvPolynomial.X 0 : S) ∈ 𝔓₀ := h𝔓₀_prime.mem_of_pow_mem N0 (h𝔓₀_min.1.2 hXN0_IK)
      have hJ_in : J ≤ 𝔓₀ := le_trans hJ_le_IK h𝔓₀_min.1.2
      have hHinf_in : H_inf ≤ 𝔓₀ := sup_le (le_trans le_sup_left hJ_in) ((Ideal.span_singleton_le_iff_mem 𝔓₀).mpr hX0_in)
      obtain ⟨𝔔, h𝔔_min, h𝔔_le⟩ := Ideal.exists_minimalPrimes_le hHinf_in
      have : 𝔔.IsPrime := h𝔔_min.1.1
      have h𝔔_dim : varDim 𝔔 = 1 := by have := varDim_minimalPrime_sup_span hX0_not h𝔔_min; omega
      have hLh_in : L_h ∈ 𝔓₀ := by
        have h1 : L_α ∈ 𝔓₀ := hJ_in (Ideal.mem_sup_right (Ideal.subset_span rfl))
        have h2 : MvPolynomial.C α * MvPolynomial.X 0 ∈ 𝔓₀ := 𝔓₀.mul_mem_left _ hX0_in
        have := 𝔓₀.add_mem h1 h2; simpa [L_α] using this
      have h𝔔_lt : 𝔔 < 𝔓₀ := lt_of_le_of_ne h𝔔_le fun heq =>
        hc_inf 𝔔 h𝔔_min (heq ▸ hLh_in)
      have h𝔓₀_dim0 : varDim 𝔓₀ = 0 := by have := varDim_lt_of_lt h𝔔_lt; omega
      exact h𝔓₀_le ((homogPrime_varDim_zero h𝔓₀_hom h𝔓₀_prime h𝔓₀_dim0).1 i)
    choose mOf hmOf using hXi_rad
    let M0 : ℕ := Finset.univ.sup mOf
    have hmon_IK : ∀ (d : ℕ) (f : S), f.IsHomogeneous d → (r₂ + 1) * M0 ≤ d → f ∈ IK := by
      intro d f hf hd
      rw [MvPolynomial.as_sum f]
      refine IK.sum_mem fun e he => ?_
      have he_deg : ∑ i : Fin (r₂ + 1), e i = d := by
        rw [← finsupp_degree_eq_sum]
        have := hf (MvPolynomial.mem_support_iff.mp he)
        rwa [finsupp_weight_one_eq_sum] at this
      have hex_i : ∃ i : Fin (r₂ + 1), M0 ≤ e i := by
        by_contra h; push Not at h
        have hsum_lt : ∑ i : Fin (r₂ + 1), e i ≤ ∑ _i : Fin (r₂ + 1), M0 :=
          Finset.sum_le_sum fun i _ => le_of_lt (h i)
        by_cases hM0 : M0 = 0
        · exact absurd (h 0) (by omega)
        · have hstrict : ∑ i : Fin (r₂ + 1), e i < ∑ _i : Fin (r₂ + 1), M0 :=
            Finset.sum_lt_sum (fun i _ => le_of_lt (h i)) ⟨0, Finset.mem_univ _, h 0⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
          omega
      obtain ⟨i, hi⟩ := hex_i
      have hmi : mOf i ≤ e i := le_trans (Finset.le_sup (f := mOf) (Finset.mem_univ i)) hi
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hpow : (MvPolynomial.X i : S) ^ e i ∈ IK := by
        rw [show e i = (e i - mOf i) + mOf i by omega, pow_add]
        exact IK.mul_mem_left _ (hmOf i)
      exact IK.mul_mem_left _ (IK.mul_mem_right _ hpow)
    have hKinf_zero : ∀ n ≥ DK + (r₂ + 1) * M0, ∀ y : S ⧸ J, y ∈ GJ.piece n → y ∈ K_inf → y = 0 := by
      intro n hn y hy_p hy_K
      have hmem : (⟨y, hy_K⟩ : K_inf) ∈ Submodule.span S ((Hgens.image Sigma.snd : Finset K_inf) : Set K_inf) :=
        hHgens_span ▸ Submodule.mem_top
      have hcomp_zero' : ∀ z : K_inf, z ∈ Submodule.span S ((Hgens.image Sigma.snd : Finset K_inf) : Set K_inf) →
          ∀ f : S, GJ.homComp n (f • z.1) = 0 := by
        intro z hz
        refine Submodule.span_induction (p := fun w _ => ∀ f : S, GJ.homComp n (f • w.1) = 0) ?_ ?_ ?_ ?_ hz
        · intro w hw f
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hw
          obtain ⟨p, hp, rfl⟩ := hw
          have hp_le : p.1 ≤ DK := Finset.le_sup (f := Sigma.fst) hp
          rw [GJ.homComp_smul]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [GJ.homComp_of_mem (hHgens_piece p hp)]
          split_ifs with hsub
          · have hi_ge : (r₂ + 1) * M0 ≤ i := by
              have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              omega
            have hf_IK : MvPolynomial.homogeneousComponent i f ∈ IK :=
              hmon_IK i _ (MvPolynomial.homogeneousComponent_isHomogeneous i f) hi_ge
            exact congrArg Subtype.val (Module.mem_annihilator.mp hf_IK p.2)
          · exact smul_zero _
        · intro f; change GJ.homComp n (f • (0 : S ⧸ J)) = 0
          rw [smul_zero, GJ.homComp_of_mem (GJ.piece 0).zero_mem]; split_ifs <;> rfl
        · intro a b _ _ ha hb f
          change GJ.homComp n (f • (a.1 + b.1)) = 0
          rw [smul_add, GJ.homComp_add, ha f, hb f, add_zero]
        · intro g w _ hw f
          change GJ.homComp n (f • (g • w.1)) = 0
          rw [← mul_smul]; exact hw (f * g)
      have hy0 := hcomp_zero' ⟨y, hy_K⟩ hmem 1
      rw [one_smul, GJ.homComp_of_mem hy_p, if_pos rfl] at hy0
      exact hy0
    -- Step 2c: For `n = max N₁ (DK + (r₂ + 1) * M0)`, `dehomog r₂` embeds `GJ.piece n` into `A_aff`!
    obtain ⟨N₁, hN₁⟩ := hJ_hilb
    let n₀ := max N₁ (DK + (r₂ + 1) * M0)
    have hde_J : J.map (dehomog r₂).toRingHom = I_aff := by
      rw [show J = H ⊔ Ideal.span {L_α} from rfl, Ideal.map_sup, map_dehomog_homogIdeal, Ideal.map_span,
        Set.image_singleton]
      have hde_Lα : dehomog r₂ L_α = L - MvPolynomial.C α := by simp [L_α, map_sub, map_mul, hde_Lh]
      simp [I_aff, hde_Lα]
    let ψ_emb : GJ.piece n₀ →ₗ[ℂ] A_aff :=
      { toFun := fun y =>
          Ideal.Quotient.liftₐ J (πaff.comp (dehomog r₂)) (fun g hg => by
            change Ideal.Quotient.mk I_aff (dehomog r₂ g) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, ← hde_J]; exact Ideal.mem_map_of_mem _ hg) y.1
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun c y => map_smul _ c y.1 }
    have hψ_inj : Function.Injective ψ_emb := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨y, hy⟩ h0
      apply Subtype.ext
      obtain ⟨g, hg_mem, hg_eq⟩ := Submodule.mem_map.mp hy
      have hg_hom : g.IsHomogeneous n₀ := (MvPolynomial.mem_homogeneousSubmodule n₀ g).mp hg_mem
      have hde_in : dehomog r₂ g ∈ J.map (dehomog r₂).toRingHom := by
        rw [hde_J, ← Ideal.Quotient.eq_zero_iff_mem]
        have h2 : (⟨Ideal.Quotient.mk J g, hg_eq.symm ▸ hy⟩ : GJ.piece n₀) = ⟨y, hy⟩ := Subtype.ext hg_eq
        rw [← h2] at h0
        exact h0
      obtain ⟨h, hhJ, hhg⟩ := (Ideal.mem_map_iff_of_surjective _ (dehomog_surjective r₂)).mp hde_in
      -- Just as in `homogIdeal_map_dehomog_of_isHomog_isPrime`, `(X 0)^M * g ∈ J`!
      let Mdeg := max n₀ h.totalDegree
      have hpow_in : (MvPolynomial.X 0 : S) ^ (Mdeg - n₀) * g ∈ J := by
        have hadd_hp : ∀ p q : MvPolynomial (Fin r₂) ℂ, homogPoly Mdeg (p + q) = homogPoly Mdeg p + homogPoly Mdeg q := by
          intro p q; unfold homogPoly; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by rw [map_add, map_add, mul_add]
        have hsum_hp : ∀ (s : Finset ℕ) (u : ℕ → MvPolynomial (Fin r₂) ℂ),
            homogPoly Mdeg (∑ k ∈ s, u k) = ∑ k ∈ s, homogPoly Mdeg (u k) := by
          intro s u; induction s using Finset.induction with
          | empty => simp [homogPoly]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd_hp, ih]
        have hdeg_g := dehomog_totalDegree_le_of_isHomogeneous hg_hom
        have hlhs : homogPoly Mdeg (dehomog r₂ g) = (MvPolynomial.X 0 : S) ^ (Mdeg - n₀) * g := by
          have h1 : Mdeg = n₀ + (Mdeg - n₀) := by omega
          conv_lhs => rw [h1, homogPoly_add_eq_X_pow_mul hdeg_g, homogPoly_dehomog_eq_self hg_hom]
        rw [← hlhs, ← hhg]
        have hh_sum : dehomog r₂ h = ∑ k ∈ Finset.range (h.totalDegree + 1),
            dehomog r₂ (MvPolynomial.homogeneousComponent k h) := by
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent h]
          rw [map_sum]
        rw [hh_sum, hsum_hp]
        refine J.sum_mem fun k hk => ?_
        have hk_le : k ≤ Mdeg := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (le_max_right _ _)
        have hcomp_hom := MvPolynomial.homogeneousComponent_isHomogeneous k h
        have hdeg_k := dehomog_totalDegree_le_of_isHomogeneous hcomp_hom
        have heq_k : homogPoly Mdeg (dehomog r₂ (MvPolynomial.homogeneousComponent k h)) =
            (MvPolynomial.X 0 : S) ^ (Mdeg - k) * MvPolynomial.homogeneousComponent k h := by
          have h1 : Mdeg = k + (Mdeg - k) := by omega
          conv_lhs => rw [h1, homogPoly_add_eq_X_pow_mul hdeg_k, homogPoly_dehomog_eq_self hcomp_hom]
        rw [heq_k]
        exact J.mul_mem_left _ (hJ_hom h hhJ k)
      have hy_K : y ∈ K_inf := ⟨Mdeg - n₀, by
        rw [← hg_eq]
        change Ideal.Quotient.mk J ((MvPolynomial.X 0 : S) ^ (Mdeg - n₀) * g) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hpow_in⟩
      exact hKinf_zero n₀ (le_max_right _ _) y hy hy_K
    have hle_fin := LinearMap.finrank_le_finrank_of_injective hψ_inj
    have hhilb_eq : Module.finrank ℂ (GJ.piece n₀) = varDeg Q := hN₁ n₀ (le_max_left _ _)
    omega

set_option maxHeartbeats 600000 in
/-- Extend any `m₀ ≤ varDim P` algebraically independent affine polynomials `g₀` on `V(P)`
to a transcendence basis `g : Fin (varDim P) → MvPolynomial (Fin r) ℂ` of affine polynomials
agreeing with `g₀` on the first `m₀` coordinates. -/
lemma exists_affine_trdeg_basis_extending {r m₀ : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
    (hm₀ : m₀ ≤ varDim P) (g₀ : Fin m₀ → MvPolynomial (Fin r) ℂ)
    (hg₀_deg : ∀ i, (g₀ i).totalDegree ≤ 1)
    (hg₀_ind : AlgebraicIndependent ℂ fun i =>
      algebraMap (MvPolynomial (Fin r) ℂ ⧸ P)
        (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)) (Ideal.Quotient.mk P (g₀ i))) :
    ∃ g : Fin (varDim P) → MvPolynomial (Fin r) ℂ,
      (∀ i : Fin m₀, g ⟨i.1, lt_of_lt_of_le i.2 hm₀⟩ = g₀ i) ∧
      (∀ i, (g i).totalDegree ≤ 1) ∧
      AlgebraicIndependent ℂ fun i =>
        algebraMap (MvPolynomial (Fin r) ℂ ⧸ P)
          (FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)) (Ideal.Quotient.mk P (g i)) := by
  classical
  let E_P := FractionRing (MvPolynomial (Fin r) ℂ ⧸ P)
  let toEP : MvPolynomial (Fin r) ℂ →ₐ[ℂ] E_P :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r) ℂ ⧸ P) E_P).comp (Ideal.Quotient.mkₐ ℂ P)
  let d := varDim P
  have hstep : ∀ k : ℕ, (hk : m₀ + k ≤ d) →
      ∃ g : Fin (m₀ + k) → MvPolynomial (Fin r) ℂ,
        (∀ i : Fin m₀, g ⟨i.1, by omega⟩ = g₀ i) ∧
        (∀ i, (g i).totalDegree ≤ 1) ∧
        AlgebraicIndependent ℂ (fun i => toEP (g i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨g₀, fun i => rfl, hg₀_deg, hg₀_ind⟩
    | succ k ih =>
      intro hk
      obtain ⟨g', hg'0, hg'_deg, hg'_ind⟩ := ih (by omega)
      let m := m₀ + k
      let K' := IntermediateField.adjoin ℂ (Set.range fun i : Fin m => toEP (g' i))
      have hex_a : ∃ a : Fin r, ¬ IsAlgebraic K' (toEP (MvPolynomial.X a)) := by
        by_contra hall
        push Not at hall
        have hE_alg : Algebra.IsAlgebraic K' E_P := by
          let S : Set E_P := Set.range fun a : Fin r => toEP (MvPolynomial.X a)
          have htop : IntermediateField.adjoin K' S = ⊤ := by
            rw [eq_top_iff]; intro y _
            obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin r) ℂ ⧸ P) y
            obtain ⟨fu, rfl⟩ := Ideal.Quotient.mk_surjective u
            obtain ⟨fv, rfl⟩ := Ideal.Quotient.mk_surjective v
            have hmem : ∀ f : MvPolynomial (Fin r) ℂ, toEP f ∈ IntermediateField.adjoin K' S := fun f => by
              induction f using MvPolynomial.induction_on with
              | C c =>
                have : toEP (MvPolynomial.C c) = algebraMap K' E_P (algebraMap ℂ K' c) := by
                  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
                rw [this]; exact IntermediateField.algebraMap_mem _ _
              | add p q hp hq => rw [map_add]; exact add_mem hp hq
              | mul_X p a hp => rw [map_mul]; exact mul_mem hp (IntermediateField.subset_adjoin K' S ⟨a, rfl⟩)
            exact div_mem (hmem fu) (hmem fv)
          have : Module.Finite K' (IntermediateField.adjoin K' S) :=
            IntermediateField.finiteDimensional_adjoin fun x hx => by
              obtain ⟨a, rfl⟩ := hx; exact (hall a).isIntegral
          have : Module.Finite K' E_P :=
            Module.Finite.equiv ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
          exact Algebra.IsAlgebraic.of_finite K' E_P
        have htb : IsTranscendenceBasis ℂ (fun i : Fin m => toEP (g' i)) := by
          rw [AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic hg'_ind]
          let R' := Algebra.adjoin ℂ (Set.range fun i : Fin m => toEP (g' i))
          have hK'_frac : ∀ z : K', ∃ a b : R', (b : E_P) ≠ 0 ∧ (z : E_P) = (a : E_P) / (b : E_P) := by
            let Fsub : IntermediateField ℂ E_P :=
              { carrier := {y : E_P | ∃ a b : R', (b : E_P) ≠ 0 ∧ y = (a : E_P) / (b : E_P)}
                add_mem' := by
                  rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
                  exact ⟨a₁ * b₂ + b₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
                    rw [div_add_div _ _ hb₁ hb₂]; simp only [Subalgebra.coe_add, Subalgebra.coe_mul]⟩
                zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
                mul_mem' := by rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩; exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by simp [div_mul_div_comm]⟩
                one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
                algebraMap_mem' := fun c => ⟨algebraMap ℂ R' c, 1, one_ne_zero, by simp⟩
                inv_mem' := by
                  rintro _ ⟨a, b, hb, rfl⟩
                  by_cases ha : (a : E_P) = 0
                  · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
                  · exact ⟨b, a, ha, by simp [inv_div]⟩ }
            have hle : K' ≤ Fsub := IntermediateField.adjoin_le_iff.mpr (by
              rintro _ ⟨i, rfl⟩
              exact ⟨⟨toEP (g' i), Algebra.subset_adjoin ⟨i, rfl⟩⟩, 1, one_ne_zero, by simp⟩)
            intro z; exact hle z.2
          refine ⟨fun y => ?_⟩
          obtain ⟨f, hf_ne, hf_ev⟩ := hE_alg.isAlgebraic y
          choose af bf hbf hfrac using fun j : Fin (f.natDegree + 1) => hK'_frac (f.coeff j.1)
          let D_R : R' := ∏ j : Fin (f.natDegree + 1), bf j
          let f_R : Polynomial R' := ∑ j : Fin (f.natDegree + 1),
            Polynomial.C (af j * ∏ k ∈ Finset.univ.erase j, bf k) * Polynomial.X ^ j.1
          refine ⟨f_R, ?_, ?_⟩
          · intro h0
            let jtop : Fin (f.natDegree + 1) := ⟨f.natDegree, Nat.lt_succ_self _⟩
            have hc := congrArg (fun p => p.coeff f.natDegree) h0
            simp only [f_R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
            rw [Finset.sum_eq_single jtop] at hc
            · rw [if_pos rfl] at hc
              have hval := congrArg Subtype.val hc
              simp only [ZeroMemClass.coe_zero, Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd] at hval
              have hprod_ne : (∏ k ∈ Finset.univ.erase jtop, (bf k : E_P)) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun k _ => hbf k
              have ha0 : (af jtop : E_P) = 0 := (mul_eq_zero.mp hval).resolve_right hprod_ne
              have hlc0 : ((f.coeff f.natDegree : K') : E_P) = 0 := by
                change ((f.coeff jtop.1 : K') : E_P) = 0
                rw [hfrac jtop, ha0, zero_div]
              exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne (Subtype.ext hlc0)
            · intro j _ hne; exact if_neg (fun h => hne (Fin.ext h.symm))
            · intro h; exact absurd (Finset.mem_univ jtop) h
          · simp only [f_R, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
            have hterm : ∀ j : Fin (f.natDegree + 1),
                algebraMap R' E_P (af j) * algebraMap R' E_P (∏ k ∈ Finset.univ.erase j, bf k) * y ^ j.1 =
                (D_R : E_P) * (((f.coeff j.1 : K') : E_P) * y ^ j.1) := fun j => by
              have hprod_eq : algebraMap R' E_P (∏ k ∈ Finset.univ.erase j, bf k) =
                  ∏ k ∈ Finset.univ.erase j, (bf k : E_P) := SubmonoidClass.coe_finsetProd _ _
              rw [hprod_eq]
              change ((af j : E_P) * ∏ k ∈ Finset.univ.erase j, (bf k : E_P)) * y ^ j.1 = _
              rw [hfrac j]
              have hD_split : (D_R : E_P) = (bf j : E_P) * ∏ k ∈ Finset.univ.erase j, (bf k : E_P) := by
                simp only [D_R, SubmonoidClass.coe_finsetProd]
                exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
              rw [hD_split]
              exact mul_prod_eq_mul_div (hbf j)
            rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
            have hsum0 : ∑ j : Fin (f.natDegree + 1), ((f.coeff j.1 : K') : E_P) * y ^ j.1 = 0 := by
              rw [Fin.sum_univ_eq_sum_range (fun j => ((f.coeff j : K') : E_P) * y ^ j)]
              simpa [Polynomial.aeval_eq_sum_range, Algebra.smul_def] using hf_ev
            rw [hsum0, mul_zero]
        have hcard := htb.cardinalMk_eq_trdeg
        rw [trdeg_funcField_eq_varDim P, Cardinal.mk_fintype, Fintype.card_fin] at hcard
        have hmd' : m = d := by exact_mod_cast hcard
        omega
      obtain ⟨a, ha⟩ := hex_a
      refine ⟨Fin.snoc (α := fun _ => MvPolynomial (Fin r) ℂ) g' (MvPolynomial.X a), ?_, ?_, ?_⟩
      · intro i
        have hi : (⟨i.1, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨i.1, by omega⟩ := rfl
        rw [hi, Fin.snoc_castSucc]
        exact hg'0 i
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [MvPolynomial.totalDegree_X]
        · simpa using hg'_deg j
      · rw [algebraicIndependent_iff]
        intro p hp
        let optEq : Option (Fin m) ≃ Fin (m + 1) :=
          { toFun := Option.elim' (Fin.last m) Fin.castSucc
            invFun := Fin.lastCases none some
            left_inv := fun o => by cases o <;> simp
            right_inv := fun i => by refine Fin.lastCases (by simp) (fun j => by simp) i }
        let e' : MvPolynomial (Fin (m + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin m) ℂ) :=
          (MvPolynomial.renameEquiv ℂ optEq.symm).trans (MvPolynomial.optionEquivLeft ℂ (Fin m))
        let evK' : MvPolynomial (Fin m) ℂ →ₐ[ℂ] K' :=
          MvPolynomial.aeval fun j : Fin m => ⟨toEP (g' j), IntermediateField.subset_adjoin ℂ _ ⟨j, rfl⟩⟩
        let q_p : Polynomial K' := (e' p).map evK'.toRingHom
        have hqp_ev : Polynomial.aeval (toEP (MvPolynomial.X a)) q_p = 0 := by
          have hhom : MvPolynomial.aeval (fun i => toEP (Fin.snoc (α := fun _ => MvPolynomial (Fin r) ℂ) g' (MvPolynomial.X a) i)) =
              ((Polynomial.aeval (toEP (MvPolynomial.X a))).restrictScalars ℂ).comp
                ((Polynomial.mapAlgHom evK').comp e'.toAlgHom) := by
            apply MvPolynomial.algHom_ext
            intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', MvPolynomial.aeval_X,
                Fin.snoc_last]
              have he_last : e'.toAlgHom (MvPolynomial.X (Fin.last (m₀ + k))) = Polynomial.X := by
                change e' (MvPolynomial.X (Fin.last m)) = Polynomial.X
                dsimp only [e']
                rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
                have hlast : optEq.symm (Fin.last m) = none := optEq.symm_apply_eq.mpr rfl
                rw [hlast, MvPolynomial.optionEquivLeft_X_none]
              rw [he_last, Polynomial.coe_mapAlgHom, Polynomial.map_X, Polynomial.aeval_X]
            · simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', MvPolynomial.aeval_X,
                Fin.snoc_castSucc]
              have he_cs : e'.toAlgHom (MvPolynomial.X (Fin.castSucc j)) = Polynomial.C (MvPolynomial.X j) := by
                change e' (MvPolynomial.X (Fin.castSucc j)) = Polynomial.C (MvPolynomial.X j)
                dsimp only [e']
                rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
                have hcs : optEq.symm (Fin.castSucc j) = some j := optEq.symm_apply_eq.mpr rfl
                rw [hcs, MvPolynomial.optionEquivLeft_X_some]
              rw [he_cs, Polynomial.coe_mapAlgHom, Polynomial.map_C, Polynomial.aeval_C]
              simp only [evK', RingHom.coe_coe, MvPolynomial.aeval_X]; rfl
          exact (AlgHom.congr_fun hhom p).symm.trans hp
        have hqp0 : q_p = 0 := by by_contra hne; exact ha ⟨q_p, hne, hqp_ev⟩
        apply e'.injective
        rw [map_zero]
        refine Polynomial.ext fun j => ?_
        have hj := congrArg (fun f => f.coeff j) hqp0
        simp only [q_p, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coeff_zero] at hj
        rw [Polynomial.coeff_zero]
        have hval : MvPolynomial.aeval (fun i : Fin m => toEP (g' i)) ((e' p).coeff j) = 0 := by
          have hcomp : (Subalgebra.val _).comp evK' = MvPolynomial.aeval (fun i : Fin m => toEP (g' i)) :=
            MvPolynomial.algHom_ext fun i => by simp [evK']; rfl
          have h1 := congrArg Subtype.val hj
          change ((Subalgebra.val _).comp evK') ((e' p).coeff j) = 0 at h1
          rwa [hcomp] at h1
        exact (algebraicIndependent_iff.mp hg'_ind) _ hval
  obtain ⟨g, hg0, hg_deg, hg_ind⟩ := hstep (d - m₀) (by omega)
  have hlen : m₀ + (d - m₀) = d := Nat.add_sub_cancel' hm₀
  refine ⟨fun i => g (Fin.cast hlen.symm i), ?_, fun i => hg_deg _, ?_⟩
  · intro i; exact hg0 i
  · exact hg_ind.comp (Fin.cast hlen.symm) (Fin.cast_injective _)

set_option maxHeartbeats 1200000 in
/-- **AG3 (Linear Projection onto a Curve):**
If `φ : ℂ^{r₁} → ℂ^{r₂}` is an affine map pulling back a prime `P` to a curve ideal `Q`
(`Q = P.comap φ.pullback`, `varDim Q = 1`), then `varDeg Q ≤ varDeg P`. -/
theorem ag3_linear_projection_curve {r₁ r₂ : ℕ} {P : Ideal (MvPolynomial (Fin r₁) ℂ)} [P.IsPrime]
    (φ : AffineMapC r₁ r₂)
    (Q : Ideal (MvPolynomial (Fin r₂) ℂ))
    (hQ_eq : Q = P.comap φ.pullback.toRingHom)
    (hQ_dim : varDim Q = 1) :
    letI : Q.IsPrime := hQ_eq ▸ Ideal.IsPrime.comap φ.pullback.toRingHom
    varDeg Q ≤ varDeg P := by
  classical
  have : Q.IsPrime := hQ_eq ▸ Ideal.IsPrime.comap φ.pullback.toRingHom
  obtain ⟨c, _, hc_inf, hL_nonconst, hL_trans⟩ := ag3_choose_good_linear (Q := Q) hQ_dim
  let L : MvPolynomial (Fin r₂) ℂ := ∑ j : Fin r₂, MvPolynomial.C (c j) * MvPolynomial.X j
  have hL_deg : L.totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_X]
  let E_Q := FractionRing (MvPolynomial (Fin r₂) ℂ ⧸ Q)
  let toEQ : MvPolynomial (Fin r₂) ℂ →ₐ[ℂ] E_Q :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r₂) ℂ ⧸ Q) E_Q).comp (Ideal.Quotient.mkₐ ℂ Q)
  let K_Q := IntermediateField.adjoin ℂ (Set.range fun _ : Fin 1 => toEQ L)
  have hQ_fin : Module.Finite K_Q E_Q := by
    have htr : Algebra.trdeg ℂ E_Q = ((1 : ℕ) : Cardinal) := by rw [trdeg_funcField_eq_varDim Q, hQ_dim]
    have halg := isAlgebraic_adjoin_of_trdeg_eq htr hL_trans
    let S : Set E_Q := Set.range fun a : Fin r₂ => toEQ (MvPolynomial.X a)
    have htop : IntermediateField.adjoin K_Q S = ⊤ := by
      rw [eq_top_iff]; intro y _
      obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin r₂) ℂ ⧸ Q) y
      obtain ⟨fu, rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨fv, rfl⟩ := Ideal.Quotient.mk_surjective v
      have hmem : ∀ f : MvPolynomial (Fin r₂) ℂ, toEQ f ∈ IntermediateField.adjoin K_Q S := fun f => by
        induction f using MvPolynomial.induction_on with
        | C c =>
          have : toEQ (MvPolynomial.C c) = algebraMap K_Q E_Q (algebraMap ℂ K_Q c) := by
            rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
          rw [this]; exact IntermediateField.algebraMap_mem _ _
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | mul_X p a hp => rw [map_mul]; exact mul_mem hp (IntermediateField.subset_adjoin K_Q S ⟨a, rfl⟩)
      exact div_mem (hmem fu) (hmem fv)
    have : Module.Finite K_Q (IntermediateField.adjoin K_Q S) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => (halg x).isIntegral
    exact Module.Finite.equiv ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
  have : Module.Finite K_Q E_Q := hQ_fin
  have : Algebra.IsAlgebraic K_Q E_Q := Algebra.IsAlgebraic.of_finite K_Q E_Q
  let k := Module.finrank K_Q E_Q
  obtain ⟨α, hfin_Aaff, hfinrank_Aaff⟩ := ag3_exists_alpha_finrank_le (Q := Q) L hL_trans hQ_fin
  have hvarDeg_le_k : varDeg Q ≤ k :=
    le_trans (ag3_varDeg_le_finrank_quot hQ_dim c hc_inf hL_nonconst α hfin_Aaff) hfinrank_Aaff
  -- Step 3: Embed `E_Q ↪ E_P`, extend `φ.pullback L` to a transcendence basis of `E_P`, and apply AG4!
  let E_P := FractionRing (MvPolynomial (Fin r₁) ℂ ⧸ P)
  let toEP : MvPolynomial (Fin r₁) ℂ →ₐ[ℂ] E_P :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r₁) ℂ ⧸ P) E_P).comp (Ideal.Quotient.mkₐ ℂ P)
  let qToP : (MvPolynomial (Fin r₂) ℂ ⧸ Q) →ₐ[ℂ] (MvPolynomial (Fin r₁) ℂ ⧸ P) :=
    Ideal.Quotient.liftₐ Q ((Ideal.Quotient.mkₐ ℂ P).comp φ.pullback) fun f hf => by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [hQ_eq] at hf; exact hf
  have hqToP_inj : Function.Injective qToP := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, hQ_eq]
    change φ.pullback f ∈ P
    change Ideal.Quotient.mk P (φ.pullback f) = 0 at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hg_inj : Function.Injective ((IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r₁) ℂ ⧸ P) E_P).comp qToP) :=
    fun x y h => hqToP_inj (IsFractionRing.injective (MvPolynomial (Fin r₁) ℂ ⧸ P) E_P h)
  let ι_φ : E_Q →ₐ[ℂ] E_P :=
    IsFractionRing.liftAlgHom (R := ℂ) (A := MvPolynomial (Fin r₂) ℂ ⧸ Q) (K := E_Q) hg_inj
  have hι_inj : Function.Injective ι_φ := ι_φ.toRingHom.injective
  have hι_toE : ∀ f : MvPolynomial (Fin r₂) ℂ, ι_φ (toEQ f) = toEP (φ.pullback f) := fun f => by
    change IsFractionRing.liftAlgHom hg_inj (algebraMap (MvPolynomial (Fin r₂) ℂ ⧸ Q) E_Q (Ideal.Quotient.mk Q f)) = _
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  let d := varDim P
  have hd1 : 1 ≤ d := by
    have h1 := trdeg_le_of_injective ι_φ hι_inj
    rw [trdeg_funcField_eq_varDim Q, trdeg_funcField_eq_varDim P, hQ_dim] at h1
    exact_mod_cast h1
  -- Extend `g₀ := φ.pullback L` to `d` algebraically independent affine polynomials `g : Fin d → ℂ[X]`!
  have hgL_ind : AlgebraicIndependent ℂ (fun _ : Fin 1 => toEP (φ.pullback L)) := by
    have hcomp : (fun _ : Fin 1 => toEP (φ.pullback L)) = ι_φ ∘ (fun _ : Fin 1 => toEQ L) := by
      ext i; exact (hι_toE L).symm
    rw [hcomp]
    exact hL_trans.map' (f := ι_φ) hι_inj
  obtain ⟨g, hg0_all, hg_deg, hg_ind⟩ :=
    exists_affine_trdeg_basis_extending (P := P) hd1 (fun _ : Fin 1 => φ.pullback L)
      (fun _ => le_trans (φ.totalDegree_pullback_le L) hL_deg) hgL_ind
  have hg0 : g ⟨0, by omega⟩ = φ.pullback L := hg0_all ⟨0, Nat.zero_lt_one⟩
  let K_P := IntermediateField.adjoin ℂ (Set.range fun i : Fin d => toEP (g i))
  obtain ⟨hP_fin, hP_deg⟩ := ag4_field_degree_le (P := P) g hg_deg hg_ind
  have : Module.Finite K_P E_P := hP_fin
  -- Show `k = finrank K_Q E_Q ≤ finrank K_P E_P` by proving a `K_Q`-basis `b` of `E_Q` maps to `K_P`-lin. indep. elements!
  let basQ : Module.Basis (Fin k) K_Q E_Q := Module.finBasisOfFinrankEq K_Q E_Q rfl
  have hli : LinearIndependent K_P (fun m : Fin k => ι_φ (basQ m)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    obtain ⟨m₀, hm₀⟩ := hnot
    -- Clear denominators of `c m ∈ K_P` in `B := MvPolynomial (Fin d) ℂ`:
    let B := MvPolynomial (Fin d) ℂ
    let ψP : B →ₐ[ℂ] E_P := MvPolynomial.aeval fun i : Fin d => toEP (g i)
    have hψP_inj : Function.Injective ψP := algebraicIndependent_iff_injective_aeval.mp hg_ind
    have hKP_frac : ∀ z : K_P, ∃ u v : B, v ≠ 0 ∧ (z : E_P) = ψP u / ψP v := by
      let Fsub : IntermediateField ℂ E_P :=
        { carrier := {y : E_P | ∃ u v : B, v ≠ 0 ∧ y = ψP u / ψP v}
          add_mem' := by
            rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
            have h1 : ψP v₁ ≠ 0 := (map_ne_zero_iff _ hψP_inj).mpr hv₁
            have h2 : ψP v₂ ≠ 0 := (map_ne_zero_iff _ hψP_inj).mpr hv₂
            exact ⟨u₁ * v₂ + v₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, by
              rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]⟩
          zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
          mul_mem' := by rintro _ _ ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩; exact ⟨u₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, by simp [div_mul_div_comm]⟩
          one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
          algebraMap_mem' := fun a => ⟨MvPolynomial.C a, 1, one_ne_zero, by
            dsimp [ψP]; rw [MvPolynomial.aeval_C, map_one, div_one]⟩
          inv_mem' := by
            rintro _ ⟨u, v, hv, rfl⟩
            by_cases hu : u = 0
            · exact ⟨0, 1, one_ne_zero, by simp [hu]⟩
            · exact ⟨v, u, hu, by simp [inv_div]⟩ }
      have hle : K_P ≤ Fsub := IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, 1, one_ne_zero, by
          dsimp [ψP]; rw [MvPolynomial.aeval_X, map_one, div_one]⟩)
      intro z; exact hle z.2
    choose uC vC hvC hfracC using fun m : Fin k => hKP_frac (c m)
    let p_m (m : Fin k) : B := uC m * ∏ j ∈ Finset.univ.erase m, vC j
    have hpm_ne : p_m m₀ ≠ 0 := by
      have hu0 : uC m₀ ≠ 0 := fun hu => hm₀ (Subtype.ext (by rw [hfracC m₀, hu, map_zero, zero_div]; rfl))
      exact mul_ne_zero hu0 (Finset.prod_ne_zero_iff.mpr fun j _ => hvC j)
    have hsum_pm : ∑ m : Fin k, ψP (p_m m) * ι_φ (basQ m) = 0 := by
      let Dprod : B := ∏ j : Fin k, vC j
      have hmul : ψP Dprod * ∑ m : Fin k, ((c m : K_P) : E_P) * ι_φ (basQ m) = 0 := by
        have h1 : ∑ m : Fin k, ((c m : K_P) : E_P) * ι_φ (basQ m) = 0 := by
          rw [← hc]
          refine Finset.sum_congr rfl fun m _ =>
            (Algebra.smul_def (R := K_P) (A := E_P) (c m) (ι_φ (basQ m))).symm
        rw [h1, mul_zero]
      rw [Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hfracC m]
      have hD_split : ψP Dprod = ψP (vC m) * ∏ j ∈ Finset.univ.erase m, ψP (vC j) := by
        dsimp only [Dprod]; rw [map_prod]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ m)).symm
      dsimp only [p_m]
      rw [map_mul, map_prod, hD_split]
      have hvm : ψP (vC m) ≠ 0 := (map_ne_zero_iff _ hψP_inj).mpr (hvC m)
      exact mul_prod_eq_mul_div hvm
    let tailU : Fin (d - 1) → E_P := fun j => toEP (g ⟨j.1 + 1, by omega⟩)
    -- `tailU` is algebraically independent over `F₀ := ℂ(toEP (g 0)) = ι_φ(K_Q)`, hence over `L₀ := ι_φ(E_Q)`!
    let F₀ : IntermediateField ℂ E_P := IntermediateField.adjoin ℂ {toEP (g ⟨0, by omega⟩)}
    let L₀ : IntermediateField ℂ E_P := ι_φ.fieldRange
    have hF₀_le_L₀ : F₀ ≤ L₀ := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ rfl
      refine ⟨toEQ L, ?_⟩
      change ι_φ (toEQ L) = toEP (g ⟨0, by omega⟩)
      rw [hι_toE L, ← hg0])
    have hF₀_alg_L₀ : ∀ y : L₀, IsAlgebraic F₀ (y : E_P) := by
      intro y
      obtain ⟨z, hz⟩ := y.2
      obtain ⟨f, hf_ne, hf_ev⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K_Q) z
      have hKQ_in_F₀ : ∀ w : K_Q, ι_φ (w : E_Q) ∈ F₀ := by
        let Fpre : IntermediateField ℂ E_Q :=
          { carrier := {x : E_Q | ι_φ x ∈ F₀}
            add_mem' := fun {a b} ha hb => by
              simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact F₀.add_mem ha hb
            zero_mem' := by simp [F₀.zero_mem]
            mul_mem' := fun {a b} ha hb => by
              simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; exact F₀.mul_mem ha hb
            one_mem' := by simp [F₀.one_mem]
            algebraMap_mem' := fun c => by
              simp only [Set.mem_ofPred_eq, AlgHom.commutes]; exact F₀.algebraMap_mem c
            inv_mem' := fun {a} ha => by
              simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; exact F₀.inv_mem ha }
        have hle : K_Q ≤ Fpre := IntermediateField.adjoin_le_iff.mpr (by
          rintro _ ⟨_, rfl⟩
          change ι_φ (toEQ L) ∈ F₀
          rw [hι_toE L, ← hg0]
          exact IntermediateField.subset_adjoin ℂ _ rfl)
        intro w; exact hle w.2
      let mapKF : K_Q →+* F₀ :=
        { toFun := fun w => ⟨ι_φ w.1, hKQ_in_F₀ w⟩
          map_one' := Subtype.ext (by simp)
          map_mul' := fun _ _ => Subtype.ext (map_mul ι_φ _ _)
          map_zero' := Subtype.ext (by simp)
          map_add' := fun _ _ => Subtype.ext (map_add ι_φ _ _) }
      have hmapKF_inj : Function.Injective mapKF := fun a b h =>
        Subtype.ext (hι_inj (congrArg Subtype.val h))
      refine ⟨f.map mapKF, (Polynomial.map_ne_zero_iff hmapKF_inj).mpr hf_ne, ?_⟩
      have h1 := congrArg ι_φ hf_ev
      rw [map_zero, Polynomial.aeval_eq_sum_range, map_sum] at h1
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, ← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow, ← hz]
      rfl
    have htail_ind_F₀ : AlgebraicIndependent F₀ tailU := by
      let a : Fin d := ⟨0, hd1⟩
      let y : Fin d → E_P := fun i => toEP (g i)
      let t : Set (Fin d) := {a}ᶜ
      have hdis : Disjoint ({a} : Set (Fin d)) t := disjoint_compl_right
      have hind := (show AlgebraicIndependent ℂ y from hg_ind).adjoin_of_disjoint hdis
      rw [Set.image_singleton] at hind
      let j : Fin (d - 1) → t := fun b => ⟨⟨b.1 + 1, by omega⟩, by
        change (⟨b.1 + 1, _⟩ : Fin d) ≠ a
        intro he
        have := congrArg Fin.val he
        simp [a] at this⟩
      have hj : Function.Injective j := by
        intro u v huv
        have h := congrArg (fun z : t => z.val.val) huv
        exact Fin.ext (Nat.succ.inj h)
      have h' : AlgebraicIndependent (Algebra.adjoin ℂ ({y a} : Set E_P)) tailU :=
        hind.comp j hj
      open scoped IntermediateField.algebraAdjoinAdjoin in
        exact h'.extendScalars (IntermediateField.adjoin ℂ ({y a} : Set E_P))
    have htail_ind_L₀ : AlgebraicIndependent L₀ tailU :=
      algebraicIndependent_of_intermediate_alg F₀ L₀ hF₀_le_L₀ hF₀_alg_L₀ htail_ind_F₀
    -- Write `∑ m, ψP (p_m m) * ι_φ (basQ m) = 0` as a polynomial in `tailU` with coefficients in `L₀`!
    let tailPart (μ : Fin d →₀ ℕ) : Fin (d - 1) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun j => μ ⟨j.1 + 1, by omega⟩
    let S_tail : Finset (Fin (d - 1) →₀ ℕ) :=
      Finset.univ.biUnion fun m : Fin k => (p_m m).support.image tailPart
    let q_tail (m : Fin k) (e : Fin (d - 1) →₀ ℕ) : Polynomial ℂ :=
      ∑ μ ∈ (p_m m).support.filter (fun μ => tailPart μ = e),
        Polynomial.C (MvPolynomial.coeff μ (p_m m)) * Polynomial.X ^ (μ ⟨0, by omega⟩)
    let c_L0 (e : Fin (d - 1) →₀ ℕ) : L₀ :=
      ∑ m : Fin k, ⟨ι_φ (Polynomial.aeval (toEQ L) (q_tail m e) * basQ m), ⟨_, rfl⟩⟩
    let P_L0 : MvPolynomial (Fin (d - 1)) L₀ := ∑ e ∈ S_tail, MvPolynomial.monomial e (c_L0 e)
    have hPL0_ev : MvPolynomial.aeval tailU P_L0 = 0 := by
      rw [← hsum_pm]
      have hc : ∀ e, algebraMap L₀ E_P (c_L0 e) =
          ∑ m : Fin k, ι_φ (Polynomial.aeval (toEQ L) (q_tail m e) * basQ m) := by
        intro e
        dsimp only [c_L0]
        rw [map_sum]
        rfl
      simp only [P_L0, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        hc]
      have distrib : ∀ e : Fin (d - 1) →₀ ℕ, (∑ m : Fin k, ι_φ (Polynomial.aeval (toEQ L) (q_tail m e) * basQ m)) * (∏ i, tailU i ^ e i) = ∑ m : Fin k, ι_φ (Polynomial.aeval (toEQ L) (q_tail m e) * basQ m) * (∏ i, tailU i ^ e i) := fun e => Finset.sum_mul _ _ _
      rw [Finset.sum_congr rfl (fun x _ => distrib x)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      conv_rhs => rw [MvPolynomial.as_sum (p_m m), map_sum, Finset.sum_mul]
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := (p_m m).support) (g := tailPart) (t := S_tail)
        (fun μ hμ => Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_image_of_mem _ hμ⟩)
        (fun μ => ψP (MvPolynomial.monomial μ (MvPolynomial.coeff μ (p_m m))) * ι_φ (basQ m))).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [q_tail]
      rw [map_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [map_mul ι_φ, map_mul (Polynomial.aeval _), Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, map_mul ι_φ, map_pow, hι_toE L, ← hg0]
      have htail_eq : tailPart μ = e := (Finset.mem_filter.mp hμ).2
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      simp only [map_pow]
      have hprod_split : ∏ i : Fin d, ψP (MvPolynomial.X i) ^ μ i =
          toEP (g ⟨0, by omega⟩) ^ μ ⟨0, by omega⟩ * ∏ j : Fin (d - 1), tailU j ^ e j := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
        congr 1
        · dsimp only [ψP]; rw [MvPolynomial.aeval_X]
        · refine Finset.prod_bij (fun i hi => ⟨i.1 - 1, by
              have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
              have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
              omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ h₁ i₂ h₂ h => by
              have h1 : i₁.1 ≠ 0 := fun hz => (Finset.mem_erase.mp h₁).1 (Fin.ext hz)
              have h2 : i₂.1 ≠ 0 := fun hz => (Finset.mem_erase.mp h₂).1 (Fin.ext hz)
              have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
            (fun j _ => ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
              Fin.ext (by dsimp)⟩)
            (fun i hi => by
              have hi0 : i.1 ≠ 0 := fun hz => (Finset.mem_erase.mp hi).1 (Fin.ext hz)
              have he_j : e ⟨i.1 - 1, by omega⟩ = μ i := by
                rw [← htail_eq]; simp [tailPart, show (⟨i.1 - 1 + 1, by omega⟩ : Fin d) = i from Fin.ext (by dsimp; omega)]
              have hg_j : tailU ⟨i.1 - 1, by omega⟩ = toEP (g i) := by
                simp [tailU, show (⟨i.1 - 1 + 1, by omega⟩ : Fin d) = i from Fin.ext (by dsimp; omega)]
              dsimp only [ψP]; rw [MvPolynomial.aeval_X, he_j, hg_j])
      rw [hprod_split]
      dsimp only [ψP]
      rw [MvPolynomial.aeval_C, AlgHom.commutes]
      exact ring_mul_reorder4 _ _ _ _
    have hPL0_zero : P_L0 = 0 := (algebraicIndependent_iff.mp htail_ind_L₀) P_L0 hPL0_ev
    -- Pick `μ₀ ∈ (p_m m₀).support`, let `e₀ := tailPart μ₀`: then `q_tail m₀ e₀ ≠ 0`, so `c_L0 e₀ ≠ 0`, contradicting `P_L0 = 0`!
    obtain ⟨μ₀, hμ₀⟩ := MvPolynomial.support_nonempty.mpr hpm_ne
    let e₀ := tailPart μ₀
    have he₀_mem : e₀ ∈ S_tail := Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_univ _, Finset.mem_image_of_mem _ hμ₀⟩
    have hc_e₀ : c_L0 e₀ = 0 := by
      have h := congrArg (MvPolynomial.coeff e₀) hPL0_zero
      rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at h
      simp_rw [MvPolynomial.coeff_monomial] at h
      rwa [Finset.sum_ite_eq' S_tail e₀, if_pos he₀_mem] at h
    have hlin_Q : ∑ m : Fin k, (⟨Polynomial.aeval (toEQ L) (q_tail m e₀), by
        induction (q_tail m e₀) using Polynomial.induction_on with
        | C a => rw [Polynomial.aeval_C]; exact K_Q.algebraMap_mem a
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | monomial n a _ =>
          rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          exact mul_mem (K_Q.algebraMap_mem a) (pow_mem (IntermediateField.subset_adjoin ℂ (Set.range fun _ : Fin 1 => toEQ L) ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩) (n + 1))⟩ : K_Q) • basQ m = 0 := by
      apply hι_inj
      rw [map_zero, map_sum]
      have hval := congrArg Subtype.val hc_e₀
      rw [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum] at hval
      simpa [Algebra.smul_def, map_mul] using hval
    have hqm0_ev : Polynomial.aeval (toEQ L) (q_tail m₀ e₀) = 0 := by
      have h0 := Fintype.linearIndependent_iff.mp basQ.linearIndependent _ hlin_Q m₀
      exact congrArg Subtype.val h0
    have hqm0_zero : q_tail m₀ e₀ = 0 := by
      let fromP : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := Polynomial.aeval (MvPolynomial.X 0)
      have hcomp : (MvPolynomial.aeval (fun _ : Fin 1 => toEQ L)).comp fromP = Polynomial.aeval (toEQ L) :=
        Polynomial.algHom_ext (by simp [fromP])
      have h0 := (algebraicIndependent_iff.mp hL_trans) (fromP (q_tail m₀ e₀))
        ((AlgHom.congr_fun hcomp _).trans hqm0_ev)
      have hto : (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))).comp fromP = AlgHom.id ℂ _ :=
        Polynomial.algHom_ext (by simp [fromP])
      have := congrArg (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))) h0
      rwa [← AlgHom.comp_apply, hto, map_zero] at this
    have hcoeff_μ0 := congrArg (fun f : Polynomial ℂ => f.coeff (μ₀ ⟨0, by omega⟩)) hqm0_zero
    simp only [q_tail, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff_μ0
    rw [Finset.sum_eq_single μ₀] at hcoeff_μ0
    · rw [if_pos rfl] at hcoeff_μ0
      exact MvPolynomial.mem_support_iff.mp hμ₀ hcoeff_μ0
    · intro μ hμ hne
      have htail := (Finset.mem_filter.mp hμ).2
      rw [if_neg]
      intro h0_eq
      apply hne
      ext i
      by_cases hi : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi_eq, h0_eq]
      · have hj := congrArg (fun u : Fin (d - 1) →₀ ℕ => u ⟨i.1 - 1, by omega⟩) htail
        simp only [e₀, tailPart, Finsupp.equivFunOnFinite_symm_apply_apply,
          show (⟨i.1 - 1 + 1, by omega⟩ : Fin d) = i from Fin.ext (by dsimp; omega)] at hj
        exact hj
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_filter.mpr ⟨hμ₀, rfl⟩
  have hk_le : k ≤ Module.finrank K_P E_P := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  exact le_trans hvarDeg_le_k (le_trans hk_le hP_deg)

end DegreeAndBezout

end Research410.CP238
