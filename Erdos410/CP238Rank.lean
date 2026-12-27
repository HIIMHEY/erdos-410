module

public import Mathlib
public import Erdos410.CP238Transfers

@[expose] public section

/-!
# CP238 §3 (Part 1): Real-variable Taylor dimension bound for matching rough words

Formalizes the analytic rank theorem of Section 3 of `SUPERPOLYNOMIAL.md`:
- Smooth backward transfer map `g_e(x) = x + ρ_e(x)` and its `C^∞` inverse on `(0, ∞)`.
- Uniform `O_{b, k}(1 / X)` bounds on all derivatives `iteratedDeriv k (ρ_e) x` near rough masses.
- Inductive Leibniz-rule bounds `‖h_t^(k)(τ)‖_1 = O_{b, k}(‖u‖_1^k)` uniformly over word lengths
  `L ≤ X^(1/8)`, and polynomiality of the `τ = 0` Taylor terms via `iteratedFDeriv`.
- Multilinear determinant bound for `2M × 2M` minors of `Q + E` with `rank Q ≤ M`.
- Integral minor vanishing ⇒ rational affine span of all prime coordinates has dimension `< 2M = R₀`.
-/

namespace Research410.CP238

open scoped Matrix

/-! ### Part 1: Multilinear Determinant Bound and Rational Affine Basis Extraction -/

/-- Expand `det (Q + E)` over subsets `S : Finset (Fin n)` picking column `j` from `Q` if `j ∈ S`
and from `E` if `j ∉ S`. -/
lemma det_add_eq_sum_subsets {n : ℕ} (Q E : Matrix (Fin n) (Fin n) ℝ) :
    (Q + E).det =
      ∑ S : Finset (Fin n),
        (Matrix.of fun i j : Fin n => if j ∈ S then Q i j else E i j).det := by
  -- Prove by induction on the number `k` of columns already split, starting from `k = 0`.
  have hgen : ∀ (k : ℕ) (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ),
      (Matrix.of fun i j : Fin n => if j.1 < k then Q i j + E i j else A i j).det =
      ∑ S ∈ (Finset.univ.filter fun j : Fin n => j.1 < k).powerset,
        (Matrix.of fun i j : Fin n =>
          if j.1 < k then (if j ∈ S then Q i j else E i j) else A i j).det := by
    intro k
    induction k with
    | zero =>
      intro _ A
      have hfilt : (Finset.univ.filter fun j : Fin n => j.1 < 0) = ∅ := by ext j; simp
      rw [hfilt, Finset.powerset_empty, Finset.sum_singleton]
      apply congrArg Matrix.det
      ext i j; simp only [Matrix.of_apply, Nat.not_lt_zero, ↓reduceIte]
    | succ k ih =>
      intro hk A
      let jk : Fin n := ⟨k, by omega⟩
      let M_Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
        if j.1 < k then Q i j + E i j else if j = jk then Q i j else A i j
      let M_E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
        if j.1 < k then Q i j + E i j else if j = jk then E i j else A i j
      have hsplit : (Matrix.of fun i j : Fin n => if j.1 < k + 1 then Q i j + E i j else A i j).det =
          M_Q.det + M_E.det := by
        have hupd : (Matrix.of fun i j : Fin n => if j.1 < k + 1 then Q i j + E i j else A i j) =
            M_Q.updateCol jk ((fun i => Q i jk) + (fun i => E i jk)) := by
          ext i j
          by_cases hj : j = jk
          · subst hj; simp [Matrix.updateCol_self, jk]
          · have hjne : j.1 ≠ k := fun h => hj (Fin.ext h)
            simp only [Matrix.of_apply, Matrix.updateCol_ne hj, M_Q]
            have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
            simp [hiff, hj]
        have hQ : M_Q.updateCol jk (fun i => Q i jk) = M_Q := by
          ext i j
          by_cases hj : j = jk
          · subst hj; simp [Matrix.updateCol_self, M_Q, jk]
          · simp [Matrix.updateCol_ne hj]
        have hE : M_Q.updateCol jk (fun i => E i jk) = M_E := by
          ext i j
          by_cases hj : j = jk
          · subst hj; simp [Matrix.updateCol_self, M_E, jk]
          · simp [M_Q, M_E, hj]
        rw [hupd, Matrix.det_updateCol_add, hQ, hE]
      rw [hsplit]
      have h1 := ih (by omega) (Matrix.of fun i j => if j = jk then Q i j else A i j)
      have h2 := ih (by omega) (Matrix.of fun i j => if j = jk then E i j else A i j)
      change (Matrix.of fun i j => if j.1 < k then Q i j + E i j else
        (Matrix.of fun i j => if j = jk then Q i j else A i j) i j).det +
        (Matrix.of fun i j => if j.1 < k then Q i j + E i j else
        (Matrix.of fun i j => if j = jk then E i j else A i j) i j).det = _
      rw [h1, h2]
      let Ik : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.1 < k
      let Ik1 : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.1 < k + 1
      have hIk1 : Ik1 = insert jk Ik := by
        ext j
        simp only [Ik, Ik1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          by_cases heq : j.1 = k
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | h)
          · dsimp [jk]; omega
          · omega
      have hjk_not : jk ∉ Ik := by simp [Ik, jk]
      have hpow_split : Ik1.powerset = Ik.powerset.image (insert jk) ∪ Ik.powerset := by
        rw [hIk1, Finset.powerset_insert, Finset.union_comm]
      have hdisj : Disjoint (Ik.powerset.image (insert jk)) Ik.powerset := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h1
        have hsub := Finset.mem_powerset.mp h2
        exact hjk_not (hsub (Finset.mem_insert_self jk T))
      change (∑ S ∈ Ik.powerset, _) + (∑ S ∈ Ik.powerset, _) = ∑ S ∈ Ik1.powerset, _
      rw [hpow_split, Finset.sum_union hdisj, Finset.sum_image]
      · congr 1
        · refine Finset.sum_congr rfl fun S hS => ?_
          congr 1; ext i j
          simp only [Matrix.of_apply]
          have hSsub := Finset.mem_powerset.mp hS
          by_cases hjk_eq : j = jk
          · subst hjk_eq; simp [jk]
          · have hjne : j.1 ≠ k := fun h => hjk_eq (Fin.ext h)
            by_cases hlt : j.1 < k
            · have hlt1 : j.1 < k + 1 := by omega
              simp [hlt, hlt1, hjk_eq]
            · have hlt1 : ¬ (j.1 < k + 1) := by omega
              simp [hlt, hlt1, hjk_eq]
        · refine Finset.sum_congr rfl fun S hS => ?_
          congr 1; ext i j
          simp only [Matrix.of_apply]
          have hSsub := Finset.mem_powerset.mp hS
          by_cases hjk_eq : j = jk
          · subst hjk_eq
            have hnotS : jk ∉ S := fun h => hjk_not (hSsub h)
            simp [jk, hnotS]
          · have hjne : j.1 ≠ k := fun h => hjk_eq (Fin.ext h)
            by_cases hlt : j.1 < k
            · have hlt1 : j.1 < k + 1 := by omega
              simp [hlt, hlt1]
            · have hlt1 : ¬ (j.1 < k + 1) := by omega
              simp [hlt, hlt1, hjk_eq]
      · intro S₁ h₁ S₂ h₂ heq
        have hnot1 : jk ∉ S₁ := fun h => hjk_not (Finset.mem_powerset.mp h₁ h)
        have hnot2 : jk ∉ S₂ := fun h => hjk_not (Finset.mem_powerset.mp h₂ h)
        have h1' := congrArg (fun T => Finset.erase T jk) heq
        simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using h1'
  have hres := hgen n le_rfl 0
  have huniv : (Finset.univ.filter fun j : Fin n => j.1 < n) = Finset.univ := by
    ext j; simp
  rw [huniv] at hres
  have hlhs : (Matrix.of fun i j : Fin n => if j.1 < n then Q i j + E i j else (0 : Matrix (Fin n) (Fin n) ℝ) i j) = Q + E := by
    ext i j; simp
  rw [hlhs] at hres
  rw [hres]
  refine Finset.sum_congr (by ext S; simp) fun S _ => ?_
  congr 1; ext i j; simp

/-- If `Q = L * R` has inner dimension `M`, then any `2M × 2M` matrix whose columns are
chosen from `Q` (on `S`) and `E` (outside `S`) has determinant `0` whenever `M < S.card`. -/
lemma det_eq_zero_of_rank_lt {M : ℕ} (L : Matrix (Fin (2 * M)) (Fin M) ℝ)
    (R : Matrix (Fin M) (Fin (2 * M)) ℝ) (E : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
    (S : Finset (Fin (2 * M))) (hS : M < S.card) :
    (Matrix.of fun i j : Fin (2 * M) => if j ∈ S then (L * R) i j else E i j).det = 0 := by
  -- The `S.card` column vectors `(R · j)_{j ∈ S}` in `Fin M → ℝ` are linearly dependent since `M < S.card`!
  let colR : S → (Fin M → ℝ) := fun j k => R k j.1
  have hcard : Module.finrank ℝ (Fin M → ℝ) < Fintype.card S := by
    rw [Module.finrank_pi, Fintype.card_coe]; simpa using hS
  have hdep : ¬ LinearIndependent ℝ colR := fun hli =>
    not_le_of_gt hcard hli.fintype_card_le_finrank
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc_sum, ⟨j₀, hj₀⟩⟩ := hdep
  -- Lift `c` to `v : Fin (2*M) → ℝ` supported on `S` with `v j₀ ≠ 0`, and check `(M_S *ᵥ v) = 0`!
  let M_S : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
    Matrix.of fun i j => if j ∈ S then (L * R) i j else E i j
  let v : Fin (2 * M) → ℝ := fun j => if hj : j ∈ S then c ⟨j, hj⟩ else 0
  have hv_ne : v ≠ 0 := fun h => by
    have := congrFun h j₀.1
    simp [v, j₀.2] at this
    exact hj₀ this
  have hmul_zero : M_S *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M_S, Matrix.of_apply, v]
    have h1 : ∑ j : Fin (2 * M), (if j ∈ S then (L * R) i j else E i j) *
        (if hj : j ∈ S then c ⟨j, hj⟩ else 0) =
        ∑ j : S, (L * R) i j.1 * c j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * M) => j ∈ S)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * M) => j ∉ S),
          (if j ∈ S then (L * R) i j else E i j) * (if hj : j ∈ S then c ⟨j, hj⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnot : j ∉ S := (Finset.mem_filter.mp hj).2
        simp [hnot]
      rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun j _ => by simp [j.2]
    rw [h1]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : ∑ j : S, L i k * R k j.1 * c j = L i k * ∑ j : S, c j * R k j.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hk]
    have hcsum_k := congrFun hc_sum k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, colR] at hcsum_k
    rw [hcsum_k, mul_zero]
  by_contra hdet
  have hinv := Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det M_S |>.mpr (Ne.isUnit hdet))
  exact hv_ne (hinv (by rw [hmul_zero, Matrix.mulVec_zero]))

/-- **Multilinear determinant bound (§3):**
If `Q = L * R` has rank `≤ M`, entries of `Q` are bounded by `A ≥ 1`, and entries of `E`
are bounded by `ε ∈ [0, 1]`, then `|(Q + E).det| ≤ (4 * A)^M * (2*M)! * ε^M`. -/
theorem det_add_bound_of_rank_le {M : ℕ} (L : Matrix (Fin (2 * M)) (Fin M) ℝ)
    (R : Matrix (Fin M) (Fin (2 * M)) ℝ) (E : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
    {A ε : ℝ} (hA : 1 ≤ A) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hQ : ∀ i j, |(L * R) i j| ≤ A) (hE : ∀ i j, |E i j| ≤ ε) :
    |(L * R + E).det| ≤ (2 : ℝ) ^ (2 * M) * ((2 * M).factorial : ℝ) * A ^ M * ε ^ M := by
  rw [det_add_eq_sum_subsets]
  calc
    |∑ S : Finset (Fin (2 * M)),
        (Matrix.of fun i j => if j ∈ S then (L * R) i j else E i j).det|
        ≤ ∑ S : Finset (Fin (2 * M)),
            |(Matrix.of fun i j => if j ∈ S then (L * R) i j else E i j).det| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : Finset (Fin (2 * M)), (((2 * M).factorial : ℝ) * A ^ M * ε ^ M) := by
          refine Finset.sum_le_sum fun S _ => ?_
          by_cases hS : M < S.card
          · rw [det_eq_zero_of_rank_lt L R E S hS, abs_zero]
            positivity
          · push Not at hS
            let M_S : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
              Matrix.of fun i j => if j ∈ S then (L * R) i j else E i j
            rw [Matrix.det_apply']
            calc
              |∑ σ : Equiv.Perm (Fin (2 * M)), (Equiv.Perm.sign σ : ℝ) * ∏ i, M_S (σ i) i|
                  ≤ ∑ σ : Equiv.Perm (Fin (2 * M)), |(Equiv.Perm.sign σ : ℝ) * ∏ i, M_S (σ i) i| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _σ : Equiv.Perm (Fin (2 * M)), (A ^ M * ε ^ M) := by
                    refine Finset.sum_le_sum fun σ _ => ?_
                    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
                      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
                    rw [abs_mul, hsign, one_mul, Finset.abs_prod]
                    have hprod_le : ∏ i : Fin (2 * M), |M_S (σ i) i| ≤
                        ∏ i : Fin (2 * M), (if i ∈ S then A else ε) := by
                      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
                      dsimp [M_S]; split_ifs with hi
                      · exact hQ _ _
                      · exact hE _ _
                    have hprod_eval : ∏ i : Fin (2 * M), (if i ∈ S then A else ε) =
                        A ^ S.card * ε ^ (2 * M - S.card) := by
                      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 * M) => i ∈ S)]
                      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * M) => i ∈ S),
                          (if i ∈ S then A else ε) = A ^ S.card := by
                        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
                        rw [Finset.prod_congr rfl (fun i hi => if_pos hi), Finset.prod_const]
                      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * M) => i ∉ S),
                          (if i ∈ S then A else ε) = ε ^ (2 * M - S.card) := by
                        have hcard_c : (Finset.univ.filter (fun i : Fin (2 * M) => i ∉ S)).card = 2 * M - S.card := by
                          have hsp := Finset.card_filter_add_card_filter_not
                            (s := (Finset.univ : Finset (Fin (2 * M)))) (p := fun i => i ∈ S)
                          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hsp
                          omega
                        rw [Finset.prod_congr rfl (fun i hi => if_neg (Finset.mem_filter.mp hi).2),
                          Finset.prod_const, hcard_c]
                      rw [h1, h2]
                    have hApow : A ^ S.card ≤ A ^ M := pow_le_pow_right₀ hA hS
                    have hεpow : ε ^ (2 * M - S.card) ≤ ε ^ M :=
                      pow_le_pow_of_le_one hε0 hε1 (by omega)
                    exact le_trans hprod_le (hprod_eval ▸ mul_le_mul hApow hεpow (pow_nonneg hε0 _) (by positivity))
              _ = ((2 * M).factorial : ℝ) * (A ^ M * ε ^ M) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
              _ = ((2 * M).factorial : ℝ) * A ^ M * ε ^ M := by ring
    _ = (2 : ℝ) ^ (2 * M) * ((2 * M).factorial : ℝ) * A ^ M * ε ^ M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring

/-- Linear algebra extraction: if a family of functions `f : V → (ι → ℚ)` (with `V` finite)
has every `R₀ × R₀` minor of `(const 1, f)` vanishing (`R₀ ≥ 1`), then there exist `r < R₀`,
a basis `basis : Fin r → V`, and rational coefficients `c₀, c` expressing every `f v` as an
affine combination of `f (basis a)` on all of `ι`. -/
theorem exists_rational_affine_basis {V ι : Type*} [Fintype V] (f : V → ι → ℚ)
    {R₀ : ℕ} (hR₀ : 1 ≤ R₀)
    (hminors : ∀ (rows : Fin R₀ → Option V) (cols : Fin R₀ → ι),
      (Matrix.of fun a b : Fin R₀ => match rows a with | none => (1 : ℚ) | some v => f v (cols b)).det = 0) :
    ∃ (r : ℕ) (_ : r < R₀) (basis : Fin r → V) (c₀ : V → ℚ) (c : V → Fin r → ℚ),
      ∀ (v : V) (s : ι), f v s = c₀ v + ∑ a : Fin r, c v a * f (basis a) s := by
  classical
  -- Consider the `ℚ`-subspace `S` of `ι → ℚ` spanned by `{const 1} ∪ {f v | v : V}`.
  let vec : Option V → (ι → ℚ)
    | none => fun _ => 1
    | some v => f v
  let S : Submodule ℚ (ι → ℚ) := Submodule.span ℚ (Set.range vec)
  have hS_fin : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range vec)
  -- Show `finrank ℚ S < R₀`! Otherwise pick `R₀` linearly independent vectors from `Set.range vec`!
  have hdim_lt : Module.finrank ℚ S < R₀ := by
    by_contra hge
    push Not at hge
    -- Extract a basis of `S` contained in `Set.range vec` (`exists_linearIndependent`!).
    obtain ⟨B_idx, _, hB_span, hB_li⟩ := exists_linearIndependent ℚ (Set.range vec)
    have hB_eq : Submodule.span ℚ B_idx = S := hB_span
    have hB_fin : B_idx.Finite := Set.Finite.subset (Set.finite_range vec) (by
      -- Wait: `exists_linearIndependent` returns `B_idx ⊆ Set.range vec`!
      assumption)
    -- Actually prove directly: if `R₀ ≤ finrank ℚ S`, then `∃ rows : Fin R₀ → Option V`,
    -- `LinearIndependent ℚ (vec ∘ rows)`, hence `∃ cols : Fin R₀ → ι` with nonzero `det`!
    have hex_li : ∃ rows : Fin R₀ → Option V, LinearIndependent ℚ (fun a => vec (rows a)) := by
      have : Fintype B_idx := hB_fin.fintype
      let b_S : Module.Basis B_idx ℚ S :=
        Module.Basis.mk (v := fun x : B_idx => ⟨x.1, Submodule.subset_span (‹B_idx ⊆ Set.range vec› x.2)⟩)
          (by
            have h1 := hB_li
            rw [linearIndependent_iff'] at h1 ⊢
            intro t g hg i hi
            apply h1 t g _ i hi
            have := congrArg Subtype.val hg
            simpa using this)
          (by
            rw [top_le_iff]
            ext ⟨y, hy⟩
            simp only [Submodule.mem_top, iff_true]
            rw [← hB_eq] at hy
            rw [Submodule.mem_span_set] at hy
            obtain ⟨c, hc_supp, hc_sum⟩ := hy
            -- Express `⟨y, hy⟩` as a linear combination of `b_S` elements!
            have hsub : ∀ x ∈ c.support, x ∈ B_idx := fun x hx => hc_supp hx
            have heq_y : (⟨y, hy⟩ : S) = ∑ x ∈ c.support.attach,
                c x.1 • (⟨x.1, Submodule.subset_span (‹B_idx ⊆ Set.range vec› (hsub x.1 x.2))⟩ : S) := by
              ext s
              simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ← hc_sum, Finsupp.sum,
                Finset.sum_apply, Pi.smul_apply]
              exact (Finset.sum_attach c.support (fun x => c x • x s)).symm
            rw [heq_y]
            exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
              (Submodule.subset_span ⟨⟨x.1, hsub x.1 x.2⟩, rfl⟩))
      have hcard_B : R₀ ≤ Fintype.card B_idx := by
        have := Module.finrank_eq_card_basis b_S
        omega
      let eB : Fin (Fintype.card B_idx) ≃ B_idx := (Fintype.equivFin B_idx).symm
      have hex_pre : ∀ a : Fin R₀, ∃ opt : Option V, vec opt = (eB ⟨a.1, by omega⟩).1 := fun a =>
        ‹B_idx ⊆ Set.range vec› (eB ⟨a.1, by omega⟩).2
      choose rows hrows using hex_pre
      refine ⟨rows, ?_⟩
      have hcomp : (fun a : Fin R₀ => vec (rows a)) =
          (fun x : B_idx => x.1) ∘ (fun a : Fin R₀ => eB ⟨a.1, by omega⟩) := by
        funext a; exact hrows a
      rw [hcomp]
      exact hB_li.comp _ fun a₁ a₂ h => by
        have := congrArg Fin.val (eB.injective h)
        exact Fin.ext this
    obtain ⟨rows, hrows_li⟩ := hex_li
    -- Prove by induction on `k ≤ R₀` that `k` linearly independent functions `Fin k → (ι → ℚ)`
    -- admit `k` evaluation points `cols : Fin k → ι` with nonzero determinant!
    have hex_cols : ∀ (k : ℕ) (g : Fin k → ι → ℚ), LinearIndependent ℚ g →
        ∃ cols : Fin k → ι, (Matrix.of fun a b : Fin k => g a (cols b)).det ≠ 0 := by
      intro k
      induction k with
      | zero =>
        intro g _
        exact ⟨Fin.elim0, by simp⟩
      | succ k ih =>
        intro g hg
        have hg' : LinearIndependent ℚ (fun a : Fin k => g a.castSucc) :=
          hg.comp Fin.castSucc (Fin.castSucc_injective k)
        obtain ⟨cols', hdet'⟩ := ih (fun a => g a.castSucc) hg'
        let M' : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun a b => g a.castSucc (cols' b)
        -- Solve `M'ᵀ *ᵥ c = (g (Fin.last k) (cols' b))_b`!
        let rhs : Fin k → ℚ := fun b => g (Fin.last k) (cols' b)
        let coeff : Fin k → ℚ := M'ᵀ⁻¹ *ᵥ rhs
        -- Since `g` is linearly independent, `g (Fin.last k) ≠ ∑ a, coeff a • g a.castSucc`,
        -- so there is some `s₀ : ι` where they differ!
        have hex_s0 : ∃ s₀ : ι, g (Fin.last k) s₀ ≠ ∑ a : Fin k, coeff a * g a.castSucc s₀ := by
          by_contra h
          push Not at h
          have hlin : ∑ a : Fin k, coeff a • g a.castSucc + (-1 : ℚ) • g (Fin.last k) = 0 := by
            ext s; simp [h s]
          have hcomb : ∑ a : Fin (k + 1), (Fin.snoc (α := fun _ => ℚ) coeff (-1 : ℚ)) a • g a = 0 := by
            rw [Fin.sum_univ_castSucc]
            simpa [Fin.snoc_castSucc, Fin.snoc_last] using hlin
          have h0 := (Fintype.linearIndependent_iff.mp hg) (Fin.snoc (α := fun _ => ℚ) coeff (-1 : ℚ)) hcomb (Fin.last k)
          simp [Fin.snoc_last] at h0
        obtain ⟨s₀, hs₀⟩ := hex_s0
        let cols : Fin (k + 1) → ι := Fin.snoc cols' s₀
        refine ⟨cols, ?_⟩
        -- Row-reduce the last row of `M` by subtracting `∑ a, coeff a * row a`!
        let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := Matrix.of fun a b => g a (cols b)
        have hlast_eq : ∀ b : Fin k, ∑ a : Fin k, coeff a * M a.castSucc b.castSucc = M (Fin.last k) b.castSucc := by
          intro b
          have hinv : M'ᵀ *ᵥ coeff = rhs := by
            dsimp [coeff]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv]
            · simp
            · rw [Matrix.det_transpose]; exact Ne.isUnit hdet'
          have hb := congrFun hinv b
          simpa [M, M', cols, Fin.snoc_castSucc, Matrix.mulVec, dotProduct, mul_comm, rhs] using hb
        -- Define `M_red` by replacing the last row with `row (last k) - ∑ a, coeff a • row a.castSucc`.
        -- By multilinearity of `det` (`Matrix.det_updateRow_sub`, `Matrix.det_updateRow_sum`), `M_red.det = M.det`!
        let r_new : Fin (k + 1) → ℚ := fun b => M (Fin.last k) b - ∑ a : Fin k, coeff a * M a.castSucc b
        have hdet_eq : (M.updateRow (Fin.last k) r_new).det = M.det := by
          have hr_def : r_new = M (Fin.last k) + (-1 : ℚ) • (∑ a : Fin k, coeff a • M a.castSucc) := by
            ext b; simp [r_new, Finset.sum_apply, smul_eq_mul, sub_eq_add_neg]
          have hzero_sum : ∀ (s : Finset (Fin k)),
              (M.updateRow (Fin.last k) (∑ a ∈ s, coeff a • M a.castSucc)).det = 0 := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              rw [Finset.sum_empty]
              exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last k) (by simp [Matrix.updateRow_self])
            | @insert a s ha ihs =>
              rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ihs, add_zero, Matrix.det_updateRow_smul,
                Matrix.det_zero_of_row_eq (i := Fin.last k) (j := a.castSucc)
                  (Fin.castSucc_lt_last a).ne' (by simp [Matrix.updateRow_self]),
                mul_zero]
          rw [hr_def, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
            hzero_sum Finset.univ, mul_zero, add_zero]
        -- Expand `(M.updateRow (Fin.last k) r_new).det` along the last row (only entry `b = last k` is nonzero!).
        have hr_zero : ∀ b : Fin k, r_new b.castSucc = 0 := fun b => by
          dsimp [r_new]; rw [hlast_eq b, sub_self]
        have hr_last : r_new (Fin.last k) ≠ 0 := by
          dsimp [r_new, M, cols]
          simp only [Fin.snoc_last]
          exact sub_ne_zero.mpr hs₀
        rw [← hdet_eq, Matrix.det_succ_row _ (Fin.last k)]
        rw [Fin.sum_univ_castSucc]
        have hsum0 : ∑ b : Fin k, (-1 : ℚ) ^ ((Fin.last k : ℕ) + (b.castSucc : ℕ)) *
            (M.updateRow (Fin.last k) r_new) (Fin.last k) b.castSucc *
            ((M.updateRow (Fin.last k) r_new).submatrix (Fin.last k).succAbove b.castSucc.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [Matrix.updateRow_self, hr_zero b]
        rw [hsum0, zero_add]
        have hsub_eq : (M.updateRow (Fin.last k) r_new).submatrix (Fin.last k).succAbove (Fin.last k).succAbove = M' := by
          ext a b
          simp [Matrix.submatrix_apply, Fin.succAbove_last, M, M', cols, Fin.snoc_castSucc]
        rw [hsub_eq, Matrix.updateRow_self]
        have hsign_ne : (-1 : ℚ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) ≠ 0 := by positivity
        exact mul_ne_zero (mul_ne_zero hsign_ne hr_last) hdet'
    obtain ⟨cols, hdet_ne⟩ := hex_cols R₀ (fun a => vec (rows a)) hrows_li
    apply hdet_ne
    have hmeq : (Matrix.of fun a b : Fin R₀ => vec (rows a) (cols b)) =
        Matrix.of fun a b : Fin R₀ => match rows a with | none => (1 : ℚ) | some v => f v (cols b) := by
      ext a b; simp only [Matrix.of_apply]; cases rows a <;> rfl
    rw [hmeq]
    exact hminors rows cols
  -- Now extend `{vec none}` (which is linearly independent if `ι` is nonempty, else trivial!) to a basis of `S`
  -- using elements of `{vec (some v) | v : V}`!
  by_cases hι : IsEmpty ι
  · exact ⟨0, hR₀, Fin.elim0, fun _ => 0, fun _ => Fin.elim0, fun _ s => hι.elim s⟩
  · rw [not_isEmpty_iff] at hι
    have hnone_ne : vec none ≠ 0 := fun h0 => by
      have := congrFun h0 (Classical.arbitrary ι)
      simp [vec] at this
    have hnone_li : LinearIndepOn ℚ id ({vec none} : Set (ι → ℚ)) := by
      rw [LinearIndepOn]
      exact linearIndependent_unique_iff.mpr hnone_ne
    have hnone_sub_rng : ({vec none} : Set (ι → ℚ)) ⊆ Set.range vec :=
      Set.singleton_subset_iff.mpr ⟨none, rfl⟩
    let B : Set (ι → ℚ) := hnone_li.extend hnone_sub_rng
    have hnone_sub : ({vec none} : Set (ι → ℚ)) ⊆ B := hnone_li.subset_extend hnone_sub_rng
    have hB_sub : B ⊆ Set.range vec := hnone_li.extend_subset hnone_sub_rng
    have hB_li : LinearIndependent ℚ (fun x : B => x.1) := hnone_li.linearIndepOn_extend hnone_sub_rng
    have hB_span : Submodule.span ℚ B = Submodule.span ℚ (Set.range vec) :=
      le_antisymm (Submodule.span_mono hB_sub) (hnone_li.subset_span_extend hnone_sub_rng |> Submodule.span_le.mpr)
    have hB_fin : B.Finite := (Set.finite_range vec).subset hB_sub
    let B' : Set (ι → ℚ) := B \ {vec none}
    have hB'_fin : B'.Finite := hB_fin.sdiff
    let r : ℕ := hB'_fin.toFinset.card
    have hB_card : hB_fin.toFinset.card ≤ Module.finrank ℚ S := by
      have hcomp : LinearIndependent ℚ (fun x : hB_fin.toFinset => x.1) :=
        hB_li.comp (fun x : hB_fin.toFinset => (⟨x.1, hB_fin.mem_toFinset.mp x.2⟩ : B))
          (fun x₁ x₂ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      have hli_S : LinearIndependent ℚ (fun x : hB_fin.toFinset =>
          (⟨x.1, Submodule.subset_span (hB_sub (hB_fin.mem_toFinset.mp x.2))⟩ : S)) := by
        rw [linearIndependent_iff'] at hcomp ⊢
        intro t g hg i hi
        apply hcomp t g _ i hi
        simpa using congrArg Subtype.val hg
      simpa using hli_S.fintype_card_le_finrank
    have hr_lt : r < R₀ := by
      have hmem : vec none ∈ hB_fin.toFinset := hB_fin.mem_toFinset.mpr (hnone_sub rfl)
      have hcard_B : hB_fin.toFinset.card = r + 1 := by
        have hdiff : hB'_fin.toFinset = hB_fin.toFinset.erase (vec none) := by
          ext x; simp [B', and_comm]
        dsimp [r]; rw [hdiff, Finset.card_erase_of_mem hmem]
        have := Finset.card_pos.mpr ⟨vec none, hmem⟩; omega
      omega
    let eB' : Fin r ≃ hB'_fin.toFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
    have hex_v : ∀ a : Fin r, ∃ v : V, f v = (eB' a).1 := by
      intro a
      have ha_mem : (eB' a).1 ∈ B' := hB'_fin.mem_toFinset.mp (eB' a).2
      have ha_rng : (eB' a).1 ∈ Set.range vec := hB_sub ha_mem.1
      obtain ⟨opt, hopt⟩ := ha_rng
      cases opt with
      | none => exact absurd hopt.symm ha_mem.2
      | some v => exact ⟨v, hopt⟩
    choose basis hbasis using hex_v
    -- Every `f v` lies in `Submodule.span ℚ B = Submodule.span ℚ ({vec none} ∪ range (f ∘ basis))`.
    have hmem_span : ∀ v : V, f v ∈ Submodule.span ℚ (insert (vec none) (Set.range fun a : Fin r => f (basis a))) := by
      intro v
      have h1 : f v ∈ Submodule.span ℚ (Set.range vec) := Submodule.subset_span ⟨some v, rfl⟩
      rw [← hB_span] at h1
      refine Submodule.span_mono ?_ h1
      intro x hx
      by_cases hx0 : x = vec none
      · exact Set.mem_insert_iff.mpr (Or.inl hx0)
      · refine Set.mem_insert_iff.mpr (Or.inr ?_)
        have hx' : x ∈ hB'_fin.toFinset := hB'_fin.mem_toFinset.mpr ⟨hx, hx0⟩
        exact ⟨eB'.symm ⟨x, hx'⟩, by simpa using hbasis (eB'.symm ⟨x, hx'⟩)⟩
    have hex_coeff : ∀ v : V, ∃ (c₀ : ℚ) (c : Fin r → ℚ),
        f v = c₀ • vec none + ∑ a : Fin r, c a • f (basis a) := by
      intro v
      have hm := hmem_span v
      rw [Submodule.mem_span_insert] at hm
      obtain ⟨c₀, y, hy, heq⟩ := hm
      rw [Submodule.mem_span_range_iff_exists_fun] at hy
      obtain ⟨c, rfl⟩ := hy
      exact ⟨c₀, c, heq⟩
    choose c₀ c hcc using hex_coeff
    refine ⟨r, hr_lt, basis, c₀, c, fun v s => ?_⟩
    have hs := congrFun (hcc v) s
    simpa [vec, Finset.sum_apply, smul_eq_mul] using hs

/-! ### Part 2: Smoothness of `ρ_e`, `g_e`, and Leibniz Derivative Bounds -/

private lemma contDiffAt_deriv_real {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f x) : ContDiffAt ℝ (n : WithTop ℕ∞) (deriv f) x := by
  have h1 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun t => fderiv ℝ f t 1) x :=
    (hf.fderiv_right (by norm_cast)).clm_apply contDiffAt_const
  exact h1

private lemma contDiffAt_iteratedDeriv_real {n : ℕ} (k : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((n + k : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (iteratedDeriv k f) x := by
  induction k generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    have h1 : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k f) x :=
      ih (n := n + 1) (by convert hf using 2; ring)
    have h2 : ContDiffAt ℝ (n : WithTop ℕ∞) (deriv (iteratedDeriv k f)) x :=
      contDiffAt_deriv_real h1
    rw [iteratedDeriv_succ]
    exact h2

private lemma contDiffAt_iteratedDeriv_top {k : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ⊤ f x) (n : ℕ) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (iteratedDeriv k f) x :=
  contDiffAt_iteratedDeriv_real k (hf.of_le le_top)

private lemma contDiffAt_eventually_differentiableAt_real {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f x) :
    ∀ᶠ t in nhds x, DifferentiableAt ℝ f t := by
  have h1 : ContDiffAt ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) f x :=
    hf.of_le (by exact_mod_cast (by omega : 0 + 1 ≤ n + 1))
  obtain ⟨f', ⟨u, hu, hfd⟩, _⟩ := contDiffAt_succ_iff_hasFDerivAt.mp h1
  exact Filter.eventually_of_mem hu fun y hy => (hfd y hy).differentiableAt

/-- The log-correction function `ρ_e(x) = log (1 + ∑_{ν=1}^e exp(-ν x / e))`. -/
noncomputable def rho (e : ℕ) (x : ℝ) : ℝ :=
  Real.log (1 + ∑ ν ∈ Finset.Icc 1 e, Real.exp (-(ν : ℝ) * x / (e : ℝ)))

/-- The backward transfer function `g_e(x) = x + ρ_e(x)`. -/
noncomputable def gFun (e : ℕ) (x : ℝ) : ℝ :=
  x + rho e x

/-- Auxiliary analytic function `φ_e(z) = log (1 + ∑_{ν=1}^e z^ν)` on `(-1/(2e+2), 1/(2e+2))`. -/
noncomputable def phiAux (e : ℕ) (z : ℝ) : ℝ :=
  Real.log (1 + ∑ ν ∈ Finset.Icc 1 e, z ^ ν)

lemma rho_eq_phiAux_exp {e : ℕ} (x : ℝ) :
    rho e x = phiAux e (Real.exp (-x / (e : ℝ))) := by
  unfold rho phiAux
  congr 2
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Real.exp_nat_mul]
  congr 1; ring

lemma phiAux_denom_pos {e : ℕ} {z : ℝ} (hz : |z| ≤ 1 / (2 * (e : ℝ) + 2)) :
    (1 : ℝ) / 2 ≤ 1 + ∑ ν ∈ Finset.Icc 1 e, z ^ ν := by
  have hsum_abs : |∑ ν ∈ Finset.Icc 1 e, z ^ ν| ≤ 1 / 2 := by
    calc
      |∑ ν ∈ Finset.Icc 1 e, z ^ ν| ≤ ∑ ν ∈ Finset.Icc 1 e, |z ^ ν| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ν ∈ Finset.Icc 1 e, |z| := by
            refine Finset.sum_le_sum fun ν hν => ?_
            rw [abs_pow]
            have h1 : 1 ≤ ν := (Finset.mem_Icc.mp hν).1
            have hz1 : |z| ≤ 1 := le_trans hz (by
              rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) e])
            simpa using pow_le_pow_of_le_one (abs_nonneg z) hz1 h1
      _ = (e : ℝ) * |z| := by simp [nsmul_eq_mul]
      _ ≤ (e : ℝ) * (1 / (2 * (e : ℝ) + 2)) := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
      _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
  have := (abs_le.mp hsum_abs).1
  linarith

lemma contDiffOn_phiAux (e : ℕ) :
    ContDiffOn ℝ ⊤ (phiAux e) (Set.Ioo (-(1 / (2 * (e : ℝ) + 2))) (1 / (2 * (e : ℝ) + 2))) := by
  unfold phiAux
  refine ContDiffOn.log ?_ fun z hz => ?_
  · refine contDiffOn_const.add (ContDiffOn.sum fun ν _ => (contDiffOn_id.pow ν))
  · have habs : |z| ≤ 1 / (2 * (e : ℝ) + 2) := by
      rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
    linarith [phiAux_denom_pos habs]

/-- Uniform bound on `iteratedDeriv k (rho e) x` for `x ≥ e * log X - 1` and `X ≥ 20 * b + 20`. -/
theorem iteratedDeriv_rho_bound (b k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : ℕ), 1 ≤ e → e ≤ b → ∀ (X : ℕ), 20 * b + 20 ≤ X →
      ∀ x : ℝ, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x →
        |iteratedDeriv k (rho e) x| ≤ C / (X : ℝ) := by
  -- First prove for each `e ≥ 1` and `k` that `iteratedDeriv k (rho e) x` is a fixed linear combination
  -- of `exp (-j * x / e) * iteratedDeriv j (phiAux e) (exp (-x / e))` for `1 ≤ j ≤ k` (when `k ≥ 1`).
  have hper_e : ∀ (e : ℕ), 1 ≤ e →
      ∃ C_e : ℝ, 0 ≤ C_e ∧ ∀ (X : ℕ), 20 * e + 20 ≤ X →
        ∀ x : ℝ, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x →
          |iteratedDeriv k (rho e) x| ≤ C_e / (X : ℝ) := by
    intro e he
    let r0 : ℝ := 1 / (2 * (e : ℝ) + 2)
    have hr0_pos : 0 < r0 := by positivity
    -- On `Icc (-r0/2) (r0/2)`, every `iteratedDeriv j (phiAux e)` is continuous, hence bounded!
    have hphi_bd : ∀ j : ℕ, ∃ M_j : ℝ, 0 ≤ M_j ∧
        ∀ z ∈ Set.Icc (-(r0 / 2)) (r0 / 2), |iteratedDeriv j (phiAux e) z| ≤ M_j := by
      intro j
      have hcont : ContinuousOn (iteratedDeriv j (phiAux e)) (Set.Icc (-(r0 / 2)) (r0 / 2)) := by
        intro z hz
        have hmem : z ∈ Set.Ioo (-r0) r0 := ⟨by linarith [hz.1, hr0_pos], by linarith [hz.2, hr0_pos]⟩
        have hcd : ContDiffAt ℝ ⊤ (phiAux e) z := (contDiffOn_phiAux e).contDiffAt (isOpen_Ioo.mem_nhds hmem)
        exact (contDiffAt_iteratedDeriv_top hcd 0).continuousAt.continuousWithinAt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      exact ⟨max M 0, le_max_right _ _, fun z hz => le_trans (by simpa [Real.norm_eq_abs] using hM z hz) (le_max_left _ _)⟩
    -- Helper: for any `m : ℕ` and any `j : ℕ`, `iteratedDeriv m (fun x => exp(-j * x / e) * iteratedDeriv j (phiAux e) (exp(-x/e)))`
    -- is bounded by `C(m, j) * exp(-max(j, 1) * x / e)` when `exp(-x/e) ∈ (0, r0/2)`!
    have hgen_bd : ∀ (m : ℕ), ∀ (j : ℕ), ∃ B : ℝ, 0 ≤ B ∧
        ∀ x : ℝ, Real.exp (-x / (e : ℝ)) < r0 / 2 →
          |iteratedDeriv m (fun t => Real.exp (-(j : ℝ) * t / (e : ℝ)) *
            iteratedDeriv j (phiAux e) (Real.exp (-t / (e : ℝ)))) x| ≤
            B * (if j = 0 ∧ m = 0 then |phiAux e (Real.exp (-x / (e : ℝ)))|
                 else Real.exp (-((max j 1 : ℕ) : ℝ) * x / (e : ℝ))) := by
      intro m
      induction m with
      | zero =>
        intro j
        obtain ⟨Mj, hMj0, hMj⟩ := hphi_bd j
        refine ⟨max Mj 1, by positivity, fun x hx => ?_⟩
        rw [iteratedDeriv_zero]
        by_cases hj : j = 0
        · subst hj; simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero,
            one_mul, iteratedDeriv_zero, and_self, ↓reduceIte]
          have h1 : (1 : ℝ) ≤ max Mj 1 := le_max_right _ _
          nlinarith [abs_nonneg (phiAux e (Real.exp (-x / (e : ℝ))))]
        · simp only [hj, false_and, ↓reduceIte, max_eq_left (Nat.one_le_iff_ne_zero.mpr hj)]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hmem : Real.exp (-x / (e : ℝ)) ∈ Set.Icc (-(r0 / 2)) (r0 / 2) :=
            ⟨by linarith [Real.exp_pos (-x / (e : ℝ)), hr0_pos], hx.le⟩
          have h1 := hMj _ hmem
          have h2 : Mj ≤ max Mj 1 := le_max_left _ _
          have hexp_p : 0 < Real.exp (-(j : ℝ) * x / (e : ℝ)) := Real.exp_pos _
          have hMj_le : |iteratedDeriv j (phiAux e) (Real.exp (-x / (e : ℝ)))| ≤ max Mj 1 := le_trans h1 h2
          calc
            Real.exp (-(j : ℝ) * x / (e : ℝ)) * |iteratedDeriv j (phiAux e) (Real.exp (-x / (e : ℝ)))|
                ≤ Real.exp (-(j : ℝ) * x / (e : ℝ)) * max Mj 1 :=
                  mul_le_mul_of_nonneg_left hMj_le hexp_p.le
            _ = max Mj 1 * Real.exp (-(j : ℝ) * x / (e : ℝ)) := by ring
      | succ m ih =>
        intro j
        obtain ⟨B1, hB10, hB1⟩ := ih j
        obtain ⟨B2, hB20, hB2⟩ := ih (j + 1)
        let α1 : ℝ := -(j : ℝ) / (e : ℝ)
        let α2 : ℝ := -(1 : ℝ) / (e : ℝ)
        refine ⟨|α1| * B1 + |α2| * B2, by positivity, fun x hx => ?_⟩
        -- On the open set `U = {t | exp(-t / e) < r0 / 2}`, compute the first derivative explicitly!
        let f_orig (t : ℝ) : ℝ := Real.exp (-(j : ℝ) * t / (e : ℝ)) *
          iteratedDeriv j (phiAux e) (Real.exp (-t / (e : ℝ)))
        let g1 (t : ℝ) : ℝ := Real.exp (-(j : ℝ) * t / (e : ℝ)) *
          iteratedDeriv j (phiAux e) (Real.exp (-t / (e : ℝ)))
        let g2 (t : ℝ) : ℝ := Real.exp (-((j + 1 : ℕ) : ℝ) * t / (e : ℝ)) *
          iteratedDeriv (j + 1) (phiAux e) (Real.exp (-t / (e : ℝ)))
        have hU_open : IsOpen {t : ℝ | Real.exp (-t / (e : ℝ)) < r0 / 2} :=
          isOpen_lt (Real.continuous_exp.comp (continuous_neg.div_const _)) continuous_const
        have hderiv_eq : ∀ t ∈ {t : ℝ | Real.exp (-t / (e : ℝ)) < r0 / 2},
            deriv f_orig t = α1 * g1 t + α2 * g2 t := by
          intro t ht
          have hmem : Real.exp (-t / (e : ℝ)) ∈ Set.Ioo (-r0) r0 := by
            have hlt : r0 / 2 < r0 := by linarith
            exact ⟨by linarith [Real.exp_pos (-t / (e : ℝ)), hr0_pos], lt_trans ht hlt⟩
          have hd_exp1 : HasDerivAt (fun s => Real.exp (-(j : ℝ) * s / (e : ℝ)))
              (α1 * Real.exp (-(j : ℝ) * t / (e : ℝ))) t := by
            have hlin : HasDerivAt (fun s => -(j : ℝ) * s / (e : ℝ)) α1 t := by
              simpa [α1] using ((hasDerivAt_id t).const_mul (-(j : ℝ))).div_const (e : ℝ)
            simpa [mul_comm] using hlin.exp
          have hd_inner : HasDerivAt (fun s => Real.exp (-s / (e : ℝ)))
              (α2 * Real.exp (-t / (e : ℝ))) t := by
            have hlin : HasDerivAt (fun s => -s / (e : ℝ)) α2 t := by
              simpa [α2] using (hasDerivAt_id t).neg.div_const (e : ℝ)
            simpa [mul_comm] using hlin.exp
          have hd_phi : HasDerivAt (iteratedDeriv j (phiAux e))
              (iteratedDeriv (j + 1) (phiAux e) (Real.exp (-t / (e : ℝ)))) (Real.exp (-t / (e : ℝ))) := by
            have hdiff : DifferentiableAt ℝ (iteratedDeriv j (phiAux e)) (Real.exp (-t / (e : ℝ))) := by
              have hcd1 : ContDiffAt ℝ ⊤ (phiAux e) (Real.exp (-t / (e : ℝ))) :=
                (contDiffOn_phiAux e).contDiffAt (isOpen_Ioo.mem_nhds hmem)
              exact (contDiffAt_iteratedDeriv_top hcd1 1).differentiableAt (by simp)
            rw [iteratedDeriv_succ]
            exact hdiff.hasDerivAt
          have hcomp := hd_phi.comp t hd_inner
          have hmul := hd_exp1.mul hcomp
          have hfeq : f_orig = (fun s => Real.exp (-(j : ℝ) * s / (e : ℝ))) *
              (iteratedDeriv j (phiAux e) ∘ fun s => Real.exp (-s / (e : ℝ))) := rfl
          rw [hfeq, hmul.deriv]
          dsimp [g1, g2]
          have hexp_add : Real.exp (-(j : ℝ) * t / (e : ℝ)) * Real.exp (-t / (e : ℝ)) =
              Real.exp (-((j + 1 : ℕ) : ℝ) * t / (e : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [← hexp_add]; ring
        have heq_iter : iteratedDeriv (m + 1) f_orig x =
            α1 * iteratedDeriv m g1 x + α2 * iteratedDeriv m g2 x := by
          rw [iteratedDeriv_succ']
          have hcongr : iteratedDeriv m (deriv f_orig) x =
              iteratedDeriv m (fun t => α1 * g1 t + α2 * g2 t) x :=
            Filter.EventuallyEq.iteratedDeriv_eq m
              (Filter.eventually_of_mem (hU_open.mem_nhds hx) hderiv_eq)
          rw [hcongr]
          have hmemx : Real.exp (-x / (e : ℝ)) ∈ Set.Ioo (-r0) r0 :=
            ⟨by linarith [Real.exp_pos (-x / (e : ℝ)), hr0_pos], by linarith [hx, hr0_pos]⟩
          have hg1_cd : ContDiffAt ℝ (m : WithTop ℕ∞) g1 x := by
            refine (ContDiffAt.exp ?_).mul ?_
            · exact (contDiffAt_const.mul contDiffAt_id).div_const _
            · have hcd_phi : ContDiffAt ℝ ⊤ (phiAux e) (Real.exp (-x / (e : ℝ))) :=
                (contDiffOn_phiAux e).contDiffAt (isOpen_Ioo.mem_nhds hmemx)
              exact (contDiffAt_iteratedDeriv_top hcd_phi m).comp x
                ((contDiffAt_id.neg.div_const _).exp.of_le le_top)
          have hg2_cd : ContDiffAt ℝ (m : WithTop ℕ∞) g2 x := by
            refine (ContDiffAt.exp ?_).mul ?_
            · exact (contDiffAt_const.mul contDiffAt_id).div_const _
            · have hcd_phi : ContDiffAt ℝ ⊤ (phiAux e) (Real.exp (-x / (e : ℝ))) :=
                (contDiffOn_phiAux e).contDiffAt (isOpen_Ioo.mem_nhds hmemx)
              exact (contDiffAt_iteratedDeriv_top hcd_phi m).comp x
                ((contDiffAt_id.neg.div_const _).exp.of_le le_top)
          change iteratedDeriv m ((fun t => α1 * g1 t) + (fun t => α2 * g2 t)) x = _
          rw [iteratedDeriv_add (contDiffAt_const.mul hg1_cd) (contDiffAt_const.mul hg2_cd),
            iteratedDeriv_const_mul α1 hg1_cd, iteratedDeriv_const_mul α2 hg2_cd]
        change |iteratedDeriv (m + 1) f_orig x| ≤ _
        rw [heq_iter]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have h1 := hB1 x hx
        have h2 := hB2 x hx
        have hexp_le : Real.exp (-((j + 1 : ℕ) : ℝ) * x / (e : ℝ)) ≤ Real.exp (-((max j 1 : ℕ) : ℝ) * x / (e : ℝ)) := by
          have hneg : -x / (e : ℝ) < 0 := by
            have hr1 : r0 / 2 < 1 := by
              dsimp [r0]; rw [div_lt_one (by norm_num), div_lt_iff₀ (by positivity)]
              linarith [Nat.cast_nonneg (α := ℝ) e]
            exact Real.exp_lt_one_iff.mp (lt_trans hx hr1)
          refine Real.exp_le_exp.mpr ?_
          have h1' : -((j + 1 : ℕ) : ℝ) * x / (e : ℝ) = ((j + 1 : ℕ) : ℝ) * (-x / (e : ℝ)) := by ring
          have h2' : -((max j 1 : ℕ) : ℝ) * x / (e : ℝ) = ((max j 1 : ℕ) : ℝ) * (-x / (e : ℝ)) := by ring
          rw [h1', h2']
          have hle_j : ((max j 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show max j 1 ≤ j + 1 by omega)
          nlinarith
        have htri := abs_add_le (α1 * iteratedDeriv m g1 x) (α2 * iteratedDeriv m g2 x)
        rw [abs_mul, abs_mul] at htri
        by_cases hj0 : j = 0
        · subst hj0
          have hα1 : α1 = 0 := by simp [α1]
          have hmax0 : max (0 : ℕ) 1 = 1 := rfl
          rw [hmax0, Nat.cast_one]
          have h2' : |iteratedDeriv m g2 x| ≤ B2 * Real.exp (-(1 : ℝ) * x / (e : ℝ)) := by
            simpa [g2, hmax0] using h2
          have hbound : |α2| * |iteratedDeriv m g2 x| ≤ |α2| * (B2 * Real.exp (-(1 : ℝ) * x / (e : ℝ))) :=
            mul_le_mul_of_nonneg_left h2' (abs_nonneg α2)
          rw [hα1, abs_zero, zero_mul, zero_add] at htri ⊢
          exact le_trans htri (by simpa [mul_assoc] using hbound)
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          have hmax1 : max j 1 = j := max_eq_left hj1
          have hmax2 : max (j + 1) 1 = j + 1 := max_eq_left (Nat.succ_pos j)
          rw [hmax1] at hexp_le ⊢
          have h1' : |iteratedDeriv m g1 x| ≤ B1 * Real.exp (-(j : ℝ) * x / (e : ℝ)) := by
            simpa [hj0, hmax1, g1] using h1
          have h2' : |iteratedDeriv m g2 x| ≤ B2 * Real.exp (-((j + 1 : ℕ) : ℝ) * x / (e : ℝ)) := by
            simpa [hmax2, g2] using h2
          calc
            |α1 * iteratedDeriv m g1 x + α2 * iteratedDeriv m g2 x|
                ≤ |α1| * |iteratedDeriv m g1 x| + |α2| * |iteratedDeriv m g2 x| := htri
            _ ≤ |α1| * (B1 * Real.exp (-(j : ℝ) * x / (e : ℝ))) +
                |α2| * (B2 * Real.exp (-((j + 1 : ℕ) : ℝ) * x / (e : ℝ))) :=
                add_le_add (mul_le_mul_of_nonneg_left h1' (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left h2' (abs_nonneg _))
            _ ≤ |α1| * (B1 * Real.exp (-(j : ℝ) * x / (e : ℝ))) +
                |α2| * (B2 * Real.exp (-(j : ℝ) * x / (e : ℝ))) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hB20) (abs_nonneg _))
            _ = (|α1| * B1 + |α2| * B2) * Real.exp (-(j : ℝ) * x / (e : ℝ)) := by ring
    -- Apply `hgen_bd k 0`!
    obtain ⟨B, hB0, hB⟩ := hgen_bd k 0
    refine ⟨max (3 * B) (6 * (e : ℝ)), by positivity, fun X hX x hx => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
    have hexp_x : Real.exp (-x / (e : ℝ)) ≤ 3 / (X : ℝ) := by
      have harg : -x / (e : ℝ) ≤ -Real.log (X : ℝ) + 1 := by
        have h1 : -x ≤ -((e : ℝ) * Real.log (X : ℝ)) + 1 := by linarith
        have h2 := div_le_div_of_nonneg_right h1 he_pos.le
        have h3 : (-((e : ℝ) * Real.log (X : ℝ)) + 1) / (e : ℝ) = -Real.log (X : ℝ) + 1 / (e : ℝ) := by
          field_simp [he_pos.ne']
        have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
        have h4 : 1 / (e : ℝ) ≤ 1 := by rw [div_le_one he_pos]; exact he1
        linarith
      calc
        Real.exp (-x / (e : ℝ)) ≤ Real.exp (-Real.log (X : ℝ) + 1) := Real.exp_le_exp.mpr harg
        _ = Real.exp 1 / (X : ℝ) := by rw [Real.exp_add, Real.exp_neg, Real.exp_log hX_pos]; ring
        _ ≤ 3 / (X : ℝ) := div_le_div_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hX_pos.le
    have hlt_r0 : Real.exp (-x / (e : ℝ)) < r0 / 2 := by
      have h1 : 3 / (X : ℝ) < r0 / 2 := by
        dsimp [r0]
        rw [div_div, div_lt_div_iff₀ hX_pos (by positivity)]
        have hXr : (20 * (e : ℝ) + 20) ≤ (X : ℝ) := by exact_mod_cast hX
        linarith [Nat.cast_nonneg (α := ℝ) e]
      exact lt_of_le_of_lt hexp_x h1
    have hrho_eq : (fun t => Real.exp (-(0 : ℕ) * t / (e : ℝ)) *
        iteratedDeriv 0 (phiAux e) (Real.exp (-t / (e : ℝ)))) = rho e := by
      funext t; simp [rho_eq_phiAux_exp]
    have hbd := hB x hlt_r0
    rw [hrho_eq] at hbd
    by_cases hk0 : k = 0
    · subst hk0
      simp only [true_and, ↓reduceIte, iteratedDeriv_zero, rho_eq_phiAux_exp] at hbd ⊢
      -- `|phiAux e z| = |log (1 + ∑_{ν=1}^e z^ν)| ≤ 2 * e * z ≤ 6 * e / X` for `0 < z < r0/2`!
      set z := Real.exp (-x / (e : ℝ))
      have hz_pos : 0 < z := Real.exp_pos _
      have hz1 : z ≤ 1 := by
        have hr1 : r0 / 2 < 1 := by
          dsimp [r0]; rw [div_lt_one (by norm_num), div_lt_iff₀ (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) e]
        linarith [hlt_r0]
      have hsum_nn : 0 ≤ ∑ ν ∈ Finset.Icc 1 e, z ^ ν := Finset.sum_nonneg fun _ _ => pow_nonneg hz_pos.le _
      have hsum_le : ∑ ν ∈ Finset.Icc 1 e, z ^ ν ≤ (e : ℝ) * z := by
        calc
          ∑ ν ∈ Finset.Icc 1 e, z ^ ν ≤ ∑ _ν ∈ Finset.Icc 1 e, z := Finset.sum_le_sum fun ν hν => by
            simpa using pow_le_pow_of_le_one hz_pos.le hz1 (Finset.mem_Icc.mp hν).1
          _ = (e : ℝ) * z := by simp [nsmul_eq_mul]
      have hlog_nn : 0 ≤ phiAux e z := Real.log_nonneg (by linarith)
      have hlog_le : phiAux e z ≤ (e : ℝ) * z := by
        unfold phiAux
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ∑ ν ∈ Finset.Icc 1 e, z ^ ν)
        linarith
      rw [abs_of_nonneg hlog_nn]
      calc
        phiAux e z ≤ (e : ℝ) * z := hlog_le
        _ ≤ (e : ℝ) * (3 / (X : ℝ)) := mul_le_mul_of_nonneg_left hexp_x (Nat.cast_nonneg _)
        _ = (3 * (e : ℝ)) / (X : ℝ) := by ring
        _ ≤ max (3 * B) (6 * (e : ℝ)) / (X : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hX_pos.le
            have : 3 * (e : ℝ) ≤ 6 * (e : ℝ) := by linarith
            exact le_trans this (le_max_right _ _)
    · simp only [hk0, and_false, ↓reduceIte, max_eq_right (Nat.zero_le 1), Nat.cast_one, neg_mul,
        one_mul] at hbd
      have hbd' : |iteratedDeriv k (rho e) x| ≤ B * Real.exp (-x / (e : ℝ)) := by
        simpa [Nat.cast_zero, max_eq_right (zero_le_one (α := ℝ))] using hbd
      calc
        |iteratedDeriv k (rho e) x| ≤ B * Real.exp (-x / (e : ℝ)) := hbd'
        _ ≤ B * (3 / (X : ℝ)) := mul_le_mul_of_nonneg_left hexp_x hB0
        _ = (3 * B) / (X : ℝ) := by ring
        _ ≤ max (3 * B) (6 * (e : ℝ)) / (X : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hX_pos.le
  -- Take `max` over `e ∈ Finset.Icc 1 b`!
  have hfin : ∀ e : Fin (b + 1), ∃ C_e : ℝ, 0 ≤ C_e ∧
      (1 ≤ e.1 → ∀ (X : ℕ), 20 * b + 20 ≤ X → ∀ x : ℝ, (e.1 : ℝ) * Real.log (X : ℝ) - 1 ≤ x →
        |iteratedDeriv k (rho e.1) x| ≤ C_e / (X : ℝ)) := by
    intro e
    by_cases h1 : 1 ≤ e.1
    · obtain ⟨Ce, hCe0, hCe⟩ := hper_e e.1 h1
      exact ⟨Ce, hCe0, fun _ X hX x hx => hCe X (by have := e.2; omega) x hx⟩
    · exact ⟨0, le_rfl, fun h => absurd h h1⟩
  choose Cfn hCfn0 hCfn using hfin
  refine ⟨Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ Cfn,
    le_trans (hCfn0 0) (Finset.le_sup' Cfn (Finset.mem_univ 0)),
    fun e he1 heb X hX x hx => ?_⟩
  have hle := hCfn ⟨e, by omega⟩ he1 X hX x hx
  have hsup : Cfn ⟨e, by omega⟩ ≤ Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ Cfn :=
    Finset.le_sup' Cfn (Finset.mem_univ ⟨e, by omega⟩)
  exact le_trans hle (div_le_div_of_nonneg_right hsup (Nat.cast_nonneg _))

/-- Full Leibniz-rule bound on higher derivatives of a composition `ψ ∘ f` for `m ≥ 1`. -/
lemma iteratedDeriv_comp_bound :
    ∀ (m : ℕ), 1 ≤ m → ∃ C : ℕ, ∀ (ψ f : ℝ → ℝ) (τ : ℝ) (A B U : ℝ),
      0 ≤ A → 0 ≤ B → 0 ≤ U →
      ContDiffAt ℝ m ψ (f τ) → ContDiffAt ℝ m f τ →
      (∀ r : ℕ, 1 ≤ r → r ≤ m → |iteratedDeriv r ψ (f τ)| ≤ A) →
      (∀ j : ℕ, 1 ≤ j → j ≤ m → |iteratedDeriv j f τ| ≤ B * U ^ j) →
      |iteratedDeriv m (ψ ∘ f) τ| ≤ (C : ℝ) * A * (max B 1) ^ m * U ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        refine ⟨1, fun ψ f τ A B U hA hB hU hψ hf hψ_bd hf_bd => ?_⟩
        rw [iteratedDeriv_one, deriv_comp τ (hψ.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
          abs_mul]
        have h1 : |deriv ψ (f τ)| ≤ A := by simpa [iteratedDeriv_one] using hψ_bd 1 le_rfl le_rfl
        have h2 : |deriv f τ| ≤ B * U := by simpa [iteratedDeriv_one] using hf_bd 1 le_rfl le_rfl
        have hB1 : B ≤ max B 1 := le_max_left _ _
        have h2' : |deriv f τ| ≤ max B 1 * U := le_trans h2 (mul_le_mul_of_nonneg_right hB1 hU)
        have hmul := mul_le_mul h1 h2' (abs_nonneg _) hA
        calc
          |deriv ψ (f τ)| * |deriv f τ| ≤ A * (max B 1 * U) := hmul
          _ = (1 : ℕ) * A * (max B 1) ^ 1 * U ^ 1 := by simp [mul_assoc]
      | succ m'' =>
        have hex_C : ∀ j : Fin (m'' + 2), ∃ Cj : ℕ,
            1 ≤ Cj ∧ (1 ≤ j.1 → ∀ (ψ f : ℝ → ℝ) (τ A B U : ℝ),
              0 ≤ A → 0 ≤ B → 0 ≤ U →
              ContDiffAt ℝ j.1 ψ (f τ) → ContDiffAt ℝ j.1 f τ →
              (∀ r, 1 ≤ r → r ≤ j.1 → |iteratedDeriv r ψ (f τ)| ≤ A) →
              (∀ i, 1 ≤ i → i ≤ j.1 → |iteratedDeriv i f τ| ≤ B * U ^ i) →
              |iteratedDeriv j.1 (ψ ∘ f) τ| ≤ (Cj : ℝ) * A * (max B 1) ^ j.1 * U ^ j.1) := by
          intro j
          by_cases hj : 1 ≤ j.1
          · obtain ⟨Cj, hCj⟩ := ih j.1 (by omega) hj
            refine ⟨max Cj 1, le_max_right _ _, fun _ ψ f τ A B U hA hB hU hψ hf hψb hfb => ?_⟩
            refine le_trans (hCj ψ f τ A B U hA hB hU hψ hf hψb hfb) ?_
            have hC_le : (Cj : ℝ) ≤ (max Cj 1 : ℕ) := by exact_mod_cast le_max_left Cj 1
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hA)
                (pow_nonneg (le_trans zero_le_one (le_max_right B 1)) _))
              (pow_nonneg hU _)
          · exact ⟨1, le_rfl, fun h => absurd h hj⟩
        choose Cfn hCfn1 hCfn using hex_C
        let C_tot : ℕ := ∑ j : Fin (m'' + 2), Nat.choose (m'' + 1) j.1 * Cfn j
        refine ⟨C_tot, fun ψ f τ A B U hA hB hU hψ hf hψ_bd hf_bd => ?_⟩
        have hderiv_eq : deriv (ψ ∘ f) =ᶠ[nhds τ] fun t => deriv ψ (f t) * deriv f t := by
          have hf_cont : ContinuousAt f τ := hf.continuousAt
          filter_upwards [hf_cont.eventually (contDiffAt_eventually_differentiableAt_real hψ),
            contDiffAt_eventually_differentiableAt_real hf] with t hψt hft
          exact deriv_comp t hψt hft
        have hiter_eq : iteratedDeriv (m'' + 2) (ψ ∘ f) τ =
            iteratedDeriv (m'' + 1) ((deriv ψ ∘ f) * deriv f) τ := by
          rw [iteratedDeriv_succ']
          exact hderiv_eq.iteratedDeriv_eq (m'' + 1)
        rw [hiter_eq]
        have hcd1 : ContDiffAt ℝ ((m'' + 1 : ℕ) : WithTop ℕ∞) (deriv ψ ∘ f) τ :=
          (contDiffAt_deriv_real hψ).comp τ (hf.of_le (by exact_mod_cast (by omega : m'' + 1 ≤ m'' + 2)))
        have hcd2 : ContDiffAt ℝ ((m'' + 1 : ℕ) : WithTop ℕ∞) (deriv f) τ :=
          contDiffAt_deriv_real hf
        rw [iteratedDeriv_mul (f := deriv ψ ∘ f) (g := deriv f) hcd1 hcd2]
        calc
          |∑ j ∈ Finset.range (m'' + 2),
              (Nat.choose (m'' + 1) j : ℝ) * iteratedDeriv j (deriv ψ ∘ f) τ *
                iteratedDeriv (m'' + 1 - j) (deriv f) τ|
              ≤ ∑ j ∈ Finset.range (m'' + 2),
                  |(Nat.choose (m'' + 1) j : ℝ) * iteratedDeriv j (deriv ψ ∘ f) τ *
                    iteratedDeriv (m'' + 1 - j) (deriv f) τ| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin (m'' + 2),
                  (Nat.choose (m'' + 1) j.1 : ℝ) * |iteratedDeriv j.1 (deriv ψ ∘ f) τ| *
                    |iteratedDeriv (m'' + 1 - j.1) (deriv f) τ| := by
                rw [← Fin.sum_univ_eq_sum_range]
                refine Finset.sum_congr rfl fun j _ => by
                  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ ∑ j : Fin (m'' + 2),
                  ((Nat.choose (m'' + 1) j.1 * Cfn j : ℕ) : ℝ) * A * (max B 1) ^ (m'' + 2) * U ^ (m'' + 2) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hterm2 : |iteratedDeriv (m'' + 1 - j.1) (deriv f) τ| ≤ max B 1 * U ^ (m'' + 2 - j.1) := by
                  have hshift : iteratedDeriv (m'' + 1 - j.1) (deriv f) τ = iteratedDeriv (m'' + 2 - j.1) f τ := by
                    have : m'' + 2 - j.1 = (m'' + 1 - j.1) + 1 := by omega
                    rw [this, iteratedDeriv_succ']
                  rw [hshift]
                  have hf1 := hf_bd (m'' + 2 - j.1) (by omega) (by omega)
                  exact le_trans hf1 (mul_le_mul_of_nonneg_right (le_max_left B 1) (pow_nonneg hU _))
                have hterm1 : |iteratedDeriv j.1 (deriv ψ ∘ f) τ| ≤
                    (Cfn j : ℝ) * A * (max B 1) ^ j.1 * U ^ j.1 := by
                  by_cases hj0 : j.1 = 0
                  · rw [hj0, iteratedDeriv_zero]
                    have h1 : |deriv ψ (f τ)| ≤ A := by
                      simpa [iteratedDeriv_one] using hψ_bd 1 le_rfl (by omega)
                    have hC1 : (1 : ℝ) ≤ (Cfn j : ℝ) := by exact_mod_cast hCfn1 j
                    simpa using le_trans h1 (by nlinarith)
                  · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
                    refine hCfn j hj1 (deriv ψ) f τ A B U hA hB hU
                      ((contDiffAt_deriv_real hψ).of_le (by exact_mod_cast (by omega : j.1 ≤ m'' + 1)))
                      (hf.of_le (by exact_mod_cast (by omega : j.1 ≤ m'' + 2)))
                      (fun r hr1 hrj => by
                        have hsh : iteratedDeriv r (deriv ψ) (f τ) = iteratedDeriv (r + 1) ψ (f τ) :=
                          (congrFun iteratedDeriv_succ' (f τ)).symm
                        rw [hsh]; exact hψ_bd (r + 1) (by omega) (by omega))
                      (fun i hi1 hij => hf_bd i hi1 (by omega))
                have hexpB : (max B 1) ^ j.1 * (max B 1) = (max B 1) ^ (j.1 + 1) := (pow_succ _ _).symm
                have hBpow : (max B 1) ^ (j.1 + 1) ≤ (max B 1) ^ (m'' + 2) :=
                  pow_le_pow_right₀ (le_max_right B 1) (by omega)
                have hexpU : U ^ j.1 * U ^ (m'' + 2 - j.1) = U ^ (m'' + 2) := by
                  rw [← pow_add, Nat.add_sub_cancel' (by omega)]
                push_cast
                have hprod := mul_le_mul hterm1 hterm2 (abs_nonneg _) (by positivity)
                have hprod2 : (Cfn j : ℝ) * A * (max B 1) ^ j.1 * U ^ j.1 * (max B 1 * U ^ (m'' + 2 - j.1)) ≤
                    (Cfn j : ℝ) * A * (max B 1) ^ (m'' + 2) * U ^ (m'' + 2) := by
                  calc
                    (Cfn j : ℝ) * A * (max B 1) ^ j.1 * U ^ j.1 * (max B 1 * U ^ (m'' + 2 - j.1))
                        = (Cfn j : ℝ) * A * ((max B 1) ^ j.1 * max B 1) * (U ^ j.1 * U ^ (m'' + 2 - j.1)) := by ring
                    _ = (Cfn j : ℝ) * A * (max B 1) ^ (j.1 + 1) * U ^ (m'' + 2) := by rw [hexpB, hexpU]
                    _ ≤ (Cfn j : ℝ) * A * (max B 1) ^ (m'' + 2) * U ^ (m'' + 2) := by
                        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hU _)
                        exact mul_le_mul_of_nonneg_left hBpow (by positivity)
                calc
                  (Nat.choose (m'' + 1) j.1 : ℝ) * |iteratedDeriv j.1 (deriv ψ ∘ f) τ| *
                      |iteratedDeriv (m'' + 1 - j.1) (deriv f) τ|
                      = (Nat.choose (m'' + 1) j.1 : ℝ) * (|iteratedDeriv j.1 (deriv ψ ∘ f) τ| *
                          |iteratedDeriv (m'' + 1 - j.1) (deriv f) τ|) := by ring
                  _ ≤ (Nat.choose (m'' + 1) j.1 : ℝ) * ((Cfn j : ℝ) * A * (max B 1) ^ (m'' + 2) * U ^ (m'' + 2)) :=
                      mul_le_mul_of_nonneg_left (le_trans hprod hprod2) (Nat.cast_nonneg _)
                  _ = (Nat.choose (m'' + 1) j.1 : ℝ) * (Cfn j : ℝ) * A * (max B 1) ^ (m'' + 2) * U ^ (m'' + 2) := by ring
          _ = (C_tot : ℝ) * A * (max B 1) ^ (m'' + 2) * U ^ (m'' + 2) := by
                dsimp [C_tot]
                rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, Nat.cast_sum]

/-- Leibniz-rule bound on higher derivatives of a composition `ψ ∘ f` minus the top linear term
`deriv ψ (f τ) * iteratedDeriv k f τ`. Used for `rho e ∘ h`. -/
theorem iteratedDeriv_comp_sub_linear_bound :
    ∀ (k : ℕ), ∃ C : ℕ, ∀ (ψ f : ℝ → ℝ) (τ : ℝ) (A B U : ℝ),
      0 ≤ A → 0 ≤ B → 0 ≤ U →
      ContDiffAt ℝ k ψ (f τ) → ContDiffAt ℝ k f τ →
      (∀ r : ℕ, 1 ≤ r → r ≤ k → |iteratedDeriv r ψ (f τ)| ≤ A) →
      (∀ j : ℕ, 1 ≤ j → j < k → |iteratedDeriv j f τ| ≤ B * U ^ j) →
      (k ≥ 2 → |iteratedDeriv k (ψ ∘ f) τ - deriv ψ (f τ) * iteratedDeriv k f τ| ≤
        (C : ℝ) * A * (max B 1) ^ k * U ^ k) := by
  have hfull := iteratedDeriv_comp_bound
  -- Now deduce the `k ≥ 2` subtracted-linear bound directly by dropping the `j = 0` term from `iteratedDeriv_mul`!
  intro k
  cases k with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ hk => by omega⟩
  | succ k' =>
    cases k' with
    | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ hk => by omega⟩
    | succ k'' =>
      -- Terms `j = 1, ..., k'' + 1` in `iteratedDeriv_mul` ONLY use `iteratedDeriv i f τ` for `i ≤ k'' + 1 < k'' + 2`!
      have hex_C : ∀ j : Fin (k'' + 1), ∃ Cj : ℕ,
          ∀ (ψ f : ℝ → ℝ) (τ A B U : ℝ),
            0 ≤ A → 0 ≤ B → 0 ≤ U →
            ContDiffAt ℝ (j.1 + 1) ψ (f τ) → ContDiffAt ℝ (j.1 + 1) f τ →
            (∀ r, 1 ≤ r → r ≤ j.1 + 1 → |iteratedDeriv r ψ (f τ)| ≤ A) →
            (∀ i, 1 ≤ i → i ≤ j.1 + 1 → |iteratedDeriv i f τ| ≤ B * U ^ i) →
            |iteratedDeriv (j.1 + 1) (ψ ∘ f) τ| ≤ (Cj : ℝ) * A * (max B 1) ^ (j.1 + 1) * U ^ (j.1 + 1) :=
        fun j => hfull (j.1 + 1) (Nat.succ_pos j.1)
      choose Cfn hCfn using hex_C
      let C_tot : ℕ := ∑ j : Fin (k'' + 1), Nat.choose (k'' + 1) (j.1 + 1) * Cfn j
      refine ⟨C_tot, fun ψ f τ A B U hA hB hU hψ hf hψ_bd hf_bd _ => ?_⟩
      have hderiv_eq : deriv (ψ ∘ f) =ᶠ[nhds τ] fun t => deriv ψ (f t) * deriv f t := by
        have hf_cont : ContinuousAt f τ := hf.continuousAt
        filter_upwards [hf_cont.eventually (contDiffAt_eventually_differentiableAt_real hψ),
          contDiffAt_eventually_differentiableAt_real hf] with t hψt hft
        exact deriv_comp t hψt hft
      have hiter_eq : iteratedDeriv (k'' + 2) (ψ ∘ f) τ =
          iteratedDeriv (k'' + 1) ((deriv ψ ∘ f) * deriv f) τ := by
        rw [iteratedDeriv_succ']
        exact hderiv_eq.iteratedDeriv_eq (k'' + 1)
      have hcd1 : ContDiffAt ℝ ((k'' + 1 : ℕ) : WithTop ℕ∞) (deriv ψ ∘ f) τ :=
        (contDiffAt_deriv_real hψ).comp τ (hf.of_le (by exact_mod_cast (by omega : k'' + 1 ≤ k'' + 2)))
      have hcd2 : ContDiffAt ℝ ((k'' + 1 : ℕ) : WithTop ℕ∞) (deriv f) τ :=
        contDiffAt_deriv_real hf
      rw [hiter_eq, iteratedDeriv_mul (f := deriv ψ ∘ f) (g := deriv f) hcd1 hcd2,
        Finset.sum_range_succ']
      have hterm0 : (Nat.choose (k'' + 1) 0 : ℝ) * iteratedDeriv 0 (deriv ψ ∘ f) τ *
          iteratedDeriv (k'' + 1 - 0) (deriv f) τ = deriv ψ (f τ) * iteratedDeriv (k'' + 2) f τ := by
        simp [iteratedDeriv_succ']
      rw [hterm0, add_sub_cancel_right]
      calc
        |∑ j ∈ Finset.range (k'' + 1),
            (Nat.choose (k'' + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) (deriv ψ ∘ f) τ *
              iteratedDeriv (k'' + 1 - (j + 1)) (deriv f) τ|
            ≤ ∑ j ∈ Finset.range (k'' + 1),
                |(Nat.choose (k'' + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) (deriv ψ ∘ f) τ *
                  iteratedDeriv (k'' + 1 - (j + 1)) (deriv f) τ| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin (k'' + 1),
                (Nat.choose (k'' + 1) (j.1 + 1) : ℝ) * |iteratedDeriv (j.1 + 1) (deriv ψ ∘ f) τ| *
                  |iteratedDeriv (k'' + 1 - (j.1 + 1)) (deriv f) τ| := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ => by
                rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ ∑ j : Fin (k'' + 1),
                ((Nat.choose (k'' + 1) (j.1 + 1) * Cfn j : ℕ) : ℝ) * A * (max B 1) ^ (k'' + 2) * U ^ (k'' + 2) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hterm1 : |iteratedDeriv (j.1 + 1) (deriv ψ ∘ f) τ| ≤
                  (Cfn j : ℝ) * A * (max B 1) ^ (j.1 + 1) * U ^ (j.1 + 1) :=
                hCfn j (deriv ψ) f τ A B U hA hB hU
                  ((contDiffAt_deriv_real hψ).of_le (by exact_mod_cast (by omega : j.1 + 1 ≤ k'' + 1)))
                  (hf.of_le (by exact_mod_cast (by omega : j.1 + 1 ≤ k'' + 2)))
                  (fun r hr1 hrj => by
                    have hsh : iteratedDeriv r (deriv ψ) (f τ) = iteratedDeriv (r + 1) ψ (f τ) :=
                      (congrFun iteratedDeriv_succ' (f τ)).symm
                    rw [hsh]; exact hψ_bd (r + 1) (by omega) (by omega))
                  (fun i hi1 hij => hf_bd i hi1 (by omega))
              have hterm2 : |iteratedDeriv (k'' + 1 - (j.1 + 1)) (deriv f) τ| ≤
                  max B 1 * U ^ (k'' + 1 - j.1) := by
                have hsh : iteratedDeriv (k'' + 1 - (j.1 + 1)) (deriv f) τ =
                    iteratedDeriv (k'' + 1 - j.1) f τ := by
                  have : k'' + 1 - j.1 = (k'' + 1 - (j.1 + 1)) + 1 := by omega
                  rw [this, iteratedDeriv_succ']
                rw [hsh]
                exact le_trans (hf_bd (k'' + 1 - j.1) (by omega) (by omega))
                  (mul_le_mul_of_nonneg_right (le_max_left B 1) (pow_nonneg hU _))
              have hBpow : (max B 1) ^ (j.1 + 1) * max B 1 ≤ (max B 1) ^ (k'' + 2) := by
                rw [← pow_succ]; exact pow_le_pow_right₀ (le_max_right B 1) (by omega)
              have hexpU : U ^ (j.1 + 1) * U ^ (k'' + 1 - j.1) = U ^ (k'' + 2) := by
                rw [← pow_add]; congr 1; omega
              have hprod := mul_le_mul hterm1 hterm2 (abs_nonneg _) (by positivity)
              have hprod2 : (Cfn j : ℝ) * A * (max B 1) ^ (j.1 + 1) * U ^ (j.1 + 1) *
                  (max B 1 * U ^ (k'' + 1 - j.1)) ≤
                  (Cfn j : ℝ) * A * (max B 1) ^ (k'' + 2) * U ^ (k'' + 2) := by
                calc
                  _ = (Cfn j : ℝ) * A * ((max B 1) ^ (j.1 + 1) * max B 1) *
                        (U ^ (j.1 + 1) * U ^ (k'' + 1 - j.1)) := by ring
                  _ ≤ (Cfn j : ℝ) * A * (max B 1) ^ (k'' + 2) * U ^ (k'' + 2) := by
                        rw [hexpU]
                        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBpow (by positivity))
                          (pow_nonneg hU _)
              calc
                (Nat.choose (k'' + 1) (j.1 + 1) : ℝ) * |iteratedDeriv (j.1 + 1) (deriv ψ ∘ f) τ| *
                    |iteratedDeriv (k'' + 1 - (j.1 + 1)) (deriv f) τ|
                    = (Nat.choose (k'' + 1) (j.1 + 1) : ℝ) * (|iteratedDeriv (j.1 + 1) (deriv ψ ∘ f) τ| *
                        |iteratedDeriv (k'' + 1 - (j.1 + 1)) (deriv f) τ|) := by ring
                _ ≤ (Nat.choose (k'' + 1) (j.1 + 1) : ℝ) *
                      ((Cfn j : ℝ) * A * (max B 1) ^ (k'' + 2) * U ^ (k'' + 2)) :=
                    mul_le_mul_of_nonneg_left (le_trans hprod hprod2) (Nat.cast_nonneg _)
                _ = ((Nat.choose (k'' + 1) (j.1 + 1) * Cfn j : ℕ) : ℝ) * A *
                      (max B 1) ^ (k'' + 2) * U ^ (k'' + 2) := by rw [Nat.cast_mul]; ring
        _ = (C_tot : ℝ) * A * (max B 1) ^ (k'' + 2) * U ^ (k'' + 2) := by
              dsimp [C_tot]
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, Nat.cast_sum]

/-! ### Part 3: Smooth Inverse `invG` of `gFun e` on `(0, ∞)` -/

lemma gFun_eq_log_sum {e : ℕ} (he : 1 ≤ e) (x : ℝ) :
    gFun e x = Real.log (∑ k ∈ Finset.range (e + 1), Real.exp ((k : ℝ) * x / (e : ℝ))) := by
  unfold gFun rho
  have hsum_pos : 0 < 1 + ∑ ν ∈ Finset.Icc 1 e, Real.exp (-(ν : ℝ) * x / (e : ℝ)) := by
    have := Finset.sum_nonneg (s := Finset.Icc 1 e)
      (f := fun ν : ℕ => Real.exp (-(ν : ℝ) * x / (e : ℝ))) fun _ _ => (Real.exp_pos _).le
    linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hlog_lhs : x + Real.log (1 + ∑ ν ∈ Finset.Icc 1 e, Real.exp (-(ν : ℝ) * x / (e : ℝ))) =
      Real.log (Real.exp x * (1 + ∑ ν ∈ Finset.Icc 1 e, Real.exp (-(ν : ℝ) * x / (e : ℝ)))) := by
    rw [Real.log_mul hexp_pos.ne' hsum_pos.ne', Real.log_exp]
  rw [hlog_lhs]
  congr 1
  have h1 : 1 + ∑ ν ∈ Finset.Icc 1 e, Real.exp (-(ν : ℝ) * x / (e : ℝ)) =
      ∑ ν ∈ Finset.range (e + 1), Real.exp (-(ν : ℝ) * x / (e : ℝ)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, add_comm]
    congr 1
    refine Finset.sum_bij (fun ν _ => ν - 1) ?_ ?_ ?_ ?_
    · intro ν hν; rw [Finset.mem_Icc] at hν; exact Finset.mem_range.mpr (by omega)
    · intro ν₁ h₁ ν₂ h₂ heq; rw [Finset.mem_Icc] at h₁ h₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    · intro ν hν; rw [Finset.mem_Icc] at hν; rw [Nat.sub_add_cancel hν.1]
  rw [h1, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => Real.exp ((k : ℝ) * x / (e : ℝ))) (e + 1)]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [Finset.mem_range] at hν
  rw [← Real.exp_add]
  congr 1
  have hsub : e + 1 - 1 - ν = e - ν := by omega
  rw [hsub]
  have hcast : ((e - ν : ℕ) : ℝ) = (e : ℝ) - (ν : ℝ) := Nat.cast_sub (by omega)
  rw [hcast]
  have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [he_ne]
  ring

lemma gFun_pos {e : ℕ} (he : 1 ≤ e) (x : ℝ) : 0 < gFun e x := by
  rw [gFun_eq_log_sum he]
  refine Real.log_pos ?_
  have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]; rcases hk with rfl | rfl <;> omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k : ℕ => Real.exp ((k : ℝ) * x / (e : ℝ))) h01 (fun _ _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsum
  simp only [Nat.cast_zero, zero_mul, zero_div, Real.exp_zero, Nat.cast_one, one_mul] at hsum
  linarith [Real.exp_pos (x / (e : ℝ))]

lemma gFun_hasDerivAt {e : ℕ} (he : 1 ≤ e) (x : ℝ) :
    HasDerivAt (gFun e)
      ((∑ k ∈ Finset.range (e + 1), ((k : ℝ) / (e : ℝ)) * Real.exp ((k : ℝ) * x / (e : ℝ))) /
        (∑ k ∈ Finset.range (e + 1), Real.exp ((k : ℝ) * x / (e : ℝ)))) x := by
  have heq : gFun e = fun t => Real.log (∑ k ∈ Finset.range (e + 1), Real.exp ((k : ℝ) * t / (e : ℝ))) :=
    funext (gFun_eq_log_sum he)
  rw [heq]
  have hden_pos : 0 < ∑ k ∈ Finset.range (e + 1), Real.exp ((k : ℝ) * x / (e : ℝ)) := by
    have h0 : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
    exact lt_of_lt_of_le (Real.exp_pos _) (Finset.single_le_sum
      (f := fun k : ℕ => Real.exp ((k : ℝ) * x / (e : ℝ))) (fun _ _ => (Real.exp_pos _).le) h0)
  have hsum_hd : HasDerivAt (fun t => ∑ k ∈ Finset.range (e + 1), Real.exp ((k : ℝ) * t / (e : ℝ)))
      (∑ k ∈ Finset.range (e + 1), ((k : ℝ) / (e : ℝ)) * Real.exp ((k : ℝ) * x / (e : ℝ))) x := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hlin : HasDerivAt (fun t => (k : ℝ) * t / (e : ℝ)) ((k : ℝ) / (e : ℝ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (k : ℝ)).div_const (e : ℝ)
    simpa [mul_comm] using hlin.exp
  exact hsum_hd.log hden_pos.ne'

lemma gFun_deriv_pos {e : ℕ} (he : 1 ≤ e) (x : ℝ) : 0 < deriv (gFun e) x := by
  rw [(gFun_hasDerivAt he x).deriv]
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < ∑ k ∈ Finset.range (e + 1), Real.exp ((k : ℝ) * x / (e : ℝ)) := by
    have h0 : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
    exact lt_of_lt_of_le (Real.exp_pos _) (Finset.single_le_sum
      (f := fun k : ℕ => Real.exp ((k : ℝ) * x / (e : ℝ))) (fun _ _ => (Real.exp_pos _).le) h0)
  have hnum_pos : 0 < ∑ k ∈ Finset.range (e + 1), ((k : ℝ) / (e : ℝ)) * Real.exp ((k : ℝ) * x / (e : ℝ)) := by
    have h1 : 1 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
    have hterm : 0 < (((1 : ℕ) : ℝ) / (e : ℝ)) * Real.exp (((1 : ℕ) : ℝ) * x / (e : ℝ)) := by positivity
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun k : ℕ => ((k : ℝ) / (e : ℝ)) * Real.exp ((k : ℝ) * x / (e : ℝ)))
      (fun _ _ => by positivity) h1)
  exact div_pos hnum_pos hden_pos

lemma gFun_contDiff {e : ℕ} (he : 1 ≤ e) : ContDiff ℝ ⊤ (gFun e) := by
  have heq : gFun e = fun t => Real.log (∑ k ∈ Finset.range (e + 1), Real.exp ((k : ℝ) * t / (e : ℝ))) :=
    funext (gFun_eq_log_sum he)
  rw [heq]
  refine ContDiff.log ?_ fun x => ?_
  · refine ContDiff.sum fun k _ => ?_
    exact ((contDiff_const.mul contDiff_id).div_const _).exp
  · have h0 : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
    exact (lt_of_lt_of_le (Real.exp_pos _)
      (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) h0)).ne'

lemma rho_contDiff {e : ℕ} (he : 1 ≤ e) : ContDiff ℝ ⊤ (rho e) := by
  have heq : rho e = fun x => gFun e x - x := funext fun x => by unfold gFun; ring
  rw [heq]
  exact (gFun_contDiff he).sub contDiff_id

lemma tendsto_gFun_atTop {e : ℕ} : Filter.Tendsto (gFun e) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun x => ?_) Filter.tendsto_id
  dsimp only [id_eq]
  unfold gFun rho
  have h1 : 1 ≤ 1 + ∑ ν ∈ Finset.Icc 1 e, Real.exp (-(ν : ℝ) * x / (e : ℝ)) := by
    have := Finset.sum_nonneg (s := Finset.Icc 1 e)
      (f := fun ν : ℕ => Real.exp (-(ν : ℝ) * x / (e : ℝ))) fun _ _ => (Real.exp_pos _).le
    linarith
  linarith [Real.log_nonneg h1]

lemma tendsto_gFun_atBot {e : ℕ} (he : 1 ≤ e) :
    Filter.Tendsto (gFun e) Filter.atBot (nhds 0) := by
  have heq : gFun e = fun t => Real.log (1 + ∑ k ∈ Finset.Icc 1 e, Real.exp ((k : ℝ) * t / (e : ℝ))) := by
    funext t
    rw [gFun_eq_log_sum he, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.exp_zero, add_comm]
    congr 2
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  rw [heq]
  have hsum_zero : Filter.Tendsto (fun t => ∑ k ∈ Finset.Icc 1 e, Real.exp ((k : ℝ) * t / (e : ℝ)))
      Filter.atBot (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _k ∈ Finset.Icc 1 e, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hc : 0 < (k : ℝ) / (e : ℝ) := by positivity
    have hlin : Filter.Tendsto (fun t : ℝ => (k : ℝ) * t / (e : ℝ)) Filter.atBot Filter.atBot := by
      have : (fun t : ℝ => (k : ℝ) * t / (e : ℝ)) = fun t => ((k : ℝ) / (e : ℝ)) * t := by funext t; ring
      rw [this]
      exact Filter.Tendsto.const_mul_atBot hc Filter.tendsto_id
    exact Real.tendsto_exp_atBot.comp hlin
  have hadd : Filter.Tendsto (fun t => 1 + ∑ k ∈ Finset.Icc 1 e, Real.exp ((k : ℝ) * t / (e : ℝ)))
      Filter.atBot (nhds 1) := by
    simpa using tendsto_const_nhds.add hsum_zero
  simpa [Real.log_one, Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hadd

/-- Log-composition `logGFun e x = log (gFun e x)`, a smooth global diffeomorphism `ℝ ≃ₜ ℝ`. -/
noncomputable def logGFun (e : ℕ) (x : ℝ) : ℝ := Real.log (gFun e x)

lemma logGFun_hasDerivAt {e : ℕ} (he : 1 ≤ e) (x : ℝ) :
    HasDerivAt (logGFun e) (deriv (gFun e) x / gFun e x) x :=
  ((gFun_hasDerivAt he x).deriv ▸ gFun_hasDerivAt he x).log (gFun_pos he x).ne'

lemma logGFun_strictMono {e : ℕ} (he : 1 ≤ e) : StrictMono (logGFun e) :=
  strictMono_of_deriv_pos fun x => by
    rw [(logGFun_hasDerivAt he x).deriv]
    exact div_pos (gFun_deriv_pos he x) (gFun_pos he x)

lemma logGFun_contDiff {e : ℕ} (he : 1 ≤ e) : ContDiff ℝ ⊤ (logGFun e) :=
  (gFun_contDiff he).log fun x => (gFun_pos he x).ne'

lemma logGFun_surjective {e : ℕ} (he : 1 ≤ e) : Function.Surjective (logGFun e) := by
  have htop : Filter.Tendsto (logGFun e) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_gFun_atTop
  have hbot : Filter.Tendsto (logGFun e) Filter.atBot Filter.atBot := by
    have hgt : Filter.Tendsto (gFun e) Filter.atBot (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_gFun_atBot he)
        (Filter.Eventually.of_forall fun x => gFun_pos he x)
    exact Real.tendsto_log_nhdsGT_zero.comp hgt
  intro y
  obtain ⟨a, ha⟩ := (hbot.eventually (Filter.eventually_le_atBot y)).exists
  obtain ⟨b, hb⟩ := (htop.eventually (Filter.eventually_ge_atTop y)).exists
  have hcont : Continuous (logGFun e) := (logGFun_contDiff he).continuous
  by_cases hab : a ≤ b
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx⟩
  · have hmono := logGFun_strictMono he
    have : logGFun e b ≤ logGFun e a := hmono.monotone (le_of_not_ge hab)
    exact ⟨a, le_antisymm ha (le_trans hb this)⟩

/-- Global homeomorphism `ℝ ≃ₜ ℝ` realizing `log ∘ gFun e`. -/
noncomputable def logGFunEquiv (e : ℕ) (he : 1 ≤ e) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (logGFun e) (logGFun_strictMono he) (logGFun_surjective he)).toHomeomorph

lemma logGFunEquiv_contDiff_symm (e : ℕ) (he : 1 ≤ e) :
    ContDiff ℝ ⊤ ((logGFunEquiv e he).symm : ℝ → ℝ) :=
  Homeomorph.contDiff_symm_deriv (logGFunEquiv e he)
    (f' := fun x => deriv (gFun e) x / gFun e x)
    (fun x => (div_pos (gFun_deriv_pos he x) (gFun_pos he x)).ne')
    (fun x => logGFun_hasDerivAt he x)
    (logGFun_contDiff he)

/-- Smooth inverse of `gFun e` on `(0, ∞)`. -/
noncomputable def invG (e : ℕ) (y : ℝ) : ℝ :=
  if he : 1 ≤ e then (logGFunEquiv e he).symm (Real.log y) else 0

lemma invG_contDiffOn {e : ℕ} (he : 1 ≤ e) : ContDiffOn ℝ ⊤ (invG e) (Set.Ioi 0) := by
  have heq : invG e = fun y => (logGFunEquiv e he).symm (Real.log y) := funext fun y => dif_pos he
  rw [heq]
  exact (logGFunEquiv_contDiff_symm e he).comp_contDiffOn
    (contDiffOn_id.log fun y hy => ne_of_gt hy)

lemma invG_gFun {e : ℕ} (he : 1 ≤ e) (x : ℝ) : invG e (gFun e x) = x := by
  unfold invG
  rw [dif_pos he]
  exact (logGFunEquiv e he).symm_apply_apply x

lemma gFun_invG {e : ℕ} (he : 1 ≤ e) {y : ℝ} (hy : 0 < y) : gFun e (invG e y) = y := by
  unfold invG
  rw [dif_pos he]
  have hlog : Real.log (gFun e ((logGFunEquiv e he).symm (Real.log y))) = Real.log y :=
    (logGFunEquiv e he).apply_symm_apply (Real.log y)
  exact Real.log_injOn_pos (gFun_pos he _) hy hlog

lemma invG_strictMonoOn {e : ℕ} (he : 1 ≤ e) : StrictMonoOn (invG e) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge
  push Not at hge
  have hmono : StrictMono (gFun e) := strictMono_of_deriv_pos (gFun_deriv_pos he)
  have := hmono.monotone hge
  rw [gFun_invG he hy₁, gFun_invG he hy₂] at this
  linarith

lemma gFun_eq_log_U {e p : ℕ} (he : 1 ≤ e) (hp : 0 < p) :
    gFun e ((e : ℝ) * Real.log (p : ℝ)) = Real.log ((U e p : ℕ) : ℝ) := by
  rw [gFun_eq_log_sum he]
  congr 1
  unfold U
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (k : ℝ) * ((e : ℝ) * Real.log (p : ℝ)) / (e : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
    field_simp [he_ne]
  rw [harg, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp)]

/-! ### Part 4: Backward Transfer Map `backMap` and Uniform Proximity/Smoothness -/

/-- Column-stochastic backward weight matrix `F_{ij} = m_{ij} / e'_j`. -/
noncomputable def Fmat {b L : ℕ} (W : OrderedWord b L) (t : Fin L)
    (i : Fin (W.w t.castSucc)) (j : Fin (W.w t.succ)) : ℝ :=
  (W.m t i j : ℝ) / (W.e t.succ j : ℝ)

lemma Fmat_nonneg {b L : ℕ} (W : OrderedWord b L) (t : Fin L) (i j) : 0 ≤ Fmat W t i j := by
  unfold Fmat; positivity

lemma Fmat_col_sum {b L : ℕ} (W : OrderedWord b L) (t : Fin L) (j : Fin (W.w t.succ)) :
    ∑ i : Fin (W.w t.castSucc), Fmat W t i j = 1 := by
  unfold Fmat
  rw [← Finset.sum_div, ← Nat.cast_sum, W.col_sum t j,
    div_self (Nat.cast_ne_zero.mpr (W.e_pos t.succ j).ne')]

lemma Fmat_le_one {b L : ℕ} (W : OrderedWord b L) (t : Fin L) (i j) : Fmat W t i j ≤ 1 := by
  calc
    Fmat W t i j ≤ ∑ i', Fmat W t i' j :=
      Finset.single_le_sum (f := fun i' => Fmat W t i' j) (fun _ _ => Fmat_nonneg W t _ _) (Finset.mem_univ i)
    _ = 1 := Fmat_col_sum W t j

/-- One backward step `h_i = invG_{e_i}(∑_j F_{ij} h'_j)`. -/
noncomputable def stepBack {b L : ℕ} (W : OrderedWord b L) (t : Fin L)
    (h' : Fin (W.w t.succ) → ℝ) : Fin (W.w t.castSucc) → ℝ :=
  fun i => invG (W.e t.castSucc i) (∑ j, Fmat W t i j * h' j)

noncomputable def backMapAux {b L : ℕ} (W : OrderedWord b L)
    (hL : Fin (W.w (Fin.last L)) → ℝ) : (d : ℕ) → (hd : d ≤ L) → Fin (W.w ⟨L - d, by omega⟩) → ℝ
  | 0, _ => fun i => hL (Fin.cast rfl i)
  | d + 1, hd =>
    let t : Fin L := ⟨L - (d + 1), by omega⟩
    let prev : Fin (W.w t.succ) → ℝ :=
      fun j => backMapAux W hL d (by omega) (Fin.cast (by congr 1; ext; dsimp [t]; omega) j)
    fun i => stepBack W t prev (Fin.cast rfl i)

/-- Smooth backward trajectory `backMap W t hL` computing masses at date `t` from terminal masses `hL`. -/
noncomputable def backMap {b L : ℕ} (W : OrderedWord b L) (t : Fin (L + 1))
    (hL : Fin (W.w (Fin.last L)) → ℝ) : Fin (W.w t) → ℝ :=
  fun i => backMapAux W hL (L - t.1) (by omega) (Fin.cast (by congr 1; ext; dsimp; omega) i)

lemma backMap_last {b L : ℕ} (W : OrderedWord b L) (hL : Fin (W.w (Fin.last L)) → ℝ) :
    backMap W (Fin.last L) hL = hL := by
  funext i
  unfold backMap
  have hd : L - (Fin.last L).1 = 0 := Nat.sub_self L
  have haux : ∀ (d : ℕ) (hd0 : d = 0) (hle : d ≤ L) (j : Fin (W.w ⟨L - d, by omega⟩)),
      backMapAux W hL d hle j = hL (Fin.cast (by congr 1; ext; dsimp; omega) j) := by
    intro d hd0; subst hd0; intro _ _; rfl
  rw [haux _ hd _ _]
  congr 1

lemma backMap_step {b L : ℕ} (W : OrderedWord b L) (t : Fin L)
    (hL : Fin (W.w (Fin.last L)) → ℝ) :
    backMap W t.castSucc hL = stepBack W t (backMap W t.succ hL) := by
  funext i
  unfold backMap
  have hd : L - t.castSucc.1 = (L - t.succ.1) + 1 := by simp; omega
  have haux : ∀ (d₁ d₂ : ℕ) (heq : d₁ = d₂ + 1) (h1 : d₁ ≤ L) (h2 : d₂ ≤ L)
      (j : Fin (W.w ⟨L - d₁, by omega⟩)),
      backMapAux W hL d₁ h1 j =
        stepBack W ⟨L - (d₂ + 1), by omega⟩
          (fun k => backMapAux W hL d₂ h2 (Fin.cast (by congr 1; ext; dsimp; omega) k))
          (Fin.cast (by congr 1; ext; dsimp; omega) j) := by
    intro d₁ d₂ heq; subst heq; intro _ _ _; rfl
  rw [haux (L - t.castSucc.1) (L - t.succ.1) hd (by omega) (by omega)]
  have ht_eq : (⟨L - (L - t.succ.1 + 1), by omega⟩ : Fin L) = t := by ext; simp; omega
  have hstep_congr : ∀ (t₁ t₂ : Fin L) (ht : t₁ = t₂)
      (f₁ : Fin (W.w t₁.succ) → ℝ) (f₂ : Fin (W.w t₂.succ) → ℝ)
      (hf : ∀ k, f₁ (Fin.cast (by rw [ht]) k) = f₂ k)
      (j₁ : Fin (W.w t₁.castSucc)) (j₂ : Fin (W.w t₂.castSucc))
      (hj : j₁.1 = j₂.1),
      stepBack W t₁ f₁ j₁ = stepBack W t₂ f₂ j₂ := by
    intro t₁ t₂ ht; subst ht; intro f₁ f₂ hf j₁ j₂ hj
    have hfeq : f₁ = f₂ := funext fun k => by simpa using hf k
    have hjeq : j₁ = j₂ := Fin.ext hj
    rw [hfeq, hjeq]
  refine hstep_congr _ t ht_eq _ _ (fun k => ?_) _ i (by simp)
  congr 1

/-- Log-mass vector `h_{t,i} = e_{t,i} log(p_{t,i})` of a realization `s`. -/
noncomputable def hOf {X b L : ℕ} {W : OrderedWord b L} (s : Realization X b L W)
    (t : Fin (L + 1)) (i : Fin (W.w t)) : ℝ :=
  (W.e t i : ℝ) * Real.log (s.P t i : ℝ)

lemma hOf_step_eq {X b L : ℕ} {W : OrderedWord b L} (s : Realization X b L W)
    (t : Fin L) (i : Fin (W.w t.castSucc)) :
    gFun (W.e t.castSucc i) (hOf s t.castSucc i) = ∑ j, Fmat W t i j * hOf s t.succ j := by
  unfold hOf Fmat
  rw [gFun_eq_log_U (W.e_pos t.castSucc i) (s.prime t.castSucc i).pos, s.eq_transfer t i]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (s.prime t.succ j).ne_zero))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow]
  have he_ne : (W.e t.succ j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (W.e_pos t.succ j).ne'
  field_simp [he_ne]

lemma backMap_realization {X b L : ℕ} {W : OrderedWord b L} (s : Realization X b L W)
    (t : Fin (L + 1)) : backMap W t (hOf s (Fin.last L)) = hOf s t := by
  -- Induct on `d = L - t.1`!
  have hgen : ∀ (d : ℕ) (t : Fin (L + 1)), L - t.1 = d → backMap W t (hOf s (Fin.last L)) = hOf s t := by
    intro d
    induction d with
    | zero =>
      intro t ht
      have htL : t = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
      rw [htL, backMap_last]
    | succ d ih =>
      intro t ht
      let t' : Fin L := ⟨t.1, by omega⟩
      have ht_cast : t = t'.castSucc := Fin.ext rfl
      rw [ht_cast, backMap_step, ih t'.succ (by simp [t']; omega)]
      funext i
      unfold stepBack
      rw [← hOf_step_eq s t' i, invG_gFun (W.e_pos t'.castSucc i)]
  exact hgen (L - t.1) t rfl

/-- One-step stability of `stepBack`: if `‖h' - h'_ref‖_1 ≤ 1/2` and `X` is large enough that
`|ρ'_e(x)| ≤ C₁ / X ≤ 1/4` for `x ≥ e log X - 1`, then `stepBack` stays within coordinate
distance `1` of `h_ref` and grows `ℓ¹`-distance by at most `1 + 2 C₁ / X`. -/
private lemma stepBack_contract {X b L : ℕ} {W : OrderedWord b L} (s₀ : Realization X b L W)
    (C₁ : ℝ) (hC₁0 : 0 ≤ C₁)
    (hX_big : 20 * b + 20 ≤ X) (hC₁X : C₁ / (X : ℝ) ≤ 1 / 4)
    (hrho1 : ∀ e, 1 ≤ e → e ≤ b → ∀ x, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x → |deriv (rho e) x| ≤ C₁ / (X : ℝ))
    (t : Fin L) (h' : Fin (W.w t.succ) → ℝ)
    (hdist : ∑ j, |h' j - hOf s₀ t.succ j| ≤ 1 / 2) :
    (∀ i, 0 < ∑ j, Fmat W t i j * h' j) ∧
    (∀ i, |stepBack W t h' i - hOf s₀ t.castSucc i| ≤ 1) ∧
    (∑ i, |stepBack W t h' i - hOf s₀ t.castSucc i| ≤
      (1 + 2 * C₁ / (X : ℝ)) * ∑ j, |h' j - hOf s₀ t.succ j|) := by
  have he_le : ∀ i : Fin (W.w t.castSucc), W.e t.castSucc i ≤ b := fun i =>
    le_trans (Finset.single_le_sum (f := fun i' => W.e t.castSucc i') (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (W.e_sum_le t.castSucc)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have href_ge : ∀ i : Fin (W.w t.castSucc), (W.e t.castSucc i : ℝ) * Real.log (X : ℝ) ≤ hOf s₀ t.castSucc i := by
    intro i; unfold hOf
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hX_pos (by exact_mod_cast (s₀.gt_X _ _).le)) (Nat.cast_nonneg _)
  have hg'_ge : ∀ i : Fin (W.w t.castSucc), ∀ x ∈ Set.Icc (hOf s₀ t.castSucc i - 1) (hOf s₀ t.castSucc i + 1),
      1 - C₁ / (X : ℝ) ≤ deriv (gFun (W.e t.castSucc i)) x := by
    intro i x hx
    have hge_x : (W.e t.castSucc i : ℝ) * Real.log (X : ℝ) - 1 ≤ x := by linarith [href_ge i, hx.1]
    have hrho_bd := hrho1 (W.e t.castSucc i) (W.e_pos _ _) (he_le i) x hge_x
    have hg_d : deriv (gFun (W.e t.castSucc i)) x = 1 + deriv (rho (W.e t.castSucc i)) x := by
      have hd : HasDerivAt (gFun (W.e t.castSucc i)) (1 + deriv (rho (W.e t.castSucc i)) x) x :=
        (hasDerivAt_id x).add ((rho_contDiff (W.e_pos _ _)).differentiable (by simp) x).hasDerivAt
      exact hd.deriv
    rw [hg_d]
    linarith [(abs_le.mp hrho_bd).1]
  have hy_close : ∀ i : Fin (W.w t.castSucc),
      |∑ j, Fmat W t i j * h' j - gFun (W.e t.castSucc i) (hOf s₀ t.castSucc i)| ≤
        ∑ j, Fmat W t i j * |h' j - hOf s₀ t.succ j| := by
    intro i
    rw [hOf_step_eq s₀ t i, ← Finset.sum_sub_distrib]
    calc
      |∑ j, (Fmat W t i j * h' j - Fmat W t i j * hOf s₀ t.succ j)|
          ≤ ∑ j, |Fmat W t i j * h' j - Fmat W t i j * hOf s₀ t.succ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, Fmat W t i j * |h' j - hOf s₀ t.succ j| := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [← mul_sub, abs_mul, abs_of_nonneg (Fmat_nonneg W t i j)]
  have hy_half : ∀ i : Fin (W.w t.castSucc),
      |∑ j, Fmat W t i j * h' j - gFun (W.e t.castSucc i) (hOf s₀ t.castSucc i)| ≤ 1 / 2 := by
    intro i
    calc
      _ ≤ ∑ j, Fmat W t i j * |h' j - hOf s₀ t.succ j| := hy_close i
      _ ≤ ∑ j, 1 * |h' j - hOf s₀ t.succ j| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (Fmat_le_one W t i j) (abs_nonneg _)
      _ = ∑ j, |h' j - hOf s₀ t.succ j| := by simp
      _ ≤ 1 / 2 := hdist
  -- Lower bound `gFun(x_ref) - gFun(x_ref - 1) ≥ 3/4` and `gFun(x_ref + 1) - gFun(x_ref) ≥ 3/4` by MVT!
  have hmvt_diff : ∀ i : Fin (W.w t.castSucc), ∀ a c : ℝ,
      a ∈ Set.Icc (hOf s₀ t.castSucc i - 1) (hOf s₀ t.castSucc i + 1) →
      c ∈ Set.Icc (hOf s₀ t.castSucc i - 1) (hOf s₀ t.castSucc i + 1) →
      a ≤ c → (1 - C₁ / (X : ℝ)) * (c - a) ≤ gFun (W.e t.castSucc i) c - gFun (W.e t.castSucc i) a := by
    intro i a c ha hc hac
    rcases eq_or_lt_of_le hac with rfl | hlt
    · simp
    · have hcont : ContinuousOn (gFun (W.e t.castSucc i)) (Set.Icc a c) :=
        (gFun_contDiff (W.e_pos _ _)).continuous.continuousOn
      have hdiff : ∀ ξ ∈ Set.Ioo a c, HasDerivAt (gFun (W.e t.castSucc i))
          (deriv (gFun (W.e t.castSucc i)) ξ) ξ := fun ξ _ =>
        ((gFun_contDiff (W.e_pos _ _)).differentiable (by simp) ξ).hasDerivAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gFun (W.e t.castSucc i))
        (deriv (gFun (W.e t.castSucc i))) hlt hcont hdiff
      have hξ_mem : ξ ∈ Set.Icc (hOf s₀ t.castSucc i - 1) (hOf s₀ t.castSucc i + 1) :=
        ⟨by linarith [ha.1, hξ.1], by linarith [hc.2, hξ.2]⟩
      have hge := hg'_ge i ξ hξ_mem
      rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hge
      exact hge
  have hy_between : ∀ i : Fin (W.w t.castSucc),
      gFun (W.e t.castSucc i) (hOf s₀ t.castSucc i - 1) < ∑ j, Fmat W t i j * h' j ∧
      ∑ j, Fmat W t i j * h' j < gFun (W.e t.castSucc i) (hOf s₀ t.castSucc i + 1) := by
    intro i
    have hlo := hmvt_diff i (hOf s₀ t.castSucc i - 1) (hOf s₀ t.castSucc i)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hhi := hmvt_diff i (hOf s₀ t.castSucc i) (hOf s₀ t.castSucc i + 1)
      ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have h1 := abs_le.mp (hy_half i)
    constructor <;> linarith
  have hy_pos : ∀ i, 0 < ∑ j, Fmat W t i j * h' j := fun i =>
    lt_trans (gFun_pos (W.e_pos _ _) _) (hy_between i).1
  have hcoord_close : ∀ i, |stepBack W t h' i - hOf s₀ t.castSucc i| ≤ 1 := by
    intro i
    have h1 := invG_strictMonoOn (W.e_pos t.castSucc i) (gFun_pos (W.e_pos _ _) _) (hy_pos i) (hy_between i).1
    have h2 := invG_strictMonoOn (W.e_pos t.castSucc i) (hy_pos i) (gFun_pos (W.e_pos _ _) _) (hy_between i).2
    rw [invG_gFun (W.e_pos _ _)] at h1 h2
    rw [abs_le]
    change -(1 : ℝ) ≤ stepBack W t h' i - hOf s₀ t.castSucc i ∧ stepBack W t h' i - hOf s₀ t.castSucc i ≤ 1
    unfold stepBack
    constructor <;> linarith
  refine ⟨hy_pos, hcoord_close, ?_⟩
  have hcoord_mvt : ∀ i : Fin (W.w t.castSucc),
      (1 - C₁ / (X : ℝ)) * |stepBack W t h' i - hOf s₀ t.castSucc i| ≤
        ∑ j, Fmat W t i j * |h' j - hOf s₀ t.succ j| := by
    intro i
    set x := stepBack W t h' i
    set xr := hOf s₀ t.castSucc i
    have hx_mem : x ∈ Set.Icc (xr - 1) (xr + 1) := by
      have := abs_le.mp (hcoord_close i); exact ⟨by linarith, by linarith⟩
    have hxr_mem : xr ∈ Set.Icc (xr - 1) (xr + 1) := ⟨by linarith, by linarith⟩
    have hgx : gFun (W.e t.castSucc i) x = ∑ j, Fmat W t i j * h' j :=
      gFun_invG (W.e_pos _ _) (hy_pos i)
    have hdiff_le : (1 - C₁ / (X : ℝ)) * |x - xr| ≤ |gFun (W.e t.castSucc i) x - gFun (W.e t.castSucc i) xr| := by
      rcases le_total xr x with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hm := hmvt_diff i xr x hxr_mem hx_mem hle
        exact le_trans hm (le_abs_self _)
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have hm := hmvt_diff i x xr hx_mem hxr_mem hle
        rw [abs_sub_comm]
        exact le_trans hm (le_abs_self _)
    exact le_trans hdiff_le (hgx ▸ hy_close i)
  have hsum_mvt : (1 - C₁ / (X : ℝ)) * ∑ i, |stepBack W t h' i - hOf s₀ t.castSucc i| ≤
      ∑ j, |h' j - hOf s₀ t.succ j| := by
    rw [Finset.mul_sum]
    calc
      ∑ i, (1 - C₁ / (X : ℝ)) * |stepBack W t h' i - hOf s₀ t.castSucc i|
          ≤ ∑ i, ∑ j, Fmat W t i j * |h' j - hOf s₀ t.succ j| := Finset.sum_le_sum fun i _ => hcoord_mvt i
      _ = ∑ j, ∑ i, Fmat W t i j * |h' j - hOf s₀ t.succ j| := Finset.sum_comm
      _ = ∑ j, (∑ i, Fmat W t i j) * |h' j - hOf s₀ t.succ j| :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j, |h' j - hOf s₀ t.succ j| := by simp [Fmat_col_sum]
  have hden_pos : 0 < 1 - C₁ / (X : ℝ) := by linarith
  have hinv_le : (1 - C₁ / (X : ℝ))⁻¹ ≤ 1 + 2 * C₁ / (X : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hden_pos]
    have hnn : 0 ≤ C₁ / (X : ℝ) := div_nonneg hC₁0 hX_pos.le
    have h2eq : 2 * C₁ / (X : ℝ) = 2 * (C₁ / (X : ℝ)) := by ring
    rw [h2eq]
    nlinarith only [hC₁X, hnn]
  have hdiv := (le_div_iff₀' hden_pos).mpr hsum_mvt
  rw [div_eq_inv_mul] at hdiv
  exact le_trans hdiv (mul_le_mul_of_nonneg_right hinv_le (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-- Backward trajectory along the line `τ ↦ h_ref L + τ • u`. -/
noncomputable def hLine {X b L : ℕ} {W : OrderedWord b L} (s₀ : Realization X b L W)
    (u : Fin (W.w (Fin.last L)) → ℝ) (t : Fin (L + 1)) (i : Fin (W.w t)) (τ : ℝ) : ℝ :=
  backMap W t (fun j => hOf s₀ (Fin.last L) j + τ * u j) i

/-- Uniform proximity, smoothness on `(-1, 2)`, and exact backward identity for `hLine`. -/
lemma backMap_line_bounds {X b L : ℕ} {W : OrderedWord b L} (s₀ : Realization X b L W)
    (C₁ : ℝ) (hC₁0 : 0 ≤ C₁)
    (hX_big : 20 * b + 20 ≤ X) (hC₁X : C₁ / (X : ℝ) ≤ 1 / 4)
    (hL_small : (L : ℝ) * (2 * C₁ / (X : ℝ)) ≤ 1 / 2)
    (hrho1 : ∀ e, 1 ≤ e → e ≤ b → ∀ x, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x → |deriv (rho e) x| ≤ C₁ / (X : ℝ))
    (u : Fin (W.w (Fin.last L)) → ℝ) (hu : ∑ j, |u j| ≤ 1 / 8) :
    (∀ (t : Fin (L + 1)) (τ : ℝ), τ ∈ Set.Ioo (-1 : ℝ) 2 →
      ∑ i, |hLine s₀ u t i τ - hOf s₀ t i| ≤ (1 + 2 * C₁ / (X : ℝ)) ^ (L - t.1) * (|τ| * ∑ j, |u j|) ∧
      ∑ i, |hLine s₀ u t i τ - hOf s₀ t i| ≤ 1 / 2) ∧
    (∀ (t : Fin (L + 1)) (i : Fin (W.w t)), ContDiffOn ℝ ⊤ (hLine s₀ u t i) (Set.Ioo (-1 : ℝ) 2)) ∧
    (∀ (t : Fin L) (i : Fin (W.w t.castSucc)) (τ : ℝ), τ ∈ Set.Ioo (-1 : ℝ) 2 →
      gFun (W.e t.castSucc i) (hLine s₀ u t.castSucc i τ) =
        ∑ j, Fmat W t i j * hLine s₀ u t.succ j τ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_le2 : ∀ d : ℕ, d ≤ L → (1 + 2 * C₁ / (X : ℝ)) ^ d ≤ 2 := by
    intro d hd
    have hnn : 0 ≤ 2 * C₁ / (X : ℝ) := by positivity
    have h1 : 1 + 2 * C₁ / (X : ℝ) ≤ Real.exp (2 * C₁ / (X : ℝ)) := by
      linarith [Real.add_one_le_exp (2 * C₁ / (X : ℝ))]
    calc
      (1 + 2 * C₁ / (X : ℝ)) ^ d ≤ (Real.exp (2 * C₁ / (X : ℝ))) ^ d :=
        pow_le_pow_left₀ (by linarith) h1 d
      _ = Real.exp ((d : ℝ) * (2 * C₁ / (X : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1 / 2 : ℝ) := by
        refine Real.exp_le_exp.mpr ?_
        have hdL : (d : ℝ) ≤ (L : ℝ) := by exact_mod_cast hd
        exact le_trans (mul_le_mul_of_nonneg_right hdL hnn) hL_small
      _ ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  -- Prove by induction on `d = L - t.1` that all three properties hold at date `t`!
  have hgen : ∀ (d : ℕ) (t : Fin (L + 1)), L - t.1 = d →
      (∀ τ ∈ Set.Ioo (-1 : ℝ) 2,
        ∑ i, |hLine s₀ u t i τ - hOf s₀ t i| ≤ (1 + 2 * C₁ / (X : ℝ)) ^ d * (|τ| * ∑ j, |u j|) ∧
        ∑ i, |hLine s₀ u t i τ - hOf s₀ t i| ≤ 1 / 2) ∧
      (∀ i, ContDiffOn ℝ ⊤ (hLine s₀ u t i) (Set.Ioo (-1 : ℝ) 2)) := by
    intro d
    induction d with
    | zero =>
      intro t ht
      have htL : t = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
      subst htL
      constructor
      · intro τ hτ
        have heq : ∀ i, hLine s₀ u (Fin.last L) i τ - hOf s₀ (Fin.last L) i = τ * u i := by
          intro i; unfold hLine; rw [backMap_last]; ring
        have hsum : ∑ i, |hLine s₀ u (Fin.last L) i τ - hOf s₀ (Fin.last L) i| = |τ| * ∑ j, |u j| := by
          simp_rw [heq, abs_mul, ← Finset.mul_sum]
        rw [hsum, pow_zero, one_mul]
        refine ⟨le_rfl, ?_⟩
        have hτ2 : |τ| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
        nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (W.w (Fin.last L))))) fun j _ => abs_nonneg (u j)]
      · intro i
        have hfn : hLine s₀ u (Fin.last L) i = fun τ => hOf s₀ (Fin.last L) i + τ * u i := by
          funext τ; unfold hLine; rw [backMap_last]
        rw [hfn]
        exact (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
    | succ d ih =>
      intro t ht
      obtain ⟨t', rfl⟩ : ∃ t' : Fin L, t = t'.castSucc := ⟨⟨t.1, by omega⟩, Fin.ext rfl⟩
      obtain ⟨ih_bd, ih_cd⟩ := ih t'.succ (by simp at ht ⊢; omega)
      have hstep_eq : ∀ i τ, hLine s₀ u t'.castSucc i τ = stepBack W t' (fun j => hLine s₀ u t'.succ j τ) i := by
        intro i τ; unfold hLine; rw [backMap_step]
      have hstep_prop : ∀ τ ∈ Set.Ioo (-1 : ℝ) 2,
          (∀ i, 0 < ∑ j, Fmat W t' i j * hLine s₀ u t'.succ j τ) ∧
          (∑ i, |hLine s₀ u t'.castSucc i τ - hOf s₀ t'.castSucc i| ≤
            (1 + 2 * C₁ / (X : ℝ)) ^ (d + 1) * (|τ| * ∑ j, |u j|)) ∧
          (∑ i, |hLine s₀ u t'.castSucc i τ - hOf s₀ t'.castSucc i| ≤ 1 / 2) := by
        intro τ hτ
        obtain ⟨hprev_pow, hprev_half⟩ := ih_bd τ hτ
        obtain ⟨hy_pos, _, hcontr⟩ := stepBack_contract s₀ C₁ hC₁0 hX_big hC₁X hrho1 t'
          (fun j => hLine s₀ u t'.succ j τ) hprev_half
        simp_rw [hstep_eq]
        have hpow_bd : ∑ i, |stepBack W t' (fun j => hLine s₀ u t'.succ j τ) i - hOf s₀ t'.castSucc i| ≤
            (1 + 2 * C₁ / (X : ℝ)) ^ (d + 1) * (|τ| * ∑ j, |u j|) := by
          calc
            _ ≤ (1 + 2 * C₁ / (X : ℝ)) * ∑ j, |hLine s₀ u t'.succ j τ - hOf s₀ t'.succ j| := hcontr
            _ ≤ (1 + 2 * C₁ / (X : ℝ)) * ((1 + 2 * C₁ / (X : ℝ)) ^ d * (|τ| * ∑ j, |u j|)) :=
                mul_le_mul_of_nonneg_left hprev_pow (by positivity)
            _ = (1 + 2 * C₁ / (X : ℝ)) ^ (d + 1) * (|τ| * ∑ j, |u j|) := by rw [pow_succ']; ring
        refine ⟨hy_pos, hpow_bd, ?_⟩
        have hτ2 : |τ| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
        have h2 := hpow_le2 (d + 1) (by omega)
        have hsu_nn : 0 ≤ ∑ j, |u j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hprod1 : |τ| * ∑ j, |u j| ≤ 2 * (1 / 8) := mul_le_mul hτ2 hu hsu_nn (by norm_num)
        have hprod2 : (1 + 2 * C₁ / (X : ℝ)) ^ (d + 1) * (|τ| * ∑ j, |u j|) ≤ 2 * (2 * (1 / 8)) :=
          mul_le_mul h2 hprod1 (mul_nonneg (abs_nonneg _) hsu_nn) (by norm_num)
        linarith
      refine ⟨fun τ hτ => ⟨(hstep_prop τ hτ).2.1, (hstep_prop τ hτ).2.2⟩, fun i => ?_⟩
      have hfn : hLine s₀ u t'.castSucc i =
          invG (W.e t'.castSucc i) ∘ fun τ => ∑ j, Fmat W t' i j * hLine s₀ u t'.succ j τ := by
        funext τ; exact hstep_eq i τ
      rw [hfn]
      refine (invG_contDiffOn (W.e_pos _ _)).comp ?_ fun τ hτ => (hstep_prop τ hτ).1 i
      exact ContDiffOn.sum fun j _ => contDiffOn_const.mul (ih_cd j)
  refine ⟨fun t τ hτ => (hgen (L - t.1) t rfl).1 τ hτ, fun t i => (hgen (L - t.1) t rfl).2 i, ?_⟩
  intro t i τ hτ
  have hprev_half := ((hgen (L - t.succ.1) t.succ rfl).1 τ hτ).2
  obtain ⟨hy_pos, _, _⟩ := stepBack_contract s₀ C₁ hC₁0 hX_big hC₁X hrho1 t
    (fun j => hLine s₀ u t.succ j τ) hprev_half
  have hstep_eq : hLine s₀ u t.castSucc i τ = stepBack W t (fun j => hLine s₀ u t.succ j τ) i := by
    unfold hLine; rw [backMap_step]
  rw [hstep_eq]
  exact gFun_invG (W.e_pos _ _) (hy_pos i)

/-! ### Part 5: Inductive Derivative Bounds & Taylor Remainder -/

/-- Uniform bound on `∑ i, |iteratedDeriv k (hLine s₀ u t i) τ| ≤ C_{b,k} * ‖u‖_1^k` for `k ≥ 1`. -/
lemma hLine_iteratedDeriv_bound (b : ℕ) :
    ∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 1 ≤ Ck ∧
      ∀ (C₁ : ℝ), 0 ≤ C₁ →
        (∀ e, 1 ≤ e → e ≤ b → ∀ X, 20 * b + 20 ≤ X → ∀ x, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x →
          |deriv (rho e) x| ≤ C₁ / (X : ℝ)) →
        ∀ (X L : ℕ) (W : OrderedWord b L) (s₀ : Realization X b L W),
          20 * b + 20 ≤ X → C₁ / (X : ℝ) ≤ 1 / 4 → (L : ℝ) * (2 * C₁ / (X : ℝ)) ≤ 1 / 2 →
          (L : ℝ) ≤ (X : ℝ) →
          ∀ (u : Fin (W.w (Fin.last L)) → ℝ), ∑ j, |u j| ≤ 1 / 8 →
            ∀ (t : Fin (L + 1)) (τ : ℝ), τ ∈ Set.Ioo (-1 : ℝ) 2 →
              ∑ i, |iteratedDeriv k (hLine s₀ u t i) τ| ≤ Ck * (∑ j, |u j|) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        -- `k = 1`: direct differentiation of `h_i + ρ_{e_i}(h_i) = ∑_j F_{ij} h'_j`!
        refine ⟨2, by norm_num, fun C₁ hC₁0 hrho1 X L W s₀ hX_big hC₁X hL_small _ u hu t τ hτ => ?_⟩
        obtain ⟨hprox, hcd, hg_eq⟩ := backMap_line_bounds s₀ C₁ hC₁0 hX_big hC₁X hL_small
          (fun e he1 heb x hx => hrho1 e he1 heb X hX_big x hx) u hu
        have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow_le2 : ∀ d : ℕ, d ≤ L → (1 + 2 * C₁ / (X : ℝ)) ^ d ≤ 2 := by
          intro d hd
          have h1 : 1 + 2 * C₁ / (X : ℝ) ≤ Real.exp (2 * C₁ / (X : ℝ)) := by
            linarith [Real.add_one_le_exp (2 * C₁ / (X : ℝ))]
          calc
            (1 + 2 * C₁ / (X : ℝ)) ^ d ≤ (Real.exp (2 * C₁ / (X : ℝ))) ^ d :=
              pow_le_pow_left₀ (by positivity) h1 d
            _ = Real.exp ((d : ℝ) * (2 * C₁ / (X : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr
                (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)) hL_small)
            _ ≤ 2 := by
              have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
              nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
        have hgen : ∀ (d : ℕ) (t : Fin (L + 1)), L - t.1 = d →
            ∑ i, |deriv (hLine s₀ u t i) τ| ≤ (1 + 2 * C₁ / (X : ℝ)) ^ d * ∑ j, |u j| := by
          intro d
          induction d with
          | zero =>
            intro t ht
            have htL : t = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
            subst htL
            have hd_eq : ∀ i, deriv (hLine s₀ u (Fin.last L) i) τ = u i := by
              intro i
              have hfn : hLine s₀ u (Fin.last L) i = fun s => hOf s₀ (Fin.last L) i + s * u i := by
                funext s; unfold hLine; rw [backMap_last]
              rw [hfn]
              have hd : HasDerivAt (fun s => hOf s₀ (Fin.last L) i + s * u i) (u i) τ := by
                simpa using ((hasDerivAt_id τ).mul_const (u i)).const_add (hOf s₀ (Fin.last L) i)
              exact hd.deriv
            simp [hd_eq]
          | succ d ihd =>
            intro t ht
            obtain ⟨t', rfl⟩ : ∃ t' : Fin L, t = t'.castSucc := ⟨⟨t.1, by omega⟩, Fin.ext rfl⟩
            have hprev := ihd t'.succ (by simp at ht ⊢; omega)
            have hstep_d : ∀ i : Fin (W.w t'.castSucc),
                (1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ)) *
                  deriv (hLine s₀ u t'.castSucc i) τ =
                ∑ j, Fmat W t' i j * deriv (hLine s₀ u t'.succ j) τ := by
              intro i
              have hev : (fun s => gFun (W.e t'.castSucc i) (hLine s₀ u t'.castSucc i s)) =ᶠ[nhds τ]
                  (fun s => ∑ j, Fmat W t' i j * hLine s₀ u t'.succ j s) :=
                Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun s hs => hg_eq t' i s hs
              have hd_lhs : HasDerivAt (fun s => gFun (W.e t'.castSucc i) (hLine s₀ u t'.castSucc i s))
                  ((1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ)) *
                    deriv (hLine s₀ u t'.castSucc i) τ) τ := by
                have hg_hd : HasDerivAt (gFun (W.e t'.castSucc i))
                    (1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ))
                    (hLine s₀ u t'.castSucc i τ) :=
                  (hasDerivAt_id _).add
                    ((rho_contDiff (W.e_pos _ _)).differentiable (by simp) _).hasDerivAt
                have hh_hd : HasDerivAt (hLine s₀ u t'.castSucc i) (deriv (hLine s₀ u t'.castSucc i) τ) τ :=
                  ((hcd t'.castSucc i).contDiffAt (isOpen_Ioo.mem_nhds hτ)).differentiableAt (by simp) |>.hasDerivAt
                exact hg_hd.comp τ hh_hd
              have hd_rhs : HasDerivAt (fun s => ∑ j, Fmat W t' i j * hLine s₀ u t'.succ j s)
                  (∑ j, Fmat W t' i j * deriv (hLine s₀ u t'.succ j) τ) τ := by
                refine HasDerivAt.fun_sum fun j _ => ?_
                have hj := ((hcd t'.succ j).contDiffAt (isOpen_Ioo.mem_nhds hτ)).differentiableAt (by simp) |>.hasDerivAt
                exact hj.const_mul (Fmat W t' i j)
              rw [← hd_lhs.deriv, hev.deriv_eq, hd_rhs.deriv]
            have hrow_bd : ∀ i : Fin (W.w t'.castSucc),
                (1 - C₁ / (X : ℝ)) * |deriv (hLine s₀ u t'.castSucc i) τ| ≤
                  ∑ j, Fmat W t' i j * |deriv (hLine s₀ u t'.succ j) τ| := by
              intro i
              have he_le : W.e t'.castSucc i ≤ b := le_trans
                (Finset.single_le_sum (f := fun i' => W.e t'.castSucc i') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
                (W.e_sum_le t'.castSucc)
              have hi_close : |hLine s₀ u t'.castSucc i τ - hOf s₀ t'.castSucc i| ≤ 1 / 2 :=
                le_trans (Finset.single_le_sum (f := fun i' => |hLine s₀ u t'.castSucc i' τ - hOf s₀ t'.castSucc i'|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (hprox t'.castSucc τ hτ).2
              have hx_ge : (W.e t'.castSucc i : ℝ) * Real.log (X : ℝ) - 1 ≤ hLine s₀ u t'.castSucc i τ := by
                have href : (W.e t'.castSucc i : ℝ) * Real.log (X : ℝ) ≤ hOf s₀ t'.castSucc i := by
                  unfold hOf; exact mul_le_mul_of_nonneg_left
                    (Real.log_le_log hX_pos (by exact_mod_cast (s₀.gt_X _ _).le)) (Nat.cast_nonneg _)
                linarith [(abs_le.mp hi_close).1]
              have hrho_bd := hrho1 (W.e t'.castSucc i) (W.e_pos _ _) he_le X hX_big _ hx_ge
              have hcoef : 1 - C₁ / (X : ℝ) ≤ |1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ)| := by
                have h1 : 1 - C₁ / (X : ℝ) ≤ 1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ) := by
                  linarith [(abs_le.mp hrho_bd).1]
                exact le_trans h1 (le_abs_self _)
              calc
                (1 - C₁ / (X : ℝ)) * |deriv (hLine s₀ u t'.castSucc i) τ|
                    ≤ |1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ)| *
                        |deriv (hLine s₀ u t'.castSucc i) τ| :=
                      mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
                _ = |(1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ)) *
                        deriv (hLine s₀ u t'.castSucc i) τ| := (abs_mul _ _).symm
                _ = |∑ j, Fmat W t' i j * deriv (hLine s₀ u t'.succ j) τ| := by rw [hstep_d i]
                _ ≤ ∑ j, |Fmat W t' i j * deriv (hLine s₀ u t'.succ j) τ| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ j, Fmat W t' i j * |deriv (hLine s₀ u t'.succ j) τ| :=
                      Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (Fmat_nonneg W t' i j)]
            have hsum_bd : (1 - C₁ / (X : ℝ)) * ∑ i, |deriv (hLine s₀ u t'.castSucc i) τ| ≤
                ∑ j, |deriv (hLine s₀ u t'.succ j) τ| := by
              rw [Finset.mul_sum]
              calc
                _ ≤ ∑ i, ∑ j, Fmat W t' i j * |deriv (hLine s₀ u t'.succ j) τ| :=
                      Finset.sum_le_sum fun i _ => hrow_bd i
                _ = ∑ j, (∑ i, Fmat W t' i j) * |deriv (hLine s₀ u t'.succ j) τ| := by
                      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
                _ = ∑ j, |deriv (hLine s₀ u t'.succ j) τ| := by simp [Fmat_col_sum]
            have hden_pos : 0 < 1 - C₁ / (X : ℝ) := by linarith
            have hinv_le : (1 - C₁ / (X : ℝ))⁻¹ ≤ 1 + 2 * C₁ / (X : ℝ) := by
              rw [inv_le_iff_one_le_mul₀ hden_pos]
              have hnn : 0 ≤ C₁ / (X : ℝ) := by positivity
              have h2eq : 2 * C₁ / (X : ℝ) = 2 * (C₁ / (X : ℝ)) := by ring
              rw [h2eq]
              nlinarith only [hC₁X, hnn]
            have hdiv := (le_div_iff₀' hden_pos).mpr hsum_bd
            rw [div_eq_inv_mul] at hdiv
            calc
              _ ≤ (1 + 2 * C₁ / (X : ℝ)) * ∑ j, |deriv (hLine s₀ u t'.succ j) τ| :=
                    le_trans hdiv (mul_le_mul_of_nonneg_right hinv_le (Finset.sum_nonneg fun _ _ => abs_nonneg _))
              _ ≤ (1 + 2 * C₁ / (X : ℝ)) * ((1 + 2 * C₁ / (X : ℝ)) ^ d * ∑ j, |u j|) :=
                    mul_le_mul_of_nonneg_left hprev (by positivity)
              _ = (1 + 2 * C₁ / (X : ℝ)) ^ (d + 1) * ∑ j, |u j| := by rw [pow_succ']; ring
        have h1 := hgen (L - t.1) t rfl
        have h2 := hpow_le2 (L - t.1) (Nat.sub_le L t.1)
        change ∑ i, |iteratedDeriv 1 (hLine s₀ u t i) τ| ≤ 2 * (∑ j, |u j|) ^ 1
        simp_rw [iteratedDeriv_one]
        rw [pow_one]
        exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      | succ k'' =>
        -- `k = k'' + 2 ≥ 2`: use induction for `1 ≤ j < k` and `iteratedDeriv_comp_sub_linear_bound`!
        let m := k'' + 2
        have hex_prev : ∀ j : Fin (k'' + 1), ∃ Cj : ℝ, 1 ≤ Cj ∧
            ∀ (C₁ : ℝ), 0 ≤ C₁ →
              (∀ e, 1 ≤ e → e ≤ b → ∀ X, 20 * b + 20 ≤ X → ∀ x, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x →
                |deriv (rho e) x| ≤ C₁ / (X : ℝ)) →
              ∀ (X L : ℕ) (W : OrderedWord b L) (s₀ : Realization X b L W),
                20 * b + 20 ≤ X → C₁ / (X : ℝ) ≤ 1 / 4 → (L : ℝ) * (2 * C₁ / (X : ℝ)) ≤ 1 / 2 →
                (L : ℝ) ≤ (X : ℝ) →
                ∀ (u : Fin (W.w (Fin.last L)) → ℝ), ∑ j, |u j| ≤ 1 / 8 →
                  ∀ (t : Fin (L + 1)) (τ : ℝ), τ ∈ Set.Ioo (-1 : ℝ) 2 →
                    ∑ i, |iteratedDeriv (j.1 + 1) (hLine s₀ u t i) τ| ≤ Cj * (∑ r, |u r|) ^ (j.1 + 1) :=
          fun j => ih (j.1 + 1) (by omega) (Nat.succ_pos _)
        choose Cprev hCprev1 hCprev using hex_prev
        let B_prev : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ Cprev
        have hB1 : 1 ≤ B_prev := le_trans (hCprev1 0) (Finset.le_sup' Cprev (Finset.mem_univ 0))
        have hex_rho : ∀ r : Fin m, ∃ Ar : ℝ, 0 ≤ Ar ∧
            ∀ e, 1 ≤ e → e ≤ b → ∀ X, 20 * b + 20 ≤ X → ∀ x, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x →
              |iteratedDeriv (r.1 + 1) (rho e) x| ≤ Ar / (X : ℝ) :=
          fun r => iteratedDeriv_rho_bound b (r.1 + 1)
        choose Arho hArho0 hArho using hex_rho
        let A_rho : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Arho
        have hA0 : 0 ≤ A_rho := le_trans (hArho0 ⟨0, by omega⟩) (Finset.le_sup' Arho (Finset.mem_univ _))
        obtain ⟨C_sub, hC_sub⟩ := iteratedDeriv_comp_sub_linear_bound m
        let F_const : ℝ := (b : ℝ) * ((C_sub : ℝ) * A_rho * B_prev ^ m)
        refine ⟨max (4 * F_const) 1, le_max_right _ _,
          fun C₁ hC₁0 hrho1 X L W s₀ hX_big hC₁X hL_small hLX u hu t τ hτ => ?_⟩
        obtain ⟨hprox, hcd, hg_eq⟩ := backMap_line_bounds s₀ C₁ hC₁0 hX_big hC₁X hL_small
          (fun e he1 heb x hx => hrho1 e he1 heb X hX_big x hx) u hu
        have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
        have hU0 : 0 ≤ ∑ j, |u j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hpow_le2 : ∀ d : ℕ, d ≤ L → (1 + 2 * C₁ / (X : ℝ)) ^ d ≤ 2 := by
          intro d hd
          have h1 : 1 + 2 * C₁ / (X : ℝ) ≤ Real.exp (2 * C₁ / (X : ℝ)) := by
            linarith [Real.add_one_le_exp (2 * C₁ / (X : ℝ))]
          calc
            (1 + 2 * C₁ / (X : ℝ)) ^ d ≤ (Real.exp (2 * C₁ / (X : ℝ))) ^ d :=
              pow_le_pow_left₀ (by positivity) h1 d
            _ = Real.exp ((d : ℝ) * (2 * C₁ / (X : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr
                (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)) hL_small)
            _ ≤ 2 := by
              have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
              nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
        have hgen : ∀ (d : ℕ) (t : Fin (L + 1)), L - t.1 = d →
            ∑ i, |iteratedDeriv m (hLine s₀ u t i) τ| ≤
              (d : ℝ) * (1 + 2 * C₁ / (X : ℝ)) ^ d * (F_const / (X : ℝ) * (∑ j, |u j|) ^ m) := by
          intro d
          induction d with
          | zero =>
            intro t ht
            have htL : t = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
            subst htL
            have hzero : ∀ i, iteratedDeriv m (hLine s₀ u (Fin.last L) i) τ = 0 := by
              intro i
              have hfn : hLine s₀ u (Fin.last L) i = fun s => hOf s₀ (Fin.last L) i + s * u i := by
                funext s; unfold hLine; rw [backMap_last]
              rw [hfn]
              have hd1 : deriv (fun s => hOf s₀ (Fin.last L) i + s * u i) = fun _ => u i := by
                funext s
                have hd : HasDerivAt (fun x => hOf s₀ (Fin.last L) i + x * u i) (u i) s := by
                  simpa using ((hasDerivAt_id s).mul_const (u i)).const_add (hOf s₀ (Fin.last L) i)
                exact hd.deriv
              have hm_eq : m = (k'' + 1) + 1 := rfl
              rw [hm_eq, iteratedDeriv_succ', hd1, iteratedDeriv_succ', deriv_const']
              exact iteratedDeriv_const_zero (n := k'')
            simp [hzero]
          | succ d ihd =>
            intro t ht
            obtain ⟨t', rfl⟩ : ∃ t' : Fin L, t = t'.castSucc := ⟨⟨t.1, by omega⟩, Fin.ext rfl⟩
            have hprev := ihd t'.succ (by simp at ht ⊢; omega)
            have hstep_bd : (1 - C₁ / (X : ℝ)) * ∑ i, |iteratedDeriv m (hLine s₀ u t'.castSucc i) τ| ≤
                ∑ j, |iteratedDeriv m (hLine s₀ u t'.succ j) τ| + F_const / (X : ℝ) * (∑ j, |u j|) ^ m := by
              have hrow : ∀ i : Fin (W.w t'.castSucc),
                  (1 - C₁ / (X : ℝ)) * |iteratedDeriv m (hLine s₀ u t'.castSucc i) τ| ≤
                    (∑ j, Fmat W t' i j * |iteratedDeriv m (hLine s₀ u t'.succ j) τ|) +
                      (C_sub : ℝ) * (A_rho / (X : ℝ)) * B_prev ^ m * (∑ j, |u j|) ^ m := by
                intro i
                have he_le : W.e t'.castSucc i ≤ b := le_trans
                  (Finset.single_le_sum (f := fun i' => W.e t'.castSucc i') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
                  (W.e_sum_le t'.castSucc)
                have hi_close : |hLine s₀ u t'.castSucc i τ - hOf s₀ t'.castSucc i| ≤ 1 / 2 :=
                  le_trans (Finset.single_le_sum (f := fun i' => |hLine s₀ u t'.castSucc i' τ - hOf s₀ t'.castSucc i'|)
                    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (hprox t'.castSucc τ hτ).2
                have hx_ge : (W.e t'.castSucc i : ℝ) * Real.log (X : ℝ) - 1 ≤ hLine s₀ u t'.castSucc i τ := by
                  have href : (W.e t'.castSucc i : ℝ) * Real.log (X : ℝ) ≤ hOf s₀ t'.castSucc i := by
                    unfold hOf; exact mul_le_mul_of_nonneg_left
                      (Real.log_le_log hX_pos (by exact_mod_cast (s₀.gt_X _ _).le)) (Nat.cast_nonneg _)
                  linarith [(abs_le.mp hi_close).1]
                have hcd_i : ContDiffAt ℝ ⊤ (hLine s₀ u t'.castSucc i) τ :=
                  (hcd t'.castSucc i).contDiffAt (isOpen_Ioo.mem_nhds hτ)
                have hcd_rho : ContDiffAt ℝ ⊤ (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ) :=
                  (rho_contDiff (W.e_pos _ _)).contDiffAt
                have hev : (fun s => hLine s₀ u t'.castSucc i s + rho (W.e t'.castSucc i) (hLine s₀ u t'.castSucc i s)) =ᶠ[nhds τ]
                    (fun s => ∑ j, Fmat W t' i j * hLine s₀ u t'.succ j s) :=
                  Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun s hs => hg_eq t' i s hs
                have hiter_eq : iteratedDeriv m (hLine s₀ u t'.castSucc i) τ +
                    iteratedDeriv m (rho (W.e t'.castSucc i) ∘ hLine s₀ u t'.castSucc i) τ =
                    ∑ j, Fmat W t' i j * iteratedDeriv m (hLine s₀ u t'.succ j) τ := by
                  have hlhs := iteratedDeriv_add (n := m) (f := hLine s₀ u t'.castSucc i)
                    (g := rho (W.e t'.castSucc i) ∘ hLine s₀ u t'.castSucc i)
                    (hcd_i.of_le le_top) ((hcd_rho.comp τ hcd_i).of_le le_top)
                  have hrhs : iteratedDeriv m (fun s => ∑ j, Fmat W t' i j * hLine s₀ u t'.succ j s) τ =
                      ∑ j, Fmat W t' i j * iteratedDeriv m (hLine s₀ u t'.succ j) τ := by
                    have hsum_cd : ∀ j ∈ (Finset.univ : Finset (Fin (W.w t'.succ))),
                        ContDiffAt ℝ (m : WithTop ℕ∞) (fun s => Fmat W t' i j * hLine s₀ u t'.succ j s) τ := fun j _ =>
                      (contDiffAt_const.mul ((hcd t'.succ j).contDiffAt (isOpen_Ioo.mem_nhds hτ))).of_le le_top
                    rw [iteratedDeriv_fun_sum hsum_cd]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    exact iteratedDeriv_const_mul (Fmat W t' i j)
                      (((hcd t'.succ j).contDiffAt (isOpen_Ioo.mem_nhds hτ)).of_le le_top)
                  rw [← hlhs, ← hrhs]
                  exact hev.iteratedDeriv_eq m
                have hsub := hC_sub (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i) τ
                  (A_rho / (X : ℝ)) B_prev (∑ j, |u j|)
                  (div_nonneg hA0 hX_pos.le) (by linarith) hU0
                  (hcd_rho.of_le le_top) (hcd_i.of_le le_top)
                  (fun r hr1 hrm => by
                    have hAr := hArho ⟨r - 1, by omega⟩ (W.e t'.castSucc i) (W.e_pos _ _) he_le X hX_big _ hx_ge
                    have hr_eq : (⟨r - 1, by omega⟩ : Fin m).1 + 1 = r := by dsimp; omega
                    rw [hr_eq] at hAr
                    exact le_trans hAr (div_le_div_of_nonneg_right
                      (Finset.le_sup' Arho (Finset.mem_univ ⟨r - 1, by omega⟩)) hX_pos.le))
                  (fun j hj1 hjm => by
                    have h1 := hCprev ⟨j - 1, by omega⟩ C₁ hC₁0 hrho1 X L W s₀ hX_big hC₁X hL_small hLX u hu t'.castSucc τ hτ
                    have hj_eq : (⟨j - 1, by omega⟩ : Fin (k'' + 1)).1 + 1 = j := by dsimp; omega
                    rw [hj_eq] at h1
                    have hsingle : |iteratedDeriv j (hLine s₀ u t'.castSucc i) τ| ≤
                        ∑ i', |iteratedDeriv j (hLine s₀ u t'.castSucc i') τ| :=
                      Finset.single_le_sum
                        (f := fun i' => |iteratedDeriv j (hLine s₀ u t'.castSucc i') τ|)
                        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
                    exact le_trans (le_trans hsingle h1)
                      (mul_le_mul_of_nonneg_right (Finset.le_sup' Cprev (Finset.mem_univ ⟨j - 1, by omega⟩)) (pow_nonneg hU0 _)))
                  (by omega)
                rw [max_eq_left hB1] at hsub
                have hrho1_bd := hrho1 (W.e t'.castSucc i) (W.e_pos _ _) he_le X hX_big _ hx_ge
                have hcoef : 1 - C₁ / (X : ℝ) ≤ |1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ)| := by
                  have h1 : 1 - C₁ / (X : ℝ) ≤ 1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ) := by
                    linarith [(abs_le.mp hrho1_bd).1]
                  exact le_trans h1 (le_abs_self _)
                have hlin_eq : (1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ)) *
                    iteratedDeriv m (hLine s₀ u t'.castSucc i) τ =
                    (∑ j, Fmat W t' i j * iteratedDeriv m (hLine s₀ u t'.succ j) τ) -
                    (iteratedDeriv m (rho (W.e t'.castSucc i) ∘ hLine s₀ u t'.castSucc i) τ -
                      deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ) *
                        iteratedDeriv m (hLine s₀ u t'.castSucc i) τ) := by
                  linarith
                have hsum_abs : |∑ j, Fmat W t' i j * iteratedDeriv m (hLine s₀ u t'.succ j) τ| ≤
                    ∑ j, Fmat W t' i j * |iteratedDeriv m (hLine s₀ u t'.succ j) τ| := by
                  calc
                    _ ≤ ∑ j, |Fmat W t' i j * iteratedDeriv m (hLine s₀ u t'.succ j) τ| := Finset.abs_sum_le_sum_abs _ _
                    _ = _ := Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (Fmat_nonneg W t' i j)]
                calc
                  (1 - C₁ / (X : ℝ)) * |iteratedDeriv m (hLine s₀ u t'.castSucc i) τ|
                      ≤ |1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ)| *
                          |iteratedDeriv m (hLine s₀ u t'.castSucc i) τ| :=
                        mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
                  _ = |(1 + deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ)) *
                          iteratedDeriv m (hLine s₀ u t'.castSucc i) τ| := (abs_mul _ _).symm
                  _ ≤ |∑ j, Fmat W t' i j * iteratedDeriv m (hLine s₀ u t'.succ j) τ| +
                        |iteratedDeriv m (rho (W.e t'.castSucc i) ∘ hLine s₀ u t'.castSucc i) τ -
                          deriv (rho (W.e t'.castSucc i)) (hLine s₀ u t'.castSucc i τ) *
                            iteratedDeriv m (hLine s₀ u t'.castSucc i) τ| := by
                        rw [hlin_eq]; exact abs_sub _ _
                  _ ≤ (∑ j, Fmat W t' i j * |iteratedDeriv m (hLine s₀ u t'.succ j) τ|) +
                        (C_sub : ℝ) * (A_rho / (X : ℝ)) * B_prev ^ m * (∑ j, |u j|) ^ m :=
                        add_le_add hsum_abs hsub
              rw [Finset.mul_sum]
              calc
                ∑ i, (1 - C₁ / (X : ℝ)) * |iteratedDeriv m (hLine s₀ u t'.castSucc i) τ|
                    ≤ ∑ i, ((∑ j, Fmat W t' i j * |iteratedDeriv m (hLine s₀ u t'.succ j) τ|) +
                        (C_sub : ℝ) * (A_rho / (X : ℝ)) * B_prev ^ m * (∑ j, |u j|) ^ m) :=
                      Finset.sum_le_sum fun i _ => hrow i
                _ = (∑ i, ∑ j, Fmat W t' i j * |iteratedDeriv m (hLine s₀ u t'.succ j) τ|) +
                      (W.w t'.castSucc : ℝ) * ((C_sub : ℝ) * (A_rho / (X : ℝ)) * B_prev ^ m * (∑ j, |u j|) ^ m) := by
                      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                _ ≤ (∑ j, |iteratedDeriv m (hLine s₀ u t'.succ j) τ|) + F_const / (X : ℝ) * (∑ j, |u j|) ^ m := by
                      have hcol : ∑ i, ∑ j, Fmat W t' i j * |iteratedDeriv m (hLine s₀ u t'.succ j) τ| =
                          ∑ j, |iteratedDeriv m (hLine s₀ u t'.succ j) τ| := by
                        rw [Finset.sum_comm]
                        simp_rw [← Finset.sum_mul, Fmat_col_sum, one_mul]
                      rw [hcol]
                      refine add_le_add le_rfl ?_
                      have hw_le : (W.w t'.castSucc : ℝ) ≤ (b : ℝ) := by exact_mod_cast W.w_le t'.castSucc
                      have hterm_nn : 0 ≤ (C_sub : ℝ) * (A_rho / (X : ℝ)) * B_prev ^ m * (∑ j, |u j|) ^ m := by positivity
                      calc
                        (W.w t'.castSucc : ℝ) * ((C_sub : ℝ) * (A_rho / (X : ℝ)) * B_prev ^ m * (∑ j, |u j|) ^ m)
                            ≤ (b : ℝ) * ((C_sub : ℝ) * (A_rho / (X : ℝ)) * B_prev ^ m * (∑ j, |u j|) ^ m) :=
                              mul_le_mul_of_nonneg_right hw_le hterm_nn
                        _ = F_const / (X : ℝ) * (∑ j, |u j|) ^ m := by dsimp [F_const]; ring
            have hden_pos : 0 < 1 - C₁ / (X : ℝ) := by linarith
            have hinv_le : (1 - C₁ / (X : ℝ))⁻¹ ≤ 1 + 2 * C₁ / (X : ℝ) := by
              rw [inv_le_iff_one_le_mul₀ hden_pos]
              have hnn : 0 ≤ C₁ / (X : ℝ) := by positivity
              have h2eq : 2 * C₁ / (X : ℝ) = 2 * (C₁ / (X : ℝ)) := by ring
              rw [h2eq]
              nlinarith only [hC₁X, hnn]
            have hdiv := (le_div_iff₀' hden_pos).mpr hstep_bd
            rw [div_eq_inv_mul] at hdiv
            set q := 1 + 2 * C₁ / (X : ℝ)
            have hq1 : 1 ≤ q := by
              dsimp [q]; linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC₁0) hX_pos.le]
            have hF_nn : 0 ≤ F_const / (X : ℝ) * (∑ j, |u j|) ^ m := by positivity
            have hsum_nn : 0 ≤ ∑ j, |iteratedDeriv m (hLine s₀ u t'.succ j) τ| + F_const / (X : ℝ) * (∑ j, |u j|) ^ m :=
              add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hF_nn
            calc
              ∑ i, |iteratedDeriv m (hLine s₀ u t'.castSucc i) τ|
                  ≤ q * (∑ j, |iteratedDeriv m (hLine s₀ u t'.succ j) τ| + F_const / (X : ℝ) * (∑ j, |u j|) ^ m) :=
                    le_trans hdiv (mul_le_mul_of_nonneg_right hinv_le hsum_nn)
              _ ≤ q * ((d : ℝ) * q ^ d * (F_const / (X : ℝ) * (∑ j, |u j|) ^ m) +
                    F_const / (X : ℝ) * (∑ j, |u j|) ^ m) :=
                    mul_le_mul_of_nonneg_left (add_le_add hprev le_rfl) (by linarith)
              _ = ((d : ℝ) * q ^ (d + 1) + q) * (F_const / (X : ℝ) * (∑ j, |u j|) ^ m) := by
                    rw [pow_succ']; ring
              _ ≤ ((d : ℝ) * q ^ (d + 1) + q ^ (d + 1)) * (F_const / (X : ℝ) * (∑ j, |u j|) ^ m) := by
                    refine mul_le_mul_of_nonneg_right ?_ hF_nn
                    have hqp : q ≤ q ^ (d + 1) := by
                      calc q = q ^ 1 := (pow_one q).symm
                        _ ≤ q ^ (d + 1) := pow_le_pow_right₀ hq1 (Nat.succ_pos d)
                    linarith
              _ = ((d + 1 : ℕ) : ℝ) * q ^ (d + 1) * (F_const / (X : ℝ) * (∑ j, |u j|) ^ m) := by
                    push_cast; ring
        have h1 := hgen (L - t.1) t rfl
        have hd_le_L : ((L - t.1 : ℕ) : ℝ) ≤ (X : ℝ) :=
          le_trans (by exact_mod_cast Nat.sub_le L t.1) hLX
        have hq_le2 : (1 + 2 * C₁ / (X : ℝ)) ^ (L - t.1) ≤ 2 := hpow_le2 (L - t.1) (Nat.sub_le L t.1)
        have hF_nn : 0 ≤ F_const / (X : ℝ) * (∑ j, |u j|) ^ m := by positivity
        calc
          ∑ i, |iteratedDeriv m (hLine s₀ u t i) τ|
              ≤ ((L - t.1 : ℕ) : ℝ) * (1 + 2 * C₁ / (X : ℝ)) ^ (L - t.1) *
                  (F_const / (X : ℝ) * (∑ j, |u j|) ^ m) := h1
          _ ≤ (X : ℝ) * 2 * (F_const / (X : ℝ) * (∑ j, |u j|) ^ m) := by
                refine mul_le_mul_of_nonneg_right ?_ hF_nn
                exact mul_le_mul hd_le_L hq_le2 (by positivity) hX_pos.le
          _ = 2 * F_const * (∑ j, |u j|) ^ m := by field_simp [hX_pos.ne']
          _ ≤ max (4 * F_const) 1 * (∑ j, |u j|) ^ m := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hU0 _)
                exact le_trans (by linarith [show 0 ≤ F_const by positivity]) (le_max_left _ _)

/-- Normalized prime coordinate along the line: `φ_{t,i}(τ) = exp((hLine t i τ - hRef t i) / e_{t,i})`. -/
noncomputable def normCoord {X b L : ℕ} {W : OrderedWord b L} (s₀ : Realization X b L W)
    (u : Fin (W.w (Fin.last L)) → ℝ) (t : Fin (L + 1)) (i : Fin (W.w t)) (τ : ℝ) : ℝ :=
  Real.exp ((hLine s₀ u t i τ - hOf s₀ t i) / (W.e t i : ℝ))

lemma normCoord_at_one {X b L : ℕ} {W : OrderedWord b L} (s₀ s : Realization X b L W)
    (t : Fin (L + 1)) (i : Fin (W.w t)) :
    normCoord s₀ (fun j => hOf s (Fin.last L) j - hOf s₀ (Fin.last L) j) t i 1 =
      (s.P t i : ℝ) / (s₀.P t i : ℝ) := by
  unfold normCoord hLine
  have hL : (fun j => hOf s₀ (Fin.last L) j + 1 * (hOf s (Fin.last L) j - hOf s₀ (Fin.last L) j)) =
      hOf s (Fin.last L) := by funext j; ring
  rw [hL, backMap_realization s t]
  unfold hOf
  have he_ne : (W.e t i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (W.e_pos t i).ne'
  have harg : ((W.e t i : ℝ) * Real.log (s.P t i : ℝ) - (W.e t i : ℝ) * Real.log (s₀.P t i : ℝ)) /
      (W.e t i : ℝ) = Real.log (s.P t i : ℝ) - Real.log (s₀.P t i : ℝ) := by
    field_simp [he_ne]
  rw [harg, Real.exp_sub, Real.exp_log (Nat.cast_pos.mpr (s.prime t i).pos),
    Real.exp_log (Nat.cast_pos.mpr (s₀.prime t i).pos)]

/-- Uniform bound on `|iteratedDeriv m (normCoord s₀ u t i) τ| ≤ C'_{b,m} * ‖u‖_1^m` for `m ≥ 1`. -/
lemma normCoord_iteratedDeriv_bound (b m : ℕ) (hm : 1 ≤ m) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧
      ∀ (C₁ : ℝ), 0 ≤ C₁ →
        (∀ e, 1 ≤ e → e ≤ b → ∀ X, 20 * b + 20 ≤ X → ∀ x, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x →
          |deriv (rho e) x| ≤ C₁ / (X : ℝ)) →
        ∀ (X L : ℕ) (W : OrderedWord b L) (s₀ : Realization X b L W),
          20 * b + 20 ≤ X → C₁ / (X : ℝ) ≤ 1 / 4 → (L : ℝ) * (2 * C₁ / (X : ℝ)) ≤ 1 / 2 →
          (L : ℝ) ≤ (X : ℝ) →
          ∀ (u : Fin (W.w (Fin.last L)) → ℝ), ∑ j, |u j| ≤ 1 / 8 →
            ∀ (t : Fin (L + 1)) (i : Fin (W.w t)) (τ : ℝ), τ ∈ Set.Ioo (-1 : ℝ) 2 →
              |iteratedDeriv m (normCoord s₀ u t i) τ| ≤ Cm * (∑ j, |u j|) ^ m := by
  have hex_h : ∀ j : Fin m, ∃ Cj : ℝ, 1 ≤ Cj ∧
      ∀ (C₁ : ℝ), 0 ≤ C₁ →
        (∀ e, 1 ≤ e → e ≤ b → ∀ X, 20 * b + 20 ≤ X → ∀ x, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x →
          |deriv (rho e) x| ≤ C₁ / (X : ℝ)) →
        ∀ (X L : ℕ) (W : OrderedWord b L) (s₀ : Realization X b L W),
          20 * b + 20 ≤ X → C₁ / (X : ℝ) ≤ 1 / 4 → (L : ℝ) * (2 * C₁ / (X : ℝ)) ≤ 1 / 2 →
          (L : ℝ) ≤ (X : ℝ) →
          ∀ (u : Fin (W.w (Fin.last L)) → ℝ), ∑ r, |u r| ≤ 1 / 8 →
            ∀ (t : Fin (L + 1)) (τ : ℝ), τ ∈ Set.Ioo (-1 : ℝ) 2 →
              ∑ i, |iteratedDeriv (j.1 + 1) (hLine s₀ u t i) τ| ≤ Cj * (∑ r, |u r|) ^ (j.1 + 1) :=
    fun j => hLine_iteratedDeriv_bound b (j.1 + 1) (Nat.succ_pos _)
  choose Cfn hCfn1 hCfn using hex_h
  let B_h : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Cfn
  have hB1 : 1 ≤ B_h := le_trans (hCfn1 ⟨0, by omega⟩) (Finset.le_sup' Cfn (Finset.mem_univ _))
  obtain ⟨C_comp, hC_comp⟩ := iteratedDeriv_comp_bound m hm
  refine ⟨max ((C_comp : ℝ) * 3 * B_h ^ m) 1, le_max_right _ _,
    fun C₁ hC₁0 hrho1 X L W s₀ hX_big hC₁X hL_small hLX u hu t i τ hτ => ?_⟩
  obtain ⟨hprox, hcd, _⟩ := backMap_line_bounds s₀ C₁ hC₁0 hX_big hC₁X hL_small
    (fun e he1 heb x hx => hrho1 e he1 heb X hX_big x hx) u hu
  let ψ : ℝ → ℝ := fun x => Real.exp ((x - hOf s₀ t i) / (W.e t i : ℝ))
  have hcomp_eq : normCoord s₀ u t i = ψ ∘ hLine s₀ u t i := rfl
  rw [hcomp_eq]
  have hψ_deriv : ∀ r : ℕ, ∀ x : ℝ,
      iteratedDeriv r ψ x = ((W.e t i : ℝ)⁻¹) ^ r * Real.exp ((x - hOf s₀ t i) / (W.e t i : ℝ)) := by
    intro r
    induction r with
    | zero => intro x; simp [ψ]
    | succ r ihr =>
      intro x
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv r ψ = fun y => ((W.e t i : ℝ)⁻¹) ^ r * Real.exp ((y - hOf s₀ t i) / (W.e t i : ℝ)) :=
        funext ihr
      rw [hfn]
      have hd_arg : HasDerivAt (fun y => (y - hOf s₀ t i) / (W.e t i : ℝ)) ((W.e t i : ℝ)⁻¹) x := by
        simpa [one_div] using ((hasDerivAt_id x).sub_const (hOf s₀ t i)).div_const (W.e t i : ℝ)
      have hd : HasDerivAt (fun y => ((W.e t i : ℝ)⁻¹) ^ r * Real.exp ((y - hOf s₀ t i) / (W.e t i : ℝ)))
          (((W.e t i : ℝ)⁻¹) ^ r * (Real.exp ((x - hOf s₀ t i) / (W.e t i : ℝ)) * (W.e t i : ℝ)⁻¹)) x :=
        hd_arg.exp.const_mul _
      rw [hd.deriv, pow_succ]; ring
  have hψ_bd : ∀ r : ℕ, 1 ≤ r → r ≤ m → |iteratedDeriv r ψ (hLine s₀ u t i τ)| ≤ 3 := by
    intro r _ _
    rw [hψ_deriv r, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _),
      abs_of_pos (Real.exp_pos _)]
    have he1 : (1 : ℝ) ≤ (W.e t i : ℝ) := by exact_mod_cast W.e_pos t i
    have hinv_le1 : ((W.e t i : ℝ)⁻¹) ^ r ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ he1)
    have hi_close : |hLine s₀ u t i τ - hOf s₀ t i| ≤ 1 / 2 :=
      le_trans (Finset.single_le_sum (f := fun i' => |hLine s₀ u t i' τ - hOf s₀ t i'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (hprox t τ hτ).2
    have harg_le1 : (hLine s₀ u t i τ - hOf s₀ t i) / (W.e t i : ℝ) ≤ 1 := by
      have h1 : hLine s₀ u t i τ - hOf s₀ t i ≤ 1 := by linarith [(abs_le.mp hi_close).2]
      rw [div_le_one (by linarith)]; linarith
    have hexp_le3 : Real.exp ((hLine s₀ u t i τ - hOf s₀ t i) / (W.e t i : ℝ)) ≤ 3 :=
      le_trans (Real.exp_le_exp.mpr harg_le1) (by linarith [Real.exp_one_lt_d9])
    exact le_trans (mul_le_mul hinv_le1 hexp_le3 (Real.exp_pos _).le zero_le_one) (by norm_num)
  have hU0 : 0 ≤ ∑ j, |u j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hψ_cd : ContDiffAt ℝ ⊤ ψ (hLine s₀ u t i τ) :=
    (((contDiff_id.sub contDiff_const).div_const _).exp).contDiffAt
  have hbd := hC_comp ψ (hLine s₀ u t i) τ 3 B_h (∑ j, |u j|) (by norm_num) (by linarith) hU0
    (hψ_cd.of_le le_top) (((hcd t i).contDiffAt (isOpen_Ioo.mem_nhds hτ)).of_le le_top) hψ_bd
    (fun j hj1 hjm => by
      have h1 := hCfn ⟨j - 1, by omega⟩ C₁ hC₁0 hrho1 X L W s₀ hX_big hC₁X hL_small hLX u hu t τ hτ
      have hj_eq : (⟨j - 1, by omega⟩ : Fin m).1 + 1 = j := by dsimp; omega
      rw [hj_eq] at h1
      have hsingle : |iteratedDeriv j (hLine s₀ u t i) τ| ≤ ∑ i', |iteratedDeriv j (hLine s₀ u t i') τ| :=
        Finset.single_le_sum (f := fun i' => |iteratedDeriv j (hLine s₀ u t i') τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      exact le_trans (le_trans hsingle h1)
        (mul_le_mul_of_nonneg_right (Finset.le_sup' Cfn (Finset.mem_univ ⟨j - 1, by omega⟩)) (pow_nonneg hU0 _)))
  rw [max_eq_left hB1] at hbd
  exact le_trans hbd (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hU0 _))

/-- On `Icc 0 1 ⊆ Ioo (-1) 2`, `iteratedDerivWithin k f (Icc 0 1) y = iteratedDeriv k f y` for `C^∞` `f`. -/
lemma iteratedDerivWithin_Icc01_eq {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f (Set.Ioo (-1 : ℝ) 2)) :
    ∀ (k : ℕ) (y : ℝ), y ∈ Set.Icc (0 : ℝ) 1 →
      iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1) y = iteratedDeriv k f y := by
  intro k
  induction k with
  | zero => intro y _; simp
  | succ k ih =>
    intro y hy
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    have hcongr : Set.EqOn (iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1)) (iteratedDeriv k f) (Set.Icc (0 : ℝ) 1) :=
      fun z hz => ih z hz
    rw [derivWithin_congr hcongr (ih y hy)]
    have hy_oo : y ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hcd : ContDiffAt ℝ ⊤ f y := hf.contDiffAt (isOpen_Ioo.mem_nhds hy_oo)
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) y :=
      (contDiffAt_iteratedDeriv_top hcd 1).differentiableAt (by simp)
    exact hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)

/-- Taylor remainder bound on `[0, 1]` for a function `C^∞` on `(-1, 2)`. -/
lemma taylor_remainder_Icc01 {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f (Set.Ioo (-1 : ℝ) 2))
    (d : ℕ) {C : ℝ} (hC : ∀ y ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (d + 1) f y| ≤ C) :
    |f 1 - ∑ k ∈ Finset.range (d + 1), iteratedDeriv k f 0 / (k.factorial : ℝ)| ≤ C / (d.factorial : ℝ) := by
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-1 : ℝ) 2 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcd_icc : ContDiffOn ℝ ((d + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc (0 : ℝ) 1) :=
    (hf.mono hsub).of_le le_top
  have hbound := taylor_mean_remainder_bound (f := f) (a := (0 : ℝ)) (b := (1 : ℝ)) (x := (1 : ℝ))
    (n := d) (C := C) hcd_icc ⟨zero_le_one, le_rfl⟩ (fun y hy => by
      rw [Real.norm_eq_abs, iteratedDerivWithin_Icc01_eq hf (d + 1) y hy]
      exact hC y hy)
  have htaylor_eq : ∀ n : ℕ, taylorWithinEval f n (Set.Icc (0 : ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 / (k.factorial : ℝ) := by
    intro n
    induction n with
    | zero => simp [taylor_within_zero_eval]
    | succ n ihn =>
      rw [taylorWithinEval_succ, Finset.sum_range_succ, ihn]
      congr 1
      rw [iteratedDerivWithin_Icc01_eq hf (n + 1) 0 ⟨le_rfl, zero_le_one⟩, sub_zero, one_pow, mul_one,
        smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
  rw [htaylor_eq d, Real.norm_eq_abs, sub_zero, one_pow, mul_one] at hbound
  exact hbound

/-! ### Part 6: Polynomiality of Taylor Coefficients at `τ = 0` and Rank Factorization -/

/-- Pure 1D polynomial recursion: for any `C^∞` `ψ` at `c₀` and polynomials `Q j` of degree `≤ j`
giving `iteratedDeriv j f 0`, `iteratedDeriv m (ψ ∘ f) 0` is given by a fixed polynomial `P`
of total degree `≤ m` independent of `u` and `f`. -/
lemma exists_mvPoly_iteratedDeriv_comp {wL : ℕ} (c₀ : ℝ) (Q : ℕ → MvPolynomial (Fin wL) ℝ)
    (hQ_deg : ∀ j, 1 ≤ j → (Q j).totalDegree ≤ j) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (ψ : ℝ → ℝ), ContDiffAt ℝ ⊤ ψ c₀ →
      ∃ P : MvPolynomial (Fin wL) ℝ, P.totalDegree ≤ m ∧
        ∀ (u : Fin wL → ℝ) (f : ℝ → ℝ),
          ContDiffAt ℝ ⊤ f 0 → f 0 = c₀ →
          (∀ j, 1 ≤ j → j ≤ m → iteratedDeriv j f 0 = MvPolynomial.eval u (Q j)) →
          iteratedDeriv m (ψ ∘ f) 0 = MvPolynomial.eval u P := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 ψ hψ
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        refine ⟨MvPolynomial.C (deriv ψ c₀) * Q 1, ?_, fun u f hf hf0 hQ => ?_⟩
        · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
            rw [MvPolynomial.totalDegree_C, zero_add]; exact hQ_deg 1 le_rfl)
        · rw [iteratedDeriv_one, deriv_comp 0 (hf0.symm ▸ hψ.differentiableAt (by simp))
            (hf.differentiableAt (by simp)), hf0, ← iteratedDeriv_one (f := f), hQ 1 le_rfl le_rfl]
          simp
      | succ m'' =>
        have hex_P : ∀ j : Fin (m'' + 2), ∃ Pj : MvPolynomial (Fin wL) ℝ,
            Pj.totalDegree ≤ j.1 ∧
            ∀ (u : Fin wL → ℝ) (f : ℝ → ℝ),
              ContDiffAt ℝ ⊤ f 0 → f 0 = c₀ →
              (∀ i, 1 ≤ i → i ≤ m'' + 2 → iteratedDeriv i f 0 = MvPolynomial.eval u (Q i)) →
              iteratedDeriv j.1 (deriv ψ ∘ f) 0 = MvPolynomial.eval u Pj := by
          intro j
          by_cases hj0 : j.1 = 0
          · refine ⟨MvPolynomial.C (deriv ψ c₀), by simp [MvPolynomial.totalDegree_C],
              fun u f _ hf0 _ => by simp [hj0, hf0]⟩
          · obtain ⟨Pj, hPj_deg, hPj_eval⟩ := ih j.1 (by omega) (Nat.pos_of_ne_zero hj0) (deriv ψ)
              ((hψ.fderiv_right le_top).clm_apply contDiffAt_const)
            exact ⟨Pj, hPj_deg, fun u f hf hf0 hQ => hPj_eval u f hf hf0 fun i hi1 hij => hQ i hi1 (by omega)⟩
        choose Pfn hPfn_deg hPfn_eval using hex_P
        let P_tot : MvPolynomial (Fin wL) ℝ :=
          ∑ j : Fin (m'' + 2), MvPolynomial.C (Nat.choose (m'' + 1) j.1 : ℝ) * Pfn j * Q (m'' + 2 - j.1)
        refine ⟨P_tot, ?_, fun u f hf hf0 hQ => ?_⟩
        · refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
          have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (Nat.choose (m'' + 1) j.1 : ℝ) * Pfn j) (Q (m'' + 2 - j.1))
          have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (Nat.choose (m'' + 1) j.1 : ℝ)) (Pfn j)
          rw [MvPolynomial.totalDegree_C, zero_add] at h2
          have h3 := hPfn_deg j
          have h4 := hQ_deg (m'' + 2 - j.1) (by omega)
          omega
        · have hderiv_eq : deriv (ψ ∘ f) =ᶠ[nhds 0] fun t => deriv ψ (f t) * deriv f t := by
            have hψ0 : ContDiffAt ℝ ⊤ ψ (f 0) := hf0.symm ▸ hψ
            filter_upwards [hf.continuousAt.eventually (contDiffAt_eventually_differentiableAt_real (n := 0) (hψ0.of_le le_top)),
              contDiffAt_eventually_differentiableAt_real (n := 0) (hf.of_le le_top)] with t hψt hft
            exact deriv_comp t hψt hft
          have hiter_eq : iteratedDeriv (m'' + 2) (ψ ∘ f) 0 =
              iteratedDeriv (m'' + 1) ((deriv ψ ∘ f) * deriv f) 0 := by
            rw [iteratedDeriv_succ']
            exact hderiv_eq.iteratedDeriv_eq (m'' + 1)
          have hψ0 : ContDiffAt ℝ ⊤ ψ (f 0) := hf0.symm ▸ hψ
          have hcd1 : ContDiffAt ℝ ((m'' + 1 : ℕ) : WithTop ℕ∞) (deriv ψ ∘ f) 0 :=
            (contDiffAt_deriv_real (hψ0.of_le le_top)).comp 0 (hf.of_le le_top)
          have hcd2 : ContDiffAt ℝ ((m'' + 1 : ℕ) : WithTop ℕ∞) (deriv f) 0 :=
            contDiffAt_deriv_real (hf.of_le le_top)
          rw [hiter_eq, iteratedDeriv_mul (f := deriv ψ ∘ f) (g := deriv f) hcd1 hcd2,
            ← Fin.sum_univ_eq_sum_range]
          simp only [P_tot, map_sum, map_mul, MvPolynomial.eval_C]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hPfn_eval j u f hf hf0 hQ]
          have hsh : iteratedDeriv (m'' + 1 - j.1) (deriv f) 0 = iteratedDeriv (m'' + 2 - j.1) f 0 := by
            have : m'' + 2 - j.1 = (m'' + 1 - j.1) + 1 := by omega
            rw [this, iteratedDeriv_succ']
          rw [hsh, hQ (m'' + 2 - j.1) (by omega) (by omega)]

/-- Subtracted-linear version for `m ≥ 2`: `iteratedDeriv m (ψ ∘ f) 0 - deriv ψ c₀ * iteratedDeriv m f 0`
is a polynomial of degree `≤ m` depending ONLY on `Q 1, ..., Q (m - 1)`. -/
lemma exists_mvPoly_iteratedDeriv_comp_sub_linear {wL : ℕ} (c₀ : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (Q : ℕ → MvPolynomial (Fin wL) ℝ) (hQ_deg : ∀ j, 1 ≤ j → j < m → (Q j).totalDegree ≤ j)
    (ψ : ℝ → ℝ) (hψ : ContDiffAt ℝ ⊤ ψ c₀) :
    ∃ P : MvPolynomial (Fin wL) ℝ, P.totalDegree ≤ m ∧
      ∀ (u : Fin wL → ℝ) (f : ℝ → ℝ),
        ContDiffAt ℝ ⊤ f 0 → f 0 = c₀ →
        (∀ j, 1 ≤ j → j < m → iteratedDeriv j f 0 = MvPolynomial.eval u (Q j)) →
        iteratedDeriv m (ψ ∘ f) 0 - deriv ψ c₀ * iteratedDeriv m f 0 = MvPolynomial.eval u P := by
  obtain ⟨k'', rfl⟩ : ∃ k'', m = k'' + 2 := ⟨m - 2, by omega⟩
  -- Truncate `Q` above `k'' + 1` so `hQ_deg` holds globally!
  let Q' : ℕ → MvPolynomial (Fin wL) ℝ := fun j => if j < k'' + 2 then Q j else 0
  have hQ'_deg : ∀ j, 1 ≤ j → (Q' j).totalDegree ≤ j := fun j hj => by
    dsimp [Q']; split_ifs with hlt
    · exact hQ_deg j hj hlt
    · simp
  have hψ' : ContDiffAt ℝ ⊤ (deriv ψ) c₀ := (hψ.fderiv_right le_top).clm_apply contDiffAt_const
  have hex_P : ∀ j : Fin (k'' + 1), ∃ Pj : MvPolynomial (Fin wL) ℝ,
      Pj.totalDegree ≤ j.1 + 1 ∧
      ∀ (u : Fin wL → ℝ) (f : ℝ → ℝ),
        ContDiffAt ℝ ⊤ f 0 → f 0 = c₀ →
        (∀ i, 1 ≤ i → i < k'' + 2 → iteratedDeriv i f 0 = MvPolynomial.eval u (Q i)) →
        iteratedDeriv (j.1 + 1) (deriv ψ ∘ f) 0 = MvPolynomial.eval u Pj := by
    intro j
    obtain ⟨Pj, hPj_deg, hPj_eval⟩ :=
      exists_mvPoly_iteratedDeriv_comp c₀ Q' hQ'_deg (j.1 + 1) (Nat.succ_pos _) (deriv ψ) hψ'
    refine ⟨Pj, hPj_deg, fun u f hf hf0 hQ => hPj_eval u f hf hf0 fun i hi1 hij => ?_⟩
    have hlt : i < k'' + 2 := by omega
    simp only [Q', hlt, ↓reduceIte]
    exact hQ i hi1 hlt
  choose Pfn hPfn_deg hPfn_eval using hex_P
  let P_tot : MvPolynomial (Fin wL) ℝ :=
    ∑ j : Fin (k'' + 1), MvPolynomial.C (Nat.choose (k'' + 1) (j.1 + 1) : ℝ) * Pfn j * Q (k'' + 1 - j.1)
  refine ⟨P_tot, ?_, fun u f hf hf0 hQ => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (Nat.choose (k'' + 1) (j.1 + 1) : ℝ) * Pfn j) (Q (k'' + 1 - j.1))
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (Nat.choose (k'' + 1) (j.1 + 1) : ℝ)) (Pfn j)
    rw [MvPolynomial.totalDegree_C, zero_add] at h2
    have h3 := hPfn_deg j
    have h4 := hQ_deg (k'' + 1 - j.1) (by omega) (by omega)
    omega
  · have hψ0 : ContDiffAt ℝ ⊤ ψ (f 0) := hf0.symm ▸ hψ
    have hderiv_eq : deriv (ψ ∘ f) =ᶠ[nhds 0] fun t => deriv ψ (f t) * deriv f t := by
      filter_upwards [hf.continuousAt.eventually (contDiffAt_eventually_differentiableAt_real (n := 0) (hψ0.of_le le_top)),
        contDiffAt_eventually_differentiableAt_real (n := 0) (hf.of_le le_top)] with t hψt hft
      exact deriv_comp t hψt hft
    have hiter_eq : iteratedDeriv (k'' + 2) (ψ ∘ f) 0 =
        iteratedDeriv (k'' + 1) ((deriv ψ ∘ f) * deriv f) 0 := by
      rw [iteratedDeriv_succ']
      exact hderiv_eq.iteratedDeriv_eq (k'' + 1)
    have hcd1 : ContDiffAt ℝ ((k'' + 1 : ℕ) : WithTop ℕ∞) (deriv ψ ∘ f) 0 :=
      (contDiffAt_deriv_real (hψ0.of_le le_top)).comp 0 (hf.of_le le_top)
    have hcd2 : ContDiffAt ℝ ((k'' + 1 : ℕ) : WithTop ℕ∞) (deriv f) 0 :=
      contDiffAt_deriv_real (hf.of_le le_top)
    rw [hiter_eq, iteratedDeriv_mul (f := deriv ψ ∘ f) (g := deriv f) hcd1 hcd2, Finset.sum_range_succ']
    have hterm0 : (Nat.choose (k'' + 1) 0 : ℝ) * iteratedDeriv 0 (deriv ψ ∘ f) 0 *
        iteratedDeriv (k'' + 1 - 0) (deriv f) 0 = deriv ψ c₀ * iteratedDeriv (k'' + 2) f 0 := by
      simp [iteratedDeriv_succ', hf0]
    rw [hterm0, add_sub_cancel_right, ← Fin.sum_univ_eq_sum_range]
    simp only [P_tot, map_sum, map_mul, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hPfn_eval j u f hf hf0 hQ]
    have hsh : iteratedDeriv (k'' + 1 - (j.1 + 1)) (deriv f) 0 = iteratedDeriv (k'' + 1 - j.1) f 0 := by
      have : k'' + 1 - j.1 = (k'' + 1 - (j.1 + 1)) + 1 := by omega
      rw [this, iteratedDeriv_succ']
    rw [hsh, hQ (k'' + 1 - j.1) (by omega) (by omega)]

/-- Every derivative `iteratedDeriv k (hLine s₀ u t i) 0` is a polynomial in `u` of total degree `≤ k`
independent of `u` (for all `‖u‖_1 ≤ 1/8`). -/
lemma hLine_iteratedDeriv_zero_poly {X b L : ℕ} {W : OrderedWord b L} (s₀ : Realization X b L W)
    (C₁ : ℝ) (hC₁0 : 0 ≤ C₁)
    (hX_big : 20 * b + 20 ≤ X) (hC₁X : C₁ / (X : ℝ) ≤ 1 / 4)
    (hL_small : (L : ℝ) * (2 * C₁ / (X : ℝ)) ≤ 1 / 2)
    (hrho1 : ∀ e, 1 ≤ e → e ≤ b → ∀ x, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x → |deriv (rho e) x| ≤ C₁ / (X : ℝ)) :
    ∀ k : ℕ, 1 ≤ k → ∃ P : ∀ (t : Fin (L + 1)), Fin (W.w t) → MvPolynomial (Fin (W.w (Fin.last L))) ℝ,
      (∀ t i, (P t i).totalDegree ≤ k) ∧
      (∀ (u : Fin (W.w (Fin.last L)) → ℝ), ∑ j, |u j| ≤ 1 / 8 →
        ∀ t i, iteratedDeriv k (hLine s₀ u t i) 0 = MvPolynomial.eval u (P t i)) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hh0 : ∀ u t i, hLine s₀ u t i 0 = hOf s₀ t i := by
    intro u t i; unfold hLine
    have heq : (fun j => hOf s₀ (Fin.last L) j + (0 : ℝ) * u j) = hOf s₀ (Fin.last L) := by funext j; ring
    rw [heq, backMap_realization s₀ t]
  have hg'_ne : ∀ t i, 1 + deriv (rho (W.e t i)) (hOf s₀ t i) ≠ 0 := by
    intro t i
    have hd : HasDerivAt (gFun (W.e t i)) (1 + deriv (rho (W.e t i)) (hOf s₀ t i)) (hOf s₀ t i) :=
      (hasDerivAt_id _).add ((rho_contDiff (W.e_pos _ _)).differentiable (by simp) _).hasDerivAt
    rw [← hd.deriv]
    exact (gFun_deriv_pos (W.e_pos _ _) _).ne'
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        -- `k = 1`: linear backward recursion on `d = L - t.1`!
        have hgen : ∀ d : ℕ, d ≤ L →
            ∃ Pd : Fin (W.w ⟨L - d, by omega⟩) → MvPolynomial (Fin (W.w (Fin.last L))) ℝ,
              (∀ i, (Pd i).totalDegree ≤ 1) ∧
              (∀ u, ∑ j, |u j| ≤ 1 / 8 → ∀ i,
                deriv (hLine s₀ u ⟨L - d, by omega⟩ i) 0 = MvPolynomial.eval u (Pd i)) := by
          intro d
          induction d with
          | zero =>
            intro _
            let P0 : Fin (W.w ⟨L - 0, by omega⟩) → MvPolynomial (Fin (W.w (Fin.last L))) ℝ :=
              fun i => MvPolynomial.X (Fin.cast rfl i)
            refine ⟨P0, fun i => by simp [P0, MvPolynomial.totalDegree_X], fun u _ i => ?_⟩
            have htL : (⟨L - 0, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp [Fin.last])
            have hfn : hLine s₀ u ⟨L - 0, by omega⟩ i = fun τ =>
                hOf s₀ (Fin.last L) (Fin.cast rfl i) + τ * u (Fin.cast rfl i) := by
              funext τ; unfold hLine
              have hcast : ∀ (t₁ t₂ : Fin (L + 1)) (ht : t₁ = t₂) (j : Fin (W.w t₁)),
                  backMap W t₁ (fun r => hOf s₀ (Fin.last L) r + τ * u r) j =
                  backMap W t₂ (fun r => hOf s₀ (Fin.last L) r + τ * u r) (Fin.cast (by rw [ht]) j) := by
                intro t₁ t₂ ht; subst ht; intro _; rfl
              rw [hcast _ _ htL i, backMap_last]
            rw [hfn]
            have hd : HasDerivAt (fun τ : ℝ =>
                hOf s₀ (Fin.last L) (Fin.cast rfl i) + τ * u (Fin.cast rfl i))
                (u (Fin.cast rfl i)) (0 : ℝ) := by
              simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u (Fin.cast rfl i))).const_add
                (hOf s₀ (Fin.last L) (Fin.cast rfl i))
            rw [hd.deriv]; simp [P0]
          | succ d ihd =>
            intro hdL
            obtain ⟨Pprev, hPprev_deg, hPprev_eval⟩ := ihd (by omega)
            let t' : Fin L := ⟨L - (d + 1), by omega⟩
            let Pd : Fin (W.w ⟨L - (d + 1), by omega⟩) → MvPolynomial (Fin (W.w (Fin.last L))) ℝ :=
              fun i =>
                let i' : Fin (W.w t'.castSucc) := Fin.cast (by congr 1) i
                MvPolynomial.C ((1 + deriv (rho (W.e t'.castSucc i')) (hOf s₀ t'.castSucc i'))⁻¹) *
                  ∑ j : Fin (W.w t'.succ), MvPolynomial.C (Fmat W t' i' j) *
                    Pprev (Fin.cast (by congr 1; ext; dsimp [t']; omega) j)
            refine ⟨Pd, fun i => ?_, fun u hu i => ?_⟩
            · dsimp only [Pd]
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, zero_add]
              refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, zero_add]
              exact hPprev_deg _
            · obtain ⟨_, hcd, hg_eq⟩ := backMap_line_bounds s₀ C₁ hC₁0 hX_big hC₁X hL_small hrho1 u hu
              let i' : Fin (W.w t'.castSucc) := Fin.cast (by congr 1) i
              have hev : (fun s => gFun (W.e t'.castSucc i') (hLine s₀ u t'.castSucc i' s)) =ᶠ[nhds 0]
                  (fun s => ∑ j, Fmat W t' i' j * hLine s₀ u t'.succ j s) :=
                Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun s hs => hg_eq t' i' s hs
              have hd_lhs : HasDerivAt (fun s => gFun (W.e t'.castSucc i') (hLine s₀ u t'.castSucc i' s))
                  ((1 + deriv (rho (W.e t'.castSucc i')) (hOf s₀ t'.castSucc i')) *
                    deriv (hLine s₀ u t'.castSucc i') 0) 0 := by
                have hg_hd : HasDerivAt (gFun (W.e t'.castSucc i'))
                    (1 + deriv (rho (W.e t'.castSucc i')) (hOf s₀ t'.castSucc i'))
                    (hLine s₀ u t'.castSucc i' 0) := by
                  rw [hh0 u t'.castSucc i']
                  exact (hasDerivAt_id _).add ((rho_contDiff (W.e_pos _ _)).differentiable (by simp) _).hasDerivAt
                have hh_hd := ((hcd t'.castSucc i').contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).differentiableAt (by simp) |>.hasDerivAt
                exact hg_hd.comp 0 hh_hd
              have hd_rhs : HasDerivAt (fun s => ∑ j, Fmat W t' i' j * hLine s₀ u t'.succ j s)
                  (∑ j, Fmat W t' i' j * deriv (hLine s₀ u t'.succ j) 0) 0 := by
                refine HasDerivAt.fun_sum fun j _ => ?_
                exact (((hcd t'.succ j).contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).differentiableAt (by simp) |>.hasDerivAt).const_mul _
              have heq_d : (1 + deriv (rho (W.e t'.castSucc i')) (hOf s₀ t'.castSucc i')) *
                  deriv (hLine s₀ u t'.castSucc i') 0 =
                  ∑ j, Fmat W t' i' j * deriv (hLine s₀ u t'.succ j) 0 := by
                rw [← hd_lhs.deriv, hev.deriv_eq, hd_rhs.deriv]
              have hinv_eq : deriv (hLine s₀ u t'.castSucc i') 0 =
                  (1 + deriv (rho (W.e t'.castSucc i')) (hOf s₀ t'.castSucc i'))⁻¹ *
                    ∑ j, Fmat W t' i' j * deriv (hLine s₀ u t'.succ j) 0 := by
                rw [← heq_d, inv_mul_cancel_left₀ (hg'_ne t'.castSucc i')]
              have hcast_succ : ∀ j : Fin (W.w t'.succ),
                  deriv (hLine s₀ u t'.succ j) 0 =
                    deriv (hLine s₀ u ⟨L - d, by omega⟩ (Fin.cast (by congr 1; ext; dsimp [t']; omega) j)) 0 := by
                intro j
                have hts : t'.succ = ⟨L - d, by omega⟩ := Fin.ext (by simp [t']; omega)
                have hcongr : ∀ (t₁ t₂ : Fin (L + 1)) (ht : t₁ = t₂) (k : Fin (W.w t₁)),
                    hLine s₀ u t₁ k = hLine s₀ u t₂ (Fin.cast (by rw [ht]) k) := by
                  intro t₁ t₂ ht; subst ht; intro _; rfl
                rw [hcongr _ _ hts j]
              change deriv (hLine s₀ u t'.castSucc i') 0 = _
              rw [hinv_eq]
              simp only [Pd, map_mul, map_sum, MvPolynomial.eval_C]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hcast_succ j, hPprev_eval u hu _]
        choose PbyD hPbyD_deg hPbyD_eval using hgen
        let P (t : Fin (L + 1)) (i : Fin (W.w t)) : MvPolynomial (Fin (W.w (Fin.last L))) ℝ :=
          PbyD (L - t.1) (Nat.sub_le L t.1) (Fin.cast (by congr 1; ext; dsimp; omega) i)
        refine ⟨P, fun t i => hPbyD_deg _ _ _, fun u hu t i => ?_⟩
        rw [iteratedDeriv_one]
        have hteq : t = ⟨L - (L - t.1), by omega⟩ := Fin.ext (by dsimp; omega)
        have hcongr : ∀ (t₁ t₂ : Fin (L + 1)) (ht : t₁ = t₂) (j : Fin (W.w t₁)),
            hLine s₀ u t₁ j = hLine s₀ u t₂ (Fin.cast (by rw [ht]) j) := by
          intro t₁ t₂ ht; subst ht; intro _; rfl
        rw [hcongr t ⟨L - (L - t.1), by omega⟩ hteq i]
        exact hPbyD_eval (L - t.1) (Nat.sub_le L t.1) u hu _
      | succ k'' =>
        -- `k = k'' + 2 ≥ 2`: use `ih` for `1 ≤ j < m` and `exists_mvPoly_iteratedDeriv_comp_sub_linear`!
        let m := k'' + 2
        have hex_prev : ∀ j : Fin (k'' + 1),
            ∃ Pj : ∀ (t : Fin (L + 1)), Fin (W.w t) → MvPolynomial (Fin (W.w (Fin.last L))) ℝ,
              (∀ t i, (Pj t i).totalDegree ≤ j.1 + 1) ∧
              (∀ u, ∑ r, |u r| ≤ 1 / 8 → ∀ t i,
                iteratedDeriv (j.1 + 1) (hLine s₀ u t i) 0 = MvPolynomial.eval u (Pj t i)) :=
          fun j => ih (j.1 + 1) (by omega) (Nat.succ_pos _)
        choose Pprev hPprev_deg hPprev_eval using hex_prev
        -- For each `(t, i)`, build the forcing polynomial `R_sub t i` of degree `≤ m` representing
        -- `iteratedDeriv m (rho e ∘ hLine t i) 0 - deriv (rho e) (hOf s₀ t i) * iteratedDeriv m (hLine t i) 0`!
        have hex_R : ∀ (t : Fin (L + 1)) (i : Fin (W.w t)),
            ∃ R : MvPolynomial (Fin (W.w (Fin.last L))) ℝ, R.totalDegree ≤ m ∧
              ∀ u, ∑ r, |u r| ≤ 1 / 8 →
                iteratedDeriv m (rho (W.e t i) ∘ hLine s₀ u t i) 0 -
                  deriv (rho (W.e t i)) (hOf s₀ t i) * iteratedDeriv m (hLine s₀ u t i) 0 =
                MvPolynomial.eval u R := by
          intro t i
          let Qti : ℕ → MvPolynomial (Fin (W.w (Fin.last L))) ℝ := fun j =>
            if hj : 1 ≤ j ∧ j < m then Pprev ⟨j - 1, by omega⟩ t i else 0
          have hQti_deg : ∀ j, 1 ≤ j → j < m → (Qti j).totalDegree ≤ j := by
            intro j hj1 hjm
            dsimp [Qti]; rw [dif_pos ⟨hj1, hjm⟩]
            have := hPprev_deg ⟨j - 1, by omega⟩ t i; dsimp at this; omega
          obtain ⟨R, hR_deg, hR_eval⟩ := exists_mvPoly_iteratedDeriv_comp_sub_linear (hOf s₀ t i) m (by omega)
            Qti hQti_deg (rho (W.e t i)) (rho_contDiff (W.e_pos _ _)).contDiffAt
          refine ⟨R, hR_deg, fun u hu => ?_⟩
          obtain ⟨_, hcd, _⟩ := backMap_line_bounds s₀ C₁ hC₁0 hX_big hC₁X hL_small hrho1 u hu
          refine hR_eval u (hLine s₀ u t i) ((hcd t i).contDiffAt (isOpen_Ioo.mem_nhds h0_mem)) (hh0 u t i)
            fun j hj1 hjm => ?_
          dsimp [Qti]; rw [dif_pos ⟨hj1, hjm⟩]
          have hj_eq : (⟨j - 1, by omega⟩ : Fin (k'' + 1)).1 + 1 = j := by dsimp; omega
          simpa [hj_eq] using hPprev_eval ⟨j - 1, by omega⟩ u hu t i
        choose Rsub hRsub_deg hRsub_eval using hex_R
        -- Backward recursion on `d = L - t.1` for the `m`-th derivative polynomial!
        have hgen : ∀ d : ℕ, d ≤ L →
            ∃ Pd : Fin (W.w ⟨L - d, by omega⟩) → MvPolynomial (Fin (W.w (Fin.last L))) ℝ,
              (∀ i, (Pd i).totalDegree ≤ m) ∧
              (∀ u, ∑ r, |u r| ≤ 1 / 8 → ∀ i,
                iteratedDeriv m (hLine s₀ u ⟨L - d, by omega⟩ i) 0 = MvPolynomial.eval u (Pd i)) := by
          intro d
          induction d with
          | zero =>
            intro _
            refine ⟨fun _ => 0, fun _ => by simp, fun u _ i => ?_⟩
            have htL : (⟨L - 0, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp [Fin.last])
            have hfn : hLine s₀ u ⟨L - 0, by omega⟩ i = fun τ =>
                hOf s₀ (Fin.last L) (Fin.cast rfl i) + τ * u (Fin.cast rfl i) := by
              funext τ; unfold hLine
              have hcast : ∀ (t₁ t₂ : Fin (L + 1)) (ht : t₁ = t₂) (j : Fin (W.w t₁)),
                  backMap W t₁ (fun r => hOf s₀ (Fin.last L) r + τ * u r) j =
                  backMap W t₂ (fun r => hOf s₀ (Fin.last L) r + τ * u r) (Fin.cast (by rw [ht]) j) := by
                intro t₁ t₂ ht; subst ht; intro _; rfl
              rw [hcast _ _ htL i, backMap_last]
            rw [hfn]
            have hd1 : deriv (fun τ : ℝ =>
                hOf s₀ (Fin.last L) (Fin.cast rfl i) + τ * u (Fin.cast rfl i)) =
                fun _ => u (Fin.cast rfl i) := by
              funext s
              have hd : HasDerivAt (fun τ : ℝ =>
                  hOf s₀ (Fin.last L) (Fin.cast rfl i) + τ * u (Fin.cast rfl i))
                  (u (Fin.cast rfl i)) s := by
                simpa using ((hasDerivAt_id s).mul_const (u (Fin.cast rfl i))).const_add
                  (hOf s₀ (Fin.last L) (Fin.cast rfl i))
              exact hd.deriv
            have hm_eq : m = (k'' + 1) + 1 := rfl
            rw [hm_eq, iteratedDeriv_succ', hd1, iteratedDeriv_succ', deriv_const']
            change iteratedDeriv k'' (0 : ℝ → ℝ) 0 = MvPolynomial.eval u 0
            rw [iteratedDeriv_const_zero (n := k''), map_zero]
          | succ d ihd =>
            intro hdL
            obtain ⟨Pprev_d, hPprev_d_deg, hPprev_d_eval⟩ := ihd (by omega)
            let t' : Fin L := ⟨L - (d + 1), by omega⟩
            let Pd : Fin (W.w ⟨L - (d + 1), by omega⟩) → MvPolynomial (Fin (W.w (Fin.last L))) ℝ :=
              fun i =>
                let i' : Fin (W.w t'.castSucc) := Fin.cast (by congr 1) i
                MvPolynomial.C ((1 + deriv (rho (W.e t'.castSucc i')) (hOf s₀ t'.castSucc i'))⁻¹) *
                  ((∑ j : Fin (W.w t'.succ), MvPolynomial.C (Fmat W t' i' j) *
                    Pprev_d (Fin.cast (by congr 1; ext; dsimp [t']; omega) j)) - Rsub t'.castSucc i')
            refine ⟨Pd, fun i => ?_, fun u hu i => ?_⟩
            · dsimp only [Pd]
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, zero_add]
              refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (hRsub_deg _ _))
              refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              rw [MvPolynomial.totalDegree_C, zero_add]
              exact hPprev_d_deg _
            · obtain ⟨_, hcd, hg_eq⟩ := backMap_line_bounds s₀ C₁ hC₁0 hX_big hC₁X hL_small hrho1 u hu
              let i' : Fin (W.w t'.castSucc) := Fin.cast (by congr 1) i
              have hcd_i : ContDiffAt ℝ ⊤ (hLine s₀ u t'.castSucc i') 0 :=
                (hcd t'.castSucc i').contDiffAt (isOpen_Ioo.mem_nhds h0_mem)
              have hcd_rho : ContDiffAt ℝ ⊤ (rho (W.e t'.castSucc i')) (hLine s₀ u t'.castSucc i' 0) :=
                (rho_contDiff (W.e_pos _ _)).contDiffAt
              have hev : (fun s => hLine s₀ u t'.castSucc i' s + rho (W.e t'.castSucc i') (hLine s₀ u t'.castSucc i' s)) =ᶠ[nhds 0]
                  (fun s => ∑ j, Fmat W t' i' j * hLine s₀ u t'.succ j s) :=
                Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun s hs => hg_eq t' i' s hs
              have hiter_eq : iteratedDeriv m (hLine s₀ u t'.castSucc i') 0 +
                  iteratedDeriv m (rho (W.e t'.castSucc i') ∘ hLine s₀ u t'.castSucc i') 0 =
                  ∑ j, Fmat W t' i' j * iteratedDeriv m (hLine s₀ u t'.succ j) 0 := by
                have hlhs := iteratedDeriv_add (n := m) (f := hLine s₀ u t'.castSucc i')
                  (g := rho (W.e t'.castSucc i') ∘ hLine s₀ u t'.castSucc i')
                  (hcd_i.of_le le_top) ((hcd_rho.comp 0 hcd_i).of_le le_top)
                have hrhs : iteratedDeriv m (fun s => ∑ j, Fmat W t' i' j * hLine s₀ u t'.succ j s) 0 =
                    ∑ j, Fmat W t' i' j * iteratedDeriv m (hLine s₀ u t'.succ j) 0 := by
                  have hsum_cd : ∀ j ∈ (Finset.univ : Finset (Fin (W.w t'.succ))),
                      ContDiffAt ℝ (m : WithTop ℕ∞) (fun s => Fmat W t' i' j * hLine s₀ u t'.succ j s) 0 := fun j _ =>
                    (contDiffAt_const.mul ((hcd t'.succ j).contDiffAt (isOpen_Ioo.mem_nhds h0_mem))).of_le le_top
                  rw [iteratedDeriv_fun_sum hsum_cd]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  exact iteratedDeriv_const_mul (Fmat W t' i' j)
                    (((hcd t'.succ j).contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).of_le le_top)
                rw [← hlhs, ← hrhs]
                exact hev.iteratedDeriv_eq m
              have hlin_eq : (1 + deriv (rho (W.e t'.castSucc i')) (hOf s₀ t'.castSucc i')) *
                  iteratedDeriv m (hLine s₀ u t'.castSucc i') 0 =
                  (∑ j, Fmat W t' i' j * iteratedDeriv m (hLine s₀ u t'.succ j) 0) -
                  (iteratedDeriv m (rho (W.e t'.castSucc i') ∘ hLine s₀ u t'.castSucc i') 0 -
                    deriv (rho (W.e t'.castSucc i')) (hOf s₀ t'.castSucc i') *
                      iteratedDeriv m (hLine s₀ u t'.castSucc i') 0) := by
                linarith
              have hinv_eq : iteratedDeriv m (hLine s₀ u t'.castSucc i') 0 =
                  (1 + deriv (rho (W.e t'.castSucc i')) (hOf s₀ t'.castSucc i'))⁻¹ *
                    ((∑ j, Fmat W t' i' j * iteratedDeriv m (hLine s₀ u t'.succ j) 0) -
                    (iteratedDeriv m (rho (W.e t'.castSucc i') ∘ hLine s₀ u t'.castSucc i') 0 -
                      deriv (rho (W.e t'.castSucc i')) (hOf s₀ t'.castSucc i') *
                        iteratedDeriv m (hLine s₀ u t'.castSucc i') 0)) := by
                rw [← hlin_eq, inv_mul_cancel_left₀ (hg'_ne t'.castSucc i')]
              have hcast_succ : ∀ j : Fin (W.w t'.succ),
                  iteratedDeriv m (hLine s₀ u t'.succ j) 0 =
                    iteratedDeriv m (hLine s₀ u ⟨L - d, by omega⟩ (Fin.cast (by congr 1; ext; dsimp [t']; omega) j)) 0 := by
                intro j
                have hts : t'.succ = ⟨L - d, by omega⟩ := Fin.ext (by simp [t']; omega)
                have hcongr : ∀ (t₁ t₂ : Fin (L + 1)) (ht : t₁ = t₂) (r : Fin (W.w t₁)),
                    hLine s₀ u t₁ r = hLine s₀ u t₂ (Fin.cast (by rw [ht]) r) := by
                  intro t₁ t₂ ht; subst ht; intro _; rfl
                rw [hcongr _ _ hts j]
              change iteratedDeriv m (hLine s₀ u t'.castSucc i') 0 = _
              rw [hinv_eq, hRsub_eval t'.castSucc i' u hu]
              simp only [Pd, map_mul, map_sub, map_sum, MvPolynomial.eval_C]
              congr 2
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hcast_succ j, hPprev_d_eval u hu _]
        choose PbyD hPbyD_deg hPbyD_eval using hgen
        let P (t : Fin (L + 1)) (i : Fin (W.w t)) : MvPolynomial (Fin (W.w (Fin.last L))) ℝ :=
          PbyD (L - t.1) (Nat.sub_le L t.1) (Fin.cast (by congr 1; ext; dsimp; omega) i)
        refine ⟨P, fun t i => hPbyD_deg _ _ _, fun u hu t i => ?_⟩
        have hteq : t = ⟨L - (L - t.1), by omega⟩ := Fin.ext (by dsimp; omega)
        have hcongr : ∀ (t₁ t₂ : Fin (L + 1)) (ht : t₁ = t₂) (j : Fin (W.w t₁)),
            hLine s₀ u t₁ j = hLine s₀ u t₂ (Fin.cast (by rw [ht]) j) := by
          intro t₁ t₂ ht; subst ht; intro _; rfl
        rw [hcongr t ⟨L - (L - t.1), by omega⟩ hteq i]
        exact hPbyD_eval (L - t.1) (Nat.sub_le L t.1) u hu _

/-- Degree-`d` Taylor polynomial of `normCoord s₀ u t i` at `τ = 0` is given by a fixed multivariate
polynomial `Q_{t,i} : MvPolynomial (Fin (W.w (Fin.last L))) ℝ` of total degree `≤ d`. -/
lemma normCoord_taylor_poly {X b L : ℕ} {W : OrderedWord b L} (s₀ : Realization X b L W)
    (C₁ : ℝ) (hC₁0 : 0 ≤ C₁)
    (hX_big : 20 * b + 20 ≤ X) (hC₁X : C₁ / (X : ℝ) ≤ 1 / 4)
    (hL_small : (L : ℝ) * (2 * C₁ / (X : ℝ)) ≤ 1 / 2)
    (hrho1 : ∀ e, 1 ≤ e → e ≤ b → ∀ x, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x → |deriv (rho e) x| ≤ C₁ / (X : ℝ))
    (d : ℕ) :
    ∃ Q : ∀ (t : Fin (L + 1)), Fin (W.w t) → MvPolynomial (Fin (W.w (Fin.last L))) ℝ,
      (∀ t i, (Q t i).totalDegree ≤ d) ∧
      (∀ (u : Fin (W.w (Fin.last L)) → ℝ), ∑ j, |u j| ≤ 1 / 8 →
        ∀ t i, ∑ k ∈ Finset.range (d + 1), iteratedDeriv k (normCoord s₀ u t i) 0 / (k.factorial : ℝ) =
          MvPolynomial.eval u (Q t i)) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hh0 : ∀ u t i, hLine s₀ u t i 0 = hOf s₀ t i := by
    intro u t i; unfold hLine
    have heq : (fun j => hOf s₀ (Fin.last L) j + (0 : ℝ) * u j) = hOf s₀ (Fin.last L) := by funext j; ring
    rw [heq, backMap_realization s₀ t]
  have hex_hP : ∀ k : Fin d, ∃ Pk : ∀ (t : Fin (L + 1)), Fin (W.w t) → MvPolynomial (Fin (W.w (Fin.last L))) ℝ,
      (∀ t i, (Pk t i).totalDegree ≤ k.1 + 1) ∧
      (∀ u, ∑ j, |u j| ≤ 1 / 8 → ∀ t i, iteratedDeriv (k.1 + 1) (hLine s₀ u t i) 0 = MvPolynomial.eval u (Pk t i)) :=
    fun k => hLine_iteratedDeriv_zero_poly s₀ C₁ hC₁0 hX_big hC₁X hL_small hrho1 (k.1 + 1) (Nat.succ_pos _)
  choose Ph hPh_deg hPh_eval using hex_hP
  have hex_phiP : ∀ (t : Fin (L + 1)) (i : Fin (W.w t)),
      ∃ Qti : MvPolynomial (Fin (W.w (Fin.last L))) ℝ, Qti.totalDegree ≤ d ∧
        ∀ u, ∑ j, |u j| ≤ 1 / 8 →
          ∑ k ∈ Finset.range (d + 1), iteratedDeriv k (normCoord s₀ u t i) 0 / (k.factorial : ℝ) =
            MvPolynomial.eval u Qti := by
    intro t i
    let Q_h : ℕ → MvPolynomial (Fin (W.w (Fin.last L))) ℝ := fun j =>
      if hj : 1 ≤ j ∧ j ≤ d then Ph ⟨j - 1, by omega⟩ t i else 0
    have hQh_deg : ∀ j, 1 ≤ j → (Q_h j).totalDegree ≤ j := by
      intro j hj1; dsimp [Q_h]; split_ifs with h
      · have := hPh_deg ⟨j - 1, by omega⟩ t i; dsimp at this; omega
      · simp
    let ψ : ℝ → ℝ := fun x => Real.exp ((x - hOf s₀ t i) / (W.e t i : ℝ))
    have hψ_cd : ContDiffAt ℝ ⊤ ψ (hOf s₀ t i) :=
      (((contDiff_id.sub contDiff_const).div_const _).exp).contDiffAt
    have hex_term : ∀ k : Fin (d + 1), ∃ Rk : MvPolynomial (Fin (W.w (Fin.last L))) ℝ,
        Rk.totalDegree ≤ k.1 ∧
        ∀ u, ∑ j, |u j| ≤ 1 / 8 →
          iteratedDeriv k.1 (normCoord s₀ u t i) 0 = MvPolynomial.eval u Rk := by
      intro k
      by_cases hk0 : k.1 = 0
      · refine ⟨1, by simp, fun u _ => ?_⟩
        rw [hk0, iteratedDeriv_zero]; unfold normCoord
        rw [hh0 u t i, sub_self, zero_div, Real.exp_zero, map_one]
      · obtain ⟨Rk, hRk_deg, hRk_eval⟩ :=
          exists_mvPoly_iteratedDeriv_comp (hOf s₀ t i) Q_h hQh_deg k.1 (Nat.pos_of_ne_zero hk0) ψ hψ_cd
        refine ⟨Rk, hRk_deg, fun u hu => ?_⟩
        obtain ⟨_, hcd, _⟩ := backMap_line_bounds s₀ C₁ hC₁0 hX_big hC₁X hL_small hrho1 u hu
        exact hRk_eval u (hLine s₀ u t i) ((hcd t i).contDiffAt (isOpen_Ioo.mem_nhds h0_mem)) (hh0 u t i)
          fun j hj1 hjk => by
            dsimp [Q_h]; rw [dif_pos ⟨hj1, by omega⟩]
            have hj_eq : (⟨j - 1, by omega⟩ : Fin d).1 + 1 = j := by dsimp; omega
            simpa [hj_eq] using hPh_eval ⟨j - 1, by omega⟩ u hu t i
    choose Rfn hRfn_deg hRfn_eval using hex_term
    let Qti : MvPolynomial (Fin (W.w (Fin.last L))) ℝ :=
      ∑ k : Fin (d + 1), MvPolynomial.C ((k.1.factorial : ℝ)⁻¹) * Rfn k
    refine ⟨Qti, ?_, fun u hu => ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact le_trans (hRfn_deg k) (by omega)
    · rw [← Fin.sum_univ_eq_sum_range]
      simp only [Qti, map_sum, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hRfn_eval k u hu, div_eq_inv_mul]
  choose Q hQ_deg hQ_eval using hex_phiP
  exact ⟨Q, hQ_deg, fun u hu t i => hQ_eval t i u hu⟩

/-- Stars-and-bars count of multi-indices `μ : Fin w → Fin (d + 1)` with `∑ j, μ j ≤ d`. -/
private def boundedMultiIndices (w d : ℕ) : Finset (Fin w → Fin (d + 1)) :=
  Finset.univ.filter fun μ => ∑ j : Fin w, (μ j).1 ≤ d

private lemma hockey_stick (w d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), Nat.choose (w + k) k = Nat.choose (w + d + 1) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : w + (d + 1) + 1 = (w + d + 1) + 1 := by omega
    have h2 : w + (d + 1) = w + d + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (w + d + 1) d, add_comm]

private lemma card_boundedMultiIndices (w : ℕ) :
    ∀ d : ℕ, (boundedMultiIndices w d).card = Nat.choose (w + d) d := by
  induction w with
  | zero =>
    intro d
    unfold boundedMultiIndices
    have heq : (Finset.univ.filter fun μ : Fin 0 → Fin (d + 1) => ∑ j : Fin 0, (μ j).1 ≤ d) = Finset.univ := by
      ext μ; simp
    rw [heq]
    simp
  | succ w ih =>
    intro d
    unfold boundedMultiIndices
    -- Partition by `r = (μ 0).1 ∈ {0, ..., d}` via `Finset.card_eq_sum_card_fiberwise`!
    rw [Finset.card_eq_sum_card_fiberwise (f := fun μ : Fin (w + 1) → Fin (d + 1) => (μ 0).1)
      (t := Finset.range (d + 1)) (fun μ _ => Finset.mem_range.mpr (μ 0).2)]
    have hfiber : ∀ r ∈ Finset.range (d + 1),
        ((Finset.univ.filter fun μ : Fin (w + 1) → Fin (d + 1) => ∑ j, (μ j).1 ≤ d).filter
          fun μ => (μ 0).1 = r).card = Nat.choose (w + (d - r)) (d - r) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [← ih (d - r)]
      unfold boundedMultiIndices
      refine Finset.card_bij
        (fun μ _ => fun j : Fin w => ⟨(μ j.succ).1, by
          have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp ‹_›).1).2
          have h0 := (Finset.mem_filter.mp ‹_›).2
          rw [Fin.sum_univ_succ, h0] at hsum
          have hj := Finset.single_le_sum (f := fun k : Fin w => (μ k.succ).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega⟩) ?_ ?_ ?_
      · intro μ hμ
        have hsum := (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).2
        have h0 := (Finset.mem_filter.mp hμ).2
        rw [Fin.sum_univ_succ, h0] at hsum
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro μ₁ hμ₁ μ₂ hμ₂ heq
        have h0₁ := (Finset.mem_filter.mp hμ₁).2
        have h0₂ := (Finset.mem_filter.mp hμ₂).2
        funext j
        refine Fin.cases (Fin.ext (by omega)) (fun j' => ?_) j
        have := congrArg Fin.val (congrFun heq j')
        exact Fin.ext this
      · intro ν hν
        have hν_sum := (Finset.mem_filter.mp hν).2
        let μ : Fin (w + 1) → Fin (d + 1) :=
          Fin.cons ⟨r, hr⟩ (fun j => ⟨(ν j).1, by have := (ν j).2; omega⟩)
        refine ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, ?_⟩
        · rw [Fin.sum_univ_succ]; simp only [μ, Fin.cons_zero, Fin.cons_succ]; omega
        · funext j; ext; simp [μ]
    have hhs := hockey_stick w d
    have hrew : ∀ k ∈ Finset.range (d + 1), Nat.choose (w + (d + 1 - 1 - k)) (d + 1 - 1 - k) =
        Nat.choose (w + (d - k)) (d - k) := by
      intro k _; have hsub : d + 1 - 1 - k = d - k := by omega
      rw [hsub]
    have hsum_eq : ∑ k ∈ Finset.range (d + 1), Nat.choose (w + (d - k)) (d - k) =
        ∑ k ∈ Finset.range (d + 1), Nat.choose (w + k) k := by
      rw [← Finset.sum_range_reflect (fun k => Nat.choose (w + k) k) (d + 1)]
      exact (Finset.sum_congr rfl hrew).symm
    rw [Finset.sum_congr rfl hfiber, hsum_eq, hhs]
    congr 1; omega

/-- Any `2M × 2M` matrix whose entries are `MvPolynomial.eval (u c) (Q r)` with `totalDegree (Q r) ≤ d`,
`w ≤ b`, and `M = Nat.choose (b + d) d` factors as `L * R` with inner dimension `M`. -/
lemma mvPoly_matrix_factor {w b d : ℕ} (hwb : w ≤ b)
    (Q : Fin (2 * Nat.choose (b + d) d) → MvPolynomial (Fin w) ℝ)
    (hQ : ∀ r, (Q r).totalDegree ≤ d)
    (u : Fin (2 * Nat.choose (b + d) d) → Fin w → ℝ) :
    let M := Nat.choose (b + d) d
    ∃ (L : Matrix (Fin (2 * M)) (Fin M) ℝ) (R : Matrix (Fin M) (Fin (2 * M)) ℝ),
      ∀ r c, (L * R) r c = MvPolynomial.eval (u c) (Q r) := by
  classical
  intro M
  let S := boundedMultiIndices w d
  have hcard : S.card ≤ M := by
    rw [card_boundedMultiIndices w d]
    exact Nat.choose_le_choose d (Nat.add_le_add_right hwb d)
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let toFinsupp (μ : Fin w → Fin (d + 1)) : Fin w →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun j => (μ j).1
  let L : Matrix (Fin (2 * M)) (Fin M) ℝ := Matrix.of fun r k =>
    if hk : k.1 < S.card then (Q r).coeff (toFinsupp (eS ⟨k.1, hk⟩).1) else 0
  let R : Matrix (Fin M) (Fin (2 * M)) ℝ := Matrix.of fun k c =>
    if hk : k.1 < S.card then ∏ j : Fin w, (u c j) ^ ((eS ⟨k.1, hk⟩).1 j).1 else 0
  refine ⟨L, R, fun r c => ?_⟩
  rw [Matrix.mul_apply]
  have hsplit : ∑ k : Fin M, L r k * R k c =
      ∑ μ ∈ S, (Q r).coeff (toFinsupp μ) * ∏ j : Fin w, (u c j) ^ (μ j).1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin M => k.1 < S.card)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin M => ¬ k.1 < S.card), L r k * R k c = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hnot := (Finset.mem_filter.mp hk).2
      simp [L, R, hnot]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun k hk => (eS ⟨k.1, (Finset.mem_filter.mp hk).2⟩).1) ?_ ?_ ?_ ?_
    · intro k hk; exact (eS ⟨k.1, (Finset.mem_filter.mp hk).2⟩).2
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := eS.injective (Subtype.ext heq)
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    · intro μ hμ
      let k0 := eS.symm ⟨μ, hμ⟩
      refine ⟨⟨k0.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k0.2⟩, ?_⟩
      have heq_k : (⟨(⟨k0.1, by omega⟩ : Fin M).1, k0.2⟩ : Fin S.card) = k0 := by ext; rfl
      rw [heq_k]; exact congrArg Subtype.val (eS.apply_symm_apply ⟨μ, hμ⟩)
    · intro k hk
      have hlt : k.1 < S.card := (Finset.mem_filter.mp hk).2
      simp [L, R, hlt]
  rw [hsplit, MvPolynomial.eval_eq']
  -- `(Q r).support` injects into `S` because `(Q r).totalDegree ≤ d`!
  have hsupp_sub : (Q r).support ⊆ S.image toFinsupp := by
    intro m hm
    have hsum_le : ∑ j : Fin w, m j ≤ d := by
      have htd := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at htd
      exact le_trans htd (hQ r)
    have hlt : ∀ j : Fin w, m j < d + 1 := fun j => by
      have := Finset.single_le_sum (f := fun j' : Fin w => m j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    let μ : Fin w → Fin (d + 1) := fun j => ⟨m j, hlt j⟩
    refine Finset.mem_image.mpr ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_le⟩, ?_⟩
    ext j; simp [toFinsupp, μ]
  have hto_inj : Set.InjOn toFinsupp S := by
    intro μ₁ _ μ₂ _ heq
    funext j; ext
    have := congrFun (congrArg DFunLike.coe heq) j
    simpa [toFinsupp] using this
  have hsum_img : ∑ m ∈ S.image toFinsupp, (Q r).coeff m * ∏ j : Fin w, (u c j) ^ m j =
      ∑ m ∈ (Q r).support, (Q r).coeff m * ∏ j : Fin w, (u c j) ^ m j := by
    refine (Finset.sum_subset hsupp_sub fun m _ hnot => ?_).symm
    have hc0 : (Q r).coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hnot
    rw [hc0, zero_mul]
  rw [← hsum_img, Finset.sum_image (fun μ₁ h₁ μ₂ h₂ heq => hto_inj h₁ h₂ heq)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rfl

/-! ### Part 7: Main Analytic Dimension Bound of §3 (`real_taylor_rank_bound`) -/

/-- **Main Real-Variable Dimension Bound of §3 (`real_taylor_rank_bound`):**
For fixed `b ≥ 2` and `κ > 0`, there exist `R₀ ≥ 1` and `X₀` such that for all `X ≥ X₀`,
all word lengths `L ≤ ⌊X^(1/8)⌋₊`, every ordered word `W : OrderedWord b L`, and every family
`S : ι → Realization X b L W` whose terminal log-primes all differ pairwise by at most `X^(-κ)`,
all prime coordinates `((S s).P t i : ℚ)` lie in a rational affine space of dimension `r < R₀`
spanned by `r` of the prime coordinates. -/
theorem real_taylor_rank_bound (b : ℕ) (hb : 2 ≤ b) (κ : ℝ) (hκ : 0 < κ) :
    ∃ (R₀ X₀ : ℕ), 1 ≤ R₀ ∧
      ∀ (X L : ℕ), X₀ ≤ X → L ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 8)) →
        ∀ (W : OrderedWord b L) {ι : Type*} (S : ι → Realization X b L W),
          (∀ s₁ s₂ : ι, ∀ j : Fin (W.w (Fin.last L)),
            |Real.log ((S s₁).P (Fin.last L) j : ℝ) - Real.log ((S s₂).P (Fin.last L) j : ℝ)| ≤ (X : ℝ) ^ (-κ)) →
          ∃ (r : ℕ) (_ : r < R₀) (basis : Fin r → (Σ t : Fin (L + 1), Fin (W.w t)))
            (c₀ : (Σ t : Fin (L + 1), Fin (W.w t)) → ℚ)
            (c : (Σ t : Fin (L + 1), Fin (W.w t)) → Fin r → ℚ),
            ∀ (v : Σ t : Fin (L + 1), Fin (W.w t)) (s : ι),
              ((S s).P v.1 v.2 : ℚ) = c₀ v + ∑ a : Fin r, c v a * ((S s).P (basis a).1 (basis a).2 : ℚ) := by
  classical
  let d : ℕ := Nat.floor (3 * (b : ℝ) / κ) + 1
  have hκd : 3 * (b : ℝ) < ((d + 1 : ℕ) : ℝ) * κ := by
    have h1 : 3 * (b : ℝ) / κ < (d : ℝ) := by
      dsimp [d]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : 3 * (b : ℝ) < (d : ℝ) * κ := (div_lt_iff₀ hκ).mp h1
    have h3 : (d : ℝ) * κ ≤ ((d + 1 : ℕ) : ℝ) * κ := by
      push_cast; nlinarith
    linarith
  let M : ℕ := Nat.choose (b + d) d
  have hM1 : 1 ≤ M := Nat.choose_pos (Nat.le_add_left d b)
  let R₀ : ℕ := 2 * M
  obtain ⟨C₁, hC₁0, hrho1_raw⟩ := iteratedDeriv_rho_bound b 1
  have hrho1 : ∀ e, 1 ≤ e → e ≤ b → ∀ X, 20 * b + 20 ≤ X → ∀ x, (e : ℝ) * Real.log (X : ℝ) - 1 ≤ x →
      |deriv (rho e) x| ≤ C₁ / (X : ℝ) := fun e he1 heb X hX x hx => by
    simpa [iteratedDeriv_one] using hrho1_raw e he1 heb X hX x hx
  obtain ⟨Cd1, hCd1_ge1, hCd1⟩ := normCoord_iteratedDeriv_bound b (d + 1) (Nat.succ_pos d)
  let C_err : ℝ := Cd1 / (d.factorial : ℝ) * (b : ℝ) ^ (d + 1)
  have hCerr_pos : 0 < C_err := by positivity
  let A_const : ℝ := 4 + C_err
  have hA1 : 1 ≤ A_const := by dsimp [A_const]; linarith
  let K_det : ℝ := (2 : ℝ) ^ (2 * M) * ((2 * M).factorial : ℝ) * A_const ^ M * C_err ^ M
  -- Choose `X₀` large enough for all 5 asymptotic conditions!
  have h1 : ∀ᶠ X : ℕ in Filter.atTop, 20 * b + 20 ≤ X := Filter.eventually_ge_atTop _
  have h2 : ∀ᶠ X : ℕ in Filter.atTop, C₁ / (X : ℝ) ≤ 1 / 4 := by
    have hten : Filter.Tendsto (fun X : ℕ => C₁ / (X : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact hten.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have h3 : ∀ᶠ X : ℕ in Filter.atTop,
      ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 8)) : ℕ) : ℝ) * (2 * C₁ / (X : ℝ)) ≤ 1 / 2 ∧
      ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 8)) : ℕ) : ℝ) ≤ (X : ℝ) := by
    have hpow : Filter.Tendsto (fun X : ℕ => (2 * C₁ + 1) * (X : ℝ) ^ (-(7 / 8 : ℝ))) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 2, hpow.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with X hX2 hXpow
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfl : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 8)) : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) :=
      Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
    have hsplit : (X : ℝ) ^ ((1 : ℝ) / 8) / (X : ℝ) = (X : ℝ) ^ (-(7 / 8 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hX_pos]; congr 1; norm_num
    constructor
    · calc
        ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 8)) : ℕ) : ℝ) * (2 * C₁ / (X : ℝ))
            ≤ (X : ℝ) ^ ((1 : ℝ) / 8) * (2 * C₁ / (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hfl (by positivity)
        _ = (2 * C₁) * ((X : ℝ) ^ ((1 : ℝ) / 8) / (X : ℝ)) := by ring
        _ = (2 * C₁) * (X : ℝ) ^ (-(7 / 8 : ℝ)) := by rw [hsplit]
        _ ≤ (2 * C₁ + 1) * (X : ℝ) ^ (-(7 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hX_pos.le _)
        _ ≤ 1 / 2 := hXpow
    · calc
        ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 8)) : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := hfl
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
  have h4 : ∀ᶠ X : ℕ in Filter.atTop, (b : ℝ) * (X : ℝ) ^ (-κ) ≤ 1 / 8 ∧
      C_err * (X : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * κ)) ≤ 1 := by
    have ht1 : Filter.Tendsto (fun X : ℕ => (b : ℝ) * (X : ℝ) ^ (-κ)) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hκ).comp tendsto_natCast_atTop_atTop)
    have ht2 : Filter.Tendsto (fun X : ℕ => C_err * (X : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * κ))) Filter.atTop (nhds 0) := by
      have hpos : 0 < ((d + 1 : ℕ) : ℝ) * κ := by positivity
      simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop)
    exact (ht1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
      (ht2.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have h5 : ∀ᶠ X : ℕ in Filter.atTop,
      K_det * (X : ℝ) ^ (-((M : ℝ) * (b : ℝ))) < 1 := by
    have hpos : 0 < (M : ℝ) * (b : ℝ) := by positivity
    have ht : Filter.Tendsto (fun X : ℕ => K_det * (X : ℝ) ^ (-((M : ℝ) * (b : ℝ)))) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop)
    exact ht.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and h5))))
  refine ⟨R₀, X₀, by omega, fun X L hX hL W ι S hbox => ?_⟩
  rcases hX₀ X hX with ⟨hX_big, hC₁X, ⟨hL_fl, hL_flX⟩, ⟨hu_small, herr_le1⟩, hdet_lt1⟩
  have hL_small : (L : ℝ) * (2 * C₁ / (X : ℝ)) ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)) hL_fl
  have hLX : (L : ℝ) ≤ (X : ℝ) := le_trans (by exact_mod_cast hL) hL_flX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hι : IsEmpty ι
  · exact ⟨0, by omega, Fin.elim0, fun _ => 0, fun _ => Fin.elim0, fun _ s => hι.elim s⟩
  · rw [not_isEmpty_iff] at hι
    let s₀ : Realization X b L W := S (Classical.arbitrary ι)
    -- Obtain the fixed degree-`d` Taylor polynomials `Q_poly t i` for `normCoord s₀ u t i`!
    obtain ⟨Q_poly, hQ_deg, hQ_eval⟩ := normCoord_taylor_poly s₀ C₁ hC₁0 hX_big hC₁X hL_small
      (fun e he1 heb x hx => hrho1 e he1 heb X hX_big x hx) d
    -- Apply `exists_rational_affine_basis` to `f v s = ((S s).P v.1 v.2 : ℚ)`!
    refine exists_rational_affine_basis (V := Σ t : Fin (L + 1), Fin (W.w t)) (ι := ι)
      (f := fun v s => ((S s).P v.1 v.2 : ℚ)) (by omega : 1 ≤ R₀) fun rows cols => ?_
    -- Show the `R₀ × R₀` integer matrix has `|det| < 1` over `ℝ`, hence `det = 0` over `ℚ`!
    let A_int : Matrix (Fin R₀) (Fin R₀) ℤ := Matrix.of fun a c =>
      match rows a with | none => 1 | some v => ((S (cols c)).P v.1 v.2 : ℤ)
    have hA_castQ : (Matrix.of fun a c : Fin R₀ =>
        match rows a with | none => (1 : ℚ) | some v => ((S (cols c)).P v.1 v.2 : ℚ)) =
        (Int.castRingHom ℚ).mapMatrix A_int := by
      ext a c; simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, A_int]
      cases rows a <;> simp
    suffices hdet0 : A_int.det = 0 by
      have hQ0 : ((Int.castRingHom ℚ).mapMatrix A_int).det = 0 := by
        rw [← RingHom.map_det (Int.castRingHom ℚ), hdet0, map_zero]
      rw [← hA_castQ] at hQ0
      convert hQ0
      cases rows _ <;> rfl
    have hdet_real_lt1 : |(A_int.det : ℝ)| < 1 := by
      -- Factor out row scale `scale a = 1` (for `none`) or `(s₀.P v.1 v.2 : ℝ)` (for `some v`).
      let scale : Fin R₀ → ℝ := fun a => match rows a with | none => 1 | some v => (s₀.P v.1 v.2 : ℝ)
      let u_col : Fin R₀ → Fin (W.w (Fin.last L)) → ℝ :=
        fun c j => hOf (S (cols c)) (Fin.last L) j - hOf s₀ (Fin.last L) j
      have hu_col_bd : ∀ c : Fin R₀, ∑ j, |u_col c j| ≤ (b : ℝ) * (X : ℝ) ^ (-κ) := by
        intro c
        calc
          ∑ j, |u_col c j| = ∑ j, (W.e (Fin.last L) j : ℝ) *
              |Real.log ((S (cols c)).P (Fin.last L) j : ℝ) - Real.log (s₀.P (Fin.last L) j : ℝ)| := by
                refine Finset.sum_congr rfl fun j _ => by
                  dsimp [u_col, hOf]; rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ ∑ j, (W.e (Fin.last L) j : ℝ) * (X : ℝ) ^ (-κ) :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbox (cols c) _ j) (Nat.cast_nonneg _)
          _ = ((∑ j, W.e (Fin.last L) j : ℕ) : ℝ) * (X : ℝ) ^ (-κ) := by rw [← Finset.sum_mul, Nat.cast_sum]
          _ ≤ (b : ℝ) * (X : ℝ) ^ (-κ) := mul_le_mul_of_nonneg_right
                (by exact_mod_cast W.e_sum_le (Fin.last L)) (Real.rpow_nonneg hX_pos.le _)
      let Q_row : Fin R₀ → MvPolynomial (Fin (W.w (Fin.last L))) ℝ :=
        fun a => match rows a with | none => 1 | some v => Q_poly v.1 v.2
      have hQ_row_deg : ∀ a, (Q_row a).totalDegree ≤ d := fun a => by
        dsimp [Q_row]; cases rows a with | none => simp | some v => exact hQ_deg v.1 v.2
      obtain ⟨Lm, Rm, hLR⟩ := mvPoly_matrix_factor (W.w_le (Fin.last L)) Q_row hQ_row_deg u_col
      let A_norm : Matrix (Fin R₀) (Fin R₀) ℝ := Matrix.of fun a c => (A_int a c : ℝ) / scale a
      let E_mat : Matrix (Fin R₀) (Fin R₀) ℝ := A_norm - Lm * Rm
      have hA_eq : A_norm = Lm * Rm + E_mat := by simp [E_mat]
      have hscale_pos : ∀ a, 0 < scale a := fun a => by
        dsimp [scale]; cases rows a with
        | none => exact zero_lt_one
        | some v => exact Nat.cast_pos.mpr (s₀.prime v.1 v.2).pos
      have hscale_le : ∀ a, scale a ≤ (X : ℝ) ^ b := fun a => by
        cases hrow : rows a with
        | none =>
          simp only [scale, hrow]
          exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ X))
        | some v =>
          simp only [scale, hrow]
          have h1 : s₀.P v.1 v.2 ≤ s₀.term v.1 :=
            le_trans (Nat.le_self_pow (W.e_pos _ _).ne' _)
              (Finset.single_le_prod' (fun j _ => Nat.one_le_pow _ _ (s₀.prime _ j).pos) (Finset.mem_univ _))
          exact_mod_cast le_trans h1 (s₀.cap v.1)
      -- Show `|E_mat a c| ≤ C_err * X^(-(d+1)*κ)` and `|(Lm * Rm) a c| ≤ A_const`!
      let ε_val : ℝ := C_err * (X : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * κ))
      have hE_bd : ∀ a c, |E_mat a c| ≤ ε_val := by
        intro a c
        simp only [E_mat, Matrix.sub_apply, hLR a c, A_norm, Matrix.of_apply]
        cases hrow : rows a with
        | none =>
          simp [A_int, scale, Q_row, hrow]
          positivity
        | some v =>
          simp only [A_int, scale, Q_row, hrow, Matrix.of_apply, Int.cast_natCast]
          have hu_le8 : ∑ j, |u_col c j| ≤ 1 / 8 := le_trans (hu_col_bd c) hu_small
          rw [← normCoord_at_one s₀ (S (cols c)) v.1 v.2, ← hQ_eval (u_col c) hu_le8 v.1 v.2]
          obtain ⟨_, hcd, _⟩ := backMap_line_bounds s₀ C₁ hC₁0 hX_big hC₁X hL_small
            (fun e he1 heb x hx => hrho1 e he1 heb X hX_big x hx) (u_col c) hu_le8
          have hcd_phi : ContDiffOn ℝ ⊤ (normCoord s₀ (u_col c) v.1 v.2) (Set.Ioo (-1 : ℝ) 2) :=
            (((hcd v.1 v.2).sub contDiffOn_const).div_const _).exp
          have htay := taylor_remainder_Icc01 hcd_phi d (C := Cd1 * (∑ j, |u_col c j|) ^ (d + 1))
            fun y hy => hCd1 C₁ hC₁0 hrho1 X L W s₀ hX_big hC₁X hL_small hLX (u_col c) hu_le8 v.1 v.2 y
              ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hpow_u : (∑ j, |u_col c j|) ^ (d + 1) ≤ (b : ℝ) ^ (d + 1) * (X : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * κ)) := by
            calc
              (∑ j, |u_col c j|) ^ (d + 1) ≤ ((b : ℝ) * (X : ℝ) ^ (-κ)) ^ (d + 1) :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hu_col_bd c) (d + 1)
              _ = (b : ℝ) ^ (d + 1) * ((X : ℝ) ^ (-κ)) ^ (d + 1) := mul_pow _ _ _
              _ = (b : ℝ) ^ (d + 1) * (X : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * κ)) := by
                rw [← Real.rpow_natCast ((X : ℝ) ^ (-κ)), ← Real.rpow_mul hX_pos.le]; congr 2; ring
          refine le_trans htay ?_
          dsimp [ε_val, C_err]
          calc
            Cd1 * (∑ j, |u_col c j|) ^ (d + 1) / (d.factorial : ℝ)
                ≤ Cd1 * ((b : ℝ) ^ (d + 1) * (X : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * κ))) / (d.factorial : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_u (by linarith)) (Nat.cast_nonneg _)
            _ = Cd1 / (d.factorial : ℝ) * (b : ℝ) ^ (d + 1) * (X : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * κ)) := by ring
      have hQ_bd : ∀ a c, |(Lm * Rm) a c| ≤ A_const := by
        intro a c
        have htri : |(Lm * Rm) a c| ≤ |A_norm a c| + |E_mat a c| := by
          have := abs_sub_le ((Lm * Rm) a c) (A_norm a c) 0
          have hsub : (Lm * Rm) a c - A_norm a c = -E_mat a c := by simp [E_mat]
          rw [sub_zero, sub_zero, hsub, abs_neg] at this
          linarith [abs_sub_comm ((Lm * Rm) a c) (A_norm a c)]
        have hnorm_le4 : |A_norm a c| ≤ 4 := by
          simp only [A_norm, Matrix.of_apply]
          cases hrow : rows a with
          | none => simp [A_int, scale, hrow]
          | some v =>
            simp only [A_int, scale, hrow, Matrix.of_apply, Int.cast_natCast]
            have hu_le8 : ∑ j, |u_col c j| ≤ 1 / 8 := le_trans (hu_col_bd c) hu_small
            rw [← normCoord_at_one s₀ (S (cols c)) v.1 v.2]
            obtain ⟨hprox, _, _⟩ := backMap_line_bounds s₀ C₁ hC₁0 hX_big hC₁X hL_small
              (fun e he1 heb x hx => hrho1 e he1 heb X hX_big x hx) (u_col c) hu_le8
            have h1_mem : (1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
            have hi_close : |hLine s₀ (u_col c) v.1 v.2 1 - hOf s₀ v.1 v.2| ≤ 1 / 2 :=
              le_trans (Finset.single_le_sum (f := fun i' => |hLine s₀ (u_col c) v.1 i' 1 - hOf s₀ v.1 i'|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ v.2)) (hprox v.1 1 h1_mem).2
            unfold normCoord
            rw [abs_of_pos (Real.exp_pos _)]
            have harg : (hLine s₀ (u_col c) v.1 v.2 1 - hOf s₀ v.1 v.2) / (W.e v.1 v.2 : ℝ) ≤ 1 := by
              rw [div_le_one (Nat.cast_pos.mpr (W.e_pos _ _))]
              have he1 : (1 : ℝ) ≤ (W.e v.1 v.2 : ℝ) := by exact_mod_cast W.e_pos _ _
              linarith [(abs_le.mp hi_close).2]
            exact le_trans (Real.exp_le_exp.mpr harg) (by linarith [Real.exp_one_lt_d9])
        have hE_le : |E_mat a c| ≤ C_err := by
          refine le_trans (hE_bd a c) ?_
          have hpow1 : (X : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * κ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ X))
              (neg_nonpos.mpr (by positivity))
          exact le_trans (mul_le_mul_of_nonneg_left hpow1 hCerr_pos.le) (by linarith)
        dsimp [A_const]; linarith
      have hdet_norm := det_add_bound_of_rank_le Lm Rm E_mat hA1 (by positivity) herr_le1 hQ_bd hE_bd
      rw [← hA_eq] at hdet_norm
      -- Relate `(A_int.det : ℝ)` to `(∏ a, scale a) * A_norm.det` via `Matrix.diagonal scale * A_norm`!
      have hA_mul : (Int.castRingHom ℝ).mapMatrix A_int = Matrix.diagonal scale * A_norm := by
        ext a c
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Matrix.diagonal_mul, A_norm, Matrix.of_apply]
        exact (mul_div_cancel₀ _ (hscale_pos a).ne').symm
      have hdet_scale : (A_int.det : ℝ) = (∏ a : Fin R₀, scale a) * A_norm.det := by
        change (Int.castRingHom ℝ) A_int.det = _
        rw [RingHom.map_det (Int.castRingHom ℝ), hA_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hprod_le : ∏ a : Fin R₀, scale a ≤ (X : ℝ) ^ (2 * M * b) := by
        calc
          ∏ a : Fin R₀, scale a ≤ ∏ _a : Fin R₀, ((X : ℝ) ^ b) :=
            Finset.prod_le_prod₀ (fun a _ => (hscale_pos a).le) fun a _ => hscale_le a
          _ = ((X : ℝ) ^ b) ^ (2 * M) := by simp [R₀]
          _ = (X : ℝ) ^ (2 * M * b) := by rw [← pow_mul]; ring
      have hexp_combine : (X : ℝ) ^ (2 * M * b) * ((X : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * κ))) ^ M ≤
          (X : ℝ) ^ (-((M : ℝ) * (b : ℝ))) := by
        rw [← Real.rpow_natCast (X : ℝ) (2 * M * b), ← Real.rpow_natCast ((X : ℝ) ^ _),
          ← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) ?_
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
        have hκd' : 3 * (b : ℝ) < ((d : ℝ) + 1) * κ := by push_cast at hκd; exact hκd
        push_cast
        nlinarith only [hκd', hM_nn]
      rw [hdet_scale, abs_mul, abs_of_pos (Finset.prod_pos fun a _ => hscale_pos a)]
      calc
        (∏ a : Fin R₀, scale a) * |A_norm.det|
            ≤ (X : ℝ) ^ (2 * M * b) * ((2 : ℝ) ^ (2 * M) * ((2 * M).factorial : ℝ) * A_const ^ M * ε_val ^ M) :=
              mul_le_mul hprod_le hdet_norm (abs_nonneg _) (by positivity)
        _ = K_det * ((X : ℝ) ^ (2 * M * b) * ((X : ℝ) ^ (-(((d + 1 : ℕ) : ℝ) * κ))) ^ M) := by
              dsimp [K_det, ε_val]; rw [mul_pow]; ring
        _ ≤ K_det * (X : ℝ) ^ (-((M : ℝ) * (b : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_combine (by positivity)
        _ < 1 := hdet_lt1
    have hdet_int_lt1 : |A_int.det| < 1 := by exact_mod_cast hdet_real_lt1
    exact Int.abs_lt_one_iff.mp hdet_int_lt1

end Research410.CP238
