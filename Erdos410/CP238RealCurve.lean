module

public import Mathlib
public import Erdos410.CP238Transfers
public import Erdos410.CP238CurveDef

@[expose] public section

/-!
# CP238 §7: Real Curves, Connected Component Cover, and Transfer Recovery

Formalizes Section 7 of `SUPERPOLYNOMIAL.md` (plus the elementary real algebraic curve
component bound replacing Milnor's theorem):
- **Part 1:** Distinct curves intersection bound (`affineCurve_inter_card_le`) and the
  complex conjugation dichotomy (`AffineCurve.conj`, real locus finite vs real prime ideal `P_ℝ`).
- **Part 2:** Elementary real curve connected cover (`realLocus_connected_cover`) via a real
  linear primitive element, integral discriminant parameterization, and 1D simple-root continuity.
- **Part 3:** Positivity of `U_{2m}` on `ℝ`, rationality of affine prime functions on `C`,
  positivity on a connected component, backward integrality via the Rational Root Theorem,
  nonnegative integer matrix inverse rigidity, and transfer word recovery
  (`recover_unlabelled_word_of_fixed_map`, `card_unlabelled_words_of_fixed_map_le`).
-/

namespace Research410.CP238

/-! ### Part 1: Bivariate Relations, Distinct Curves Intersection Bound, and Conjugation -/

section BivariateAndIntersection

private lemma aeval_eq_eval_self {k : Type*} [CommSemiring k] {σ : Type*}
    (x : σ → k) (f : MvPolynomial σ k) :
    MvPolynomial.aeval x f = MvPolynomial.eval x f := rfl

private lemma totalDegree_mvMap_le {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  have hm' : m ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_map] at hm
    intro h0; exact hm (by rw [h0, map_zero])
  exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hm'

/-- Over an infinite field `k`, a finite family of proper `k`-submodules cannot cover a module `M`. -/
private lemma exists_notMem_biUnion_submodules {k M ι : Type*} [Field k] [Infinite k]
    [AddCommGroup M] [Module k M] (s : Finset ι) (W : ι → Submodule k M)
    (hW : ∀ i ∈ s, W i ≠ ⊤) : ∃ x : M, ∀ i ∈ s, x ∉ W i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    have hWs : ∀ i ∈ s, W i ≠ ⊤ := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    obtain ⟨y, hy⟩ := ih hWs
    have hWa : W a ≠ ⊤ := hW a (Finset.mem_insert_self a s)
    obtain ⟨x, hx⟩ : ∃ x : M, x ∉ W a := by
      by_contra hall
      push Not at hall
      exact hWa (eq_top_iff.mpr fun m _ => hall m)
    have hatmost : ∀ i ∈ insert a s, ∃ bad : Finset k, ∀ c : k, y + c • x ∈ W i → c ∈ bad := by
      intro i hi
      by_cases hxi : x ∈ W i
      · rcases Finset.mem_insert.mp hi with rfl | his
        · exact absurd hxi hx
        · refine ⟨∅, fun c hc => ?_⟩
          have hyi : y ∈ W i := by
            have := (W i).sub_mem hc ((W i).smul_mem c hxi)
            simpa using this
          exact absurd hyi (hy i his)
      · by_cases hex : ∃ c₀ : k, y + c₀ • x ∈ W i
        · obtain ⟨c₀, hc₀⟩ := hex
          refine ⟨{c₀}, fun c hc => Finset.mem_singleton.mpr ?_⟩
          by_contra hne
          have hsub : (c - c₀) • x ∈ W i := by
            have := (W i).sub_mem hc hc₀
            rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
          have hxi' : x ∈ W i := by
            have := (W i).smul_mem (c - c₀)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
          exact hxi hxi'
        · push Not at hex
          exact ⟨∅, fun c hc => absurd hc (hex c)⟩
    choose bad hbad using hatmost
    let allBad : Finset k := (insert a s).attach.biUnion fun i => bad i.1 i.2
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset allBad
    refine ⟨y + c • x, fun i hi hmem => hc ?_⟩
    exact Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, hbad i hi c hmem⟩

/-- Variable-swap ring hom on bivariate polynomials `k[T][U] →+* k[U][T]`. -/
private noncomputable def swapBivarHom (k : Type*) [CommRing k] :
    Polynomial (Polynomial k) →+* Polynomial (Polynomial k) :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)

private lemma swapBivarHom_C_C {k : Type*} [CommRing k] (c : k) :
    swapBivarHom k (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) := by
  simp [swapBivarHom]

private lemma swapBivarHom_C_X {k : Type*} [CommRing k] :
    swapBivarHom k (Polynomial.C Polynomial.X) = Polynomial.X := by
  simp [swapBivarHom]

private lemma swapBivarHom_X {k : Type*} [CommRing k] :
    swapBivarHom k Polynomial.X = Polynomial.C Polynomial.X := by
  simp [swapBivarHom]

private lemma swapBivarHom_comp_self (k : Type*) [CommRing k] :
    (swapBivarHom k).comp (swapBivarHom k) = RingHom.id _ := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext c; simp [swapBivarHom_C_C]
    · simp [swapBivarHom_C_X, swapBivarHom_X]
  · simp [swapBivarHom_X, swapBivarHom_C_X]

/-- Variable-swap ring equivalence `k[T][U] ≃+* k[U][T]`. -/
private noncomputable def swapBivar (k : Type*) [CommRing k] :
    Polynomial (Polynomial k) ≃+* Polynomial (Polynomial k) where
  toFun := swapBivarHom k
  invFun := swapBivarHom k
  left_inv x := congrArg (fun f => f x) (swapBivarHom_comp_self k)
  right_inv x := congrArg (fun f => f x) (swapBivarHom_comp_self k)
  map_mul' := (swapBivarHom k).map_mul
  map_add' := (swapBivarHom k).map_add

private lemma swapBivar_apply {k : Type*} [CommRing k] (P : Polynomial (Polynomial k)) :
    swapBivar k P = swapBivarHom k P := rfl

private lemma swapBivar_coeff_coeff {k : Type*} [CommRing k]
    (P : Polynomial (Polynomial k)) (i j : ℕ) :
    ((swapBivar k P).coeff j).coeff i = (P.coeff i).coeff j := by
  induction P using Polynomial.induction_on' generalizing i j with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a =>
    rw [swapBivar_apply, ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [map_mul, map_pow, swapBivarHom_X, ← Polynomial.C_pow]
    have hinner : swapBivarHom k (Polynomial.C a) =
        Polynomial.eval₂ (Polynomial.C.comp Polynomial.C) Polynomial.X a := by
      simp [swapBivarHom]
    rw [hinner]
    have heval : Polynomial.eval₂ (Polynomial.C.comp Polynomial.C) Polynomial.X a =
        ∑ m ∈ Finset.range (a.natDegree + 1),
          Polynomial.C (Polynomial.C (a.coeff m)) * Polynomial.X ^ m := by
      rw [Polynomial.eval₂_eq_sum_range]
      simp [Polynomial.C_mul_X_pow_eq_monomial]
    rw [heval, Finset.sum_mul, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    have hterm : ∀ m, ((Polynomial.C (Polynomial.C (a.coeff m)) * Polynomial.X ^ m *
        Polynomial.C (Polynomial.X ^ n)).coeff j).coeff i =
        if j = m ∧ i = n then a.coeff m else 0 := by
      intro m
      have hcomm : Polynomial.C (Polynomial.C (a.coeff m)) * Polynomial.X ^ m *
          Polynomial.C (Polynomial.X ^ n) =
          Polynomial.C (Polynomial.C (a.coeff m) * Polynomial.X ^ n) * Polynomial.X ^ m := by
        rw [Polynomial.C_mul]; ring
      rw [hcomm, Polynomial.coeff_C_mul_X_pow]
      by_cases hjm : j = m
      · subst hjm
        rw [if_pos rfl, Polynomial.coeff_C_mul_X_pow]
        by_cases hin : i = n <;> simp [hin]
      · rw [if_neg hjm, if_neg (fun h => hjm h.1), Polynomial.coeff_zero]
    simp_rw [hterm]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hin : i = n
    · subst hin
      simp only [↓reduceIte, and_true]
      by_cases hj : j < a.natDegree + 1
      · rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hmj; rw [if_neg (Ne.symm hmj)]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      · have h0 : a.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hlt := Finset.mem_range.mp hm
        rw [if_neg (by omega)]
    · simp only [hin, and_false, ↓reduceIte, Polynomial.coeff_zero, Finset.sum_const_zero]

private lemma coeff_natDegree_le_swapBivar_natDegree {k : Type*} [CommRing k]
    (P : Polynomial (Polynomial k)) (i : ℕ) :
    (P.coeff i).natDegree ≤ (swapBivar k P).natDegree := by
  by_cases h0 : P.coeff i = 0
  · simp [h0]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [← swapBivar_coeff_coeff]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.coeff_zero]

private lemma eval₂_swapBivar {k E : Type*} [CommRing k] [CommRing E] [Algebra k E]
    (P : Polynomial (Polynomial k)) (t u : E) :
    Polynomial.eval₂ (Polynomial.aeval u).toRingHom t (swapBivar k P) =
      Polynomial.eval₂ (Polynomial.aeval t).toRingHom u P := by
  rw [swapBivar_apply]
  let lhs : Polynomial (Polynomial k) →+* E :=
    (Polynomial.eval₂RingHom (Polynomial.aeval u).toRingHom t).comp (swapBivarHom k)
  let rhs : Polynomial (Polynomial k) →+* E :=
    Polynomial.eval₂RingHom (Polynomial.aeval t).toRingHom u
  have heq : lhs = rhs := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext c
        simp [lhs, rhs, swapBivarHom_C_C]
      · simp [lhs, rhs, swapBivarHom_C_X]
    · simp [lhs, rhs, swapBivarHom_X]
  exact congrArg (fun f => f P) heq

private lemma aeval_injective_of_trans {k E : Type*} [Field k] [Field E] [Algebra k E]
    {t : E} (ht : ∀ p : Polynomial k, p ≠ 0 → Polynomial.aeval t p ≠ 0) :
    Function.Injective (Polynomial.aeval t : Polynomial k →ₐ[k] E) := by
  intro p q hpq
  have hsub : Polynomial.aeval t (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  by_contra hne
  exact ht (p - q) (sub_ne_zero.mpr hne) hsub

/-- Lift `Polynomial.aeval t : k[T] →ₐ[k] E` to `RatFunc k →ₐ[k] E` when `t` is transcendental over `k`. -/
private noncomputable def ratFuncHomOfTrans {k E : Type*} [Field k] [Field E] [Algebra k E]
    {t : E} (ht : ∀ p : Polynomial k, p ≠ 0 → Polynomial.aeval t p ≠ 0) :
    RatFunc k →ₐ[k] E :=
  IsFractionRing.liftAlgHom (K := RatFunc k) (aeval_injective_of_trans ht)

private lemma ratFuncHomOfTrans_algebraMap {k E : Type*} [Field k] [Field E] [Algebra k E]
    {t : E} (ht : ∀ p : Polynomial k, p ≠ 0 → Polynomial.aeval t p ≠ 0) (p : Polynomial k) :
    ratFuncHomOfTrans ht (algebraMap (Polynomial k) (RatFunc k) p) = Polynomial.aeval t p := by
  change IsLocalization.lift _ (algebraMap (Polynomial k) (RatFunc k) p) = _
  exact IsLocalization.lift_eq _ p

/-- The range of `ratFuncHomOfTrans ht` is `IntermediateField.adjoin k {t}`, yielding a `k`-algebra
equivalence `RatFunc k ≃ₐ[k] IntermediateField.adjoin k {t}`. -/
private noncomputable def ratFuncEquivAdjoin {k E : Type*} [Field k] [Field E] [Algebra k E]
    {t : E} (ht : ∀ p : Polynomial k, p ≠ 0 → Polynomial.aeval t p ≠ 0) :
    RatFunc k ≃ₐ[k] IntermediateField.adjoin k ({t} : Set E) := by
  let φ := ratFuncHomOfTrans ht
  have hmem : ∀ x : RatFunc k, φ x ∈ IntermediateField.adjoin k ({t} : Set E) := by
    intro x
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) x
    have hφ : φ (algebraMap (Polynomial k) (RatFunc k) a /
        algebraMap (Polynomial k) (RatFunc k) b) =
        Polynomial.aeval t a / Polynomial.aeval t b := by
      rw [map_div₀, ratFuncHomOfTrans_algebraMap, ratFuncHomOfTrans_algebraMap]
    rw [hφ, IntermediateField.mem_adjoin_simple_iff]
    exact ⟨a, b, rfl⟩
  let toFun : RatFunc k →ₐ[k] IntermediateField.adjoin k ({t} : Set E) :=
    φ.codRestrict (IntermediateField.adjoin k ({t} : Set E)).toSubalgebra hmem
  have hinj : Function.Injective toFun := fun x y hxy =>
    φ.injective (congrArg Subtype.val hxy)
  have hsurj : Function.Surjective toFun := by
    intro ⟨y, hy⟩
    rw [IntermediateField.mem_adjoin_simple_iff] at hy
    obtain ⟨a, b, rfl⟩ := hy
    by_cases hb : b = 0
    · refine ⟨0, Subtype.ext ?_⟩
      simp [toFun, hb]
    · refine ⟨algebraMap (Polynomial k) (RatFunc k) a /
        algebraMap (Polynomial k) (RatFunc k) b, Subtype.ext ?_⟩
      change φ (algebraMap (Polynomial k) (RatFunc k) a /
        algebraMap (Polynomial k) (RatFunc k) b) = Polynomial.aeval t a / Polynomial.aeval t b
      rw [map_div₀, ratFuncHomOfTrans_algebraMap, ratFuncHomOfTrans_algebraMap]
  exact AlgEquiv.ofBijective toFun ⟨hinj, hsurj⟩

/-- Semilinear additive equivalence over a field isomorphism preserves `Module.Finite` and `Module.finrank`. -/
private lemma finite_and_finrank_of_ringEquiv {K₁ K₂ V₁ V₂ : Type*}
    [Field K₁] [Field K₂] [AddCommGroup V₁] [AddCommGroup V₂]
    [Module K₁ V₁] [Module K₂ V₂] (σ : K₁ ≃+* K₂) (e : V₁ ≃+ V₂)
    (hsmul : ∀ (c : K₁) (v : V₁), e (c • v) = σ c • e v)
    [Module.Finite K₁ V₁] :
    Module.Finite K₂ V₂ ∧ Module.finrank K₂ V₂ = Module.finrank K₁ V₁ := by
  let b := Module.finBasis K₁ V₁
  have hli : LinearIndependent K₂ (fun i => e (b i)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hsum : e (∑ j ∈ s, σ.symm (g j) • b j) = 0 := by
      rw [map_sum]
      have hterm : ∀ j ∈ s, e (σ.symm (g j) • b j) = g j • e (b j) := fun j _ => by
        rw [hsmul, σ.apply_symm_apply]
      rw [Finset.sum_congr rfl hterm]
      exact hg
    have h0 : ∑ j ∈ s, σ.symm (g j) • b j = 0 := e.injective (by simpa using hsum)
    have hgi : σ.symm (g i) = 0 := linearIndependent_iff'.mp b.linearIndependent s _ h0 i hi
    simpa using congrArg σ hgi
  have hsp : Submodule.span K₂ (Set.range (fun i => e (b i))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hmem : e.symm v ∈ Submodule.span K₁ (Set.range b) := by rw [b.span_eq]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i => σ (c i), ?_⟩
    have hv : e (∑ i, c i • b i) = v := by rw [hc]; simp
    rw [← hv, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hsmul (c i) (b i)).symm
  let b₂ : Module.Basis (Fin (Module.finrank K₁ V₁)) K₂ V₂ := Module.Basis.mk hli (le_of_eq hsp.symm)
  exact ⟨Module.Finite.of_basis b₂, by rw [Module.finrank_eq_card_basis b₂, Fintype.card_fin]⟩

/-- Helper transferring `Module.Finite` and `Module.finrank` from `k(t)` to `RatFunc k`. -/
private lemma finite_and_finrank_ratFunc_of_adjoin {k E : Type*} [Field k] [Field E] [Algebra k E]
    {t : E} (ht : ∀ p : Polynomial k, p ≠ 0 → Polynomial.aeval t p ≠ 0)
    (hfin : Module.Finite (IntermediateField.adjoin k ({t} : Set E)) E) :
    let : Algebra (RatFunc k) E := (ratFuncHomOfTrans ht).toRingHom.toAlgebra
    Module.Finite (RatFunc k) E ∧
      Module.finrank (RatFunc k) E =
        Module.finrank (IntermediateField.adjoin k ({t} : Set E)) E := by
  let : Algebra (RatFunc k) E := (ratFuncHomOfTrans ht).toRingHom.toAlgebra
  let et := ratFuncEquivAdjoin ht
  exact finite_and_finrank_of_ringEquiv et.symm.toRingEquiv (AddEquiv.refl E) fun c x => by
    change (c : E) * x = ratFuncHomOfTrans ht (et.symm c) * x
    have hc : ratFuncHomOfTrans ht (et.symm c) = (c : E) :=
      congrArg Subtype.val (et.apply_symm_apply c)
    rw [hc]

/-- Bidegree bound via Gauss's lemma: if `[E : k(t)] ≤ D` and either `u ∈ k` or `[E : k(u)] ≤ D`,
then the primitive bivariate minimal polynomial `P(T, U) ∈ k[T][U]` of `u` over `k(t)` has
`deg_U(P) ≤ D` and `deg_T(P) ≤ D`. -/
private lemma exists_bivariate_rel_of_finrank_le {k E : Type*} [Field k] [Field E] [Algebra k E]
    {t u : E} {D : ℕ} (hD : 1 ≤ D)
    (ht : ∀ p : Polynomial k, p ≠ 0 → Polynomial.aeval t p ≠ 0)
    (hfin_t : Module.Finite (IntermediateField.adjoin k ({t} : Set E)) E)
    (hrank_t : Module.finrank (IntermediateField.adjoin k ({t} : Set E)) E ≤ D)
    (hu : (∃ c : k, u = algebraMap k E c) ∨
      ((∀ p : Polynomial k, p ≠ 0 → Polynomial.aeval u p ≠ 0) ∧
        Module.Finite (IntermediateField.adjoin k ({u} : Set E)) E ∧
        Module.finrank (IntermediateField.adjoin k ({u} : Set E)) E ≤ D)) :
    let : Algebra (RatFunc k) E := (ratFuncHomOfTrans ht).toRingHom.toAlgebra
    ∃ P : Polynomial (Polynomial k),
      P.IsPrimitive ∧
      P.leadingCoeff ≠ 0 ∧
      P.map (algebraMap (Polynomial k) (RatFunc k)) =
        Polynomial.C (algebraMap (Polynomial k) (RatFunc k) P.leadingCoeff) *
          minpoly (RatFunc k) u ∧
      P.natDegree = (minpoly (RatFunc k) u).natDegree ∧
      P.natDegree ≤ D ∧
      (∀ i, (P.coeff i).natDegree ≤ D) := by
  classical
  let : Algebra (RatFunc k) E := (ratFuncHomOfTrans ht).toRingHom.toAlgebra
  have hfin_RF := finite_and_finrank_ratFunc_of_adjoin ht hfin_t
  have : Module.Finite (RatFunc k) E := hfin_RF.1
  have hu_int : IsIntegral (RatFunc k) u := Algebra.IsIntegral.isIntegral u
  set p := minpoly (RatFunc k) u with hp_def
  have hp_monic : p.Monic := minpoly.monic hu_int
  have hp_irred : Irreducible p := minpoly.irreducible hu_int
  have hp_deg_le : p.natDegree ≤ D := by
    have h1 : p.natDegree = Module.finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) ({u} : Set E)) :=
      (IntermediateField.adjoin.finrank hu_int).symm
    have h2 : Module.finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) ({u} : Set E)) ≤
        Module.finrank (RatFunc k) E :=
      Submodule.finrank_le (IntermediateField.adjoin (RatFunc k) ({u} : Set E)).toSubmodule
    omega
  rcases hu with ⟨c, rfl⟩ | ⟨hu_trans, hfin_u, hrank_u⟩
  · -- Constant case `u = c ∈ k`.
    have hp_eq : p = Polynomial.X - Polynomial.C (algebraMap k (RatFunc k) c) := by
      have hroot : Polynomial.aeval (algebraMap k E c)
          (Polynomial.X - Polynomial.C (algebraMap k (RatFunc k) c)) = 0 := by
        simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        change algebraMap k E c - ratFuncHomOfTrans ht (algebraMap k (RatFunc k) c) = 0
        rw [(ratFuncHomOfTrans ht).commutes, sub_self]
      have hmon : (Polynomial.X - Polynomial.C (algebraMap k (RatFunc k) c)).Monic :=
        Polynomial.monic_X_sub_C _
      have hdvd : p ∣ Polynomial.X - Polynomial.C (algebraMap k (RatFunc k) c) :=
        minpoly.dvd (RatFunc k) _ hroot
      have hdeg_pos : 0 < p.natDegree := minpoly.natDegree_pos hu_int
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hp_monic hmon hdvd
        (by rw [Polynomial.natDegree_X_sub_C]; omega)).symm
    let P : Polynomial (Polynomial k) := Polynomial.X - Polynomial.C (Polynomial.C c)
    have hP_mon : P.Monic := Polynomial.monic_X_sub_C _
    refine ⟨P, hP_mon.isPrimitive, by simp [hP_mon.leadingCoeff], ?_, ?_, ?_, ?_⟩
    · rw [hP_mon.leadingCoeff, map_one, map_one, one_mul, ← hp_def, hp_eq]
      simp [P, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    · rw [← hp_def, hp_eq, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    · simpa [P, Polynomial.natDegree_X_sub_C] using hD
    · intro i
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> simp
  · -- Nonconstant case: clear denominators and divide by content.
    have hden : ∀ i : Fin (p.natDegree + 1),
        ∃ a b : Polynomial k, b ≠ 0 ∧
          p.coeff i.1 = algebraMap (Polynomial k) (RatFunc k) a /
            algebraMap (Polynomial k) (RatFunc k) b := by
      intro i
      obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := Polynomial k) (p.coeff i.1)
      exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, h.symm⟩
    choose num den hden_ne hcoeff_eq using hden
    let B : Polynomial k := ∏ j : Fin (p.natDegree + 1), den j
    have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
    let Q : Polynomial (Polynomial k) :=
      ∑ i : Fin (p.natDegree + 1),
        Polynomial.C (num i * ∏ j ∈ Finset.univ.erase i, den j) * Polynomial.X ^ i.1
    have hQ_map : Q.map (algebraMap (Polynomial k) (RatFunc k)) =
        Polynomial.C (algebraMap (Polynomial k) (RatFunc k) B) * p := by
      ext n
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hn : n < p.natDegree + 1
      · let i0 : Fin (p.natDegree + 1) := ⟨n, hn⟩
        simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        have hsum_eq : ∑ i : Fin (p.natDegree + 1),
            (if n = i.1 then num i * ∏ j ∈ Finset.univ.erase i, den j else 0) =
            num i0 * ∏ j ∈ Finset.univ.erase i0, den j := by
          rw [Finset.sum_eq_single i0]
          · simp [i0]
          · intro i _ hne; simp [show n ≠ i.1 from fun h => hne (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ i0) h
        rw [hsum_eq, hcoeff_eq i0]
        have hB_split : algebraMap (Polynomial k) (RatFunc k) B =
            algebraMap (Polynomial k) (RatFunc k) (den i0) *
              algebraMap (Polynomial k) (RatFunc k) (∏ j ∈ Finset.univ.erase i0, den j) := by
          rw [← map_mul]; congr 1
          exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i0)).symm
        have hdi0 : algebraMap (Polynomial k) (RatFunc k) (den i0) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).mpr (hden_ne i0)
        rw [map_mul, hB_split]
        field_simp [hdi0]
      · have hpn : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hpn, mul_zero]
        have hQn : Q.coeff n = 0 := by
          simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [show n ≠ i.1 by omega]
        rw [hQn, map_zero]
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hQ_map
      have hB' : Polynomial.C (algebraMap (Polynomial k) (RatFunc k) B) ≠ 0 := by
        rw [ne_eq, Polynomial.C_eq_zero]
        exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).mpr hB_ne
      exact (mul_ne_zero hB' hp_monic.ne_zero) hQ_map.symm
    let P := Q.primPart
    have hP_prim : P.IsPrimitive := Polynomial.isPrimitive_primPart Q
    have hcontent_ne : Q.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hQ_ne
    have hCP : Q = Polynomial.C Q.content * P := Polynomial.eq_C_content_mul_primPart Q
    have hP_ne : P ≠ 0 := fun h0 => hQ_ne (by rw [hCP, h0, mul_zero])
    have hP_lc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hP_map_eq : Polynomial.C (algebraMap (Polynomial k) (RatFunc k) Q.content) *
        P.map (algebraMap (Polynomial k) (RatFunc k)) =
        Polynomial.C (algebraMap (Polynomial k) (RatFunc k) B) * p := by
      rw [← hQ_map]
      conv_rhs => rw [hCP]
      rw [Polynomial.map_mul, Polynomial.map_C]
    have hP_deg : P.natDegree = p.natDegree := by
      have hinj := IsFractionRing.injective (Polynomial k) (RatFunc k)
      have h1 : (P.map (algebraMap (Polynomial k) (RatFunc k))).natDegree = P.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hinj P
      have h2 := congrArg Polynomial.natDegree hP_map_eq
      rw [Polynomial.natDegree_C_mul ((map_ne_zero_iff _ hinj).mpr hcontent_ne),
        Polynomial.natDegree_C_mul ((map_ne_zero_iff _ hinj).mpr hB_ne), h1] at h2
      exact h2
    have hB_eq : Q.content * P.leadingCoeff = B := by
      have hinj := IsFractionRing.injective (Polynomial k) (RatFunc k)
      have hlc := congrArg Polynomial.leadingCoeff hP_map_eq
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_C, hp_monic.leadingCoeff, mul_one,
        Polynomial.leadingCoeff_map_of_injective hinj, ← map_mul] at hlc
      exact hinj hlc
    have hP_map : P.map (algebraMap (Polynomial k) (RatFunc k)) =
        Polynomial.C (algebraMap (Polynomial k) (RatFunc k) P.leadingCoeff) * p := by
      have hinj := IsFractionRing.injective (Polynomial k) (RatFunc k)
      have hc0 : Polynomial.C (algebraMap (Polynomial k) (RatFunc k) Q.content) ≠ 0 := by
        rw [ne_eq, Polynomial.C_eq_zero]
        exact (map_ne_zero_iff _ hinj).mpr hcontent_ne
      apply mul_left_cancel₀ hc0
      rw [hP_map_eq, ← mul_assoc, ← Polynomial.C_mul, ← map_mul, hB_eq]
    have hP_irred : Irreducible P := by
      rw [hP_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k), hP_map]
      have hu_unit : IsUnit (Polynomial.C (algebraMap (Polynomial k) (RatFunc k) P.leadingCoeff)) := by
        apply Polynomial.isUnit_C.mpr
        exact IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).mpr hP_lc_ne)
      exact (associated_unit_mul_left p _ hu_unit).symm.irreducible hp_irred
    let Ps := swapBivar k P
    have hPs_irred : Irreducible Ps :=
      (MulEquiv.irreducible_iff (swapBivar k).toMulEquiv).mpr hP_irred
    have hP_eval_zero : Polynomial.eval₂ (Polynomial.aeval t).toRingHom u P = 0 := by
      have h1 : Polynomial.aeval u (P.map (algebraMap (Polynomial k) (RatFunc k))) = 0 := by
        rw [hP_map, map_mul, hp_def, minpoly.aeval, mul_zero]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map] at h1
      have hcomp : (algebraMap (RatFunc k) E).comp (algebraMap (Polynomial k) (RatFunc k)) =
          (Polynomial.aeval t).toRingHom := by
        apply RingHom.ext
        intro q
        exact ratFuncHomOfTrans_algebraMap ht q
      simpa [hcomp] using h1
    have hPs_eval_zero : Polynomial.eval₂ (Polynomial.aeval u).toRingHom t Ps = 0 := by
      rw [eval₂_swapBivar, hP_eval_zero]
    have hPs_deg_pos : 0 < Ps.natDegree := by
      by_contra h0
      have hd0 : Ps.natDegree = 0 := by omega
      have hC : Ps = Polynomial.C (Ps.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0_ne : Ps.coeff 0 ≠ 0 := by
        intro hc
        rw [hc, map_zero] at hC
        exact hPs_irred.ne_zero hC
      rw [hC, Polynomial.eval₂_C] at hPs_eval_zero
      exact hu_trans (Ps.coeff 0) hc0_ne hPs_eval_zero
    have hPs_prim : Ps.IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r hr
      obtain ⟨q, hq⟩ := hr
      rcases hPs_irred.isUnit_or_isUnit hq with hru | hqu
      · exact Polynomial.isUnit_C.mp hru
      · have hdeg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
        have hps0 : Ps.natDegree = 0 := by
          by_cases hr0 : r = 0
          · rw [hr0, map_zero, zero_mul] at hq
            exact absurd hq hPs_irred.ne_zero
          · rw [hq, Polynomial.natDegree_C_mul hr0, hdeg0]
        omega
    have hPs_map_irred : Irreducible (Ps.map (algebraMap (Polynomial k) (RatFunc k))) :=
      (hPs_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mp hPs_irred
    have hPs_deg_le : Ps.natDegree ≤ D := by
      let : Algebra (RatFunc k) E := (ratFuncHomOfTrans hu_trans).toRingHom.toAlgebra
      have hfin_RF_u := finite_and_finrank_ratFunc_of_adjoin hu_trans hfin_u
      have : Module.Finite (RatFunc k) E := hfin_RF_u.1
      have ht_int : IsIntegral (RatFunc k) t := Algebra.IsIntegral.isIntegral t
      have hroot_t : Polynomial.aeval t (Ps.map (algebraMap (Polynomial k) (RatFunc k))) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap (RatFunc k) E).comp (algebraMap (Polynomial k) (RatFunc k)) =
            (Polynomial.aeval u).toRingHom := by
          apply RingHom.ext
          intro q
          exact ratFuncHomOfTrans_algebraMap hu_trans q
        simpa [hcomp] using hPs_eval_zero
      have hdvd : minpoly (RatFunc k) t ∣ Ps.map (algebraMap (Polynomial k) (RatFunc k)) :=
        minpoly.dvd (RatFunc k) t hroot_t
      obtain ⟨r_fac, hr_fac⟩ := hdvd
      rcases hPs_map_irred.isUnit_or_isUnit hr_fac with hm_u | hr_u
      · exact absurd hm_u (minpoly.irreducible ht_int).not_isUnit
      · have hdeg_eq : (Ps.map (algebraMap (Polynomial k) (RatFunc k))).natDegree =
            (minpoly (RatFunc k) t).natDegree := by
          rw [hr_fac, Polynomial.natDegree_mul (minpoly.ne_zero ht_int) hr_u.ne_zero,
            Polynomial.natDegree_eq_zero_of_isUnit hr_u, add_zero]
        rw [Polynomial.natDegree_map_eq_of_injective
          (IsFractionRing.injective (Polynomial k) (RatFunc k))] at hdeg_eq
        have h1 : (minpoly (RatFunc k) t).natDegree =
            Module.finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) ({t} : Set E)) :=
          (IntermediateField.adjoin.finrank ht_int).symm
        have h2 : Module.finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) ({t} : Set E)) ≤
            Module.finrank (RatFunc k) E :=
          Submodule.finrank_le (IntermediateField.adjoin (RatFunc k) ({t} : Set E)).toSubmodule
        omega
    refine ⟨P, hP_prim, hP_lc_ne, hP_map, hP_deg, by omega, fun i => ?_⟩
    exact le_trans (coeff_natDegree_le_swapBivar_natDegree P i) hPs_deg_le

/-- Evaluate a bivariate polynomial `P ∈ k[T][U]` at two multivariate polynomials `t, u ∈ MvPolynomial (Fin r) k`. -/
private noncomputable def evalBivarMv {k : Type*} [CommRing k] {r : ℕ}
    (P : Polynomial (Polynomial k)) (t u : MvPolynomial (Fin r) k) : MvPolynomial (Fin r) k :=
  Polynomial.eval₂ (Polynomial.aeval t).toRingHom u P

private lemma totalDegree_evalBivarMv_le {k : Type*} [CommRing k] {r : ℕ}
    (P : Polynomial (Polynomial k)) (t u : MvPolynomial (Fin r) k)
    (ht : t.totalDegree ≤ 1) (hu : u.totalDegree ≤ 1)
    {dT dU : ℕ} (hU : P.natDegree ≤ dU) (hT : ∀ i, (P.coeff i).natDegree ≤ dT) :
    (evalBivarMv P t u).totalDegree ≤ dT + dU := by
  unfold evalBivarMv
  rw [Polynomial.eval₂_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
  rw [Finset.mem_range] at hi
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have h1 : ((Polynomial.aeval t).toRingHom (P.coeff i)).totalDegree ≤ dT := by
    change (Polynomial.aeval t (P.coeff i)).totalDegree ≤ dT
    rw [Polynomial.aeval_eq_sum_range]
    refine MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have hdeg := hT i
    nlinarith only [ht, hj, hdeg]
  have h2 : (u ^ i).totalDegree ≤ dU := by
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    nlinarith only [hu, hi, hU]
  omega

/-- Any nonconstant polynomial on an `AffineCurve` is transcendental over `ℂ` in `C.FuncField`. -/
private lemma transcendental_toFunc_of_nonconst {r D : ℕ} (C : AffineCurve r D)
    {g : MvPolynomial (Fin r) ℂ}
    (hnc : ∀ c : ℂ, Ideal.Quotient.mk C.P g ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c)) :
    ∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (C.toFunc g) p ≠ 0 := by
  intro p hp hroot
  have hsplit := IsAlgClosed.splits p
  rw [hsplit.eq_prod_roots, map_mul, Polynomial.aeval_C, map_multiset_prod,
    Multiset.map_map] at hroot
  have hlc : algebraMap ℂ C.FuncField p.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ C.FuncField).injective).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hprod0 := (mul_eq_zero.mp hroot).resolve_left hlc
  obtain ⟨c, _, hf0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
  have hcg : C.toFunc g = algebraMap ℂ C.FuncField c := by
    simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_eq_zero] at hf0
    exact hf0
  have hmk : Ideal.Quotient.mk C.P g = Ideal.Quotient.mk C.P (MvPolynomial.C c) := by
    apply IsFractionRing.injective C.CoordRing C.FuncField
    exact hcg
  exact hnc c hmk

/-- For any finite extension `E / K` and algebraically closed field `Ω` over `K`,
`E →ₐ[K] Ω` is finite. -/
private lemma finite_algHom_of_finite {K E Ω : Type*} [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra K Ω] [Module.Finite K E] : Finite (E →ₐ[K] Ω) := by
  classical
  let b := Module.finBasis K E
  have hroots : ∀ i, ∃ s : Finset Ω, ∀ f : E →ₐ[K] Ω, f (b i) ∈ s := by
    intro i
    have hint : IsIntegral K (b i) := Algebra.IsIntegral.isIntegral (b i)
    refine ⟨((minpoly K (b i)).map (algebraMap K Ω)).roots.toFinset, fun f => ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots
      ((Polynomial.map_ne_zero_iff (algebraMap K Ω).injective).mpr (minpoly.ne_zero hint)),
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  choose s hs using hroots
  let evalB : (E →ₐ[K] Ω) → ∀ i : Fin (Module.finrank K E), {x : Ω // x ∈ s i} :=
    fun f i => ⟨f (b i), hs i f⟩
  refine Finite.of_injective evalB ?_
  intro f₁ f₂ heq
  ext x
  have hlin : f₁.toLinearMap = f₂.toLinearMap := b.ext fun i =>
    congrArg Subtype.val (congrFun heq i)
  exact congrArg (fun g => g x) hlin

/-- Given a root `α ∈ Ω` of `minpoly K u` for `u ∈ E` (finite extension of `K`, `Ω` alg. closed),
there exists a `K`-algebra hom `τ : E →ₐ[K] Ω` with `τ u = α`. -/
private lemma exists_algHom_map_eq_of_isRoot {K E Ω : Type*} [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra K Ω] [Module.Finite K E] [IsAlgClosed Ω]
    {u : E} {α : Ω} (hroot : Polynomial.aeval α (minpoly K u) = 0) :
    ∃ τ : E →ₐ[K] Ω, τ u = α := by
  have hint : IsIntegral K u := Algebra.IsIntegral.isIntegral u
  let L := IntermediateField.adjoin K ({u} : Set E)
  let pb := IntermediateField.adjoin.powerBasis hint
  have hgen : (pb.gen : E) = u := by
    rw [IntermediateField.adjoin.powerBasis_gen hint]
    rfl
  have hmin_eq : minpoly K pb.gen = minpoly K u := by
    have h1 : minpoly K (algebraMap L E pb.gen) = minpoly K pb.gen :=
      minpoly.algebraMap_eq (algebraMap L E).injective pb.gen
    simpa [hgen] using h1.symm
  have hroot' : Polynomial.aeval α (minpoly K pb.gen) = 0 := by rwa [hmin_eq]
  let φ₀ : L →ₐ[K] Ω := pb.lift α hroot'
  let : Algebra L Ω := φ₀.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.of_finite L E
  let ψ : E →ₐ[L] Ω := IsAlgClosed.lift
  let τ : E →ₐ[K] Ω :=
    { toRingHom := ψ.toRingHom
      commutes' := fun c => by
        have h1 := ψ.commutes (algebraMap K L c)
        change ψ (algebraMap K E c) = algebraMap K Ω c
        calc
          ψ (algebraMap K E c) = ψ (algebraMap L E (algebraMap K L c)) := rfl
          _ = φ₀ (algebraMap K L c) := h1
          _ = algebraMap K Ω c := φ₀.commutes c }
  refine ⟨τ, ?_⟩
  rw [← hgen]
  change ψ (algebraMap L E pb.gen) = α
  rw [ψ.commutes]
  exact pb.lift_gen α hroot'

/-- Abstract embedding comparison lemma (with opaque algebraically closed target `Ω` to avoid
unfolding `AlgebraicClosure`): if two finite `K`-extensions `E₁, E₂` carry tuples `x₁, x₂` whose
`k`-linear combinations all have identical minimal polynomials over `K`, then there exist
`K`-embeddings `τ₁ : E₁ →ₐ[K] Ω`, `τ₂ : E₂ →ₐ[K] Ω` agreeing on every `x_j`. -/
private lemma exists_algHom_eq_of_minpoly_lincomb_eq
    {k K E₁ E₂ Ω : Type*} [Field k] [Infinite k] [Field K] [Field E₁] [Field E₂] [Field Ω]
    [Algebra k K] [Algebra K E₁] [Algebra K E₂] [Algebra K Ω] [IsAlgClosed Ω]
    [Module.Finite K E₁] [Module.Finite K E₂]
    {r : ℕ} (x₁ : Fin r → E₁) (x₂ : Fin r → E₂)
    (hmin : ∀ c : Fin r → k,
      minpoly K (∑ j : Fin r, algebraMap K E₁ (algebraMap k K (c j)) * x₁ j) =
      minpoly K (∑ j : Fin r, algebraMap K E₂ (algebraMap k K (c j)) * x₂ j)) :
    ∃ (τ₁ : E₁ →ₐ[K] Ω) (τ₂ : E₂ →ₐ[K] Ω),
      ∀ j : Fin r, τ₁ (x₁ j) = τ₂ (x₂ j) := by
  classical
  have : Algebra.IsAlgebraic K E₁ := Algebra.IsAlgebraic.of_finite K E₁
  let τ₁ : E₁ →ₐ[K] Ω := IsAlgClosed.lift
  have : Finite (E₂ →ₐ[K] Ω) := finite_algHom_of_finite
  let : Fintype (E₂ →ₐ[K] Ω) := Fintype.ofFinite _
  refine ⟨τ₁, ?_⟩
  by_contra hnone
  push Not at hnone
  let ι : k →+* Ω := (algebraMap K Ω).comp (algebraMap k K)
  let W : (E₂ →ₐ[K] Ω) → Submodule k (Fin r → k) := fun τ₂ =>
    { carrier := {c | ∑ j : Fin r, ι (c j) * (τ₂ (x₂ j) - τ₁ (x₁ j)) = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change ∑ j, ι (a j + b j) * _ = 0
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
        rw [ha, hb, add_zero]
      smul_mem' := fun a {b} hb => by
        change ∑ j, ι (a * b j) * _ = 0
        simp_rw [map_mul, mul_assoc, ← Finset.mul_sum]
        rw [hb, mul_zero] }
  have hW_ne : ∀ τ₂ ∈ (Finset.univ : Finset (E₂ →ₐ[K] Ω)), W τ₂ ≠ ⊤ := by
    intro τ₂ _ htop
    obtain ⟨j, hj⟩ := hnone τ₂
    have hmem : (Pi.single j (1 : k) : Fin r → k) ∈ W τ₂ := by rw [htop]; trivial
    change ∑ i : Fin r, ι ((Pi.single j (1 : k) : Fin r → k) i) * (τ₂ (x₂ i) - τ₁ (x₁ i)) = 0 at hmem
    rw [Finset.sum_eq_single j] at hmem
    · simp only [Pi.single_eq_same, map_one, one_mul, sub_eq_zero] at hmem
      exact hj hmem.symm
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  obtain ⟨c, hc⟩ := exists_notMem_biUnion_submodules Finset.univ W hW_ne
  let u₁ : E₁ := ∑ j : Fin r, algebraMap K E₁ (algebraMap k K (c j)) * x₁ j
  let u₂ : E₂ := ∑ j : Fin r, algebraMap K E₂ (algebraMap k K (c j)) * x₂ j
  have hroot₁ : Polynomial.aeval (τ₁ u₁) (minpoly K u₁) = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [hmin c] at hroot₁
  obtain ⟨τ₂, hτ₂⟩ := exists_algHom_map_eq_of_isRoot hroot₁
  have hmem : c ∈ W τ₂ := by
    change ∑ j : Fin r, ι (c j) * (τ₂ (x₂ j) - τ₁ (x₁ j)) = 0
    have h1 : τ₁ u₁ = ∑ j : Fin r, ι (c j) * τ₁ (x₁ j) := by
      simp only [u₁, map_sum, map_mul, τ₁.commutes]; rfl
    have h2 : τ₂ u₂ = ∑ j : Fin r, ι (c j) * τ₂ (x₂ j) := by
      simp only [u₂, map_sum, map_mul, τ₂.commutes]; rfl
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← h2, ← h1]
    rw [hτ₂, sub_self]
  exact hc τ₂ (Finset.mem_univ τ₂) hmem

/-- **AG5 (Distinct Curves Intersection Bound):** Two distinct irreducible affine curves
`C₁ : AffineCurve r D₁` and `C₂ : AffineCurve r D₂` meet in at most `2 * D₁ * D₂ + D₁ + D₂`
points. -/
theorem affineCurve_inter_card_le {r D₁ D₂ : ℕ}
    (C₁ : AffineCurve r D₁) (C₂ : AffineCurve r D₂)
    (hne : C₁.P ≠ C₂.P) (S : Finset (Fin r → ℂ))
    (hS : ∀ x ∈ S, x ∈ MvPolynomial.zeroLocus ℂ C₁.P ∧ x ∈ MvPolynomial.zeroLocus ℂ C₂.P) :
    S.card ≤ 2 * D₁ * D₂ + D₁ + D₂ := by
  classical
  by_contra hgt
  push Not at hgt
  have hD₁ : 1 ≤ D₁ := C₁.D_pos
  have hD₂ : 1 ≤ D₂ := C₂.D_pos
  obtain ⟨a, ha₁⟩ := C₁.exists_nonconst
  have ha₂ : ∀ c : ℂ,
      Ideal.Quotient.mk C₂.P (MvPolynomial.X a) ≠ Ideal.Quotient.mk C₂.P (MvPolynomial.C c) := by
    intro c hc
    have hmem₂ : MvPolynomial.X a - MvPolynomial.C c ∈ C₂.P := Ideal.Quotient.eq.mp hc
    have hdeg : (MvPolynomial.X a - MvPolynomial.C c : MvPolynomial (Fin r) ℂ).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
      simp [MvPolynomial.totalDegree_X]
    have hmem₁ : MvPolynomial.X a - MvPolynomial.C c ∈ C₁.P := by
      refine C₁.vanish_of_card_gt _ S (fun x hx => ⟨(hS x hx).1, ?_⟩) ?_
      · exact (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mp (hS x hx).2 _ hmem₂
      · nlinarith only [hdeg, hgt, hD₁, hD₂]
    exact ha₁ c (Ideal.Quotient.eq.mpr hmem₁)
  let t : MvPolynomial (Fin r) ℂ := MvPolynomial.X a
  have ht_deg : t.totalDegree ≤ 1 := by simp [t, MvPolynomial.totalDegree_X]
  have ht₁_trans := transcendental_toFunc_of_nonconst C₁ ha₁
  have ht₂_trans := transcendental_toFunc_of_nonconst C₂ ha₂
  let φ₁ : RatFunc ℂ →ₐ[ℂ] C₁.FuncField := ratFuncHomOfTrans ht₁_trans
  let φ₂ : RatFunc ℂ →ₐ[ℂ] C₂.FuncField := ratFuncHomOfTrans ht₂_trans
  let : Algebra (RatFunc ℂ) C₁.FuncField := φ₁.toRingHom.toAlgebra
  let : Algebra (RatFunc ℂ) C₂.FuncField := φ₂.toRingHom.toAlgebra
  obtain ⟨hfin₁, hrank₁⟩ := C₁.finrank_le t ht_deg ha₁
  obtain ⟨hfin₂, hrank₂⟩ := C₂.finrank_le t ht_deg ha₂
  have : Module.Finite (RatFunc ℂ) C₁.FuncField :=
    (finite_and_finrank_ratFunc_of_adjoin ht₁_trans hfin₁).1
  have : Module.Finite (RatFunc ℂ) C₂.FuncField :=
    (finite_and_finrank_ratFunc_of_adjoin ht₂_trans hfin₂).1
  have hminpoly_eq : ∀ c : Fin r → ℂ,
      minpoly (RatFunc ℂ) (∑ j : Fin r, algebraMap (RatFunc ℂ) C₁.FuncField
        (algebraMap ℂ (RatFunc ℂ) (c j)) * C₁.toFunc (MvPolynomial.X j)) =
      minpoly (RatFunc ℂ) (∑ j : Fin r, algebraMap (RatFunc ℂ) C₂.FuncField
        (algebraMap ℂ (RatFunc ℂ) (c j)) * C₂.toFunc (MvPolynomial.X j)) := by
    intro c
    let u : MvPolynomial (Fin r) ℂ := ∑ j : Fin r, MvPolynomial.C (c j) * MvPolynomial.X j
    have hu_deg : u.totalDegree ≤ 1 := by
      refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      simp [MvPolynomial.totalDegree_X]
    have hsum_eq : ∀ {D' : ℕ} (C' : AffineCurve r D')
        (ht' : ∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (C'.toFunc t) p ≠ 0),
        let : Algebra (RatFunc ℂ) C'.FuncField := (ratFuncHomOfTrans ht').toRingHom.toAlgebra
        C'.toFunc u = ∑ j : Fin r, algebraMap (RatFunc ℂ) C'.FuncField
          (algebraMap ℂ (RatFunc ℂ) (c j)) * C'.toFunc (MvPolynomial.X j) := by
      intro D' C' ht'
      let : Algebra (RatFunc ℂ) C'.FuncField := (ratFuncHomOfTrans ht').toRingHom.toAlgebra
      simp only [u, AffineCurve.toFunc, map_sum, map_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      change algebraMap ℂ C'.FuncField (c j) = ratFuncHomOfTrans ht' (algebraMap ℂ (RatFunc ℂ) (c j))
      exact ((ratFuncHomOfTrans ht').commutes (c j)).symm
    rw [← hsum_eq C₁ ht₁_trans, ← hsum_eq C₂ ht₂_trans]
    have hdvd_dir : ∀ {Dₐ D_b : ℕ} (Cₐ : AffineCurve r Dₐ) (C_b : AffineCurve r D_b)
        (htₐ : ∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (Cₐ.toFunc t) p ≠ 0)
        (ht_b : ∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (C_b.toFunc t) p ≠ 0)
        (hfinₐ : Module.Finite (IntermediateField.adjoin ℂ ({Cₐ.toFunc t} : Set Cₐ.FuncField)) Cₐ.FuncField)
        (hrankₐ : Module.finrank (IntermediateField.adjoin ℂ ({Cₐ.toFunc t} : Set Cₐ.FuncField)) Cₐ.FuncField ≤ Dₐ)
        (hS_ab : ∀ x ∈ S, x ∈ MvPolynomial.zeroLocus ℂ Cₐ.P ∧ x ∈ MvPolynomial.zeroLocus ℂ C_b.P)
        (hcard : 2 * Dₐ * D_b < S.card),
        let : Algebra (RatFunc ℂ) Cₐ.FuncField := (ratFuncHomOfTrans htₐ).toRingHom.toAlgebra
        let : Algebra (RatFunc ℂ) C_b.FuncField := (ratFuncHomOfTrans ht_b).toRingHom.toAlgebra
        minpoly (RatFunc ℂ) (C_b.toFunc u) ∣ minpoly (RatFunc ℂ) (Cₐ.toFunc u) := by
      intro Dₐ D_b Cₐ C_b htₐ ht_b hfinₐ hrankₐ hS_ab hcard
      let : Algebra (RatFunc ℂ) Cₐ.FuncField := (ratFuncHomOfTrans htₐ).toRingHom.toAlgebra
      let : Algebra (RatFunc ℂ) C_b.FuncField := (ratFuncHomOfTrans ht_b).toRingHom.toAlgebra
      have hu_case : (∃ α : ℂ, Cₐ.toFunc u = algebraMap ℂ Cₐ.FuncField α) ∨
          ((∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (Cₐ.toFunc u) p ≠ 0) ∧
            Module.Finite (IntermediateField.adjoin ℂ ({Cₐ.toFunc u} : Set Cₐ.FuncField)) Cₐ.FuncField ∧
            Module.finrank (IntermediateField.adjoin ℂ ({Cₐ.toFunc u} : Set Cₐ.FuncField)) Cₐ.FuncField ≤ Dₐ) := by
        by_cases hcon : ∃ α : ℂ, Ideal.Quotient.mk Cₐ.P u = Ideal.Quotient.mk Cₐ.P (MvPolynomial.C α)
        · obtain ⟨α, hα⟩ := hcon
          left; refine ⟨α, ?_⟩
          change algebraMap Cₐ.CoordRing Cₐ.FuncField (Ideal.Quotient.mk Cₐ.P u) = _
          rw [hα]; rfl
        · push Not at hcon
          right
          obtain ⟨hf, hr⟩ := Cₐ.finrank_le u hu_deg hcon
          exact ⟨transcendental_toFunc_of_nonconst Cₐ hcon, hf, hr⟩
      obtain ⟨P, _, hPlc, hPmap, _, hPdegU, hPdegT⟩ :=
        exists_bivariate_rel_of_finrank_le Cₐ.D_pos htₐ hfinₐ hrankₐ hu_case
      let f : MvPolynomial (Fin r) ℂ := evalBivarMv P t u
      have hf_deg : f.totalDegree ≤ 2 * Dₐ := by
        have hle := totalDegree_evalBivarMv_le P t u ht_deg hu_deg hPdegU hPdegT
        change (evalBivarMv P t u).totalDegree ≤ 2 * Dₐ
        omega
      have htoFunc_eval : ∀ {D' : ℕ} (C' : AffineCurve r D')
          (ht' : ∀ p : Polynomial ℂ, p ≠ 0 → Polynomial.aeval (C'.toFunc t) p ≠ 0),
          let : Algebra (RatFunc ℂ) C'.FuncField := (ratFuncHomOfTrans ht').toRingHom.toAlgebra
          C'.toFunc f = Polynomial.aeval (C'.toFunc u) (P.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) := by
        intro D' C' ht'
        let : Algebra (RatFunc ℂ) C'.FuncField := (ratFuncHomOfTrans ht').toRingHom.toAlgebra
        let toF : MvPolynomial (Fin r) ℂ →+* C'.FuncField :=
          (algebraMap C'.CoordRing C'.FuncField).comp (Ideal.Quotient.mk C'.P)
        change toF (evalBivarMv P t u) = _
        unfold evalBivarMv
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
        congr 1
        apply Polynomial.ringHom_ext'
        · apply RingHom.ext; intro z
          change toF (Polynomial.aeval t (Polynomial.C z)) =
            ratFuncHomOfTrans ht' (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C z))
          rw [ratFuncHomOfTrans_algebraMap, Polynomial.aeval_C, Polynomial.aeval_C]
          rfl
        · change toF (Polynomial.aeval t Polynomial.X) =
            ratFuncHomOfTrans ht' (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)
          rw [ratFuncHomOfTrans_algebraMap, Polynomial.aeval_X, Polynomial.aeval_X]
          rfl
      have hf_in_a : f ∈ Cₐ.P := by
        have h0 : Cₐ.toFunc f = 0 := by
          rw [htoFunc_eval Cₐ htₐ, hPmap, map_mul, minpoly.aeval, mul_zero]
        have hq : Ideal.Quotient.mk Cₐ.P f = 0 :=
          IsFractionRing.injective Cₐ.CoordRing Cₐ.FuncField (by simpa [AffineCurve.toFunc] using h0)
        exact Ideal.Quotient.eq_zero_iff_mem.mp hq
      have hf_in_b : f ∈ C_b.P := by
        refine C_b.vanish_of_card_gt f S (fun x hx => ⟨(hS_ab x hx).2, ?_⟩) ?_
        · exact (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mp (hS_ab x hx).1 f hf_in_a
        · nlinarith only [hf_deg, hcard, C_b.D_pos]
      have hf_b0 : C_b.toFunc f = 0 := by
        change algebraMap C_b.CoordRing C_b.FuncField (Ideal.Quotient.mk C_b.P f) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf_in_b, map_zero]
      rw [htoFunc_eval C_b ht_b, hPmap, map_mul, Polynomial.aeval_C] at hf_b0
      have hlc_ne : algebraMap (RatFunc ℂ) C_b.FuncField
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) P.leadingCoeff) ≠ 0 := by
        have h1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) P.leadingCoeff ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hPlc
        exact (map_ne_zero_iff _ (algebraMap (RatFunc ℂ) C_b.FuncField).injective).mpr h1
      have hroot_b := (mul_eq_zero.mp hf_b0).resolve_left hlc_ne
      exact minpoly.dvd (RatFunc ℂ) (C_b.toFunc u) hroot_b
    have h12 := hdvd_dir C₁ C₂ ht₁_trans ht₂_trans hfin₁ hrank₁ hS (by nlinarith only [hgt, hD₁, hD₂])
    have h21 := hdvd_dir C₂ C₁ ht₂_trans ht₁_trans hfin₂ hrank₂
      (fun x hx => ⟨(hS x hx).2, (hS x hx).1⟩) (by nlinarith only [hgt, hD₁, hD₂])
    exact Polynomial.eq_of_monic_of_associated
      (minpoly.monic (Algebra.IsIntegral.isIntegral (C₁.toFunc u)))
      (minpoly.monic (Algebra.IsIntegral.isIntegral (C₂.toFunc u)))
      (associated_of_dvd_dvd h21 h12)
  obtain ⟨τ₁, τ₂, hτ_eq⟩ := exists_algHom_eq_of_minpoly_lincomb_eq
    (k := ℂ) (K := RatFunc ℂ) (Ω := AlgebraicClosure (RatFunc ℂ))
    (fun j : Fin r => C₁.toFunc (MvPolynomial.X j))
    (fun j : Fin r => C₂.toFunc (MvPolynomial.X j))
    hminpoly_eq
  let Ω := AlgebraicClosure (RatFunc ℂ)
  let : Algebra ℂ Ω := ((algebraMap (RatFunc ℂ) Ω).comp (algebraMap ℂ (RatFunc ℂ))).toAlgebra
  let h₁ : MvPolynomial (Fin r) ℂ →ₐ[ℂ] Ω :=
    { toRingHom := τ₁.toRingHom.comp
        ((algebraMap C₁.CoordRing C₁.FuncField).comp (Ideal.Quotient.mk C₁.P))
      commutes' := fun z => by
        change τ₁ (algebraMap ℂ C₁.FuncField z) =
          algebraMap (RatFunc ℂ) Ω (algebraMap ℂ (RatFunc ℂ) z)
        have h1 : algebraMap ℂ C₁.FuncField z = φ₁ (algebraMap ℂ (RatFunc ℂ) z) :=
          (φ₁.commutes z).symm
        rw [h1]
        exact τ₁.commutes (algebraMap ℂ (RatFunc ℂ) z) }
  let h₂ : MvPolynomial (Fin r) ℂ →ₐ[ℂ] Ω :=
    { toRingHom := τ₂.toRingHom.comp
        ((algebraMap C₂.CoordRing C₂.FuncField).comp (Ideal.Quotient.mk C₂.P))
      commutes' := fun z => by
        change τ₂ (algebraMap ℂ C₂.FuncField z) =
          algebraMap (RatFunc ℂ) Ω (algebraMap ℂ (RatFunc ℂ) z)
        have h1 : algebraMap ℂ C₂.FuncField z = φ₂ (algebraMap ℂ (RatFunc ℂ) z) :=
          (φ₂.commutes z).symm
        rw [h1]
        exact τ₂.commutes (algebraMap ℂ (RatFunc ℂ) z) }
  have hhom_eq : h₁ = h₂ := MvPolynomial.algHom_ext fun j => hτ_eq j
  apply hne
  ext f
  have hiff₁ : f ∈ C₁.P ↔ h₁ f = 0 := by
    change f ∈ C₁.P ↔ τ₁ (algebraMap C₁.CoordRing C₁.FuncField (Ideal.Quotient.mk C₁.P f)) = 0
    rw [map_eq_zero_iff τ₁ τ₁.injective,
      map_eq_zero_iff _ (IsFractionRing.injective C₁.CoordRing C₁.FuncField),
      Ideal.Quotient.eq_zero_iff_mem]
  have hiff₂ : f ∈ C₂.P ↔ h₂ f = 0 := by
    change f ∈ C₂.P ↔ τ₂ (algebraMap C₂.CoordRing C₂.FuncField (Ideal.Quotient.mk C₂.P f)) = 0
    rw [map_eq_zero_iff τ₂ τ₂.injective,
      map_eq_zero_iff _ (IsFractionRing.injective C₂.CoordRing C₂.FuncField),
      Ideal.Quotient.eq_zero_iff_mem]
  rw [hiff₁, hhom_eq, ← hiff₂]

end BivariateAndIntersection

/-! ### Complex Conjugation Dichotomy on an `AffineCurve` -/

section ComplexConjugation

variable {r D : ℕ}

/-- Coefficientwise complex conjugation on `MvPolynomial (Fin r) ℂ`. -/
noncomputable def conjMvPoly (r : ℕ) : MvPolynomial (Fin r) ℂ ≃+* MvPolynomial (Fin r) ℂ where
  toFun := MvPolynomial.map (starRingEnd ℂ)
  invFun := MvPolynomial.map (starRingEnd ℂ)
  left_inv f := by
    rw [MvPolynomial.map_map]
    have h : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp
    rw [h, MvPolynomial.map_id]
  right_inv f := by
    rw [MvPolynomial.map_map]
    have h : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp
    rw [h, MvPolynomial.map_id]
  map_mul' := (MvPolynomial.map (starRingEnd ℂ)).map_mul
  map_add' := (MvPolynomial.map (starRingEnd ℂ)).map_add

lemma conjMvPoly_apply (f : MvPolynomial (Fin r) ℂ) :
    conjMvPoly r f = MvPolynomial.map (starRingEnd ℂ) f := rfl

lemma conjMvPoly_involutive (f : MvPolynomial (Fin r) ℂ) :
    conjMvPoly r (conjMvPoly r f) = f := (conjMvPoly r).left_inv f

lemma eval_conjMvPoly (f : MvPolynomial (Fin r) ℂ) (x : Fin r → ℂ) :
    MvPolynomial.eval (fun a => starRingEnd ℂ (x a)) (conjMvPoly r f) =
      starRingEnd ℂ (MvPolynomial.eval x f) := by
  rw [conjMvPoly_apply, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  simp only [MvPolynomial.eval_eq', map_sum, map_mul, map_prod, map_pow]

lemma totalDegree_conjMvPoly (f : MvPolynomial (Fin r) ℂ) :
    (conjMvPoly r f).totalDegree = f.totalDegree := by
  rw [conjMvPoly_apply]
  refine le_antisymm (totalDegree_mvMap_le _ _) ?_
  conv_lhs => rw [← conjMvPoly_involutive f, conjMvPoly_apply, conjMvPoly_apply]
  exact totalDegree_mvMap_le _ _

/-- Abstract helper for semilinear conjugation of `finrank` and `pole_card_le` across two `ℂ`-fields. -/
private lemma conj_finrank_and_poles {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [Algebra ℂ E₁] [Algebra ℂ E₂] (e : E₁ ≃+* E₂)
    (heC : ∀ c : ℂ, e (algebraMap ℂ E₁ c) = algebraMap ℂ E₂ (starRingEnd ℂ c))
    (g₁ : E₁) (g₂ : E₂) (heg : e g₁ = g₂) :
    (Module.Finite (IntermediateField.adjoin ℂ ({g₁} : Set E₁)) E₁ →
      Module.Finite (IntermediateField.adjoin ℂ ({g₂} : Set E₂)) E₂ ∧
      Module.finrank (IntermediateField.adjoin ℂ ({g₂} : Set E₂)) E₂ =
        Module.finrank (IntermediateField.adjoin ℂ ({g₁} : Set E₁)) E₁) ∧
    (∀ D,
      ((∀ v : CurveVal E₁, v.poleOrder g₁ ≤ D) ∧
        ∃ Vs : Finset (Valuation E₁ (WithZero (Multiplicative ℤ))), Vs.card ≤ D ∧
          ∀ v : CurveVal E₁, 0 < v.poleOrder g₁ → v.val ∈ Vs) →
      (∀ v : CurveVal E₂, v.poleOrder g₂ ≤ D) ∧
        ∃ Vs : Finset (Valuation E₂ (WithZero (Multiplicative ℤ))), Vs.card ≤ D ∧
          ∀ v : CurveVal E₂, 0 < v.poleOrder g₂ → v.val ∈ Vs) := by
  constructor
  · intro hfin
    have hpoly : ∀ q : Polynomial ℂ,
        e (Polynomial.aeval g₁ q) = Polynomial.aeval g₂ (q.map (starRingEnd ℂ)) := fun q => by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
        ← RingEquiv.coe_toRingHom, Polynomial.hom_eval₂, RingEquiv.coe_toRingHom, heg]
      congr 1
      apply RingHom.ext; intro c; exact heC c
    have hmem_K : ∀ x : IntermediateField.adjoin ℂ ({g₁} : Set E₁),
        e x.1 ∈ IntermediateField.adjoin ℂ ({g₂} : Set E₂) := by
      intro ⟨x, hx⟩
      rw [IntermediateField.mem_adjoin_simple_iff] at hx ⊢
      obtain ⟨a, b, rfl⟩ := hx
      exact ⟨a.map (starRingEnd ℂ), b.map (starRingEnd ℂ), by rw [map_div₀, hpoly, hpoly]⟩
    have hmem_K_symm : ∀ y : IntermediateField.adjoin ℂ ({g₂} : Set E₂),
        e.symm y.1 ∈ IntermediateField.adjoin ℂ ({g₁} : Set E₁) := by
      intro ⟨y, hy⟩
      rw [IntermediateField.mem_adjoin_simple_iff] at hy ⊢
      obtain ⟨a, b, rfl⟩ := hy
      refine ⟨a.map (starRingEnd ℂ), b.map (starRingEnd ℂ), ?_⟩
      apply e.injective
      rw [e.apply_symm_apply, map_div₀, hpoly, hpoly]
      have hmap_inv : ∀ q : Polynomial ℂ,
          (q.map (starRingEnd ℂ)).map (starRingEnd ℂ) = q := fun q => by
        rw [Polynomial.map_map]
        have h : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp
        rw [h, Polynomial.map_id]
      rw [hmap_inv, hmap_inv]
    let σK : IntermediateField.adjoin ℂ ({g₁} : Set E₁) ≃+*
        IntermediateField.adjoin ℂ ({g₂} : Set E₂) :=
      { toFun := fun x => ⟨e x.1, hmem_K x⟩
        invFun := fun y => ⟨e.symm y.1, hmem_K_symm y⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1)
        map_add' := fun x y => Subtype.ext (map_add e x.1 y.1) }
    exact finite_and_finrank_of_ringEquiv σK e.toAddEquiv fun c x => map_mul e c.1 x
  · intro D ⟨hpole_le, Vs, hVs_card, hVs_mem⟩
    let pullVal : CurveVal E₂ → CurveVal E₁ := fun v =>
      { val := v.val.comap e.toRingHom
        trivial_C := fun c hc => by
          change v.val (e (algebraMap ℂ E₁ c)) = 1
          rw [heC]
          exact v.trivial_C _ (by simpa using hc)
        surj_int := fun n => by
          obtain ⟨y, hy⟩ := v.surj_int n
          exact ⟨e.symm y, by change v.val (e (e.symm y)) = _; simpa using hy⟩ }
    have hpole_eq : ∀ v : CurveVal E₂, v.poleOrder g₂ = (pullVal v).poleOrder g₁ := fun v => by
      by_cases h0 : g₁ = 0
      · have h0' : g₂ = 0 := by rw [← heg, h0, map_zero]
        simp [h0, h0']
      · have h0' : g₂ ≠ 0 := by rw [← heg]; exact (map_ne_zero_iff _ e.injective).mpr h0
        simp [CurveVal.poleOrder, h0, h0', pullVal, heg]
    refine ⟨fun v => by rw [hpole_eq]; exact hpole_le (pullVal v), ?_⟩
    classical
    refine ⟨Vs.image (fun val => val.comap e.symm.toRingHom),
      le_trans Finset.card_image_le hVs_card, fun v hv => ?_⟩
    rw [hpole_eq] at hv
    refine Finset.mem_image.mpr ⟨(pullVal v).val, hVs_mem (pullVal v) hv, ?_⟩
    ext x
    change v.val (e (e.symm x)) = v.val x
    simp

/-- Ring equivalence between the fraction fields of `ℂ[X]/P` and `ℂ[X]/(conj P)`. -/
private noncomputable def conjFractionEquiv (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime] :
    FractionRing (MvPolynomial (Fin r) ℂ ⧸ P) ≃+*
      FractionRing (MvPolynomial (Fin r) ℂ ⧸ P.map (conjMvPoly r).toRingHom) :=
  letI : (P.map (conjMvPoly r).toRingHom).IsPrime := Ideal.map_isPrime_of_equiv (conjMvPoly r)
  IsFractionRing.ringEquivOfRingEquiv
    (Ideal.quotientEquiv P (P.map (conjMvPoly r).toRingHom) (conjMvPoly r) rfl)

private lemma conjFractionEquiv_mk (P : Ideal (MvPolynomial (Fin r) ℂ)) [P.IsPrime]
    (p : MvPolynomial (Fin r) ℂ) :
    conjFractionEquiv P (algebraMap (MvPolynomial (Fin r) ℂ ⧸ P) _ (Ideal.Quotient.mk P p)) =
      algebraMap (MvPolynomial (Fin r) ℂ ⧸ P.map (conjMvPoly r).toRingHom) _
        (Ideal.Quotient.mk _ (conjMvPoly r p)) := by
  have : (P.map (conjMvPoly r).toRingHom).IsPrime := Ideal.map_isPrime_of_equiv (conjMvPoly r)
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (Ideal.quotientEquiv P (P.map (conjMvPoly r).toRingHom) (conjMvPoly r) rfl)
    (Ideal.Quotient.mk P p)

/-- The coefficientwise complex conjugate curve `C.conj : AffineCurve r D`. -/
noncomputable def AffineCurve.conj (C : AffineCurve r D) : AffineCurve r D where
  P := C.P.map (conjMvPoly r).toRingHom
  isPrime := by
    have : C.P.IsPrime := C.isPrime
    exact Ideal.map_isPrime_of_equiv (conjMvPoly r)
  D_pos := C.D_pos
  exists_nonconst := by
    obtain ⟨a, ha⟩ := C.exists_nonconst
    refine ⟨a, fun c hc => ha (starRingEnd ℂ c) ?_⟩
    have hmem : MvPolynomial.X a - MvPolynomial.C c ∈ C.P.map (conjMvPoly r).toRingHom :=
      Ideal.Quotient.eq.mp hc
    obtain ⟨g, hg, hgeq⟩ := (Ideal.mem_map_iff_of_surjective _ (conjMvPoly r).surjective).mp hmem
    have hconj : conjMvPoly r (MvPolynomial.X a - MvPolynomial.C c) ∈ C.P := by
      rw [← hgeq]; change conjMvPoly r (conjMvPoly r g) ∈ C.P; rw [conjMvPoly_involutive]; exact hg
    have hX : conjMvPoly r (MvPolynomial.X a - MvPolynomial.C c) =
        MvPolynomial.X a - MvPolynomial.C (starRingEnd ℂ c) := by
      rw [conjMvPoly_apply, map_sub, MvPolynomial.map_X, MvPolynomial.map_C]
    rw [hX] at hconj
    exact Ideal.Quotient.eq.mpr hconj
  vanish_of_card_gt f S hS hcard := by
    let conjPt : (Fin r → ℂ) → (Fin r → ℂ) := fun x a => starRingEnd ℂ (x a)
    have hconj_inj : Function.Injective conjPt := fun x y hxy => by
      ext a
      have := congrFun hxy a
      simpa [conjPt] using congrArg (starRingEnd ℂ) this
    let S' : Finset (Fin r → ℂ) := S.image conjPt
    have hS'_card : S'.card = S.card := Finset.card_image_of_injective S hconj_inj
    have hmem : conjMvPoly r f ∈ C.P := by
      refine C.vanish_of_card_gt (conjMvPoly r f) S' ?_ ?_
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        refine ⟨(MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mpr fun g hg => ?_, ?_⟩
        · have hg' : conjMvPoly r g ∈ C.P.map (conjMvPoly r).toRingHom :=
            Ideal.mem_map_of_mem _ hg
          have h0 : MvPolynomial.eval x (conjMvPoly r g) = 0 :=
            (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mp (hS x hx).1 _ hg'
          have hev := eval_conjMvPoly (conjMvPoly r g) x
          rw [conjMvPoly_involutive, h0, map_zero] at hev
          exact hev
        · rw [eval_conjMvPoly, (hS x hx).2, map_zero]
      · rw [totalDegree_conjMvPoly, hS'_card]
        exact hcard
    rw [← conjMvPoly_involutive f]
    exact Ideal.mem_map_of_mem _ hmem
  finrank_le g hg_deg hg_nc := by
    have : C.P.IsPrime := C.isPrime
    have : (C.P.map (conjMvPoly r).toRingHom).IsPrime :=
      Ideal.map_isPrime_of_equiv (conjMvPoly r)
    let g' := conjMvPoly r g
    have hg'_deg : g'.totalDegree ≤ 1 := by rwa [totalDegree_conjMvPoly]
    have hg'_nc : ∀ c : ℂ, Ideal.Quotient.mk C.P g' ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c) := by
      intro c hc
      have hmem : g' - MvPolynomial.C c ∈ C.P := Ideal.Quotient.eq.mp hc
      have hmap : conjMvPoly r (g' - MvPolynomial.C c) ∈ C.P.map (conjMvPoly r).toRingHom :=
        Ideal.mem_map_of_mem _ hmem
      have hsimp : conjMvPoly r (g' - MvPolynomial.C c) =
          g - MvPolynomial.C (starRingEnd ℂ c) := by
        rw [map_sub, conjMvPoly_involutive, conjMvPoly_apply, MvPolynomial.map_C]
      rw [hsimp] at hmap
      exact hg_nc (starRingEnd ℂ c) (Ideal.Quotient.eq.mpr hmap)
    obtain ⟨hfin, hrank⟩ := C.finrank_le g' hg'_deg hg'_nc
    have heC : ∀ c : ℂ,
        conjFractionEquiv C.P (algebraMap ℂ _ c) = algebraMap ℂ _ (starRingEnd ℂ c) := fun c => by
      have h := conjFractionEquiv_mk C.P (MvPolynomial.C c)
      rw [conjMvPoly_apply, MvPolynomial.map_C] at h
      exact h
    have heg : conjFractionEquiv C.P (algebraMap _ _ (Ideal.Quotient.mk C.P g')) =
        algebraMap _ _ (Ideal.Quotient.mk (C.P.map (conjMvPoly r).toRingHom) g) := by
      simpa [g', conjMvPoly_involutive] using conjFractionEquiv_mk C.P g'
    obtain ⟨hfin₂, hrank_eq⟩ := (conj_finrank_and_poles (conjFractionEquiv C.P) heC _ _ heg).1 hfin
    exact ⟨hfin₂, hrank_eq.le.trans hrank⟩
  pole_card_le g hg_deg hg_nc := by
    have : C.P.IsPrime := C.isPrime
    have : (C.P.map (conjMvPoly r).toRingHom).IsPrime :=
      Ideal.map_isPrime_of_equiv (conjMvPoly r)
    let g' := conjMvPoly r g
    have hg'_deg : g'.totalDegree ≤ 1 := by rwa [totalDegree_conjMvPoly]
    have hg'_nc : ∀ c : ℂ, Ideal.Quotient.mk C.P g' ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c) := by
      intro c hc
      have hmem : g' - MvPolynomial.C c ∈ C.P := Ideal.Quotient.eq.mp hc
      have hmap : conjMvPoly r (g' - MvPolynomial.C c) ∈ C.P.map (conjMvPoly r).toRingHom :=
        Ideal.mem_map_of_mem _ hmem
      have hsimp : conjMvPoly r (g' - MvPolynomial.C c) =
          g - MvPolynomial.C (starRingEnd ℂ c) := by
        rw [map_sub, conjMvPoly_involutive, conjMvPoly_apply, MvPolynomial.map_C]
      rw [hsimp] at hmap
      exact hg_nc (starRingEnd ℂ c) (Ideal.Quotient.eq.mpr hmap)
    have hpole := C.pole_card_le g' hg'_deg hg'_nc
    have heC : ∀ c : ℂ,
        conjFractionEquiv C.P (algebraMap ℂ _ c) = algebraMap ℂ _ (starRingEnd ℂ c) := fun c => by
      have h := conjFractionEquiv_mk C.P (MvPolynomial.C c)
      rw [conjMvPoly_apply, MvPolynomial.map_C] at h
      exact h
    have heg : conjFractionEquiv C.P (algebraMap _ _ (Ideal.Quotient.mk C.P g')) =
        algebraMap _ _ (Ideal.Quotient.mk (C.P.map (conjMvPoly r).toRingHom) g) := by
      simpa [g', conjMvPoly_involutive] using conjFractionEquiv_mk C.P g'
    exact (conj_finrank_and_poles (conjFractionEquiv C.P) heC _ _ heg).2 D hpole

/-- Case A of the conjugation dichotomy: if `C.P ≠ C.conj.P`, then `C.realLocus` is finite of
cardinality at most `2 * D ^ 2 + 2 * D`. -/
lemma realLocus_finite_of_ne_conj (C : AffineCurve r D) (hne : C.P ≠ C.conj.P) :
    ∃ S : Finset (Fin r → ℝ), S.card ≤ 2 * D ^ 2 + 2 * D ∧ C.realLocus = (S : Set (Fin r → ℝ)) := by
  classical
  let toC : (Fin r → ℝ) → (Fin r → ℂ) := fun x a => (x a : ℂ)
  have htoC_inj : Function.Injective toC := fun x y hxy => by
    ext a
    exact Complex.ofReal_injective (congrFun hxy a)
  have hmem_both : ∀ x ∈ C.realLocus,
      toC x ∈ MvPolynomial.zeroLocus ℂ C.P ∧ toC x ∈ MvPolynomial.zeroLocus ℂ C.conj.P := by
    intro x hx
    refine ⟨hx, (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mpr fun g hg => ?_⟩
    obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (conjMvPoly r).surjective).mp hg
    have hfix : (fun a => starRingEnd ℂ (toC x a)) = toC x := by
      ext a; simp [toC]
    have h0 : MvPolynomial.eval (toC x) f = 0 :=
      (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mp hx f hf
    have hev := eval_conjMvPoly f (toC x)
    rw [hfix, h0, map_zero] at hev
    exact hev
  have hbound : ∀ F : Finset (Fin r → ℝ), (∀ x ∈ F, x ∈ C.realLocus) →
      F.card ≤ 2 * D ^ 2 + 2 * D := by
    intro F hF
    have hcard := affineCurve_inter_card_le C C.conj hne (F.image toC) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hmem_both x (hF x hx)
    rw [Finset.card_image_of_injective F htoC_inj] at hcard
    have heq : 2 * D * D + D + D = 2 * D ^ 2 + 2 * D := by ring
    omega
  have hfin : C.realLocus.Finite := by
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * D ^ 2 + 2 * D + 1)
    have hle := hbound F fun x hx => hF_sub hx
    omega
  refine ⟨hfin.toFinset, hbound hfin.toFinset (fun x hx => hfin.mem_toFinset.mp hx), by simp⟩

/-! ### Case B (`C.P = C.conj.P`): Real Ideal, Real Coordinate Ring, and Real Function Field -/

/-- Coefficientwise real and imaginary parts of a complex multivariate polynomial. -/
noncomputable def reMvPoly (f : MvPolynomial (Fin r) ℂ) : MvPolynomial (Fin r) ℝ :=
  ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m).re

noncomputable def imMvPoly (f : MvPolynomial (Fin r) ℂ) : MvPolynomial (Fin r) ℝ :=
  ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m).im

private lemma coeff_reMvPoly (f : MvPolynomial (Fin r) ℂ) (m : Fin r →₀ ℕ) :
    (reMvPoly f).coeff m = (f.coeff m).re := by
  simp only [reMvPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro d _ hdm; simp [hdm.symm]
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.mp hm, Complex.zero_re]
    refine Finset.sum_eq_zero fun d hd => ?_
    simp [show m ≠ d from fun h => hm (h ▸ hd)]

private lemma coeff_imMvPoly (f : MvPolynomial (Fin r) ℂ) (m : Fin r →₀ ℕ) :
    (imMvPoly f).coeff m = (f.coeff m).im := by
  simp only [imMvPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro d _ hdm; simp [hdm.symm]
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.mp hm, Complex.zero_im]
    refine Finset.sum_eq_zero fun d hd => ?_
    simp [show m ≠ d from fun h => hm (h ▸ hd)]

private lemma ofReal_re_add_I_im (f : MvPolynomial (Fin r) ℂ) :
    MvPolynomial.map Complex.ofRealHom (reMvPoly f) +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (imMvPoly f) = f := by
  ext m
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, coeff_reMvPoly, coeff_imMvPoly]
  change ((f.coeff m).re : ℂ) + Complex.I * ((f.coeff m).im : ℂ) = f.coeff m
  have := Complex.re_add_im (f.coeff m)
  linear_combination this

private lemma conj_eq_re_sub_I_im (f : MvPolynomial (Fin r) ℂ) :
    conjMvPoly r f = MvPolynomial.map Complex.ofRealHom (reMvPoly f) -
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (imMvPoly f) := by
  have h := congrArg (conjMvPoly r) (ofReal_re_add_I_im f)
  have hofReal : ∀ g : MvPolynomial (Fin r) ℝ,
      conjMvPoly r (MvPolynomial.map Complex.ofRealHom g) =
        MvPolynomial.map Complex.ofRealHom g := fun g => by
    rw [conjMvPoly_apply, MvPolynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
      apply RingHom.ext; intro x; simp
    rw [hcomp]
  rw [map_add, map_mul, hofReal, hofReal] at h
  have hI : conjMvPoly r (MvPolynomial.C Complex.I) = - MvPolynomial.C Complex.I := by
    rw [conjMvPoly_apply, MvPolynomial.map_C]; simp
  rw [hI] at h
  linear_combination -h

private lemma reMvPoly_ofReal_add_I (g₁ g₂ : MvPolynomial (Fin r) ℝ) :
    reMvPoly (MvPolynomial.map Complex.ofRealHom g₁ +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom g₂) = g₁ ∧
    imMvPoly (MvPolynomial.map Complex.ofRealHom g₁ +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom g₂) = g₂ := by
  constructor <;> (ext m; simp [coeff_reMvPoly, coeff_imMvPoly, MvPolynomial.coeff_add,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map])

/-- The real prime ideal `P_ℝ = C.P ∩ ℝ[X_0, ..., X_{r-1}]`. -/
noncomputable def AffineCurve.realIdeal (C : AffineCurve r D) : Ideal (MvPolynomial (Fin r) ℝ) :=
  C.P.comap (MvPolynomial.map Complex.ofRealHom)

instance AffineCurve.realIdeal_isPrime (C : AffineCurve r D) : C.realIdeal.IsPrime := by
  have : C.P.IsPrime := C.isPrime
  exact Ideal.IsPrime.comap (MvPolynomial.map Complex.ofRealHom)

/-- The real coordinate ring `ℝ[C] = ℝ[X_0, ..., X_{r-1}] ⧸ P_ℝ`. -/
abbrev AffineCurve.RealCoordRing (C : AffineCurve r D) :=
  MvPolynomial (Fin r) ℝ ⧸ C.realIdeal

instance AffineCurve.realCoordRing_isDomain (C : AffineCurve r D) : IsDomain C.RealCoordRing :=
  Ideal.Quotient.isDomain C.realIdeal

/-- The real function field `ℝ(C) = FractionRing ℝ[C]`. -/
abbrev AffineCurve.RealFuncField (C : AffineCurve r D) :=
  FractionRing C.RealCoordRing

noncomputable def AffineCurve.toRealFunc (C : AffineCurve r D) (f : MvPolynomial (Fin r) ℝ) :
    C.RealFuncField :=
  algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal f)

lemma AffineCurve.re_im_mem_realIdeal (C : AffineCurve r D) (hreal : C.P = C.conj.P)
    {f : MvPolynomial (Fin r) ℂ} (hf : f ∈ C.P) :
    reMvPoly f ∈ C.realIdeal ∧ imMvPoly f ∈ C.realIdeal := by
  have hconj_mem : conjMvPoly r f ∈ C.P := by
    rw [hreal]
    exact Ideal.mem_map_of_mem _ hf
  have h1 := ofReal_re_add_I_im f
  have h2 := conj_eq_re_sub_I_im f
  constructor
  · change MvPolynomial.map Complex.ofRealHom (reMvPoly f) ∈ C.P
    have hre : MvPolynomial.map Complex.ofRealHom (reMvPoly f) =
        MvPolynomial.C ((1 : ℂ) / 2) * (f + conjMvPoly r f) := by
      have hsum : f + conjMvPoly r f =
          MvPolynomial.C (2 : ℂ) * MvPolynomial.map Complex.ofRealHom (reMvPoly f) := by
        rw [show MvPolynomial.C (2 : ℂ) = (2 : MvPolynomial (Fin r) ℂ) from map_ofNat _ 2]
        linear_combination -h1 + h2
      rw [hsum, ← mul_assoc, ← map_mul]
      norm_num
    rw [hre]
    exact C.P.mul_mem_left _ (C.P.add_mem hf hconj_mem)
  · change MvPolynomial.map Complex.ofRealHom (imMvPoly f) ∈ C.P
    have him : MvPolynomial.map Complex.ofRealHom (imMvPoly f) =
        MvPolynomial.C (-Complex.I / 2) * (f - conjMvPoly r f) := by
      have hdiff : f - conjMvPoly r f =
          MvPolynomial.C (2 * Complex.I) * MvPolynomial.map Complex.ofRealHom (imMvPoly f) := by
        rw [map_mul, show MvPolynomial.C (2 : ℂ) = (2 : MvPolynomial (Fin r) ℂ) from map_ofNat _ 2]
        linear_combination -h1 - h2
      rw [hdiff, ← mul_assoc, ← map_mul]
      have hI2 : (-Complex.I / 2) * (2 * Complex.I) = 1 := by ring_nf; simp [Complex.I_sq]
      rw [hI2, map_one, one_mul]
    rw [him]
    exact C.P.mul_mem_left _ (C.P.sub_mem hf hconj_mem)

lemma eval_map_ofRealHom (x : Fin r → ℝ) (g : MvPolynomial (Fin r) ℝ) :
    MvPolynomial.eval (fun a => (x a : ℂ)) (MvPolynomial.map Complex.ofRealHom g) =
      ((MvPolynomial.eval x g : ℝ) : ℂ) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq']
  simp

lemma AffineCurve.realLocus_eq_zeroLocus_realIdeal (C : AffineCurve r D) (hreal : C.P = C.conj.P) :
    C.realLocus = MvPolynomial.zeroLocus ℝ C.realIdeal := by
  ext x
  simp only [AffineCurve.realLocus, Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff,
    aeval_eq_eval_self]
  constructor
  · intro hx g hg
    have h0 := hx (MvPolynomial.map Complex.ofRealHom g) hg
    rw [eval_map_ofRealHom] at h0
    exact Complex.ofReal_eq_zero.mp h0
  · intro hx f hf
    obtain ⟨hre, him⟩ := C.re_im_mem_realIdeal hreal hf
    rw [← ofReal_re_add_I_im f, map_add, map_mul, MvPolynomial.eval_C,
      eval_map_ofRealHom, eval_map_ofRealHom, hx _ hre, hx _ him]
    simp

/-- The natural injective `ℝ`-algebra embedding `ℝ[C] →ₐ[ℝ] ℂ[C]`. -/
noncomputable def AffineCurve.realCoordEmb (C : AffineCurve r D) :
    C.RealCoordRing →ₐ[ℝ] C.CoordRing :=
  Ideal.Quotient.liftₐ C.realIdeal
    ((Ideal.Quotient.mkₐ ℝ C.P).comp (MvPolynomial.mapAlgHom Complex.ofRealAm))
    fun f hf => by
      change Ideal.Quotient.mk C.P (MvPolynomial.map Complex.ofRealHom f) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hf

lemma AffineCurve.realCoordEmb_injective (C : AffineCurve r D) :
    Function.Injective C.realCoordEmb := by
  intro x y hxy
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hsub : C.realCoordEmb (Ideal.Quotient.mk C.realIdeal (f - g)) = 0 := by
    rw [map_sub, map_sub, hxy, sub_self]
  change Ideal.Quotient.mk C.P (MvPolynomial.map Complex.ofRealHom (f - g)) = 0 at hsub
  have hmem : MvPolynomial.map Complex.ofRealHom (f - g) ∈ C.P :=
    Ideal.Quotient.eq_zero_iff_mem.mp hsub
  exact Ideal.Quotient.eq.mpr hmem

lemma realCoordEmb_comp_injective (C : AffineCurve r D) :
    Function.Injective ((IsScalarTower.toAlgHom ℝ C.CoordRing C.FuncField).comp C.realCoordEmb) :=
  (IsFractionRing.injective C.CoordRing C.FuncField).comp C.realCoordEmb_injective

/-- The natural injective `ℝ`-algebra embedding `ℝ(C) →ₐ[ℝ] ℂ(C)`. -/
noncomputable def AffineCurve.realFuncEmb (C : AffineCurve r D) :
    C.RealFuncField →ₐ[ℝ] C.FuncField :=
  IsFractionRing.liftAlgHom (K := C.RealFuncField) (realCoordEmb_comp_injective C)

lemma AffineCurve.realFuncEmb_algebraMap (C : AffineCurve r D) (x : C.RealCoordRing) :
    C.realFuncEmb (algebraMap C.RealCoordRing C.RealFuncField x) =
      algebraMap C.CoordRing C.FuncField (C.realCoordEmb x) := by
  change IsLocalization.lift _ (algebraMap C.RealCoordRing C.RealFuncField x) = _
  exact IsLocalization.lift_eq _ x

lemma AffineCurve.realFuncEmb_toRealFunc (C : AffineCurve r D) (f : MvPolynomial (Fin r) ℝ) :
    C.realFuncEmb (C.toRealFunc f) = C.toFunc (MvPolynomial.map Complex.ofRealHom f) :=
  C.realFuncEmb_algebraMap (Ideal.Quotient.mk C.realIdeal f)

/-- Abstract fraction-field complexification helper (keeps `field_simp` away from `FractionRing`). -/
private lemma complex_basis_of_ring_basis {Rℝ Rℂ Eℝ Eℂ : Type*}
    [CommRing Rℝ] [IsDomain Rℝ] [CommRing Rℂ] [IsDomain Rℂ]
    [Field Eℝ] [Field Eℂ] [Algebra Rℝ Eℝ] [IsFractionRing Rℝ Eℝ]
    [Algebra Rℂ Eℂ] [IsFractionRing Rℂ Eℂ] [Algebra ℂ Rℂ] [Algebra ℂ Eℂ]
    [IsScalarTower ℂ Rℂ Eℂ]
    (ιR : Rℝ →+* Rℂ) (ιE : Eℝ →+* Eℂ)
    (hcomm : ∀ x : Rℝ, ιE (algebraMap Rℝ Eℝ x) = algebraMap Rℂ Eℂ (ιR x))
    (hindep_R : ∀ a b : Rℝ, ιR a + algebraMap ℂ Rℂ Complex.I * ιR b = 0 → a = 0 ∧ b = 0)
    (hspan_R : ∀ z : Rℂ, ∃ a b : Rℝ, z = ιR a + algebraMap ℂ Rℂ Complex.I * ιR b) :
    (∀ a b : Eℝ, ιE a + algebraMap ℂ Eℂ Complex.I * ιE b = 0 → a = 0 ∧ b = 0) ∧
    (∀ y : Eℂ, ∃ a b : Eℝ, y = ιE a + algebraMap ℂ Eℂ Complex.I * ιE b) := by
  have hindep : ∀ a b : Eℝ, ιE a + algebraMap ℂ Eℂ Complex.I * ιE b = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    obtain ⟨p₁, d₁, hd₁_m, rfl⟩ := IsFractionRing.div_surjective (A := Rℝ) a
    obtain ⟨p₂, d₂, hd₂_m, rfl⟩ := IsFractionRing.div_surjective (A := Rℝ) b
    have hd₁ : d₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd₁_m
    have hd₂ : d₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd₂_m
    have hd₁' : ιE (algebraMap Rℝ Eℝ d₁) ≠ 0 :=
      (map_ne_zero_iff _ ιE.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective Rℝ Eℝ)).mpr hd₁)
    have hd₂' : ιE (algebraMap Rℝ Eℝ d₂) ≠ 0 :=
      (map_ne_zero_iff _ ιE.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective Rℝ Eℝ)).mpr hd₂)
    have hmul : ιE (algebraMap Rℝ Eℝ (p₁ * d₂)) +
        algebraMap ℂ Eℂ Complex.I * ιE (algebraMap Rℝ Eℝ (p₂ * d₁)) = 0 := by
      have h0 : (ιE (algebraMap Rℝ Eℝ d₁) * ιE (algebraMap Rℝ Eℝ d₂)) *
          (ιE (algebraMap Rℝ Eℝ p₁ / algebraMap Rℝ Eℝ d₁) +
          algebraMap ℂ Eℂ Complex.I * ιE (algebraMap Rℝ Eℝ p₂ / algebraMap Rℝ Eℝ d₂)) = 0 := by
        rw [hab, mul_zero]
      simp only [map_div₀, map_mul] at h0 ⊢
      field_simp [hd₁', hd₂'] at h0
      linear_combination h0
    have hring : ιR (p₁ * d₂) + algebraMap ℂ Rℂ Complex.I * ιR (p₂ * d₁) = 0 := by
      apply IsFractionRing.injective Rℂ Eℂ
      rw [map_zero, map_add, map_mul (algebraMap Rℂ Eℂ), ← hcomm (p₁ * d₂), ← hcomm (p₂ * d₁),
        ← IsScalarTower.algebraMap_apply ℂ Rℂ Eℂ]
      exact hmul
    obtain ⟨h1, h2⟩ := hindep_R _ _ hring
    have hp₁ : p₁ = 0 := (mul_eq_zero.mp h1).resolve_right hd₂
    have hp₂ : p₂ = 0 := (mul_eq_zero.mp h2).resolve_right hd₁
    simp [hp₁, hp₂]
  refine ⟨hindep, ?_⟩
  intro y
  obtain ⟨num, den, hden_m, rfl⟩ := IsFractionRing.div_surjective (A := Rℂ) y
  have hden : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden_m
  obtain ⟨a₁, b₁, hnum⟩ := hspan_R num
  obtain ⟨a₂, b₂, hden_eq⟩ := hspan_R den
  let A₁ : Eℝ := algebraMap Rℝ Eℝ a₁
  let B₁ : Eℝ := algebraMap Rℝ Eℝ b₁
  let A₂ : Eℝ := algebraMap Rℝ Eℝ a₂
  let B₂ : Eℝ := algebraMap Rℝ Eℝ b₂
  have hI2 : (algebraMap ℂ Eℂ Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hnorm_ne : A₂ ^ 2 + B₂ ^ 2 ≠ 0 := by
    intro h0
    have hmul : (ιE A₂ + algebraMap ℂ Eℂ Complex.I * ιE B₂) *
        (ιE A₂ - algebraMap ℂ Eℂ Complex.I * ιE B₂) = 0 := by
      have hsum0 : ιE (A₂ ^ 2 + B₂ ^ 2) = 0 := by rw [h0, map_zero]
      rw [map_add, map_pow, map_pow] at hsum0
      linear_combination hsum0 - (ιE B₂) ^ 2 * hI2
    rcases mul_eq_zero.mp hmul with hpos | hneg
    · obtain ⟨hA₂, hB₂⟩ := hindep A₂ B₂ hpos
      have ha₂ : a₂ = 0 := IsFractionRing.injective Rℝ Eℝ (by simpa [A₂] using hA₂)
      have hb₂ : b₂ = 0 := IsFractionRing.injective Rℝ Eℝ (by simpa [B₂] using hB₂)
      rw [ha₂, hb₂, map_zero, mul_zero, add_zero] at hden_eq
      exact hden hden_eq
    · have hneg' : ιE A₂ + algebraMap ℂ Eℂ Complex.I * ιE (-B₂) = 0 := by
        rw [map_neg]; linear_combination hneg
      obtain ⟨hA₂, hB₂⟩ := hindep A₂ (-B₂) hneg'
      have ha₂ : a₂ = 0 := IsFractionRing.injective Rℝ Eℝ (by simpa [A₂] using hA₂)
      have hb₂ : b₂ = 0 := IsFractionRing.injective Rℝ Eℝ (by simpa [B₂, neg_eq_zero] using hB₂)
      rw [ha₂, hb₂, map_zero, mul_zero, add_zero] at hden_eq
      exact hden hden_eq
  refine ⟨(A₁ * A₂ + B₁ * B₂) / (A₂ ^ 2 + B₂ ^ 2), (B₁ * A₂ - A₁ * B₂) / (A₂ ^ 2 + B₂ ^ 2), ?_⟩
  have hdenF : algebraMap Rℂ Eℂ den = ιE A₂ + algebraMap ℂ Eℂ Complex.I * ιE B₂ := by
    rw [hden_eq, map_add, map_mul, ← hcomm, ← hcomm, ← IsScalarTower.algebraMap_apply ℂ Rℂ Eℂ]
  have hnumF : algebraMap Rℂ Eℂ num = ιE A₁ + algebraMap ℂ Eℂ Complex.I * ιE B₁ := by
    rw [hnum, map_add, map_mul, ← hcomm, ← hcomm, ← IsScalarTower.algebraMap_apply ℂ Rℂ Eℂ]
  have hdenF_ne : ιE A₂ + algebraMap ℂ Eℂ Complex.I * ιE B₂ ≠ 0 := by
    rw [← hdenF]
    exact (map_ne_zero_iff _ (IsFractionRing.injective Rℂ Eℂ)).mpr hden
  have hnormF_ne : ιE (A₂ ^ 2 + B₂ ^ 2) ≠ 0 :=
    (map_ne_zero_iff _ ιE.injective).mpr hnorm_ne
  rw [hnumF, hdenF, map_div₀, map_div₀]
  field_simp [hdenF_ne, hnormF_ne]
  simp only [map_add, map_sub, map_mul, map_pow]
  linear_combination (ιE A₁ * ιE B₂ ^ 2 - ιE B₁ * ιE A₂ * ιE B₂) * hI2

/-- In Case B (`C.P = C.conj.P`), every element of `ℂ(C)` is uniquely `a + I * b` with `a, b ∈ ℝ(C)`,
so `[ℂ(C) : ℝ(C)] = 2`. -/
lemma AffineCurve.realFuncEmb_complex_basis (C : AffineCurve r D) (hreal : C.P = C.conj.P) :
    (∀ a b : C.RealFuncField,
      C.realFuncEmb a + algebraMap ℂ C.FuncField Complex.I * C.realFuncEmb b = 0 →
        a = 0 ∧ b = 0) ∧
    (∀ y : C.FuncField, ∃ a b : C.RealFuncField,
      y = C.realFuncEmb a + algebraMap ℂ C.FuncField Complex.I * C.realFuncEmb b) := by
  refine complex_basis_of_ring_basis C.realCoordEmb.toRingHom C.realFuncEmb.toRingHom
    C.realFuncEmb_algebraMap ?_ ?_
  · intro a b hab
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : MvPolynomial.map Complex.ofRealHom f +
        MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom g ∈ C.P :=
      Ideal.Quotient.eq_zero_iff_mem.mp hab
    obtain ⟨hre, him⟩ := C.re_im_mem_realIdeal hreal hmem
    obtain ⟨hre_eq, him_eq⟩ := reMvPoly_ofReal_add_I f g
    rw [hre_eq] at hre; rw [him_eq] at him
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.mpr hre, Ideal.Quotient.eq_zero_iff_mem.mpr him⟩
  · intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk C.realIdeal (reMvPoly f),
      Ideal.Quotient.mk C.realIdeal (imMvPoly f), ?_⟩
    change Ideal.Quotient.mk C.P f =
      Ideal.Quotient.mk C.P (MvPolynomial.map Complex.ofRealHom (reMvPoly f)) +
        Ideal.Quotient.mk C.P (MvPolynomial.C Complex.I) *
          Ideal.Quotient.mk C.P (MvPolynomial.map Complex.ofRealHom (imMvPoly f))
    rw [← map_mul, ← map_add, ofReal_re_add_I_im]

/-- In Case B (`C.P = C.conj.P`), `ℝ` is algebraically closed inside `ℝ(C)`: every element of
`ℝ(C)` that is algebraic over `ℝ` lies in `ℝ`. -/
lemma AffineCurve.real_of_isAlgebraic_real (C : AffineCurve r D) (hreal : C.P = C.conj.P)
    {x : C.RealFuncField} (hx : IsAlgebraic ℝ x) :
    ∃ c : ℝ, x = algebraMap ℝ C.RealFuncField c := by
  obtain ⟨p, hp_ne, hp_root⟩ := hx
  let pC : Polynomial ℂ := p.map Complex.ofRealHom
  have hpC_ne : pC ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp_ne
  have hrootC : Polynomial.aeval (C.realFuncEmb x) pC = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℂ C.FuncField).comp Complex.ofRealHom = algebraMap ℝ C.FuncField := rfl
    rw [hcomp, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, hp_root, map_zero]
  have hsplit := IsAlgClosed.splits pC
  rw [hsplit.eq_prod_roots, map_mul, Polynomial.aeval_C, map_multiset_prod,
    Multiset.map_map] at hrootC
  have hlc : algebraMap ℂ C.FuncField pC.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ C.FuncField).injective).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hpC_ne)
  obtain ⟨z, _, hf0⟩ := Multiset.mem_map.mp
    (Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hrootC).resolve_left hlc))
  have hz : C.realFuncEmb x = algebraMap ℂ C.FuncField z := by
    simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_eq_zero] at hf0
    exact hf0
  have hdiff : C.realFuncEmb (x - algebraMap ℝ C.RealFuncField z.re) +
      algebraMap ℂ C.FuncField Complex.I * C.realFuncEmb (algebraMap ℝ C.RealFuncField (-z.im)) = 0 := by
    rw [map_sub, C.realFuncEmb.commutes, C.realFuncEmb.commutes, hz]
    have hre : algebraMap ℝ C.FuncField z.re = algebraMap ℂ C.FuncField (z.re : ℂ) := rfl
    have him : algebraMap ℝ C.FuncField (-z.im) = -algebraMap ℂ C.FuncField (z.im : ℂ) := by
      change algebraMap ℂ C.FuncField ((-z.im : ℝ) : ℂ) = _; simp
    have hre_im : algebraMap ℂ C.FuncField z =
        algebraMap ℂ C.FuncField (z.re : ℂ) +
          algebraMap ℂ C.FuncField Complex.I * algebraMap ℂ C.FuncField (z.im : ℂ) := by
      rw [← map_mul, ← map_add]
      congr 1
      have := Complex.re_add_im z
      linear_combination -this
    rw [hre, him, hre_im]
    ring
  obtain ⟨hre0, _⟩ := (C.realFuncEmb_complex_basis hreal).1 _ _ hdiff
  exact ⟨z.re, sub_eq_zero.mp hre0⟩

/-- Tower-law cancellation of degree 2 across two subextensions `Kℝ ⊆ Kℂ ⊆ E` and `Kℝ ⊆ Eℝ ⊆ E`. -/
private lemma finrank_le_of_tower_two {Kℝ Kℂ Eℝ E : Type*} [Field Kℝ] [Field Kℂ] [Field Eℝ] [Field E]
    [Algebra Kℝ Kℂ] [Algebra Kℝ Eℝ] [Algebra Kℝ E] [Algebra Kℂ E] [Algebra Eℝ E]
    [IsScalarTower Kℝ Kℂ E] [IsScalarTower Kℝ Eℝ E]
    [Module.Finite Kℝ Kℂ] [Module.Finite Kℂ E] [Module.Finite Eℝ E]
    (hK : Module.finrank Kℝ Kℂ = 2) (hE : Module.finrank Eℝ E = 2)
    {D : ℕ} (hrankC : Module.finrank Kℂ E ≤ D) :
    Module.Finite Kℝ Eℝ ∧ Module.finrank Kℝ Eℝ ≤ D := by
  have hfin_Kℝ_E : Module.Finite Kℝ E := Module.Finite.trans Kℂ E
  have hfin_Kℝ_Eℝ : Module.Finite Kℝ Eℝ := Module.Finite.left Kℝ Eℝ E
  have htower₁ := Module.finrank_mul_finrank Kℝ Kℂ E
  have htower₂ := Module.finrank_mul_finrank Kℝ Eℝ E
  rw [hK] at htower₁
  rw [hE] at htower₂
  exact ⟨hfin_Kℝ_Eℝ, by omega⟩

/-- Abstract tower-law lemma for Case B: if `Eℝ →ₐ[ℝ] E` has `1, I` as an `Eℝ`-basis of `E`,
and `[E : ℂ(ι g)] ≤ D`, then `[Eℝ : ℝ(g)] = [E : ℂ(ι g)] ≤ D`. -/
private lemma real_finrank_le_of_complex_basis {Eℝ E : Type*} [Field Eℝ] [Field E]
    [Algebra ℝ Eℝ] [Algebra ℝ E] [Algebra ℂ E] [IsScalarTower ℝ ℂ E]
    (ι : Eℝ →ₐ[ℝ] E)
    (hindep : ∀ a b : Eℝ, ι a + algebraMap ℂ E Complex.I * ι b = 0 → a = 0 ∧ b = 0)
    (hspan : ∀ y : E, ∃ a b : Eℝ, y = ι a + algebraMap ℂ E Complex.I * ι b)
    (g : Eℝ) {D : ℕ}
    (hfinC : Module.Finite (IntermediateField.adjoin ℂ ({ι g} : Set E)) E)
    (hrankC : Module.finrank (IntermediateField.adjoin ℂ ({ι g} : Set E)) E ≤ D) :
    Module.Finite (IntermediateField.adjoin ℝ ({g} : Set Eℝ)) Eℝ ∧
    Module.finrank (IntermediateField.adjoin ℝ ({g} : Set Eℝ)) Eℝ ≤ D := by
  let Kℝ : IntermediateField ℝ Eℝ := IntermediateField.adjoin ℝ ({g} : Set Eℝ)
  let Kℂ : IntermediateField ℂ E := IntermediateField.adjoin ℂ ({ι g} : Set E)
  let ιK : Kℝ →+* E := ι.toRingHom.comp Kℝ.val.toRingHom
  let instAlgKℝE : Algebra Kℝ E := ιK.toAlgebra
  have hI_in_Kℂ : algebraMap ℂ E Complex.I ∈ Kℂ := Kℂ.algebraMap_mem Complex.I
  have hιK_in_Kℂ : ∀ x : Kℝ, ιK x ∈ Kℂ := by
    intro ⟨x, hx⟩
    rw [IntermediateField.mem_adjoin_simple_iff] at hx ⊢
    obtain ⟨a, b, rfl⟩ := hx
    refine ⟨a.map Complex.ofRealHom, b.map Complex.ofRealHom, ?_⟩
    have hpoly : ∀ q : Polynomial ℝ,
        ι (Polynomial.aeval g q) = Polynomial.aeval (ι g) (q.map Complex.ofRealHom) := fun q => by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
        ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
      congr 1
      apply RingHom.ext; intro c
      change ι (algebraMap ℝ Eℝ c) = algebraMap ℂ E (c : ℂ)
      rw [ι.commutes, IsScalarTower.algebraMap_apply ℝ ℂ E]; rfl
    change ι (Polynomial.aeval g a / Polynomial.aeval g b) = _
    rw [map_div₀, hpoly, hpoly]
  let ιK_Kℂ : Kℝ →+* Kℂ :=
    { toFun := fun x => ⟨ιK x, hιK_in_Kℂ x⟩
      map_one' := Subtype.ext (map_one ιK)
      map_mul' := fun x y => Subtype.ext (map_mul ιK x y)
      map_zero' := Subtype.ext (map_zero ιK)
      map_add' := fun x y => Subtype.ext (map_add ιK x y) }
  let instAlgKℝKℂ : Algebra Kℝ Kℂ := ιK_Kℂ.toAlgebra
  let instAlgEℝE : Algebra Eℝ E := ι.toRingHom.toAlgebra
  have instTower1 : @IsScalarTower Kℝ Kℂ E instAlgKℝKℂ.toSMul _ instAlgKℝE.toSMul :=
    @IsScalarTower.of_algebraMap_eq' Kℝ Kℂ E _ _ _ instAlgKℝKℂ _ instAlgKℝE rfl
  have instTower2 : @IsScalarTower Kℝ Eℝ E _ instAlgEℝE.toSMul instAlgKℝE.toSMul :=
    @IsScalarTower.of_algebraMap_eq' Kℝ Eℝ E _ _ _ _ instAlgEℝE instAlgKℝE rfl
  -- `[E : Eℝ] = 2`.
  have hE_two : @Module.Finite Eℝ E _ _ instAlgEℝE.toModule ∧
      @Module.finrank Eℝ E _ _ instAlgEℝE.toModule = 2 := by
    let : Algebra Eℝ E := instAlgEℝE
    let bE : Fin 2 → E := ![1, algebraMap ℂ E Complex.I]
    have hbE_li : LinearIndependent Eℝ bE := by
      rw [Fintype.linearIndependent_iff]
      intro f hf i
      simp only [Fin.sum_univ_two, bE, Matrix.cons_val_zero, Matrix.cons_val_one,
        Algebra.smul_def, mul_one] at hf
      have h0 : ι (f 0) + algebraMap ℂ E Complex.I * ι (f 1) = 0 := by linear_combination hf
      obtain ⟨h00, h01⟩ := hindep (f 0) (f 1) h0
      fin_cases i
      · exact h00
      · exact h01
    have hbE_sp : Submodule.span Eℝ (Set.range bE) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨a, b, rfl⟩ := hspan y
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![a, b], ?_⟩
      simp only [Fin.sum_univ_two, bE, Matrix.cons_val_zero, Matrix.cons_val_one,
        Algebra.smul_def, mul_one]
      change ι a + ι b * algebraMap ℂ E Complex.I = _
      ring
    let basisE : Module.Basis (Fin 2) Eℝ E := Module.Basis.mk hbE_li (le_of_eq hbE_sp.symm)
    exact ⟨Module.Finite.of_basis basisE, by rw [Module.finrank_eq_card_basis basisE, Fintype.card_fin]⟩
  -- `[Kℂ : Kℝ] = 2`.
  have hK_two : @Module.Finite Kℝ Kℂ _ _ instAlgKℝKℂ.toModule ∧
      @Module.finrank Kℝ Kℂ _ _ instAlgKℝKℂ.toModule = 2 := by
    let : Algebra Kℝ Kℂ := instAlgKℝKℂ
    let bK : Fin 2 → Kℂ := ![1, ⟨algebraMap ℂ E Complex.I, hI_in_Kℂ⟩]
    have hbK_li : LinearIndependent Kℝ bK := by
      rw [Fintype.linearIndependent_iff]
      intro f hf i
      have hval := congrArg Subtype.val hf
      simp only [Fin.sum_univ_two, bK, Matrix.cons_val_zero, Matrix.cons_val_one,
        ZeroMemClass.coe_zero, IntermediateField.coe_add] at hval
      have h0 : ι (f 0).1 + algebraMap ℂ E Complex.I * ι (f 1).1 = 0 := by
        change ι (f 0).1 * 1 + ι (f 1).1 * algebraMap ℂ E Complex.I = 0 at hval
        linear_combination hval
      obtain ⟨h00, h01⟩ := hindep _ _ h0
      fin_cases i
      · exact Subtype.ext h00
      · exact Subtype.ext h01
    have hbK_sp : Submodule.span Kℝ (Set.range bK) = ⊤ := by
      rw [eq_top_iff]
      intro ⟨y, hy⟩ _
      rw [IntermediateField.mem_adjoin_simple_iff] at hy
      obtain ⟨a, b, rfl⟩ := hy
      let reP : Polynomial ℂ → Polynomial ℝ := fun q =>
        ∑ k ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff k).re * Polynomial.X ^ k
      let imP : Polynomial ℂ → Polynomial ℝ := fun q =>
        ∑ k ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff k).im * Polynomial.X ^ k
      have hdecomp : ∀ q : Polynomial ℂ,
          Polynomial.aeval (ι g) q =
            ι (Polynomial.aeval g (reP q)) +
            algebraMap ℂ E Complex.I * ι (Polynomial.aeval g (imP q)) := fun q => by
        rw [Polynomial.aeval_eq_sum_range]
        simp only [reP, imP, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          ι.commutes, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Algebra.smul_def]
        have hre : algebraMap ℝ E (q.coeff k).re = algebraMap ℂ E ((q.coeff k).re : ℂ) := by
          rw [IsScalarTower.algebraMap_apply ℝ ℂ E]; rfl
        have him : algebraMap ℝ E (q.coeff k).im = algebraMap ℂ E ((q.coeff k).im : ℂ) := by
          rw [IsScalarTower.algebraMap_apply ℝ ℂ E]; rfl
        rw [hre, him]
        have hc := Complex.re_add_im (q.coeff k)
        have hc' : algebraMap ℂ E (q.coeff k) =
            algebraMap ℂ E ((q.coeff k).re : ℂ) +
              algebraMap ℂ E Complex.I * algebraMap ℂ E ((q.coeff k).im : ℂ) := by
          rw [← map_mul, ← map_add]
          congr 1; linear_combination -hc
        rw [hc']; ring
      have hmem_Kℝ : ∀ q : Polynomial ℝ, Polynomial.aeval g q ∈ Kℝ := fun q => by
        rw [IntermediateField.mem_adjoin_simple_iff]
        exact ⟨q, 1, by simp⟩
      let A₁ : Kℝ := ⟨Polynomial.aeval g (reP a), hmem_Kℝ _⟩
      let B₁ : Kℝ := ⟨Polynomial.aeval g (imP a), hmem_Kℝ _⟩
      let A₂ : Kℝ := ⟨Polynomial.aeval g (reP b), hmem_Kℝ _⟩
      let B₂ : Kℝ := ⟨Polynomial.aeval g (imP b), hmem_Kℝ _⟩
      by_cases hnorm : A₂ ^ 2 + B₂ ^ 2 = 0
      · have hA₂B₂ : A₂.1 = 0 ∧ B₂.1 = 0 := by
          have h0 : A₂.1 ^ 2 + B₂.1 ^ 2 = 0 := congrArg Subtype.val hnorm
          have hmul : (ι A₂.1 + algebraMap ℂ E Complex.I * ι B₂.1) *
              (ι A₂.1 - algebraMap ℂ E Complex.I * ι B₂.1) = 0 := by
            have hI2 : (algebraMap ℂ E Complex.I) ^ 2 = -1 := by
              rw [← map_pow, Complex.I_sq, map_neg, map_one]
            have hsum0 : ι (A₂.1 ^ 2 + B₂.1 ^ 2) = 0 := by rw [h0, map_zero]
            rw [map_add, map_pow, map_pow] at hsum0
            linear_combination hsum0 - (ι B₂.1) ^ 2 * hI2
          rcases mul_eq_zero.mp hmul with h1 | h2
          · exact hindep _ _ h1
          · have h2' : ι A₂.1 + algebraMap ℂ E Complex.I * ι (-B₂.1) = 0 := by
              rw [map_neg]; linear_combination h2
            obtain ⟨hA, hB⟩ := hindep _ _ h2'
            exact ⟨hA, neg_eq_zero.mp hB⟩
        have hb0 : Polynomial.aeval (ι g) b = 0 := by
          rw [hdecomp b]
          change ι A₂.1 + algebraMap ℂ E Complex.I * ι B₂.1 = 0
          rw [hA₂B₂.1, hA₂B₂.2, map_zero, mul_zero, add_zero]
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨![0, 0], Subtype.ext ?_⟩
        simp [hb0]
      · rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨![(A₁ * A₂ + B₁ * B₂) / (A₂ ^ 2 + B₂ ^ 2),
          (B₁ * A₂ - A₁ * B₂) / (A₂ ^ 2 + B₂ ^ 2)], Subtype.ext ?_⟩
        simp only [Fin.sum_univ_two, bK, Matrix.cons_val_zero, Matrix.cons_val_one,
          IntermediateField.coe_add]
        change ι ((A₁ * A₂ + B₁ * B₂) / (A₂ ^ 2 + B₂ ^ 2)).1 * 1 +
          ι ((B₁ * A₂ - A₁ * B₂) / (A₂ ^ 2 + B₂ ^ 2)).1 * algebraMap ℂ E Complex.I =
          Polynomial.aeval (ι g) a / Polynomial.aeval (ι g) b
        rw [hdecomp a, hdecomp b]
        have hden_ne : ι A₂.1 + algebraMap ℂ E Complex.I * ι B₂.1 ≠ 0 := by
          intro h0
          obtain ⟨hA, hB⟩ := hindep _ _ h0
          apply hnorm; apply Subtype.ext; change A₂.1 ^ 2 + B₂.1 ^ 2 = 0
          rw [hA, hB]; simp
        have hnorm_ne : ι (A₂.1 ^ 2 + B₂.1 ^ 2) ≠ 0 :=
          (map_ne_zero_iff _ ι.injective).mpr fun h => hnorm (Subtype.ext h)
        have hI2 : (algebraMap ℂ E Complex.I) ^ 2 = -1 := by
          rw [← map_pow, Complex.I_sq, map_neg, map_one]
        have hcoe1 : ((A₁ * A₂ + B₁ * B₂) / (A₂ ^ 2 + B₂ ^ 2) : Kℝ).1 =
            (A₁.1 * A₂.1 + B₁.1 * B₂.1) / (A₂.1 ^ 2 + B₂.1 ^ 2) := rfl
        have hcoe2 : ((B₁ * A₂ - A₁ * B₂) / (A₂ ^ 2 + B₂ ^ 2) : Kℝ).1 =
            (B₁.1 * A₂.1 - A₁.1 * B₂.1) / (A₂.1 ^ 2 + B₂.1 ^ 2) := rfl
        rw [hcoe1, hcoe2, mul_one, map_div₀, map_div₀]
        change (ι (A₁.1 * A₂.1 + B₁.1 * B₂.1) / ι (A₂.1 ^ 2 + B₂.1 ^ 2)) +
            (ι (B₁.1 * A₂.1 - A₁.1 * B₂.1) / ι (A₂.1 ^ 2 + B₂.1 ^ 2)) * algebraMap ℂ E Complex.I =
            (ι A₁.1 + algebraMap ℂ E Complex.I * ι B₁.1) / (ι A₂.1 + algebraMap ℂ E Complex.I * ι B₂.1)
        field_simp [hden_ne, hnorm_ne]
        simp only [map_add, map_sub, map_mul, map_pow]
        linear_combination (ι B₁.1 * ι A₂.1 * ι B₂.1 - ι A₁.1 * ι B₂.1 ^ 2) * hI2
    let basisK : Module.Basis (Fin 2) Kℝ Kℂ := Module.Basis.mk hbK_li (le_of_eq hbK_sp.symm)
    exact ⟨Module.Finite.of_basis basisK, by rw [Module.finrank_eq_card_basis basisK, Fintype.card_fin]⟩
  exact @finrank_le_of_tower_two Kℝ Kℂ Eℝ E _ _ _ _ instAlgKℝKℂ _ instAlgKℝE _ instAlgEℝE
    instTower1 instTower2 hK_two.1 hfinC hE_two.1 hK_two.2 hE_two.2 D hrankC

/-- In Case B (`C.P = C.conj.P`), for any real affine polynomial `g ∈ ℝ[X_0, ..., X_{r-1}]`
nonconstant mod `P_ℝ`, `[ℝ(C) : ℝ(g)] = [ℂ(C) : ℂ(g)] ≤ D`. -/
lemma AffineCurve.realFuncField_finrank_le (C : AffineCurve r D) (hreal : C.P = C.conj.P)
    (g : MvPolynomial (Fin r) ℝ) (hg_deg : g.totalDegree ≤ 1)
    (hg_nc : ∀ c : ℝ, Ideal.Quotient.mk C.realIdeal g ≠ Ideal.Quotient.mk C.realIdeal (MvPolynomial.C c)) :
    (∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval (C.toRealFunc g) p ≠ 0) ∧
    Module.Finite (IntermediateField.adjoin ℝ ({C.toRealFunc g} : Set C.RealFuncField)) C.RealFuncField ∧
    Module.finrank (IntermediateField.adjoin ℝ ({C.toRealFunc g} : Set C.RealFuncField)) C.RealFuncField ≤ D := by
  have hg_trans : ∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval (C.toRealFunc g) p ≠ 0 := by
    intro p hp hroot
    obtain ⟨c, hc⟩ := C.real_of_isAlgebraic_real hreal ⟨p, hp, hroot⟩
    have hmk : Ideal.Quotient.mk C.realIdeal g = Ideal.Quotient.mk C.realIdeal (MvPolynomial.C c) :=
      IsFractionRing.injective C.RealCoordRing C.RealFuncField hc
    exact hg_nc c hmk
  let gC : MvPolynomial (Fin r) ℂ := MvPolynomial.map Complex.ofRealHom g
  have hgC_deg : gC.totalDegree ≤ 1 := le_trans (totalDegree_mvMap_le _ _) hg_deg
  have hgC_nc : ∀ c : ℂ, Ideal.Quotient.mk C.P gC ≠ Ideal.Quotient.mk C.P (MvPolynomial.C c) := by
    intro c hc
    have hmem : gC - MvPolynomial.C c ∈ C.P := Ideal.Quotient.eq.mp hc
    obtain ⟨hre, _⟩ := C.re_im_mem_realIdeal hreal hmem
    have hre_eq : reMvPoly (gC - MvPolynomial.C c) = g - MvPolynomial.C c.re := by
      have hdecomp : gC - MvPolynomial.C c =
          MvPolynomial.map Complex.ofRealHom (g - MvPolynomial.C c.re) +
            MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (MvPolynomial.C (-c.im)) := by
        simp only [gC, map_sub, MvPolynomial.map_C]
        have hc_eq : (MvPolynomial.C c : MvPolynomial (Fin r) ℂ) =
            MvPolynomial.C (c.re : ℂ) + MvPolynomial.C Complex.I * MvPolynomial.C (c.im : ℂ) := by
          rw [← map_mul, ← map_add]
          congr 1; have := Complex.re_add_im c; linear_combination -this
        rw [hc_eq, Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe, Complex.ofReal_neg, map_neg]
        ring
      rw [hdecomp]
      exact (reMvPoly_ofReal_add_I _ _).1
    rw [hre_eq] at hre
    exact hg_nc c.re (Ideal.Quotient.eq.mpr hre)
  obtain ⟨hfinC, hrankC⟩ := C.finrank_le gC hgC_deg hgC_nc
  have hbasis := C.realFuncEmb_complex_basis hreal
  have hfg : C.realFuncEmb (C.toRealFunc g) = C.toFunc gC := C.realFuncEmb_toRealFunc g
  have hfinC' : Module.Finite (IntermediateField.adjoin ℂ ({C.realFuncEmb (C.toRealFunc g)} : Set C.FuncField))
      C.FuncField := by rwa [hfg]
  have hrankC' : Module.finrank (IntermediateField.adjoin ℂ ({C.realFuncEmb (C.toRealFunc g)} : Set C.FuncField))
      C.FuncField ≤ D := by rwa [hfg]
  obtain ⟨hfinR, hrankR⟩ := real_finrank_le_of_complex_basis C.realFuncEmb hbasis.1 hbasis.2
    (C.toRealFunc g) hfinC' hrankC'
  exact ⟨hg_trans, hfinR, hrankR⟩

end ComplexConjugation

/-! ### Part 2: Elementary Real Curve Connected Cover (`realLocus_connected_cover`) -/

section RealConnectedCover

/-- In a finite characteristic-zero extension `E / K` with `ℝ ⊆ K`, any two elements `a, b ∈ E`
have a real linear combination `a + c * b` generating `K(a, b)`. -/
private lemma exists_real_comb_adjoin {K E : Type*} [Field K] [Field E] [Algebra K E]
    [CharZero K] [Module.Finite K E]
    [Algebra ℝ K] [Algebra ℝ E] [IsScalarTower ℝ K E] (a b : E) :
    ∃ c : ℝ, IntermediateField.adjoin K ({a + algebraMap ℝ E c * b} : Set E) =
      IntermediateField.adjoin K ({a, b} : Set E) := by
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  have : Algebra.IsIntegral K E := Algebra.IsIntegral.of_finite K E
  have : Algebra.IsSeparable K E := Algebra.IsSeparable.of_integral K E
  have : Finite (IntermediateField K E) :=
    Field.finite_intermediateField_of_exists_primitive_element K E (Field.exists_primitive_element K E)
  let f : ℝ → IntermediateField K E := fun c =>
    IntermediateField.adjoin K ({a + algebraMap ℝ E c * b} : Set E)
  obtain ⟨c₁, c₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨c₁, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    refine add_mem (IntermediateField.subset_adjoin K _ (by simp)) ?_
    refine mul_mem ?_ (IntermediateField.subset_adjoin K _ (by simp))
    rw [IsScalarTower.algebraMap_apply ℝ K E]
    exact IntermediateField.algebraMap_mem _ _
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have h1 : a + algebraMap ℝ E c₁ * b ∈ f c₁ :=
      IntermediateField.subset_adjoin K _ (by simp)
    have h2 : a + algebraMap ℝ E c₂ * b ∈ f c₁ := by
      rw [heq]; exact IntermediateField.subset_adjoin K _ (by simp)
    have hdiff : algebraMap ℝ E (c₁ - c₂) * b ∈ f c₁ := by
      have hsub := sub_mem h1 h2
      have : (a + algebraMap ℝ E c₁ * b) - (a + algebraMap ℝ E c₂ * b) =
          algebraMap ℝ E (c₁ - c₂) * b := by rw [map_sub]; ring
      rwa [this] at hsub
    have hinv_mem : algebraMap ℝ E (c₁ - c₂)⁻¹ ∈ f c₁ := by
      rw [IsScalarTower.algebraMap_apply ℝ K E]
      exact IntermediateField.algebraMap_mem _ _
    have hb_mem : b ∈ f c₁ := by
      have hmul := mul_mem hinv_mem hdiff
      have hne' : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
      have : algebraMap ℝ E (c₁ - c₂)⁻¹ * (algebraMap ℝ E (c₁ - c₂) * b) = b := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul]
      rwa [this] at hmul
    have ha_mem : a ∈ f c₁ := by
      have hcb : algebraMap ℝ E c₁ * b ∈ f c₁ := by
        refine mul_mem ?_ hb_mem
        rw [IsScalarTower.algebraMap_apply ℝ K E]
        exact IntermediateField.algebraMap_mem _ _
      have hsub := sub_mem h1 hcb
      have : (a + algebraMap ℝ E c₁ * b) - algebraMap ℝ E c₁ * b = a := by ring
      rwa [this] at hsub
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha_mem
    · exact hb_mem

/-- Any finitely generated finite extension `E / K` (with `ℝ ⊆ K`, `CharZero K`) generated by
`x : Fin r → E` has a primitive element of the form `∑ j, c j • x j` with `c : Fin r → ℝ`. -/
private lemma exists_real_linear_primitive_element {K E : Type*} [Field K] [Field E] [Algebra K E]
    [CharZero K] [Module.Finite K E]
    [Algebra ℝ K] [Algebra ℝ E] [IsScalarTower ℝ K E] :
    ∀ (r : ℕ) (x : Fin r → E),
      IntermediateField.adjoin K (Set.range x) = ⊤ →
      ∃ c : Fin r → ℝ,
        IntermediateField.adjoin K ({∑ j : Fin r, algebraMap ℝ E (c j) * x j} : Set E) = ⊤ := by
  intro r
  induction r with
  | zero =>
    intro x htop
    refine ⟨Fin.elim0, ?_⟩
    rw [← htop]
    have hrange : Set.range x = ∅ := Set.range_eq_empty x
    rw [hrange]
    refine le_antisymm ?_ (by rw [IntermediateField.adjoin_empty]; exact bot_le)
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    simp [Finset.sum_empty]
  | succ r ih =>
    intro x htop
    -- First find `c' : Fin r → ℝ` with `K(∑_{j < r} c' j * x j.castSucc) = K(x 0, ..., x (r-1))`.
    -- Actually prove the stronger statement for arbitrary `x : Fin r → E` (without `= ⊤`)!
    suffices hgen : ∀ (n : ℕ) (y : Fin n → E),
        ∃ c : Fin n → ℝ,
          IntermediateField.adjoin K ({∑ j : Fin n, algebraMap ℝ E (c j) * y j} : Set E) =
            IntermediateField.adjoin K (Set.range y) by
      obtain ⟨c, hc⟩ := hgen (r + 1) x
      exact ⟨c, hc.trans htop⟩
    intro n
    induction n with
    | zero =>
      intro y
      refine ⟨Fin.elim0, ?_⟩
      have hr : Set.range y = ∅ := Set.range_eq_empty y
      rw [hr, IntermediateField.adjoin_empty]
      refine le_antisymm ?_ bot_le
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      simp
    | succ n ihn =>
      intro y
      obtain ⟨c', hc'⟩ := ihn (fun j : Fin n => y j.castSucc)
      set a : E := ∑ j : Fin n, algebraMap ℝ E (c' j) * y j.castSucc
      obtain ⟨lam0, hlam0⟩ := exists_real_comb_adjoin (K := K) a (y (Fin.last n))
      let c : Fin (n + 1) → ℝ := Fin.snoc c' lam0
      refine ⟨c, ?_⟩
      have hsum : ∑ j : Fin (n + 1), algebraMap ℝ E (c j) * y j =
          a + algebraMap ℝ E lam0 * y (Fin.last n) := by
        rw [Fin.sum_univ_castSucc]
        simp [c, a]
      rw [hsum, hlam0]
      refine le_antisymm ?_ ?_
      · rw [IntermediateField.adjoin_le_iff]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ ?_
          · rw [IsScalarTower.algebraMap_apply ℝ K E]
            exact IntermediateField.algebraMap_mem _ _
          · exact IntermediateField.subset_adjoin K _ ⟨j.castSucc, rfl⟩
        · exact IntermediateField.subset_adjoin K _ ⟨Fin.last n, rfl⟩
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · exact IntermediateField.subset_adjoin K _ (by simp)
        · have hmem : y j'.castSucc ∈ IntermediateField.adjoin K (Set.range fun k : Fin n => y k.castSucc) :=
            IntermediateField.subset_adjoin K _ ⟨j', rfl⟩
          rw [← hc'] at hmem
          have hsub : IntermediateField.adjoin K ({a} : Set E) ≤
              IntermediateField.adjoin K ({a, y (Fin.last n)} : Set E) :=
            IntermediateField.adjoin.mono K _ _ (by intro z hz; simp at hz; simp [hz])
          exact hsub hmem

/-- Companion matrix of a polynomial `M : Polynomial R` of size `d × d`. -/
def compMat {R : Type*} [CommRing R] (d : ℕ) (M : Polynomial R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j =>
    if j.1 + 1 = d then -(M.coeff i.1)
    else if i.1 = j.1 + 1 then 1 else 0

/-- Companion-trace discriminant of a monic degree-`d` polynomial `M : Polynomial R`. -/
def polyDiscr {R : Type*} [CommRing R] (d : ℕ) (M : Polynomial R) : R :=
  (Matrix.of fun i j : Fin d => (compMat d M ^ (i.1 + j.1)).trace).det

private lemma mapMatrix_compMat {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (d : ℕ) (M : Polynomial R) :
    φ.mapMatrix (compMat d M) = compMat d (M.map φ) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, compMat, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.coeff_map]

private lemma map_polyDiscr {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (d : ℕ) (M : Polynomial R) :
    φ (polyDiscr d M) = polyDiscr d (M.map φ) := by
  unfold polyDiscr
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.trace,
    Matrix.diag_apply, map_sum]
  have hpow : ∀ m : ℕ, φ.mapMatrix (compMat d M ^ m) = compMat d (M.map φ) ^ m := by
    intro m
    rw [map_pow, mapMatrix_compMat]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := congrFun (congrFun (hpow (i.1 + j.1)) k) k
  simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this

/-- Degree bound for entries of `(compMat d M) ^ m` when `M : Polynomial (Polynomial ℝ)` has
coefficients of `natDegree ≤ W`. -/
private lemma natDegree_compMat_pow_le {d W : ℕ} (M : Polynomial (Polynomial ℝ))
    (hW : ∀ i < d, (M.coeff i).natDegree ≤ W) :
    ∀ m (i j : Fin d), ((compMat d M ^ m) i j).natDegree ≤ m * W := by
  intro m
  induction m with
  | zero =>
    intro i j
    simp only [pow_zero, zero_mul, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 := ih i k
    have h2 : (compMat d M k j).natDegree ≤ W := by
      simp only [compMat, Matrix.of_apply]
      split_ifs
      · rw [Polynomial.natDegree_neg]; exact hW k.1 k.2
      · simp
      · simp
    have : m * W + W = (m + 1) * W := by ring
    omega

/-- Degree bound for `polyDiscr d M` over `Polynomial ℝ`: `natDegree ≤ d * (d - 1) * W`. -/
private lemma natDegree_polyDiscr_le {d W : ℕ} (M : Polynomial (Polynomial ℝ))
    (hW : ∀ i < d, (M.coeff i).natDegree ≤ W) :
    (polyDiscr d M).natDegree ≤ d * (d - 1) * W := by
  unfold polyDiscr
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  simp only [Matrix.of_apply]
  have hsign : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, (compMat d M ^ ((σ i).1 + i.1)).trace).natDegree ≤
      (∏ i : Fin d, (compMat d M ^ ((σ i).1 + i.1)).trace).natDegree := by
    rw [zsmul_eq_mul]
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp
  refine le_trans hsign (le_trans (Polynomial.natDegree_prod_le _ _) ?_)
  have htr : ∀ i : Fin d, ((compMat d M ^ ((σ i).1 + i.1)).trace).natDegree ≤ ((σ i).1 + i.1) * W := by
    intro i
    unfold Matrix.trace
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact natDegree_compMat_pow_le M hW ((σ i).1 + i.1) k k
  calc
    ∑ i : Fin d, ((compMat d M ^ ((σ i).1 + i.1)).trace).natDegree
        ≤ ∑ i : Fin d, ((σ i).1 + i.1) * W := Finset.sum_le_sum fun i _ => htr i
    _ = (∑ i : Fin d, ((σ i).1 + i.1)) * W := (Finset.sum_mul _ _ _).symm
    _ = (2 * ∑ i : Fin d, i.1) * W := by
          congr 1
          rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i : Fin d => i.1), two_mul]
    _ = d * (d - 1) * W := by
          congr 1
          have hsum_fin : 2 * ∑ i : Fin d, i.1 = d * (d - 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun k => k) d]
            have hnat : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
              intro n
              induction n with
              | zero => simp
              | succ n ihn =>
                rw [Finset.sum_range_succ, mul_add, ihn]
                cases n with
                | zero => simp
                | succ n' => simp only [Nat.add_sub_cancel]; ring
            exact hnat d
          exact hsum_fin

/-- For any `PowerBasis R A` where `R` is a commutative ring, if `M : Polynomial R` is monic
of degree `pb.dim` with `Polynomial.aeval pb.gen M = 0`, then `LinearMap.toMatrix pb.basis pb.basis
(Algebra.lmul R A pb.gen) = compMat pb.dim M`. -/
private lemma toMatrix_lmul_powerBasis_eq_compMat {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (pb : PowerBasis R A) {M : Polynomial R} (hM_monic : M.Monic)
    (hM_deg : M.natDegree = pb.dim) (hM_root : Polynomial.aeval pb.gen M = 0) :
    LinearMap.toMatrix pb.basis pb.basis (Algebra.lmul R A pb.gen) = compMat pb.dim M := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (pb.basis.repr (pb.gen * pb.basis j)) i = compMat pb.dim M i j
  rw [pb.basis_eq_pow j]
  simp only [compMat, Matrix.of_apply]
  by_cases hj : j.1 + 1 = pb.dim
  · rw [if_pos hj]
    have hpow_d : pb.gen * pb.gen ^ j.1 = pb.gen ^ pb.dim := by
      rw [← pow_succ', hj]
    rw [hpow_d]
    have hM_expand : pb.gen ^ pb.dim = - ∑ k : Fin pb.dim, M.coeff k.1 • pb.basis k := by
      have hsum := hM_root
      rw [Polynomial.aeval_eq_sum_range, hM_deg, Finset.sum_range_succ,
        ← hM_deg, show M.coeff M.natDegree = 1 from hM_monic.leadingCoeff, one_smul,
        hM_deg, ← Fin.sum_univ_eq_sum_range] at hsum
      have h2 : ∑ k : Fin pb.dim, M.coeff k.1 • pb.basis k =
          ∑ k : Fin pb.dim, M.coeff k.1 • pb.gen ^ k.1 :=
        Finset.sum_congr rfl fun k _ => by rw [pb.basis_eq_pow k]
      rw [h2]
      exact eq_neg_of_add_eq_zero_right hsum
    rw [hM_expand, map_neg, map_sum, Finsupp.neg_apply, Finsupp.finsetSum_apply]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ i]
    simp
  · rw [if_neg hj]
    have hj_lt : j.1 + 1 < pb.dim := by have := j.2; omega
    let j' : Fin pb.dim := ⟨j.1 + 1, hj_lt⟩
    have hpow : pb.gen * pb.gen ^ j.1 = pb.basis j' := by
      rw [pb.basis_eq_pow j', pow_succ']
    rw [hpow, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i.1 = j.1 + 1
    · rw [if_pos hij, if_pos (Fin.ext hij)]
    · rw [if_neg hij, if_neg (fun h => hij (congrArg Fin.val h))]

/-- Companion-trace discriminant matches `Algebra.discr` for a `PowerBasis`! -/
private lemma polyDiscr_eq_discr_powerBasis {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (pb : PowerBasis R A) {M : Polynomial R} (hM_monic : M.Monic)
    (hM_deg : M.natDegree = pb.dim) (hM_root : Polynomial.aeval pb.gen M = 0) :
    polyDiscr pb.dim M = Algebra.discr R pb.basis := by
  unfold polyDiscr Algebra.discr
  congr 1
  ext i j
  simp only [Matrix.of_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  rw [pb.basis_eq_pow i, pb.basis_eq_pow j, ← pow_add]
  have hlmul : Algebra.lmul R A (pb.gen ^ (i.1 + j.1)) = (Algebra.lmul R A pb.gen) ^ (i.1 + j.1) := by
    rw [map_pow]
  rw [Algebra.trace_apply, hlmul, LinearMap.trace_eq_matrix_trace R pb.basis]
  have hpow_mat : ∀ m : ℕ, LinearMap.toMatrix pb.basis pb.basis ((Algebra.lmul R A pb.gen) ^ m) =
      (LinearMap.toMatrix pb.basis pb.basis (Algebra.lmul R A pb.gen)) ^ m := by
    intro m
    induction m with
    | zero => simp [pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]
  rw [hpow_mat, toMatrix_lmul_powerBasis_eq_compMat pb hM_monic hM_deg hM_root]

/-- If a monic real polynomial `f` of degree `d` has a multiple real root `v₀`,
then `polyDiscr d f = 0`. -/
private lemma polyDiscr_eq_zero_of_multiple_root {d : ℕ} {f : Polynomial ℝ}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = d)
    {v₀ : ℝ} (hroot : f.eval v₀ = 0) (hderiv : f.derivative.eval v₀ = 0) :
    polyDiscr d f = 0 := by
  -- Write `f = (X - C v₀) * q` where `(X - C v₀) ∣ q`.
  have hdvd1 : Polynomial.X - Polynomial.C v₀ ∣ f := Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨q, hfq⟩ := hdvd1
  have hderiv_eq : f.derivative = q + (Polynomial.X - Polynomial.C v₀) * q.derivative := by
    rw [hfq, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
  have hq_root : q.eval v₀ = 0 := by
    have := hderiv
    rw [hderiv_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at this
    exact this
  have hdvd_q : Polynomial.X - Polynomial.C v₀ ∣ q := Polynomial.dvd_iff_isRoot.mpr hq_root
  have hq_ne : q ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hfq
    exact hf_monic.ne_zero hfq
  have hq_deg_lt : q.natDegree < d := by
    have hmul_deg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero v₀) hq_ne
    rw [← hfq, hf_deg, Polynomial.natDegree_X_sub_C] at hmul_deg
    omega
  -- Work in `A := AdjoinRoot f` with `pb := AdjoinRoot.powerBasis' hf_monic`.
  let pb := AdjoinRoot.powerBasis' hf_monic
  have hpb_dim : pb.dim = d := hf_deg
  have hpb_root : Polynomial.aeval pb.gen f = 0 := by
    change Polynomial.aeval (AdjoinRoot.root f) f = 0
    exact AdjoinRoot.aeval_eq f ▸ AdjoinRoot.mk_self
  have hdiscr_eq : polyDiscr d f = Algebra.discr ℝ pb.basis := by
    subst hpb_dim
    exact polyDiscr_eq_discr_powerBasis pb hf_monic rfl hpb_root
  rw [hdiscr_eq, Algebra.discr_def]
  -- Show `(Algebra.traceMatrix ℝ pb.basis) *ᵥ vec = 0` for the nonzero vector `vec j = q.coeff j.1`!
  let vec : Fin pb.dim → ℝ := fun j => q.coeff j.1
  have hvec_ne : vec ≠ 0 := by
    intro h0
    apply hq_ne
    ext k
    by_cases hk : k < pb.dim
    · have := congrFun h0 ⟨k, hk⟩; simpa [vec] using this
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hnilp_q : IsNilpotent (AdjoinRoot.mk f q) := by
    refine ⟨2, ?_⟩
    rw [← map_pow, AdjoinRoot.mk_eq_zero]
    rw [hfq, sq]
    exact mul_dvd_mul_right hdvd_q q
  have hmulVec_zero : Matrix.mulVec (Algebra.traceMatrix ℝ pb.basis) vec = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, vec]
    have hq_mk : AdjoinRoot.mk f q = ∑ j : Fin pb.dim, q.coeff j.1 • pb.basis j := by
      have hq_sum : q = ∑ j : Fin pb.dim, Polynomial.C (q.coeff j.1) * Polynomial.X ^ j.1 := by
        conv_lhs => rw [Polynomial.as_sum_range' q pb.dim (by omega)]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => Polynomial.C_mul_X_pow_eq_monomial.symm
      conv_lhs => rw [hq_sum]
      simp only [map_sum, map_mul, map_pow, pb.basis_eq_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]; rfl
    have hsum_eq : ∑ j : Fin pb.dim, Algebra.trace ℝ (AdjoinRoot f) (pb.basis i * pb.basis j) * q.coeff j.1 =
        Algebra.trace ℝ (AdjoinRoot f) (pb.basis i * AdjoinRoot.mk f q) := by
      rw [hq_mk, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    rw [hsum_eq]
    have hnilp_prod : IsNilpotent (pb.basis i * AdjoinRoot.mk f q) :=
      Commute.isNilpotent_mul_left (Commute.all _ _) hnilp_q
    exact (Algebra.isNilpotent_trace_of_isNilpotent hnilp_prod).eq_zero
  by_contra hdet_ne
  have hinv : IsUnit (Algebra.traceMatrix ℝ pb.basis).det := isUnit_iff_ne_zero.mpr hdet_ne
  have h0 : vec = 0 := by
    have := congrArg (Matrix.mulVec (Algebra.traceMatrix ℝ pb.basis)⁻¹) hmulVec_zero
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  exact hvec_ne h0

/-- Cauchy root bound for a monic real polynomial `f` of degree `d`. -/
private lemma abs_le_cauchy_of_monic_isRoot {d : ℕ} {f : Polynomial ℝ}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = d) {v : ℝ} (hroot : f.eval v = 0) :
    |v| ≤ 1 + ∑ k ∈ Finset.range d, |f.coeff k| := by
  by_cases hv : |v| ≤ 1
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range d, |f.coeff k| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · push Not at hv
    have hv_pos : 0 < |v| := by linarith
    have hev := hroot
    rw [Polynomial.eval_eq_sum_range, hf_deg, Finset.sum_range_succ,
      ← hf_deg, hf_monic.coeff_natDegree, one_mul, hf_deg] at hev
    have hvd : v ^ d = - ∑ k ∈ Finset.range d, f.coeff k * v ^ k := eq_neg_of_add_eq_zero_right hev
    have habs : |v| ^ d ≤ (∑ k ∈ Finset.range d, |f.coeff k|) * |v| ^ (d - 1) := by
      calc
        |v| ^ d = |v ^ d| := (abs_pow v d).symm
        _ = |∑ k ∈ Finset.range d, f.coeff k * v ^ k| := by rw [hvd, abs_neg]
        _ ≤ ∑ k ∈ Finset.range d, |f.coeff k * v ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range d, |f.coeff k| * |v| ^ k := by
              refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ Finset.range d, |f.coeff k| * |v| ^ (d - 1) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk' : k < d := Finset.mem_range.mp hk
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv.le (by omega)) (abs_nonneg _)
        _ = (∑ k ∈ Finset.range d, |f.coeff k|) * |v| ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    cases d with
    | zero =>
      rw [pow_zero] at hvd
      simp at hvd
    | succ d' =>
      rw [Nat.add_sub_cancel, pow_succ'] at habs
      have hpos_pow : 0 < |v| ^ d' := pow_pos hv_pos d'
      have hle : |v| ≤ ∑ k ∈ Finset.range (d' + 1), |f.coeff k| := by
        nlinarith only [habs, hpos_pow]
      linarith

/-- Helper: If `f : Polynomial ℝ` has `f.eval v = 0` and `f.derivative.eval v ≠ 0`, then for all
sufficiently small `ε > 0`, `f.eval (v - ε)` and `f.eval (v + ε)` have opposite signs. -/
private lemma sign_change_of_simple_root {f : Polynomial ℝ} {v : ℝ}
    (hroot : f.eval v = 0) (hderiv : f.derivative.eval v ≠ 0) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (f.eval (v - ε) < 0 ∧ 0 < f.eval (v + ε)) ∨
      (0 < f.eval (v - ε) ∧ f.eval (v + ε) < 0) := by
  have hd : HasDerivAt (fun x => f.eval x) (f.derivative.eval v) v := f.hasDerivAt v
  have hlim : Filter.Tendsto (fun h : ℝ => (f.eval (v + h) - f.eval v) / h) (nhdsWithin 0 {0}ᶜ)
      (nhds (f.derivative.eval v)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hlim_pos : Filter.Tendsto (fun ε : ℝ => f.eval (v + ε) / ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (f.derivative.eval v)) := by
    have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
      nhdsWithin_mono 0 fun x (hx : 0 < x) => ne_of_gt hx
    simpa [hroot] using hlim.mono_left hsub
  have hlim_neg : Filter.Tendsto (fun ε : ℝ => f.eval (v - ε) / (-ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (f.derivative.eval v)) := by
    have hmap : Filter.Tendsto (fun ε : ℝ => -ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact neg_ne_zero.mpr hε.ne'
    have hcomp := hlim.comp hmap
    simpa [Function.comp_def, hroot, sub_eq_add_neg] using hcomp
  rcases lt_or_gt_of_ne hderiv with hneg | hpos
  · filter_upwards [self_mem_nhdsWithin, hlim_pos.eventually (gt_mem_nhds hneg),
      hlim_neg.eventually (gt_mem_nhds hneg)] with ε (hε : 0 < ε) hp hn
    right
    constructor
    · have : f.eval (v - ε) / (-ε) < 0 := hn
      rw [div_lt_iff_of_neg (by linarith)] at this
      linarith
    · have : f.eval (v + ε) / ε < 0 := hp
      rw [div_lt_iff₀ hε] at this
      linarith
  · filter_upwards [self_mem_nhdsWithin, hlim_pos.eventually (lt_mem_nhds hpos),
      hlim_neg.eventually (lt_mem_nhds hpos)] with ε (hε : 0 < ε) hp hn
    left
    constructor
    · have : 0 < f.eval (v - ε) / (-ε) := hn
      rw [lt_div_iff_of_neg (by linarith)] at this
      linarith
    · exact (lt_div_iff₀ hε).mp hp |> fun h => by linarith

/-- Two strictly increasing functions `Fin n → ℝ` with the same range are equal. -/
private lemma strictMono_eq_of_image_eq {n : ℕ} {f₁ f₂ : Fin n → ℝ}
    (h₁ : StrictMono f₁) (h₂ : StrictMono f₂)
    (himg : Set.range f₁ = Set.range f₂) : f₁ = f₂ := by
  have hind : ∀ m (hm : m < n), f₁ ⟨m, hm⟩ = f₂ ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro hm
      have h1mem : f₁ ⟨m, hm⟩ ∈ Set.range f₂ := himg ▸ Set.mem_range_self (⟨m, hm⟩ : Fin n)
      have h2mem : f₂ ⟨m, hm⟩ ∈ Set.range f₁ := himg.symm ▸ Set.mem_range_self (⟨m, hm⟩ : Fin n)
      obtain ⟨j₂, hj₂⟩ := h1mem
      obtain ⟨j₁, hj₁⟩ := h2mem
      have hj₂_ge : m ≤ j₂.1 := by
        by_contra hlt; push Not at hlt
        have heq := ihm j₂.1 hlt j₂.2
        have hlt1 : f₁ j₂ < f₁ ⟨m, hm⟩ := h₁ (show j₂ < ⟨m, hm⟩ from hlt)
        have hlt2 : f₁ j₂ = f₁ ⟨m, hm⟩ := heq.trans hj₂
        exact ne_of_lt hlt1 hlt2
      have hj₁_ge : m ≤ j₁.1 := by
        by_contra hlt; push Not at hlt
        have heq := ihm j₁.1 hlt j₁.2
        have hlt1 : f₂ j₁ < f₂ ⟨m, hm⟩ := h₂ (show j₁ < ⟨m, hm⟩ from hlt)
        have hlt2 : f₂ j₁ = f₂ ⟨m, hm⟩ := heq.symm.trans hj₁
        exact ne_of_lt hlt1 hlt2
      have hle1 : f₂ ⟨m, hm⟩ ≤ f₁ ⟨m, hm⟩ := by
        rw [← hj₂]; exact h₂.monotone (show (⟨m, hm⟩ : Fin n) ≤ j₂ from hj₂_ge)
      have hle2 : f₁ ⟨m, hm⟩ ≤ f₂ ⟨m, hm⟩ := by
        rw [← hj₁]; exact h₁.monotone (show (⟨m, hm⟩ : Fin n) ≤ j₁ from hj₁_ge)
      exact le_antisymm hle2 hle1
  funext j
  exact hind j.1 j.2

/-- A locally constant function on an open preconnected set `I ⊆ ℝ` is constant on `I`. -/
private lemma const_of_locally_const_on_preconnected {α : Type*} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (g : ℝ → α)
    (hloc : ∀ t₀ ∈ I, ∃ η > 0, ∀ t ∈ I, |t - t₀| < η → g t = g t₀)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : g t₂ = g t₁ := by
  classical
  let k := g t₁
  have hex_open : ∀ a : α, ∃ U : Set ℝ, IsOpen U ∧ ∀ t ∈ I, t ∈ U ↔ g t = a := by
    intro a
    let U : Set ℝ := ⋃ (t₀ : {x // x ∈ I ∧ g x = a}),
      I ∩ Metric.ball t₀.1 (Classical.choose (hloc t₀.1 t₀.2.1))
    refine ⟨U, isOpen_iUnion fun _ => hI_open.inter Metric.isOpen_ball, fun t ht => ?_⟩
    constructor
    · intro htU
      obtain ⟨t₀, ht_in⟩ := Set.mem_iUnion.mp htU
      have hspec := Classical.choose_spec (hloc t₀.1 t₀.2.1)
      have hdist : |t - t₀.1| < Classical.choose (hloc t₀.1 t₀.2.1) := by
        simpa [Metric.mem_ball, Real.dist_eq] using ht_in.2
      rw [hspec.2 t ht hdist, t₀.2.2]
    · intro hga
      refine Set.mem_iUnion.mpr ⟨⟨t, ht, hga⟩, ht, ?_⟩
      have hpos := (Classical.choose_spec (hloc t ht)).1
      simpa [Metric.mem_ball, Real.dist_eq] using hpos
  obtain ⟨U₁, hU₁_open, hU₁⟩ := hex_open k
  let U₂ := ⋃ (a : {x : α // x ≠ k}), Classical.choose (hex_open a.1)
  have hU₂_open : IsOpen U₂ := isOpen_iUnion fun a => (Classical.choose_spec (hex_open a.1)).1
  have hsub : I ⊆ U₁ ∪ U₂ := fun t ht => by
    by_cases hk : g t = k
    · exact Or.inl ((hU₁ t ht).mpr hk)
    · refine Or.inr (Set.mem_iUnion.mpr ⟨⟨g t, hk⟩, ?_⟩)
      exact ((Classical.choose_spec (hex_open (g t))).2 t ht).mpr rfl
  have hdisj : I ∩ (U₁ ∩ U₂) = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ht h1 h2
    have hk1 : g t = k := (hU₁ t ht).mp h1
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h2
    have hka : g t = a.1 := ((Classical.choose_spec (hex_open a.1)).2 t ht).mp ha
    exact a.2 (hka.symm.trans hk1)
  have hne1 : (I ∩ U₁).Nonempty := ⟨t₁, ht₁, (hU₁ t₁ ht₁).mpr rfl⟩
  have hnot2 : ¬ (I ∩ U₂).Nonempty := fun hne2 => by
    obtain ⟨t, ht, ht1, ht2⟩ := hI_conn U₁ U₂ hU₁_open hU₂_open hsub hne1 hne2
    have : t ∈ I ∩ (U₁ ∩ U₂) := ⟨ht, ht1, ht2⟩
    rw [hdisj] at this; exact this
  rcases hsub ht₂ with h1 | h2
  · exact (hU₁ t₂ ht₂).mp h1
  · exact absurd ⟨t₂, ht₂, h2⟩ hnot2

private noncomputable def polyFam {d : ℕ} (c : Fin d → ℝ → ℝ) (t : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j t) * Polynomial.X ^ j.1

private lemma polyFam_monic {d : ℕ} (c : Fin d → ℝ → ℝ) (t : ℝ) : (polyFam c t).Monic := by
  have hdeg_sum : (∑ j : Fin d, Polynomial.C (c j t) * Polynomial.X ^ j.1).degree <
      (Polynomial.X ^ d : Polynomial ℝ).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun j _ =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j.1 (c j t)) (WithBot.coe_lt_coe.mpr j.2)
  exact (Polynomial.monic_X_pow d).add_of_left hdeg_sum

private lemma polyFam_natDegree {d : ℕ} (c : Fin d → ℝ → ℝ) (t : ℝ) : (polyFam c t).natDegree = d := by
  have hdeg_sum : (∑ j : Fin d, Polynomial.C (c j t) * Polynomial.X ^ j.1).degree <
      (Polynomial.X ^ d : Polynomial ℝ).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun j _ =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j.1 (c j t)) (WithBot.coe_lt_coe.mpr j.2)
  rw [polyFam, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_sum, Polynomial.natDegree_X_pow]

private lemma polyFam_continuous_eval {d : ℕ} (c : Fin d → ℝ → ℝ) (hc : ∀ j, Continuous (c j)) :
    Continuous (fun p : ℝ × ℝ => (polyFam c p.1).eval p.2) := by
  have hP_eval : ∀ t v, (polyFam c t).eval v = v ^ d + ∑ j : Fin d, c j t * v ^ j.1 := fun t v => by
    simp [polyFam, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  simp_rw [hP_eval]
  refine (continuous_snd.pow d).add (continuous_finsetSum _ fun j _ => ?_)
  exact ((hc j).comp continuous_fst).mul (continuous_snd.pow j.1)

private lemma polyFam_continuous_deriv {d : ℕ} (c : Fin d → ℝ → ℝ) (hc : ∀ j, Continuous (c j)) :
    Continuous (fun p : ℝ × ℝ => (polyFam c p.1).derivative.eval p.2) := by
  have hP_deriv_eval : ∀ t v, (polyFam c t).derivative.eval v =
      (d : ℝ) * v ^ (d - 1) + ∑ j : Fin d, (j.1 : ℝ) * c j t * v ^ (j.1 - 1) := fun t v => by
    simp only [polyFam, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_sum,
      Polynomial.derivative_C_mul_X_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hP_deriv_eval]
  refine (continuous_const.mul (continuous_snd.pow (d - 1))).add
    (continuous_finsetSum _ fun j _ => ?_)
  exact (continuous_const.mul ((hc j).comp continuous_fst)).mul (continuous_snd.pow (j.1 - 1))

private noncomputable def polyFamRoots {d : ℕ} (c : Fin d → ℝ → ℝ) (t : ℝ) : Finset ℝ :=
  (polyFam c t).roots.toFinset

private noncomputable def polyFamSorted {d : ℕ} (c : Fin d → ℝ → ℝ) (t : ℝ) :
    Fin (polyFamRoots c t).card ≃o polyFamRoots c t :=
  (polyFamRoots c t).orderIsoOfFin rfl

private lemma polyFam_root_trap {d : ℕ} (c : Fin d → ℝ → ℝ) (hc : ∀ j, Continuous (c j))
    (I : Set ℝ)
    (hsimple : ∀ t ∈ I, ∀ v : ℝ, ¬((polyFam c t).eval v = 0 ∧ (polyFam c t).derivative.eval v = 0))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ m₁ m₂ : Fin (polyFamRoots c t₀).card, m₁ < m₂ →
        (polyFamSorted c t₀ m₁).1 + δ < (polyFamSorted c t₀ m₂).1 - δ) ∧
      δ ≤ ε ∧
      ∃ η : ℝ, 0 < η ∧ ∀ t ∈ I, |t - t₀| < η →
        ∀ m : Fin (polyFamRoots c t₀).card, ∃ v ∈ polyFamRoots c t,
          |v - (polyFamSorted c t₀ m).1| < δ := by
  let R := polyFamRoots c
  let sortedR := polyFamSorted c
  have hmem_R : ∀ t v, v ∈ R t ↔ (polyFam c t).eval v = 0 := fun t v => by
    simp [R, polyFamRoots, Polynomial.mem_roots (polyFam_monic c t).ne_zero, Polynomial.IsRoot]
  have hcont_eval := polyFam_continuous_eval c hc
  let k₀ := (R t₀).card
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      (∀ m₁ m₂ : Fin k₀, m₁ < m₂ → (sortedR t₀ m₁).1 + δ < (sortedR t₀ m₂).1 - δ) ∧
      (∀ m : Fin k₀,
        ((polyFam c t₀).eval ((sortedR t₀ m).1 - δ) < 0 ∧ 0 < (polyFam c t₀).eval ((sortedR t₀ m).1 + δ)) ∨
        (0 < (polyFam c t₀).eval ((sortedR t₀ m).1 - δ) ∧ (polyFam c t₀).eval ((sortedR t₀ m).1 + δ) < 0)) := by
    have hper : ∀ m : Fin k₀, ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ((polyFam c t₀).eval ((sortedR t₀ m).1 - δ) < 0 ∧ 0 < (polyFam c t₀).eval ((sortedR t₀ m).1 + δ)) ∨
        (0 < (polyFam c t₀).eval ((sortedR t₀ m).1 - δ) ∧ (polyFam c t₀).eval ((sortedR t₀ m).1 + δ) < 0) := by
      intro m
      have hrt : (polyFam c t₀).eval (sortedR t₀ m).1 = 0 := (hmem_R t₀ _).mp (sortedR t₀ m).2
      have hdn : (polyFam c t₀).derivative.eval (sortedR t₀ m).1 ≠ 0 := fun h => hsimple t₀ ht₀ _ ⟨hrt, h⟩
      exact sign_change_of_simple_root hrt hdn
    have hall_sign := Filter.eventually_all.mpr hper
    have hgap : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ m₁ m₂ : Fin k₀, m₁ < m₂ → (sortedR t₀ m₁).1 + δ < (sortedR t₀ m₂).1 - δ := by
      refine Filter.eventually_all.mpr fun m₁ => Filter.eventually_all.mpr fun m₂ => ?_
      by_cases hlt : m₁ < m₂
      · have hval_lt : (sortedR t₀ m₁).1 < (sortedR t₀ m₂).1 := (sortedR t₀).strictMono hlt
        have hhalf : 0 < ((sortedR t₀ m₂).1 - (sortedR t₀ m₁).1) / 2 := by linarith
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hhalf)] with δ hδ _
        rw [Set.mem_Iio] at hδ; linarith
      · exact Filter.Eventually.of_forall fun _ h => absurd h hlt
    have hle_ε : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), δ ≤ ε := nhdsWithin_le_nhds (Iic_mem_nhds hε)
    have hpos_ev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hδ_pos, hδ_le, hδ_gap, hδ_sign⟩ := (hpos_ev.and (hle_ε.and (hgap.and hall_sign))).exists
    exact ⟨δ, hδ_pos, hδ_le, hδ_gap, hδ_sign⟩
  obtain ⟨δ, hδ_pos, hδ_le, hδ_gap, hδ_sign⟩ := hex_δ
  have hev_sign : ∀ᶠ t : ℝ in nhds t₀, ∀ m : Fin k₀,
      ((polyFam c t).eval ((sortedR t₀ m).1 - δ) < 0 ∧ 0 < (polyFam c t).eval ((sortedR t₀ m).1 + δ)) ∨
      (0 < (polyFam c t).eval ((sortedR t₀ m).1 - δ) ∧ (polyFam c t).eval ((sortedR t₀ m).1 + δ) < 0) := by
    refine Filter.eventually_all.mpr fun m => ?_
    have hcm : Continuous (fun t => (polyFam c t).eval ((sortedR t₀ m).1 - δ)) :=
      hcont_eval.comp (continuous_id.prodMk continuous_const)
    have hcp : Continuous (fun t => (polyFam c t).eval ((sortedR t₀ m).1 + δ)) :=
      hcont_eval.comp (continuous_id.prodMk continuous_const)
    rcases hδ_sign m with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · filter_upwards [hcm.continuousAt.eventually (gt_mem_nhds h1),
        hcp.continuousAt.eventually (lt_mem_nhds h2)] with t ht1 ht2
      exact Or.inl ⟨ht1, ht2⟩
    · filter_upwards [hcm.continuousAt.eventually (lt_mem_nhds h1),
        hcp.continuousAt.eventually (gt_mem_nhds h2)] with t ht1 ht2
      exact Or.inr ⟨ht1, ht2⟩
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hev_sign
  refine ⟨δ, hδ_pos, hδ_gap, hδ_le, η, hη_pos, fun t _ ht m => ?_⟩
  have hcont_t : ContinuousOn (fun v => (polyFam c t).eval v)
      (Set.Icc ((sortedR t₀ m).1 - δ) ((sortedR t₀ m).1 + δ)) :=
    (hcont_eval.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hle_ab : (sortedR t₀ m).1 - δ ≤ (sortedR t₀ m).1 + δ := by linarith
  have hsign_t := hη (by simpa [Real.dist_eq] using ht) m
  rcases hsign_t with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h0_mem : (0 : ℝ) ∈ Set.Icc ((polyFam c t).eval ((sortedR t₀ m).1 - δ))
        ((polyFam c t).eval ((sortedR t₀ m).1 + δ)) := ⟨h1.le, h2.le⟩
    obtain ⟨v, hv_icc, hv0⟩ := intermediate_value_Icc hle_ab hcont_t h0_mem
    refine ⟨v, (hmem_R t v).mpr hv0, ?_⟩
    have hne1 : v ≠ (sortedR t₀ m).1 - δ := fun heq => by rw [heq] at hv0; linarith
    have hne2 : v ≠ (sortedR t₀ m).1 + δ := fun heq => by rw [heq] at hv0; linarith
    rw [abs_lt]; constructor <;> linarith [hv_icc.1, hv_icc.2, lt_of_le_of_ne hv_icc.1 hne1.symm,
      lt_of_le_of_ne hv_icc.2 hne2]
  · have h0_mem : (0 : ℝ) ∈ Set.Icc ((polyFam c t).eval ((sortedR t₀ m).1 + δ))
        ((polyFam c t).eval ((sortedR t₀ m).1 - δ)) := ⟨h2.le, h1.le⟩
    obtain ⟨v, hv_icc, hv0⟩ := intermediate_value_Icc' hle_ab hcont_t h0_mem
    refine ⟨v, (hmem_R t v).mpr hv0, ?_⟩
    have hne1 : v ≠ (sortedR t₀ m).1 - δ := fun heq => by rw [heq] at hv0; linarith
    have hne2 : v ≠ (sortedR t₀ m).1 + δ := fun heq => by rw [heq] at hv0; linarith
    rw [abs_lt]; constructor <;> linarith [hv_icc.1, hv_icc.2, lt_of_le_of_ne hv_icc.1 hne1.symm,
      lt_of_le_of_ne hv_icc.2 hne2]

private lemma polyFam_card_locally_const {d : ℕ} (c : Fin d → ℝ → ℝ) (hc : ∀ j, Continuous (c j))
    (I : Set ℝ)
    (hsimple : ∀ t ∈ I, ∀ v : ℝ, ¬((polyFam c t).eval v = 0 ∧ (polyFam c t).derivative.eval v = 0))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∃ η > 0, ∀ t ∈ I, |t - t₀| < η →
      (polyFamRoots c t).card = (polyFamRoots c t₀).card := by
  let R := polyFamRoots c
  let sortedR := polyFamSorted c
  have hmem_R : ∀ t v, v ∈ R t ↔ (polyFam c t).eval v = 0 := fun t v => by
    simp [R, polyFamRoots, Polynomial.mem_roots (polyFam_monic c t).ne_zero, Polynomial.IsRoot]
  have hcont_eval := polyFam_continuous_eval c hc
  have hcont_deriv := polyFam_continuous_deriv c hc
  obtain ⟨δ₁, _, hδ₁_gap, _, η₁, hη₁_pos, hη₁⟩ := polyFam_root_trap c hc I hsimple ht₀ one_pos
  have hge : ∀ t ∈ I, |t - t₀| < η₁ → (R t₀).card ≤ (R t).card := by
    intro t ht htt₀
    choose v hv_mem hv_near using hη₁ t ht htt₀
    have hinj : Function.Injective v := by
      intro m₁ m₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hg := hδ₁_gap m₁ m₂ hlt
        have h1 := (abs_lt.mp (hv_near m₁)).2
        have h2 := (abs_lt.mp (hv_near m₂)).1
        linarith
      · have hg := hδ₁_gap m₂ m₁ hgt
        have h1 := (abs_lt.mp (hv_near m₂)).2
        have h2 := (abs_lt.mp (hv_near m₁)).1
        linarith
    have hcard := Fintype.card_le_of_injective (fun m => (⟨v m, hv_mem m⟩ : R t))
      (fun m₁ m₂ h => hinj (congrArg Subtype.val h))
    simpa using hcard
  have hex_upper : ∃ η₂ > 0, ∀ t ∈ I, |t - t₀| < η₂ → (R t).card ≤ (R t₀).card := by
    by_contra hbad
    push Not at hbad
    have hseq : ∀ n : ℕ, ∃ t ∈ I, |t - t₀| < 1 / ((n : ℝ) + 1) ∧ (R t₀).card + 1 ≤ (R t).card := by
      intro n
      obtain ⟨t, htI, htdist, hcard⟩ := hbad (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨t, htI, htdist, by omega⟩
    choose tseq htseq_I htseq_dist htseq_card using hseq
    have htseq_lim : Filter.Tendsto tseq Filter.atTop (nhds t₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      refine lt_of_lt_of_le (htseq_dist n) (le_trans ?_ hN.le)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hK_cpt : IsCompact (Set.Icc (t₀ - 1) (t₀ + 1)) := isCompact_Icc
    have hcoeff_bdd : ∀ j : Fin d, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1), |c j t| ≤ Mj := by
      intro j
      have hcont_abs : ContinuousOn (fun t => |c j t|) (Set.Icc (t₀ - 1) (t₀ + 1)) :=
        (continuous_abs.comp (hc j)).continuousOn
      obtain ⟨tM, _, htM⟩ := hK_cpt.exists_isMaxOn ⟨t₀, by linarith, by linarith⟩ hcont_abs
      exact ⟨|c j tM|, abs_nonneg _, fun t ht => htM ht⟩
    choose Mj hMj0 hMj using hcoeff_bdd
    let B : ℝ := 1 + ∑ j : Fin d, Mj j
    let m_cnt := (R t₀).card + 1
    let rootVec : ℕ → (Fin m_cnt → ℝ) := fun n j =>
      (sortedR (tseq n) ⟨j.1, lt_of_lt_of_le j.2 (htseq_card n)⟩).1
    have hrootVec_mem : ∀ n, rootVec n ∈ Set.pi Set.univ (fun _ : Fin m_cnt => Set.Icc (-B) B) := by
      intro n j _
      have ht_in : tseq n ∈ Set.Icc (t₀ - 1) (t₀ + 1) := by
        have h1 : |tseq n - t₀| < 1 := lt_of_lt_of_le (htseq_dist n)
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
        rw [abs_lt] at h1; constructor <;> linarith
      have hrt : (polyFam c (tseq n)).eval (rootVec n j) = 0 :=
        (hmem_R (tseq n) _).mp (sortedR (tseq n) _).2
      have hcauchy := abs_le_cauchy_of_monic_isRoot (polyFam_monic c (tseq n)) (polyFam_natDegree c (tseq n)) hrt
      have hsum_le : ∑ k ∈ Finset.range d, |(polyFam c (tseq n)).coeff k| ≤ ∑ i : Fin d, Mj i := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun i _ => ?_
        have hcoeff_eq : (polyFam c (tseq n)).coeff i.1 = c i (tseq n) := by
          simp only [polyFam, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg i.2.ne, zero_add,
            Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; rw [if_neg (fun h => hji (Fin.ext h.symm))]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hcoeff_eq]
        exact hMj i (tseq n) ht_in
      rw [Set.mem_Icc, ← abs_le]
      exact le_trans hcauchy (by linarith)
    have hbox_cpt : IsCompact (Set.pi Set.univ (fun _ : Fin m_cnt => Set.Icc (-B) B)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ := hbox_cpt.tendsto_subseq hrootVec_mem
    have hw_root : ∀ j : Fin m_cnt, w j ∈ R t₀ := by
      intro j
      rw [hmem_R t₀]
      have ht_sub : Filter.Tendsto (tseq ∘ φ) Filter.atTop (nhds t₀) :=
        htseq_lim.comp hφ_mono.tendsto_atTop
      have hw_j : Filter.Tendsto (fun n => rootVec (φ n) j) Filter.atTop (nhds (w j)) :=
        (continuous_apply j).continuousAt.tendsto.comp hφ_lim
      have hev_lim : Filter.Tendsto (fun n => (polyFam c (tseq (φ n))).eval (rootVec (φ n) j))
          Filter.atTop (nhds ((polyFam c t₀).eval (w j))) :=
        hcont_eval.continuousAt.tendsto.comp (ht_sub.prodMk_nhds hw_j)
      have hev_zero : (fun n => (polyFam c (tseq (φ n))).eval (rootVec (φ n) j)) = fun _ => 0 := by
        funext n
        exact (hmem_R (tseq (φ n)) _).mp (sortedR (tseq (φ n)) _).2
      rw [hev_zero] at hev_lim
      exact tendsto_nhds_unique hev_lim tendsto_const_nhds
    have hcard_lt : Fintype.card (R t₀) < Fintype.card (Fin m_cnt) := by simp [m_cnt]
    obtain ⟨j₁, j₂, hj_ne, hw_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin m_cnt => (⟨w j, hw_root j⟩ : R t₀)) hcard_lt
    have hw_val_eq : w j₁ = w j₂ := congrArg Subtype.val hw_eq
    wlog hj_lt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ j₁ hj_ne.symm hw_eq.symm hw_val_eq.symm (lt_of_le_of_ne (not_lt.mp hj_lt) hj_ne.symm)
    have hrolle : ∀ n : ℕ, ∃ ξ : ℝ, rootVec (φ n) j₁ < ξ ∧ ξ < rootVec (φ n) j₂ ∧
        (polyFam c (tseq (φ n))).derivative.eval ξ = 0 := by
      intro n
      have hlt_r : rootVec (φ n) j₁ < rootVec (φ n) j₂ :=
        (sortedR (tseq (φ n))).strictMono (show (⟨j₁.1, _⟩ : Fin (R (tseq (φ n))).card) < ⟨j₂.1, _⟩ from hj_lt)
      have h1 : (polyFam c (tseq (φ n))).eval (rootVec (φ n) j₁) = 0 :=
        (hmem_R _ _).mp (sortedR _ _).2
      have h2 : (polyFam c (tseq (φ n))).eval (rootVec (φ n) j₂) = 0 :=
        (hmem_R _ _).mp (sortedR _ _).2
      obtain ⟨ξ, hξ_ioo, hξ_d⟩ := exists_deriv_eq_zero hlt_r
        (Polynomial.continuous _).continuousOn (h1.trans h2.symm)
      refine ⟨ξ, hξ_ioo.1, hξ_ioo.2, ?_⟩
      rw [← ((polyFam c (tseq (φ n))).hasDerivAt ξ).deriv]
      exact hξ_d
    choose ξseq hξ_lo hξ_hi hξ_d using hrolle
    have hξ_lim : Filter.Tendsto ξseq Filter.atTop (nhds (w j₁)) := by
      have h1 : Filter.Tendsto (fun n => rootVec (φ n) j₁) Filter.atTop (nhds (w j₁)) :=
        (continuous_apply j₁).continuousAt.tendsto.comp hφ_lim
      have h2 : Filter.Tendsto (fun n => rootVec (φ n) j₂) Filter.atTop (nhds (w j₁)) := by
        rw [hw_val_eq]; exact (continuous_apply j₂).continuousAt.tendsto.comp hφ_lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => (hξ_lo n).le) (fun n => (hξ_hi n).le)
    have ht_sub : Filter.Tendsto (tseq ∘ φ) Filter.atTop (nhds t₀) :=
      htseq_lim.comp hφ_mono.tendsto_atTop
    have hd_lim : Filter.Tendsto (fun n => (polyFam c (tseq (φ n))).derivative.eval (ξseq n))
        Filter.atTop (nhds ((polyFam c t₀).derivative.eval (w j₁))) :=
      hcont_deriv.continuousAt.tendsto.comp (ht_sub.prodMk_nhds hξ_lim)
    have hd_zero : (fun n => (polyFam c (tseq (φ n))).derivative.eval (ξseq n)) = fun _ => 0 :=
      funext hξ_d
    rw [hd_zero] at hd_lim
    have hd0 : (polyFam c t₀).derivative.eval (w j₁) = 0 :=
      tendsto_nhds_unique hd_lim tendsto_const_nhds
    exact hsimple t₀ ht₀ (w j₁) ⟨(hmem_R t₀ _).mp (hw_root j₁), hd0⟩
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := hex_upper
  exact ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun t ht htt₀ => le_antisymm
    (hη₂ t ht (lt_of_lt_of_le htt₀ (min_le_right _ _)))
    (hge t ht (lt_of_lt_of_le htt₀ (min_le_left _ _)))⟩

private lemma strictMono_eq_orderIsoOfFin {S : Finset ℝ} {n : ℕ} (hn : n = S.card)
    (v : Fin n → ℝ) (hv_mem : ∀ j, v j ∈ S) (hv_strict : StrictMono v) :
    ∀ j : Fin n, v j = (S.orderIsoOfFin rfl (Fin.cast hn j)).1 := by
  let g : Fin n → S := fun j => ⟨v j, hv_mem j⟩
  have hg_inj : Function.Injective g := fun a b h => hv_strict.injective (congrArg Subtype.val h)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [Fintype.card_fin, Fintype.card_coe, hn]⟩
  let f₁ : Fin S.card → ℝ := fun j => v (Fin.cast hn.symm j)
  let f₂ : Fin S.card → ℝ := fun j => (S.orderIsoOfFin rfl j).1
  have hf₁_mono : StrictMono f₁ := fun a b hab => hv_strict hab
  have hf₂_mono : StrictMono f₂ := fun a b hab => (S.orderIsoOfFin rfl).strictMono hab
  have hf_img : Set.range f₁ = Set.range f₂ := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨(S.orderIsoOfFin rfl).symm ⟨v (Fin.cast hn.symm j), hv_mem _⟩, ?_⟩
      change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm ⟨v (Fin.cast hn.symm j), hv_mem _⟩)).1 = f₁ j
      rw [OrderIso.apply_symm_apply]
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hg_bij.2 (S.orderIsoOfFin rfl j)
      refine ⟨Fin.cast hn i, ?_⟩
      have hcast : Fin.cast hn.symm (Fin.cast hn i) = i := Fin.ext (by simp)
      dsimp only [f₁]; rw [hcast]; exact congrArg Subtype.val hi
  have heq : f₁ = f₂ := strictMono_eq_of_image_eq hf₁_mono hf₂_mono hf_img
  intro j
  have h := congrFun heq (Fin.cast hn j)
  have hcast : Fin.cast hn.symm (Fin.cast hn j) = j := Fin.ext (by simp)
  dsimp only [f₁, f₂] at h
  rwa [hcast] at h

private lemma polyFam_roots_contOn {d : ℕ} (c : Fin d → ℝ → ℝ) (hc : ∀ j, Continuous (c j))
    (I : Set ℝ)
    (hsimple : ∀ t ∈ I, ∀ v : ℝ, ¬((polyFam c t).eval v = 0 ∧ (polyFam c t).derivative.eval v = 0))
    (k : ℕ) (hcard_const : ∀ t ∈ I, (polyFamRoots c t).card = k)
    (r : Fin k → ℝ → ℝ)
    (hr_eq : ∀ m t (ht : t ∈ I), r m t = (polyFamSorted c t (Fin.cast (hcard_const t ht).symm m)).1) :
    ∀ m, ContinuousOn (r m) I := by
  intro m
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δ, _, hδ_gap, hδ_le, η, hη_pos, hη⟩ := polyFam_root_trap c hc I hsimple ht₀ hε
  refine ⟨η, hη_pos, fun t ht htt₀ => ?_⟩
  rw [Real.dist_eq] at htt₀ ⊢
  choose v hv_mem hv_near using hη t ht htt₀
  have hv_strict : StrictMono v := by
    intro m₁ m₂ hlt
    have hg := hδ_gap m₁ m₂ hlt
    have h1 := (abs_lt.mp (hv_near m₁)).2
    have h2 := (abs_lt.mp (hv_near m₂)).1
    linarith
  have hv_eq_sorted : ∀ j : Fin (polyFamRoots c t₀).card,
      v j = (polyFamSorted c t (Fin.cast ((hcard_const t₀ ht₀).trans (hcard_const t ht).symm) j)).1 :=
    strictMono_eq_orderIsoOfFin ((hcard_const t₀ ht₀).trans (hcard_const t ht).symm) v hv_mem hv_strict
  have hm_eq : r m t = v (Fin.cast (hcard_const t₀ ht₀).symm m) := by
    rw [hr_eq m t ht, hv_eq_sorted]
    exact congrArg (fun j => (polyFamSorted c t j).1) (Fin.ext (by simp))
  rw [hm_eq, hr_eq m t₀ ht₀]
  exact lt_of_lt_of_le (hv_near (Fin.cast (hcard_const t₀ ht₀).symm m)) hδ_le

/-- **1D Real Root Continuity Lemma:**
Let `P : ℝ → Polynomial ℝ` be a continuous family of monic degree-`d` real polynomials on an open
preconnected real set `I` with no multiple real roots on `I`. Then there exist `k ≤ d` and
continuous functions `r : Fin k → ℝ → ℝ` on `I` enumerating the real roots of `P t` for every `t ∈ I`. -/
private lemma real_roots_continuous_of_simple {d : ℕ} (c : Fin d → ℝ → ℝ)
    (hc : ∀ j, Continuous (c j)) (I : Set ℝ) (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hsimple : ∀ t ∈ I, ∀ v : ℝ,
      ¬((polyFam c t).eval v = 0 ∧ (polyFam c t).derivative.eval v = 0)) :
    ∃ (k : ℕ) (_ : k ≤ d) (r : Fin k → ℝ → ℝ),
      (∀ m, ContinuousOn (r m) I) ∧
      (∀ t ∈ I, ∀ m, (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j t) * Polynomial.X ^ j.1).eval (r m t) = 0) ∧
      (∀ t ∈ I, ∀ v : ℝ,
        (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j t) * Polynomial.X ^ j.1).eval v = 0 →
        ∃ m : Fin k, r m t = v) := by
  have hmem_R : ∀ t v, v ∈ polyFamRoots c t ↔ (polyFam c t).eval v = 0 := fun t v => by
    simp [polyFamRoots, Polynomial.mem_roots (polyFam_monic c t).ne_zero, Polynomial.IsRoot]
  have hR_card_le : ∀ t, (polyFamRoots c t).card ≤ d := fun t => by
    have hdeg : (polyFam c t).roots.card ≤ (polyFam c t).natDegree := Polynomial.card_roots' _
    rw [polyFam_natDegree c t] at hdeg
    exact le_trans (Multiset.toFinset_card_le _) hdeg
  by_cases hI_ne : I.Nonempty
  · obtain ⟨t_base, ht_base⟩ := hI_ne
    let k := (polyFamRoots c t_base).card
    have hcard_const : ∀ t ∈ I, (polyFamRoots c t).card = k := fun t ht =>
      const_of_locally_const_on_preconnected hI_open hI_conn (fun s => (polyFamRoots c s).card)
        (fun t₀ ht₀ => polyFam_card_locally_const c hc I hsimple ht₀) ht_base ht
    let r : Fin k → ℝ → ℝ := fun m t =>
      @dite ℝ (t ∈ I) (Classical.propDecidable _)
        (fun ht => (polyFamSorted c t (Fin.cast (hcard_const t ht).symm m)).1) (fun _ => 0)
    have hr_eq : ∀ m t (ht : t ∈ I), r m t = (polyFamSorted c t (Fin.cast (hcard_const t ht).symm m)).1 :=
      fun m t ht => dif_pos ht
    refine ⟨k, hR_card_le t_base, r, polyFam_roots_contOn c hc I hsimple k hcard_const r hr_eq, ?_, ?_⟩
    · intro t ht m
      rw [hr_eq m t ht]
      exact (hmem_R t _).mp (polyFamSorted c t _).2
    · intro t ht v hv
      have hvR : v ∈ polyFamRoots c t := (hmem_R t v).mpr hv
      let m' := (polyFamSorted c t).symm ⟨v, hvR⟩
      refine ⟨Fin.cast (hcard_const t ht) m', ?_⟩
      rw [hr_eq _ t ht]
      have hcast : Fin.cast (hcard_const t ht).symm (Fin.cast (hcard_const t ht) m') = m' := Fin.ext (by simp)
      rw [hcast]
      change ((polyFamSorted c t) ((polyFamSorted c t).symm ⟨v, hvR⟩)).1 = v
      rw [OrderIso.apply_symm_apply]
  · rw [Set.not_nonempty_iff_eq_empty] at hI_ne
    exact ⟨0, Nat.zero_le d, Fin.elim0, fun m => m.elim0, fun t ht => by simp [hI_ne] at ht,
      fun t ht => by simp [hI_ne] at ht⟩

/-- Partition of `ℝ \ (S : Set ℝ)` for a finite set `S : Finset ℝ` into `S.card + 1` open
preconnected intervals! -/
private lemma compl_finset_real_eq_union_open_intervals (S : Finset ℝ) :
    ∃ I : Fin (S.card + 1) → Set ℝ,
      (∀ α, IsOpen (I α) ∧ IsPreconnected (I α) ∧ ∀ x ∈ I α, x ∉ S) ∧
      (∀ x : ℝ, x ∉ S → ∃ α, x ∈ I α) := by
  classical
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let I : Fin (S.card + 1) → Set ℝ := fun α =>
    if h0 : S.card = 0 then Set.univ
    else if h_first : α.1 = 0 then Set.Iio (e ⟨0, Nat.pos_of_ne_zero h0⟩).1
    else if h_last : α.1 = S.card then Set.Ioi (e ⟨S.card - 1, by omega⟩).1
    else Set.Ioo (e ⟨α.1 - 1, by omega⟩).1 (e ⟨α.1, by omega⟩).1
  refine ⟨I, fun α => ?_, fun x hx => ?_⟩
  · dsimp only [I]
    split_ifs with h0 h_first h_last
    · refine ⟨isOpen_univ, isPreconnected_univ, fun x _ hx => ?_⟩
      rw [Finset.card_eq_zero.mp h0] at hx; exact Finset.notMem_empty x hx
    · refine ⟨isOpen_Iio, isPreconnected_Iio, fun x hx hxS => ?_⟩
      let j := e.symm ⟨x, hxS⟩
      have hge : (e ⟨0, Nat.pos_of_ne_zero h0⟩).1 ≤ (e j).1 :=
        e.monotone (show (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin S.card) ≤ j from Nat.zero_le j.1)
      have hjx : (e j).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
      rw [hjx] at hge
      exact not_lt_of_ge hge hx
    · refine ⟨isOpen_Ioi, isPreconnected_Ioi, fun x hx hxS => ?_⟩
      let j := e.symm ⟨x, hxS⟩
      have hle : (e j).1 ≤ (e ⟨S.card - 1, by omega⟩).1 :=
        e.monotone (show j ≤ ⟨S.card - 1, by omega⟩ from Nat.le_sub_one_of_lt j.2)
      have hjx : (e j).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
      rw [hjx] at hle
      exact not_lt_of_ge hle hx
    · refine ⟨isOpen_Ioo, isPreconnected_Ioo, fun x hx hxS => ?_⟩
      let j := e.symm ⟨x, hxS⟩
      have hjx : (e j).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
      have hlt1 : (⟨α.1 - 1, by omega⟩ : Fin S.card) < j := by
        by_contra hle; push Not at hle
        have hle' : (e j).1 ≤ (e ⟨α.1 - 1, by omega⟩).1 := e.monotone hle
        rw [hjx] at hle'; exact not_lt_of_ge hle' hx.1
      have hlt2 : j < ⟨α.1, by omega⟩ := by
        by_contra hle; push Not at hle
        have hle' : (e ⟨α.1, by omega⟩).1 ≤ (e j).1 := e.monotone hle
        rw [hjx] at hle'; exact not_lt_of_ge hle' hx.2
      rw [Fin.lt_def] at hlt1 hlt2; dsimp at hlt1 hlt2; omega
  · by_cases h0 : S.card = 0
    · exact ⟨⟨0, by omega⟩, by simp [I, h0]⟩
    · -- Let `m` be the number of elements of `S` strictly less than `x`.
      let below := S.filter (· < x)
      let m := below.card
      have hm_le : m ≤ S.card := Finset.card_filter_le _ _
      refine ⟨⟨m, by omega⟩, ?_⟩
      dsimp only [I]
      rw [dif_neg h0]
      have hlt_iff : ∀ j : Fin S.card, (e j).1 < x ↔ j.1 < m := by
        -- `below` is an initial segment of `S` of size `m`!
        have himg : below = (Finset.univ.filter fun j : Fin S.card => j.1 < m).image (fun j => (e j).1) := by
          have hsub_dir : ∀ j₁ j₂ : Fin S.card, (e j₂).1 ∈ below → j₁ ≤ j₂ → (e j₁).1 ∈ below := by
            intro j₁ j₂ h₂ hle
            exact Finset.mem_filter.mpr ⟨(e j₁).2, lt_of_le_of_lt (e.monotone hle) (Finset.mem_filter.mp h₂).2⟩
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro y hy
            have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
            let j := e.symm ⟨y, hyS⟩
            have hjy : (e j).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyS⟩)
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hjy⟩
            -- Since all `k ≤ j` map into `below`, `j.1 + 1 ≤ below.card = m`!
            have hle_card : (Finset.univ.filter fun k : Fin S.card => k ≤ j).card ≤ below.card := by
              have hsub' : (Finset.univ.filter fun k : Fin S.card => k ≤ j).image (fun k => (e k).1) ⊆ below := by
                intro z hz
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
                exact hsub_dir k j (hjy ▸ hy) (Finset.mem_filter.mp hk).2
              calc
                (Finset.univ.filter fun k : Fin S.card => k ≤ j).card
                    = ((Finset.univ.filter fun k : Fin S.card => k ≤ j).image (fun k => (e k).1)).card :=
                      (Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))).symm
                _ ≤ below.card := Finset.card_le_card hsub'
            have hcard_init : (Finset.univ.filter fun k : Fin S.card => k ≤ j).card = j.1 + 1 := by
              have : (Finset.univ.filter fun k : Fin S.card => k ≤ j).image Fin.val = Finset.range (j.1 + 1) := by
                ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_range]
                constructor
                · rintro ⟨a, ha, rfl⟩; exact Nat.lt_succ_of_le ha
                · intro hk; exact ⟨⟨k, by omega⟩, by show k ≤ j.1; omega, rfl⟩
              rw [← Finset.card_range (j.1 + 1), ← this, Finset.card_image_of_injective _ Fin.val_injective]
            omega
          · rw [Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))]
            have hcard_lt : (Finset.univ.filter fun j : Fin S.card => j.1 < m).card = m := by
              have hval : (Finset.univ.filter fun j : Fin S.card => j.1 < m).image Fin.val = Finset.range m := by
                ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_range]
                constructor
                · rintro ⟨a, ha, rfl⟩; exact ha
                · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
              calc
                (Finset.univ.filter fun j : Fin S.card => j.1 < m).card
                    = ((Finset.univ.filter fun j : Fin S.card => j.1 < m).image Fin.val).card :=
                      (Finset.card_image_of_injective _ Fin.val_injective).symm
                _ = (Finset.range m).card := by rw [hval]
                _ = m := Finset.card_range m
            rw [hcard_lt]
        intro j
        constructor
        · intro hlt
          have hmem : (e j).1 ∈ below := Finset.mem_filter.mpr ⟨(e j).2, hlt⟩
          rw [himg] at hmem
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hmem
          have hkj : k = j := e.injective (Subtype.ext hkeq)
          exact hkj ▸ (Finset.mem_filter.mp hk).2
        · intro hjlt
          have hmem : (e j).1 ∈ below := by
            rw [himg]; exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, rfl⟩
          exact (Finset.mem_filter.mp hmem).2
      split_ifs with h_first h_last
      · change x < (e ⟨0, Nat.pos_of_ne_zero h0⟩).1
        have hnot : ¬ (e ⟨0, Nat.pos_of_ne_zero h0⟩).1 < x := by
          rw [hlt_iff]; dsimp; omega
        have hne : x ≠ (e ⟨0, Nat.pos_of_ne_zero h0⟩).1 := fun heq => hx (heq ▸ (e _).2)
        exact lt_of_le_of_ne (not_lt.mp hnot) hne
      · change (e ⟨S.card - 1, by omega⟩).1 < x
        rw [hlt_iff]; dsimp; omega
      · constructor
        · exact (hlt_iff ⟨m - 1, by omega⟩).mpr (by dsimp; omega)
        · have hnot : ¬ (e ⟨m, by omega⟩).1 < x := by
            rw [hlt_iff]; dsimp; omega
          have hne : x ≠ (e ⟨m, by omega⟩).1 := fun heq => hx (heq ▸ (e _).2)
          exact lt_of_le_of_ne (not_lt.mp hnot) hne

/-- Helper over an opaque field `E / ℝ`: given a transcendental element `t : E` with `[E : ℝ(t)] ≤ D`
and generators `xCoord : Fin r → E` whose `ℝ`-linear combinations satisfy the constant-or-degree-`≤ D`
dichotomy, constructs a real linear primitive element `u`, a monic integral polynomial `M_mon ∈ ℝ[T][V]`
for `v = ad(t) * u`, its nonzero discriminant `disc_poly = polyDiscr d M_mon`, and rational coordinate
formulas `disc_poly(t) * bPoly_j(t) * xCoord_j = APoly_j(t, v)`. -/
private lemma exists_monic_discr_coord_rep {E : Type*} [Field E] [Algebra ℝ E]
    {r D : ℕ} (hD : 1 ≤ D) (t : E) (xCoord : Fin r → E)
    (ht_trans : ∀ p : Polynomial ℝ, p ≠ 0 → Polynomial.aeval t p ≠ 0)
    (hfin_t : Module.Finite (IntermediateField.adjoin ℝ ({t} : Set E)) E)
    (hrank_t : Module.finrank (IntermediateField.adjoin ℝ ({t} : Set E)) E ≤ D)
    (hgen_R : IntermediateField.adjoin ℝ (Set.range xCoord) = ⊤)
    (hdichot : ∀ c : Fin r → ℝ,
      (∃ a : ℝ, (∑ j : Fin r, algebraMap ℝ E (c j) * xCoord j) = algebraMap ℝ E a) ∨
      ((∀ p : Polynomial ℝ, p ≠ 0 →
          Polynomial.aeval (∑ j : Fin r, algebraMap ℝ E (c j) * xCoord j) p ≠ 0) ∧
        Module.Finite (IntermediateField.adjoin ℝ
          ({∑ j : Fin r, algebraMap ℝ E (c j) * xCoord j} : Set E)) E ∧
        Module.finrank (IntermediateField.adjoin ℝ
          ({∑ j : Fin r, algebraMap ℝ E (c j) * xCoord j} : Set E)) E ≤ D)) :
    ∃ (c_lin : Fin r → ℝ) (d : ℕ) (ad : Polynomial ℝ) (M_mon : Polynomial (Polynomial ℝ))
        (disc_poly : Polynomial ℝ) (bPoly : Fin r → Polynomial ℝ)
        (APoly : Fin r → Polynomial (Polynomial ℝ)),
      1 ≤ d ∧ d ≤ D ∧ ad ≠ 0 ∧ ad.natDegree ≤ D ∧
      M_mon.Monic ∧ M_mon.natDegree = d ∧
      (∀ k < d, (M_mon.coeff k).natDegree ≤ d * D) ∧
      disc_poly = polyDiscr d M_mon ∧ disc_poly ≠ 0 ∧ disc_poly.natDegree ≤ D ^ 4 ∧
      (∀ j, bPoly j ≠ 0 ∧ (bPoly j).natDegree ≤ D) ∧
      (let v : E := Polynomial.aeval t ad * ∑ j : Fin r, algebraMap ℝ E (c_lin j) * xCoord j
       (∀ P : Polynomial (Polynomial ℝ),
         P.eval₂ (Polynomial.aeval t).toRingHom v = 0 ↔ M_mon ∣ P) ∧
       (∀ j : Fin r,
         Polynomial.aeval t (disc_poly * bPoly j) * xCoord j =
           (APoly j).eval₂ (Polynomial.aeval t).toRingHom v)) := by
  classical
  let _ : Algebra (RatFunc ℝ) E := (ratFuncHomOfTrans ht_trans).toRingHom.toAlgebra
  have : IsScalarTower ℝ (RatFunc ℝ) E := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change algebraMap ℝ E c = ratFuncHomOfTrans ht_trans (algebraMap ℝ (RatFunc ℝ) c)
    exact ((ratFuncHomOfTrans ht_trans).commutes c).symm
  have hfin_RF := finite_and_finrank_ratFunc_of_adjoin ht_trans hfin_t
  have : Module.Finite (RatFunc ℝ) E := hfin_RF.1
  have hrank_RF : Module.finrank (RatFunc ℝ) E ≤ D := by
    rw [hfin_RF.2]; exact hrank_t
  have : Algebra.IsAlgebraic (RatFunc ℝ) E := Algebra.IsAlgebraic.of_finite (RatFunc ℝ) E
  have : Algebra.IsIntegral (RatFunc ℝ) E := Algebra.IsIntegral.of_finite (RatFunc ℝ) E
  have : Algebra.IsSeparable (RatFunc ℝ) E := Algebra.IsSeparable.of_integral (RatFunc ℝ) E
  have hgen_top : IntermediateField.adjoin (RatFunc ℝ) (Set.range xCoord) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hzR : z ∈ IntermediateField.adjoin ℝ (Set.range xCoord) := by rw [hgen_R]; trivial
    have hle : (IntermediateField.adjoin ℝ (Set.range xCoord)).toSubfield ≤
        (IntermediateField.adjoin (RatFunc ℝ) (Set.range xCoord)).toSubfield := by
      have hsub : IntermediateField.adjoin ℝ (Set.range xCoord) ≤
          (IntermediateField.adjoin (RatFunc ℝ) (Set.range xCoord)).restrictScalars ℝ := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact IntermediateField.subset_adjoin (RatFunc ℝ) (Set.range xCoord) hy
      exact hsub
    exact hle hzR
  obtain ⟨c_lin, hc_lin_top⟩ :=
    exists_real_linear_primitive_element (K := RatFunc ℝ) (E := E) r xCoord hgen_top
  let u : E := ∑ j : Fin r, algebraMap ℝ E (c_lin j) * xCoord j
  have hu_top : IntermediateField.adjoin (RatFunc ℝ) ({u} : Set E) = ⊤ := hc_lin_top
  obtain ⟨M, _, hM_lc_ne, hM_map, hM_deg_eq, hM_deg_le, hM_coeff_deg⟩ :=
    exists_bivariate_rel_of_finrank_le hD ht_trans hfin_t hrank_t (hdichot c_lin)
  let d : ℕ := M.natDegree
  have hd_eq_min : d = (minpoly (RatFunc ℝ) u).natDegree := hM_deg_eq
  have hd_pos : 1 ≤ d := by
    have hmin_pos : 0 < (minpoly (RatFunc ℝ) u).natDegree :=
      minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral u)
    omega
  let ad : Polynomial ℝ := M.leadingCoeff
  have had_ne : ad ≠ 0 := hM_lc_ne
  have had_deg : ad.natDegree ≤ D := hM_coeff_deg d
  let M_mon : Polynomial (Polynomial ℝ) :=
    Polynomial.X ^ d + ∑ k ∈ Finset.range d,
      Polynomial.C (ad ^ (d - 1 - k) * M.coeff k) * Polynomial.X ^ k
  have hM_mon_lt : (∑ k ∈ Finset.range d, Polynomial.C (ad ^ (d - 1 - k) * M.coeff k) * Polynomial.X ^ k).degree <
      (Polynomial.X ^ d : Polynomial (Polynomial ℝ)).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k hk =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k _) (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
  have hM_mon_monic : M_mon.Monic := (Polynomial.monic_X_pow d).add_of_left hM_mon_lt
  have hM_mon_deg : M_mon.natDegree = d := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hM_mon_lt, Polynomial.natDegree_X_pow]
  have hM_mon_coeff : ∀ k < d, M_mon.coeff k = ad ^ (d - 1 - k) * M.coeff k := fun k hk => by
    simp only [M_mon, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg hk.ne, zero_add,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; rw [if_neg hmk.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  have hM_mon_coeff_deg : ∀ k < d, (M_mon.coeff k).natDegree ≤ d * D := fun k hk => by
    rw [hM_mon_coeff k hk]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : (ad ^ (d - 1 - k)).natDegree ≤ (d - 1 - k) * D :=
      le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ had_deg)
    have h2 : (M.coeff k).natDegree ≤ D := hM_coeff_deg k
    have h3 : (d - 1 - k) * D + D ≤ d * D := by
      have : (d - 1 - k) + 1 ≤ d := by omega
      calc (d - 1 - k) * D + D = ((d - 1 - k) + 1) * D := by ring
        _ ≤ d * D := Nat.mul_le_mul_right D this
    omega
  let _ : Algebra (Polynomial ℝ) E :=
    ((algebraMap (RatFunc ℝ) E).comp (algebraMap (Polynomial ℝ) (RatFunc ℝ))).toAlgebra
  have : IsScalarTower (Polynomial ℝ) (RatFunc ℝ) E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have halg_poly : ∀ p : Polynomial ℝ, algebraMap (Polynomial ℝ) E p = Polynomial.aeval t p :=
    fun p => ratFuncHomOfTrans_algebraMap ht_trans p
  have heval₂_eq_aeval : ∀ (P : Polynomial (Polynomial ℝ)) (y : E),
      P.eval₂ (Polynomial.aeval t).toRingHom y = Polynomial.aeval y P := by
    intro P y
    rw [Polynomial.aeval_def]
    congr 1
    exact RingHom.ext fun p : Polynomial ℝ => (halg_poly p).symm
  let v : E := algebraMap (Polynomial ℝ) E ad * u
  have hv_def : v = Polynomial.aeval t ad * u := by rw [← halg_poly]
  have hv_root_M_mon : Polynomial.aeval v M_mon = 0 := by
    have hM_u_zero : Polynomial.aeval u M = 0 := by
      have h1 := congrArg (Polynomial.aeval u) hM_map
      rw [Polynomial.aeval_map_algebraMap, map_mul, Polynomial.aeval_C, minpoly.aeval, mul_zero] at h1
      exact h1
    have hrel : Polynomial.aeval v M_mon =
        (algebraMap (Polynomial ℝ) E ad) ^ (d - 1) * Polynomial.aeval u M := by
      simp only [M_mon, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
      rw [Polynomial.aeval_eq_sum_range, show M.natDegree = d from rfl, Finset.sum_range_succ,
        mul_add, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < d := Finset.mem_range.mp hk
        rw [Algebra.smul_def]
        dsimp only [v]
        rw [mul_pow]
        have hpow : d - 1 - k + k = d - 1 := by omega
        calc
          algebraMap (Polynomial ℝ) E ad ^ (d - 1 - k) *
              algebraMap (Polynomial ℝ) E (M.coeff k) *
              (algebraMap (Polynomial ℝ) E ad ^ k * u ^ k)
              = (algebraMap (Polynomial ℝ) E ad ^ (d - 1 - k) *
                  algebraMap (Polynomial ℝ) E ad ^ k) *
                  (algebraMap (Polynomial ℝ) E (M.coeff k) * u ^ k) := by ring
          _ = algebraMap (Polynomial ℝ) E ad ^ (d - 1) *
                (algebraMap (Polynomial ℝ) E (M.coeff k) * u ^ k) := by
              rw [← pow_add, hpow]
      · rw [Algebra.smul_def]
        change (algebraMap (Polynomial ℝ) E ad * u) ^ d =
          algebraMap (Polynomial ℝ) E ad ^ (d - 1) * (algebraMap (Polynomial ℝ) E ad * u ^ d)
        rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd_pos]
    rw [hrel, hM_u_zero, mul_zero]
  have hv_int_poly : IsIntegral (Polynomial ℝ) v := ⟨M_mon, hM_mon_monic, hv_root_M_mon⟩
  have hv_top : IntermediateField.adjoin (RatFunc ℝ) ({v} : Set E) = ⊤ := by
    rw [← hu_top]
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      refine mul_mem ?_ (IntermediateField.subset_adjoin _ _ (by simp))
      rw [IsScalarTower.algebraMap_apply (Polynomial ℝ) (RatFunc ℝ) E]
      exact IntermediateField.algebraMap_mem _ _
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      have had_ne_RF : algebraMap (Polynomial ℝ) (RatFunc ℝ) ad ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ))).mpr had_ne
      have hu_from_v : u = algebraMap (RatFunc ℝ) E
          (algebraMap (Polynomial ℝ) (RatFunc ℝ) ad)⁻¹ * v := by
        simp only [v, IsScalarTower.algebraMap_apply (Polynomial ℝ) (RatFunc ℝ) E,
          ← mul_assoc, ← map_mul, inv_mul_cancel₀ had_ne_RF, map_one, one_mul]
      rw [hu_from_v]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
  let pb0 := IntermediateField.adjoin.powerBasis (K := RatFunc ℝ) (Algebra.IsIntegral.isIntegral v)
  let eTop : (IntermediateField.adjoin (RatFunc ℝ) ({v} : Set E)) ≃ₐ[RatFunc ℝ] E :=
    (IntermediateField.equivOfEq hv_top).trans IntermediateField.topEquiv
  let pb : PowerBasis (RatFunc ℝ) E := pb0.map eTop
  have hpb_gen : pb.gen = v := rfl
  have hpb_dim : pb.dim = d := by
    have h1 : pb.dim = Module.finrank (RatFunc ℝ) E := pb.finrank.symm
    have h2 : Module.finrank (RatFunc ℝ) E = (minpoly (RatFunc ℝ) u).natDegree := by
      have := IntermediateField.adjoin.finrank (K := RatFunc ℝ) (Algebra.IsIntegral.isIntegral u)
      rw [hu_top] at this
      simpa using this
    rw [h1, h2, ← hM_deg_eq]
  let disc_poly : Polynomial ℝ := polyDiscr d M_mon
  have hdisc_map : algebraMap (Polynomial ℝ) (RatFunc ℝ) disc_poly = Algebra.discr (RatFunc ℝ) pb.basis := by
    have h1 := map_polyDiscr (algebraMap (Polynomial ℝ) (RatFunc ℝ)) d M_mon
    change algebraMap (Polynomial ℝ) (RatFunc ℝ) disc_poly =
      polyDiscr d (M_mon.map (algebraMap (Polynomial ℝ) (RatFunc ℝ))) at h1
    rw [h1, ← hpb_dim]
    have hmon_map : (M_mon.map (algebraMap (Polynomial ℝ) (RatFunc ℝ))).Monic := hM_mon_monic.map _
    have hdeg_map : (M_mon.map (algebraMap (Polynomial ℝ) (RatFunc ℝ))).natDegree = pb.dim := by
      rw [hM_mon_monic.natDegree_map, hM_mon_deg, hpb_dim]
    have hroot_map : Polynomial.aeval pb.gen (M_mon.map (algebraMap (Polynomial ℝ) (RatFunc ℝ))) = 0 := by
      rw [Polynomial.aeval_map_algebraMap, hpb_gen]
      exact hv_root_M_mon
    exact polyDiscr_eq_discr_powerBasis pb hmon_map hdeg_map hroot_map
  have hdisc_ne : disc_poly ≠ 0 := by
    intro h0
    have hdiscr_ne := Algebra.discr_not_zero_of_basis (RatFunc ℝ) pb.basis
    rw [← hdisc_map, h0, map_zero] at hdiscr_ne
    exact hdiscr_ne rfl
  have hdisc_deg : disc_poly.natDegree ≤ D ^ 4 := by
    have h1 := natDegree_polyDiscr_le M_mon hM_mon_coeff_deg
    have h2 : d * (d - 1) * (d * D) ≤ D ^ 4 := by
      have hd1 : d - 1 ≤ D := by omega
      calc d * (d - 1) * (d * D) ≤ D * D * (D * D) := by gcongr
        _ = D ^ 4 := by ring
    exact le_trans h1 h2
  have hcoord_rep : ∀ j : Fin r, ∃ (bj : Polynomial ℝ) (Aj : Polynomial (Polynomial ℝ)),
      bj ≠ 0 ∧ bj.natDegree ≤ D ∧
      algebraMap (Polynomial ℝ) E (disc_poly * bj) * xCoord j = Polynomial.aeval v Aj := by
    intro j
    have hxj_eq : (∑ k : Fin r, algebraMap ℝ E (Pi.single (M := fun _ => ℝ) j (1 : ℝ) k) * xCoord k) = xCoord j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hj_dichot := hdichot (Pi.single (M := fun _ => ℝ) j (1 : ℝ))
    rw [hxj_eq] at hj_dichot
    obtain ⟨Qj, _, hQj_lc_ne, hQj_map, _, _, hQj_coeff_deg⟩ :=
      exists_bivariate_rel_of_finrank_le hD ht_trans hfin_t hrank_t hj_dichot
    let dj := Qj.natDegree
    have hdj_pos : 1 ≤ dj := by
      have h1 : Qj.natDegree = (minpoly (RatFunc ℝ) (xCoord j)).natDegree := by
        have := congrArg Polynomial.natDegree hQj_map
        rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ)),
          Polynomial.natDegree_C_mul ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQj_lc_ne)] at this
        exact this
      have := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := RatFunc ℝ) (xCoord j))
      omega
    let bj : Polynomial ℝ := Qj.leadingCoeff
    have hbj_ne : bj ≠ 0 := hQj_lc_ne
    have hbj_deg : bj.natDegree ≤ D := hQj_coeff_deg dj
    let Qj_mon : Polynomial (Polynomial ℝ) :=
      Polynomial.X ^ dj + ∑ k ∈ Finset.range dj,
        Polynomial.C (bj ^ (dj - 1 - k) * Qj.coeff k) * Polynomial.X ^ k
    have hQj_mon_lt : (∑ k ∈ Finset.range dj, Polynomial.C (bj ^ (dj - 1 - k) * Qj.coeff k) * Polynomial.X ^ k).degree <
        (Polynomial.X ^ dj : Polynomial (Polynomial ℝ)).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe dj)).mpr fun k hk =>
        lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k _) (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
    have hQj_mon_monic : Qj_mon.Monic := (Polynomial.monic_X_pow dj).add_of_left hQj_mon_lt
    have hwj_root : Polynomial.aeval (algebraMap (Polynomial ℝ) E bj * xCoord j) Qj_mon = 0 := by
      have hQj_zero : Polynomial.aeval (xCoord j) Qj = 0 := by
        have h1 := congrArg (Polynomial.aeval (xCoord j)) hQj_map
        rw [Polynomial.aeval_map_algebraMap, map_mul, Polynomial.aeval_C, minpoly.aeval, mul_zero] at h1
        exact h1
      have hrel : Polynomial.aeval (algebraMap (Polynomial ℝ) E bj * xCoord j) Qj_mon =
          (algebraMap (Polynomial ℝ) E bj) ^ (dj - 1) * Polynomial.aeval (xCoord j) Qj := by
        simp only [Qj_mon, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
        rw [Polynomial.aeval_eq_sum_range, show Qj.natDegree = dj from rfl, Finset.sum_range_succ,
          mul_add, Finset.mul_sum, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk_lt : k < dj := Finset.mem_range.mp hk
          rw [Algebra.smul_def, mul_pow]
          have hpow : dj - 1 - k + k = dj - 1 := by omega
          calc
            algebraMap (Polynomial ℝ) E bj ^ (dj - 1 - k) *
                algebraMap (Polynomial ℝ) E (Qj.coeff k) *
                (algebraMap (Polynomial ℝ) E bj ^ k * xCoord j ^ k)
                = (algebraMap (Polynomial ℝ) E bj ^ (dj - 1 - k) *
                    algebraMap (Polynomial ℝ) E bj ^ k) *
                    (algebraMap (Polynomial ℝ) E (Qj.coeff k) * xCoord j ^ k) := by ring
            _ = algebraMap (Polynomial ℝ) E bj ^ (dj - 1) *
                  (algebraMap (Polynomial ℝ) E (Qj.coeff k) * xCoord j ^ k) := by
                rw [← pow_add, hpow]
        · rw [Algebra.smul_def]
          change (algebraMap (Polynomial ℝ) E bj * xCoord j) ^ dj =
            algebraMap (Polynomial ℝ) E bj ^ (dj - 1) * (algebraMap (Polynomial ℝ) E bj * xCoord j ^ dj)
          rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hdj_pos]
      rw [hrel, hQj_zero, mul_zero]
    have hwj_int : IsIntegral (Polynomial ℝ) (algebraMap (Polynomial ℝ) E bj * xCoord j) :=
      ⟨Qj_mon, hQj_mon_monic, hwj_root⟩
    have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := Polynomial ℝ) (K := RatFunc ℝ)
      (B := pb) hv_int_poly hwj_int
    rw [← hdisc_map, Algebra.smul_def, ← IsScalarTower.algebraMap_apply (Polynomial ℝ) (RatFunc ℝ) E,
      ← mul_assoc, ← map_mul] at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨Aj, hAj⟩ := hmem
    exact ⟨bj, Aj, hbj_ne, hbj_deg, hAj.symm⟩
  choose bPoly APoly hbPoly_ne hbPoly_deg hcoord_eq using hcoord_rep
  refine ⟨c_lin, d, ad, M_mon, disc_poly, bPoly, APoly, hd_pos, hM_deg_le, had_ne, had_deg,
    hM_mon_monic, hM_mon_deg, hM_mon_coeff_deg, rfl, hdisc_ne, hdisc_deg,
    fun j => ⟨hbPoly_ne j, hbPoly_deg j⟩, ?_, ?_⟩
  · intro P
    rw [← hv_def, heval₂_eq_aeval]
    constructor
    · intro hP0
      let Rem := P %ₘ M_mon
      have hdiv := Polynomial.modByMonic_add_div P M_mon
      have hRem_zero : Rem = 0 := by
        have hRem_root : Polynomial.aeval v Rem = 0 := by
          have h1 := congrArg (Polynomial.aeval v) hdiv
          rw [map_add, map_mul, hv_root_M_mon, zero_mul, add_zero, hP0] at h1
          exact h1
        have hRem_map_root : Polynomial.aeval v (Rem.map (algebraMap (Polynomial ℝ) (RatFunc ℝ))) = 0 := by
          rwa [Polynomial.aeval_map_algebraMap]
        have hmin_dvd : minpoly (RatFunc ℝ) v ∣ Rem.map (algebraMap (Polynomial ℝ) (RatFunc ℝ)) :=
          minpoly.dvd (RatFunc ℝ) v hRem_map_root
        by_contra hne
        have hmap_ne : Rem.map (algebraMap (Polynomial ℝ) (RatFunc ℝ)) ≠ 0 :=
          (Polynomial.map_ne_zero_iff (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ))).mpr hne
        have hdeg_ge := Polynomial.natDegree_le_of_dvd hmin_dvd hmap_ne
        have hmin_deg : (minpoly (RatFunc ℝ) v).natDegree = d := by
          have := IntermediateField.adjoin.finrank (K := RatFunc ℝ) (Algebra.IsIntegral.isIntegral v)
          rw [hv_top] at this
          have hpb_f : Module.finrank (RatFunc ℝ) E = d := by rw [← hpb_dim]; exact pb.finrank
          simpa [hpb_f] using this.symm
        have hRem_deg_lt : Rem.natDegree < d := by
          have hlt := Polynomial.degree_modByMonic_lt P hM_mon_monic
          rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hM_mon_monic.ne_zero,
            hM_mon_deg] at hlt
          exact WithBot.coe_lt_coe.mp hlt
        rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ)),
          hmin_deg] at hdeg_ge
        omega
      exact ⟨P /ₘ M_mon, by
        have h0 : P %ₘ M_mon = 0 := hRem_zero
        rw [h0, zero_add] at hdiv
        exact hdiv.symm⟩
    · rintro ⟨Q, rfl⟩
      rw [map_mul, hv_root_M_mon, zero_mul]
  · intro j
    rw [← hv_def, heval₂_eq_aeval, ← halg_poly]
    exact hcoord_eq j

private noncomputable def evalTV (P : Polynomial (Polynomial ℝ)) (t₀ v₀ : ℝ) : ℝ :=
  (P.map (Polynomial.evalRingHom t₀)).eval v₀

/-- Helper 1 for `realLocus_connected_cover`: any real root `(t₀, v₀)` of `M_mon` off the
bad locus `B(t₀) = 0` lifts via `APoly / (disc_poly * bPoly)` to a point in `C.realLocus`. -/
private lemma realLocus_pt_mem {r D : ℕ} (C : AffineCurve r D) (hconj : C.P = C.conj.P)
    (i₀ : Fin r) (c_lin : Fin r → ℝ) (ad : Polynomial ℝ) (M_mon : Polynomial (Polynomial ℝ))
    (disc_poly : Polynomial ℝ) (bPoly : Fin r → Polynomial ℝ) (APoly : Fin r → Polynomial (Polynomial ℝ))
    (hM_dvd_iff : ∀ P : Polynomial (Polynomial ℝ),
      P.eval₂ (Polynomial.aeval (C.toRealFunc (MvPolynomial.X i₀))).toRingHom
        (Polynomial.aeval (C.toRealFunc (MvPolynomial.X i₀)) ad *
          ∑ j : Fin r, algebraMap ℝ C.RealFuncField (c_lin j) * C.toRealFunc (MvPolynomial.X j)) = 0 ↔
        M_mon ∣ P)
    (hcoord_eq : ∀ j : Fin r,
      Polynomial.aeval (C.toRealFunc (MvPolynomial.X i₀)) (disc_poly * bPoly j) *
          C.toRealFunc (MvPolynomial.X j) =
        (APoly j).eval₂ (Polynomial.aeval (C.toRealFunc (MvPolynomial.X i₀))).toRingHom
          (Polynomial.aeval (C.toRealFunc (MvPolynomial.X i₀)) ad *
            ∑ j : Fin r, algebraMap ℝ C.RealFuncField (c_lin j) * C.toRealFunc (MvPolynomial.X j)))
    {t₀ v₀ : ℝ}
    (hdisc0 : disc_poly.eval t₀ ≠ 0) (hbj0 : ∀ j : Fin r, (bPoly j).eval t₀ ≠ 0)
    (hM0 : evalTV M_mon t₀ v₀ = 0) :
    (fun j : Fin r => evalTV (APoly j) t₀ v₀ / (disc_poly.eval t₀ * (bPoly j).eval t₀)) ∈ C.realLocus := by
  classical
  let t : C.RealFuncField := C.toRealFunc (MvPolynomial.X i₀)
  let xCoord : Fin r → C.RealFuncField := fun j => C.toRealFunc (MvPolynomial.X j)
  let v : C.RealFuncField :=
    Polynomial.aeval t ad * ∑ j : Fin r, algebraMap ℝ C.RealFuncField (c_lin j) * xCoord j
  let pt : Fin r → ℝ := fun j => evalTV (APoly j) t₀ v₀ / (disc_poly.eval t₀ * (bPoly j).eval t₀)
  have htoReal_C : ∀ c : ℝ, C.toRealFunc (MvPolynomial.C c) = algebraMap ℝ C.RealFuncField c := fun c => by
    change algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal (MvPolynomial.C c)) = _
    rw [IsScalarTower.algebraMap_apply ℝ C.RealCoordRing C.RealFuncField]; rfl
  have heval_prod_fin : ∀ (s : Finset (Fin r)) (f : Fin r → Polynomial ℝ),
      (∏ k ∈ s, f k).eval t₀ = ∏ k ∈ s, (f k).eval t₀ := fun s f => by
    simpa only [Polynomial.coe_evalRingHom] using map_prod (Polynomial.evalRingHom t₀) f s
  rw [C.realLocus_eq_zeroLocus_realIdeal hconj, MvPolynomial.mem_zeroLocus_iff]
  intro g hg
  let D_all : Polynomial ℝ := disc_poly * ∏ j : Fin r, bPoly j
  let numJ : Fin r → Polynomial (Polynomial ℝ) := fun j =>
    Polynomial.C (∏ k ∈ Finset.univ.erase j, bPoly k) * APoly j
  have hnumJ_eq : ∀ j : Fin r,
      Polynomial.aeval t D_all * xCoord j = (numJ j).eval₂ (Polynomial.aeval t).toRingHom v := by
    intro j
    have hD_split : D_all = (∏ k ∈ Finset.univ.erase j, bPoly k) * (disc_poly * bPoly j) := by
      dsimp [D_all]
      have hprod := (Finset.mul_prod_erase Finset.univ bPoly (Finset.mem_univ j)).symm
      rw [hprod]; ring
    rw [hD_split, map_mul, mul_assoc, hcoord_eq j]
    dsimp only [numJ]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rfl
  let m := g.totalDegree
  let G : Polynomial (Polynomial ℝ) :=
    ∑ e ∈ g.support, Polynomial.C (Polynomial.C (g.coeff e) * D_all ^ (m - ∑ j : Fin r, e j)) *
      ∏ j : Fin r, (numJ j) ^ e j
  have hG_root : G.eval₂ (Polynomial.aeval t).toRingHom v = 0 := by
    have hg_zero : MvPolynomial.aeval xCoord g = 0 := by
      have haeval_toReal : ∀ p : MvPolynomial (Fin r) ℝ, MvPolynomial.aeval xCoord p = C.toRealFunc p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c => simp [htoReal_C]
        | add a b ha hb =>
          rw [map_add, ha, hb]
          change C.toRealFunc a + C.toRealFunc b =
            algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal (a + b))
          rw [RingHom.map_add, RingHom.map_add]; rfl
        | mul_X a j ha =>
          rw [map_mul, MvPolynomial.aeval_X, ha]
          change C.toRealFunc a * xCoord j =
            algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal (a * MvPolynomial.X j))
          rw [map_mul, map_mul]; rfl
      rw [haeval_toReal g, AffineCurve.toRealFunc, Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]
    have hmul : Polynomial.aeval t (D_all ^ m) * MvPolynomial.aeval xCoord g = 0 := by
      rw [hg_zero, mul_zero]
    rw [← hmul, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    simp only [G, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine Finset.sum_congr rfl fun e he => ?_
    have hsum_le : ∑ j : Fin r, e j ≤ m := by
      have := MvPolynomial.le_totalDegree he
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    have hsplit_pow : Polynomial.aeval t (D_all ^ m) =
        Polynomial.aeval t (D_all ^ (m - ∑ j : Fin r, e j)) *
        ∏ j : Fin r, (Polynomial.aeval t D_all) ^ e j := by
      rw [Finset.prod_pow_eq_pow_sum, ← map_pow, ← map_mul, ← pow_add, Nat.sub_add_cancel hsum_le]
    rw [hsplit_pow, map_mul, Polynomial.aeval_C]
    have hprod_eq : (∏ j : Fin r, (Polynomial.aeval t D_all) ^ e j) *
        (∏ j : Fin r, xCoord j ^ e j) =
        ∏ j : Fin r, (numJ j).eval₂ (Polynomial.aeval t).toRingHom v ^ e j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← mul_pow, hnumJ_eq j]
    simp only [AlgHom.toRingHom_eq_coe] at hprod_eq
    rw [← hprod_eq]; ring
  obtain ⟨Q_div, hQ_div⟩ := (hM_dvd_iff G).mp hG_root
  have hG_eval0 : evalTV G t₀ v₀ = 0 := by
    simp only [evalTV, hQ_div, Polynomial.map_mul, Polynomial.eval_mul]
    rw [show (M_mon.map (Polynomial.evalRingHom t₀)).eval v₀ = 0 from hM0, zero_mul]
  have hD_all0 : D_all.eval t₀ ≠ 0 := by
    simp only [D_all, Polynomial.eval_mul, heval_prod_fin]
    exact mul_ne_zero hdisc0 (Finset.prod_ne_zero_iff.mpr fun j _ => hbj0 j)
  have hnumJ_eval : ∀ j : Fin r, evalTV (numJ j) t₀ v₀ = D_all.eval t₀ * pt j := by
    intro j
    have hD_split : D_all.eval t₀ = (∏ k ∈ Finset.univ.erase j, (bPoly k).eval t₀) *
        (disc_poly.eval t₀ * (bPoly j).eval t₀) := by
      simp only [D_all, Polynomial.eval_mul, heval_prod_fin]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => (bPoly k).eval t₀) (Finset.mem_univ j)]
      ring
    simp only [evalTV, numJ, pt, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.coe_evalRingHom, heval_prod_fin]
    rw [hD_split]
    have hbj := hbj0 j
    field_simp [hdisc0, hbj]
  have hG_eq_eval : evalTV G t₀ v₀ = (D_all.eval t₀) ^ m * MvPolynomial.aeval pt g := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    have heval_prod_real : ∀ (s : Finset (Fin r)) (f : Fin r → Polynomial ℝ),
        (∏ j ∈ s, f j).eval v₀ = ∏ j ∈ s, (f j).eval v₀ := fun s f => by
      simpa only [Polynomial.coe_evalRingHom] using map_prod (Polynomial.evalRingHom v₀) f s
    simp only [evalTV, G, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_prod, Polynomial.map_pow, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, heval_prod_real, Polynomial.eval_pow, Polynomial.coe_evalRingHom]
    refine Finset.sum_congr rfl fun e he => ?_
    have hsum_le : ∑ j : Fin r, e j ≤ m := by
      have := MvPolynomial.le_totalDegree he
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    have hpow_split : (D_all.eval t₀) ^ m = (D_all.eval t₀) ^ (m - ∑ j : Fin r, e j) *
        ∏ j : Fin r, (D_all.eval t₀) ^ e j := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hsum_le]
    rw [hpow_split]
    have hprod_eq : (∏ j : Fin r, (D_all.eval t₀) ^ e j) * (∏ j : Fin r, (pt j) ^ e j) =
        ∏ j : Fin r, (evalTV (numJ j) t₀ v₀) ^ e j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by rw [← mul_pow, hnumJ_eval j]
    simp only [evalTV] at hprod_eq
    have hcomm_eq : g.coeff e * D_all.eval t₀ ^ (m - ∑ j : Fin r, e j) *
        ∏ j : Fin r, ((numJ j).map (Polynomial.evalRingHom t₀)).eval v₀ ^ e j =
        D_all.eval t₀ ^ (m - ∑ j : Fin r, e j) * (∏ j : Fin r, D_all.eval t₀ ^ e j) *
        (g.coeff e * ∏ j : Fin r, pt j ^ e j) := by
      rw [← hprod_eq]; ring
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hcomm_eq
  rw [hG_eq_eval] at hG_eval0
  exact (mul_eq_zero.mp hG_eval0).resolve_left (pow_ne_zero m hD_all0)

/-- Helper 2 for `realLocus_connected_cover`: every point `x ∈ C.realLocus` off the bad locus
`disc_poly(x i₀) * bPoly_j(x i₀) = 0` arises from a real root `v₀` of `M_mon(x i₀, V)`. -/
private lemma realLocus_pt_surj {r D : ℕ} (C : AffineCurve r D) (hconj : C.P = C.conj.P)
    (i₀ : Fin r) (c_lin : Fin r → ℝ) (ad : Polynomial ℝ) (M_mon : Polynomial (Polynomial ℝ))
    (disc_poly : Polynomial ℝ) (bPoly : Fin r → Polynomial ℝ) (APoly : Fin r → Polynomial (Polynomial ℝ))
    (hM_v0 : M_mon.eval₂ (Polynomial.aeval (C.toRealFunc (MvPolynomial.X i₀))).toRingHom
      (Polynomial.aeval (C.toRealFunc (MvPolynomial.X i₀)) ad *
        ∑ j : Fin r, algebraMap ℝ C.RealFuncField (c_lin j) * C.toRealFunc (MvPolynomial.X j)) = 0)
    (hcoord_eq : ∀ j : Fin r,
      Polynomial.aeval (C.toRealFunc (MvPolynomial.X i₀)) (disc_poly * bPoly j) *
          C.toRealFunc (MvPolynomial.X j) =
        (APoly j).eval₂ (Polynomial.aeval (C.toRealFunc (MvPolynomial.X i₀))).toRingHom
          (Polynomial.aeval (C.toRealFunc (MvPolynomial.X i₀)) ad *
            ∑ j : Fin r, algebraMap ℝ C.RealFuncField (c_lin j) * C.toRealFunc (MvPolynomial.X j)))
    {x : Fin r → ℝ} (hx : x ∈ C.realLocus)
    (hdisc0 : disc_poly.eval (x i₀) ≠ 0) (hbj0 : ∀ j : Fin r, (bPoly j).eval (x i₀) ≠ 0) :
    ∃ v₀ : ℝ, evalTV M_mon (x i₀) v₀ = 0 ∧
      (fun j : Fin r => evalTV (APoly j) (x i₀) v₀ / (disc_poly.eval (x i₀) * (bPoly j).eval (x i₀))) = x := by
  let t : C.RealFuncField := C.toRealFunc (MvPolynomial.X i₀)
  let xCoord : Fin r → C.RealFuncField := fun j => C.toRealFunc (MvPolynomial.X j)
  let uPoly : MvPolynomial (Fin r) ℝ := ∑ j : Fin r, MvPolynomial.C (c_lin j) * MvPolynomial.X j
  let u : C.RealFuncField := ∑ j : Fin r, algebraMap ℝ C.RealFuncField (c_lin j) * xCoord j
  let v : C.RealFuncField := Polynomial.aeval t ad * u
  have hx_real : x ∈ MvPolynomial.zeroLocus ℝ C.realIdeal := by
    rwa [← C.realLocus_eq_zeroLocus_realIdeal hconj]
  have htoReal_C : ∀ c : ℝ, C.toRealFunc (MvPolynomial.C c) = algebraMap ℝ C.RealFuncField c := fun c => by
    change algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal (MvPolynomial.C c)) = _
    rw [IsScalarTower.algebraMap_apply ℝ C.RealCoordRing C.RealFuncField]; rfl
  have htoReal_add : ∀ p q : MvPolynomial (Fin r) ℝ,
      C.toRealFunc (p + q) = C.toRealFunc p + C.toRealFunc q := fun p q => by
    change algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal (p + q)) = _
    rw [RingHom.map_add, RingHom.map_add]; rfl
  have htoReal_sub : ∀ p q : MvPolynomial (Fin r) ℝ,
      C.toRealFunc (p - q) = C.toRealFunc p - C.toRealFunc q := fun p q => by
    change algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal (p - q)) = _
    rw [map_sub, map_sub]; rfl
  have htoReal_mul : ∀ p q : MvPolynomial (Fin r) ℝ,
      C.toRealFunc (p * q) = C.toRealFunc p * C.toRealFunc q := fun p q => by
    change algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal (p * q)) = _
    rw [map_mul, map_mul]; rfl
  have htoReal_pow : ∀ (p : MvPolynomial (Fin r) ℝ) (n : ℕ),
      C.toRealFunc (p ^ n) = C.toRealFunc p ^ n := fun p n => by
    change algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal (p ^ n)) = _
    rw [map_pow, map_pow]; rfl
  have hu_eq : C.toRealFunc uPoly = u := by
    simp only [uPoly, u, AffineCurve.toRealFunc]
    rw [map_sum (Ideal.Quotient.mk C.realIdeal), map_sum (algebraMap C.RealCoordRing C.RealFuncField)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RingHom.map_mul, RingHom.map_mul, ← AffineCurve.toRealFunc, htoReal_C]; rfl
  have hev_poly : ∀ q : Polynomial ℝ,
      MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial (Fin r) ℝ) q) = q.eval (x i₀) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | monomial n a => simp [Polynomial.aeval_monomial, map_mul, map_pow]
  have htoReal_poly : ∀ q : Polynomial ℝ,
      C.toRealFunc (Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial (Fin r) ℝ) q) =
        Polynomial.aeval t q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ => rw [map_add, map_add, htoReal_add, hq₁, hq₂]
    | monomial m c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        MvPolynomial.algebraMap_eq, htoReal_mul, htoReal_C, htoReal_pow]
  let vPoly : MvPolynomial (Fin r) ℝ :=
    (Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial (Fin r) ℝ) ad) * uPoly
  let v₀ : ℝ := MvPolynomial.eval x vPoly
  have hv_eq_vPoly : C.toRealFunc vPoly = v := by
    dsimp only [vPoly, v]; rw [htoReal_mul, htoReal_poly, hu_eq]
  have htoReal_eval₂ : ∀ (P : Polynomial (Polynomial ℝ)) (yPoly : MvPolynomial (Fin r) ℝ),
      C.toRealFunc (P.eval₂ ((Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial (Fin r) ℝ)).toRingHom) yPoly) =
        P.eval₂ (Polynomial.aeval t).toRingHom (C.toRealFunc yPoly) := by
    intro P yPoly
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [Polynomial.eval₂_add, Polynomial.eval₂_add, htoReal_add, h₁, h₂]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, htoReal_mul, htoReal_pow]
      congr 1
      exact htoReal_poly a
  have hev_eval₂ : ∀ (P : Polynomial (Polynomial ℝ)) (yPoly : MvPolynomial (Fin r) ℝ),
      MvPolynomial.eval x (P.eval₂ ((Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial (Fin r) ℝ)).toRingHom) yPoly) =
        evalTV P (x i₀) (MvPolynomial.eval x yPoly) := by
    intro P yPoly
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [Polynomial.eval₂_add, map_add, h₁, h₂]
      simp [evalTV]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, map_mul, map_pow]
      simp only [evalTV, Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.coe_evalRingHom]
      congr 1
      exact hev_poly a
  refine ⟨v₀, ?_, ?_⟩
  · let liftM := M_mon.eval₂ ((Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial (Fin r) ℝ)).toRingHom) vPoly
    have hlift_mem : liftM ∈ C.realIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply IsFractionRing.injective C.RealCoordRing C.RealFuncField
      rw [map_zero]
      change C.toRealFunc liftM = 0
      dsimp only [liftM]
      rw [htoReal_eval₂, hv_eq_vPoly]
      exact hM_v0
    have hev0 : MvPolynomial.eval x liftM = 0 :=
      (MvPolynomial.mem_zeroLocus_iff (K := ℝ)).mp hx_real liftM hlift_mem
    exact (hev_eval₂ M_mon vPoly).symm.trans hev0
  · ext j
    have hdiff_zero : (APoly j).eval₂ (Polynomial.aeval t).toRingHom v -
        Polynomial.aeval t (disc_poly * bPoly j) * xCoord j = 0 := by
      rw [hcoord_eq j, sub_self]
    let liftDiff : MvPolynomial (Fin r) ℝ :=
      (APoly j).eval₂ ((Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial (Fin r) ℝ)).toRingHom) vPoly -
      Polynomial.aeval (MvPolynomial.X i₀ : MvPolynomial (Fin r) ℝ) (disc_poly * bPoly j) * MvPolynomial.X j
    have hmem : liftDiff ∈ C.realIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply IsFractionRing.injective C.RealCoordRing C.RealFuncField
      rw [map_zero]
      change C.toRealFunc liftDiff = 0
      dsimp only [liftDiff]
      rw [htoReal_sub, htoReal_eval₂, hv_eq_vPoly, htoReal_mul, htoReal_poly]
      exact hdiff_zero
    have hev0 : MvPolynomial.eval x liftDiff = 0 :=
      (MvPolynomial.mem_zeroLocus_iff (K := ℝ)).mp hx_real liftDiff hmem
    have hev_expand : MvPolynomial.eval x liftDiff =
        evalTV (APoly j) (x i₀) v₀ - (disc_poly.eval (x i₀) * (bPoly j).eval (x i₀)) * x j := by
      dsimp only [liftDiff]
      rw [map_sub, map_mul, hev_eval₂, hev_poly, Polynomial.eval_mul, MvPolynomial.eval_X]
    rw [hev_expand] at hev0
    have hden_ne : disc_poly.eval (x i₀) * (bPoly j).eval (x i₀) ≠ 0 := mul_ne_zero hdisc0 (hbj0 j)
    rw [div_eq_iff hden_ne]
    linarith

/-- Upper bound on the number of preconnected subsets needed to cover `C.realLocus`. -/
def realCurveCoverBound (r D : ℕ) : ℕ :=
  max (2 * D ^ 2 + 2 * D) (D * (2 * (D + D ^ 4 + r * D) + 1)) + 1

/-- **Real Curve Connected Cover (§7):**
For any irreducible complex affine curve `C : AffineCurve r D`, its real locus `C.realLocus ⊆ ℝ^r`
is covered by at most `realCurveCoverBound r D` preconnected subsets of `C.realLocus`. -/
theorem realLocus_connected_cover {r D : ℕ} (C : AffineCurve r D) :
    ∃ (K : ℕ) (_ : K ≤ realCurveCoverBound r D) (U : Fin K → Set (Fin r → ℝ)),
      (∀ k, U k ⊆ C.realLocus) ∧
      (∀ k, IsPreconnected (U k)) ∧
      C.realLocus ⊆ ⋃ k : Fin K, U k := by
  classical
  by_cases hconj : C.P = C.conj.P
  · -- Case B (`C.P = C.conj.P`): real algebraic curve `P_ℝ ⊆ ℝ[X_0, ..., X_{r-1}]`.
    by_cases hnc_exists : ∃ i₀ : Fin r, ∀ c : ℝ,
        Ideal.Quotient.mk C.realIdeal (MvPolynomial.X i₀) ≠
          Ideal.Quotient.mk C.realIdeal (MvPolynomial.C c)
    · obtain ⟨i₀, hi₀_nc⟩ := hnc_exists
      have hi₀_deg : (MvPolynomial.X i₀ : MvPolynomial (Fin r) ℝ).totalDegree ≤ 1 := by
        simp [MvPolynomial.totalDegree_X]
      obtain ⟨ht_trans, hfin_t, hrank_t⟩ := C.realFuncField_finrank_le hconj (MvPolynomial.X i₀) hi₀_deg hi₀_nc
      let t : C.RealFuncField := C.toRealFunc (MvPolynomial.X i₀)
      let xCoord : Fin r → C.RealFuncField := fun j => C.toRealFunc (MvPolynomial.X j)
      have htoReal_C : ∀ c : ℝ, C.toRealFunc (MvPolynomial.C c) = algebraMap ℝ C.RealFuncField c := fun c => by
        change algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal (MvPolynomial.C c)) = _
        rw [IsScalarTower.algebraMap_apply ℝ C.RealCoordRing C.RealFuncField]
        rfl
      have hgen_R : IntermediateField.adjoin ℝ (Set.range xCoord) = ⊤ := by
        refine eq_top_iff.mpr fun z _ => ?_
        obtain ⟨num, den, _, rfl⟩ := IsFractionRing.div_surjective (A := C.RealCoordRing) z
        have hmem_coord : ∀ y : C.RealCoordRing,
            algebraMap C.RealCoordRing C.RealFuncField y ∈
              IntermediateField.adjoin ℝ (Set.range xCoord) := by
          intro y
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
          induction f using MvPolynomial.induction_on with
          | C c =>
            change C.toRealFunc (MvPolynomial.C c) ∈ _
            rw [htoReal_C]
            exact IntermediateField.algebraMap_mem _ _
          | add p q hp hq =>
            change algebraMap C.RealCoordRing C.RealFuncField
              (Ideal.Quotient.mk C.realIdeal p + Ideal.Quotient.mk C.realIdeal q) ∈ _
            rw [RingHom.map_add]; exact add_mem hp hq
          | mul_X p j hp =>
            change algebraMap C.RealCoordRing C.RealFuncField
              (Ideal.Quotient.mk C.realIdeal p * Ideal.Quotient.mk C.realIdeal (MvPolynomial.X j)) ∈ _
            rw [map_mul]
            exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
        exact div_mem (hmem_coord num) (hmem_coord den)
      have hdichot : ∀ c : Fin r → ℝ,
          (∃ a : ℝ, (∑ j : Fin r, algebraMap ℝ C.RealFuncField (c j) * xCoord j) =
              algebraMap ℝ C.RealFuncField a) ∨
          ((∀ p : Polynomial ℝ, p ≠ 0 →
              Polynomial.aeval (∑ j : Fin r, algebraMap ℝ C.RealFuncField (c j) * xCoord j) p ≠ 0) ∧
            Module.Finite (IntermediateField.adjoin ℝ
              ({∑ j : Fin r, algebraMap ℝ C.RealFuncField (c j) * xCoord j} : Set C.RealFuncField)) C.RealFuncField ∧
            Module.finrank (IntermediateField.adjoin ℝ
              ({∑ j : Fin r, algebraMap ℝ C.RealFuncField (c j) * xCoord j} : Set C.RealFuncField)) C.RealFuncField ≤ D) := by
        intro c
        let f : MvPolynomial (Fin r) ℝ := ∑ j : Fin r, MvPolynomial.C (c j) * MvPolynomial.X j
        have hf_eq : C.toRealFunc f = ∑ j : Fin r, algebraMap ℝ C.RealFuncField (c j) * xCoord j := by
          have hsum_toReal : ∀ (s : Finset (Fin r)) (g : Fin r → MvPolynomial (Fin r) ℝ),
              C.toRealFunc (∑ j ∈ s, g j) = ∑ j ∈ s, C.toRealFunc (g j) := fun s g => by
            induction s using Finset.cons_induction with
            | empty => change algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal 0) = 0; rw [RingHom.map_zero, RingHom.map_zero]
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons]
              change algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal (g a + ∑ x ∈ s, g x)) = _
              rw [RingHom.map_add, RingHom.map_add, ← ih]; rfl
          dsimp only [f]
          rw [hsum_toReal]
          refine Finset.sum_congr rfl fun j _ => ?_
          change algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal (MvPolynomial.C (c j) * MvPolynomial.X j)) = _
          rw [RingHom.map_mul, RingHom.map_mul]
          change C.toRealFunc (MvPolynomial.C (c j)) * xCoord j = _
          rw [htoReal_C]
        have hf_deg : f.totalDegree ≤ 1 := by
          refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          simp [MvPolynomial.totalDegree_X]
        rw [← hf_eq]
        by_cases hconst : ∃ a : ℝ, Ideal.Quotient.mk C.realIdeal f =
            Ideal.Quotient.mk C.realIdeal (MvPolynomial.C a)
        · obtain ⟨a, ha⟩ := hconst
          exact Or.inl ⟨a, by
            change algebraMap C.RealCoordRing C.RealFuncField (Ideal.Quotient.mk C.realIdeal f) = _
            rw [ha]; exact htoReal_C a⟩
        · push Not at hconst
          exact Or.inr (C.realFuncField_finrank_le hconj f hf_deg hconst)
      obtain ⟨c_lin, d, ad, M_mon, disc_poly, bPoly, APoly, _hd_pos, hM_deg_le, had_ne, had_deg,
        hM_mon_monic, hM_mon_deg, _hM_mon_coeff_deg, hdisc_eq, hdisc_ne, hdisc_deg, hbPoly_prop,
        hM_dvd_iff, hcoord_eq⟩ :=
        exists_monic_discr_coord_rep C.D_pos t xCoord ht_trans hfin_t hrank_t hgen_R hdichot
      have hbPoly_ne : ∀ j, bPoly j ≠ 0 := fun j => (hbPoly_prop j).1
      have hbPoly_deg : ∀ j, (bPoly j).natDegree ≤ D := fun j => (hbPoly_prop j).2
      let B : Polynomial ℝ := ad * disc_poly * ∏ j : Fin r, bPoly j
      have hB_ne : B ≠ 0 := mul_ne_zero (mul_ne_zero had_ne hdisc_ne)
        (Finset.prod_ne_zero_iff.mpr fun j _ => hbPoly_ne j)
      have hB_deg : B.natDegree ≤ D + D ^ 4 + r * D := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h1 : (ad * disc_poly).natDegree ≤ D + D ^ 4 :=
          le_trans Polynomial.natDegree_mul_le (Nat.add_le_add had_deg hdisc_deg)
        have h2 : (∏ j : Fin r, bPoly j).natDegree ≤ r * D := by
          refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
          calc ∑ j : Fin r, (bPoly j).natDegree ≤ ∑ _j : Fin r, D := Finset.sum_le_sum fun j _ => hbPoly_deg j
            _ = r * D := by simp
        omega
      have hB_nz_factors : ∀ t₀ : ℝ, B.eval t₀ ≠ 0 →
          disc_poly.eval t₀ ≠ 0 ∧ ∀ j : Fin r, (bPoly j).eval t₀ ≠ 0 := fun t₀ hB0 => by
        have hprod_eval : (∏ k : Fin r, bPoly k).eval t₀ = ∏ k : Fin r, (bPoly k).eval t₀ := by
          simpa only [Polynomial.coe_evalRingHom] using map_prod (Polynomial.evalRingHom t₀) bPoly Finset.univ
        refine ⟨fun h => hB0 (by simp [B, h]), fun j h => hB0 ?_⟩
        have h0 : ∏ k : Fin r, (bPoly k).eval t₀ = 0 :=
          Finset.prod_eq_zero (f := fun k => (bPoly k).eval t₀) (Finset.mem_univ j) h
        simp [B, hprod_eval, h0]
      let pt : ℝ → ℝ → (Fin r → ℝ) := fun t₀ v₀ j =>
        evalTV (APoly j) t₀ v₀ / (disc_poly.eval t₀ * (bPoly j).eval t₀)
      have hpt_mem : ∀ t₀ v₀ : ℝ, B.eval t₀ ≠ 0 → evalTV M_mon t₀ v₀ = 0 →
          pt t₀ v₀ ∈ C.realLocus := fun t₀ v₀ hB0 hM0 =>
        realLocus_pt_mem C hconj i₀ c_lin ad M_mon disc_poly bPoly APoly hM_dvd_iff hcoord_eq
          (hB_nz_factors t₀ hB0).1 (hB_nz_factors t₀ hB0).2 hM0
      have hreal_pt_eq : ∀ x ∈ C.realLocus, B.eval (x i₀) ≠ 0 →
          ∃ v₀ : ℝ, evalTV M_mon (x i₀) v₀ = 0 ∧ pt (x i₀) v₀ = x := fun x hx hB0 =>
        realLocus_pt_surj C hconj i₀ c_lin ad M_mon disc_poly bPoly APoly
          ((hM_dvd_iff M_mon).mpr dvd_rfl) hcoord_eq hx
          (hB_nz_factors (x i₀) hB0).1 (hB_nz_factors (x i₀) hB0).2
      -- Now split `ℝ` at the real roots `S_crit = B.roots.toFinset`!
      let S_crit : Finset ℝ := B.roots.toFinset
      have hScrit_card : S_crit.card ≤ D + D ^ 4 + r * D :=
        le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' B) hB_deg)
      -- 1) Points over `S_crit`: at most `D * S_crit.card` points!
      have hcrit_fin : ∀ c ∈ S_crit,
          ∃ F : Finset (Fin r → ℝ), F.card ≤ D ∧
            ∀ x ∈ C.realLocus, x i₀ = c → x ∈ F := by
        intro c _
        have hnc_c : MvPolynomial.X i₀ - MvPolynomial.C (c : ℂ) ∉ C.P := by
          intro hmem
          have hre := (C.re_im_mem_realIdeal hconj hmem).1
          have hre_eq : reMvPoly (MvPolynomial.X i₀ - MvPolynomial.C (c : ℂ)) =
              MvPolynomial.X i₀ - MvPolynomial.C c := by
            have hd : (MvPolynomial.X i₀ - MvPolynomial.C (c : ℂ) : MvPolynomial (Fin r) ℂ) =
                MvPolynomial.map Complex.ofRealHom (MvPolynomial.X i₀ - MvPolynomial.C c) +
                MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom 0 := by
              simp [map_sub, MvPolynomial.map_X, MvPolynomial.map_C]
            rw [hd]
            exact (reMvPoly_ofReal_add_I _ _).1
          rw [hre_eq] at hre
          exact hi₀_nc c (Ideal.Quotient.eq.mpr hre)
        have hdeg_lin : (MvPolynomial.X i₀ - MvPolynomial.C (c : ℂ) : MvPolynomial (Fin r) ℂ).totalDegree ≤ 1 := by
          refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
          simp [MvPolynomial.totalDegree_X]
        have hbound_c : ∀ F : Finset (Fin r → ℝ), (∀ x ∈ F, x ∈ C.realLocus ∧ x i₀ = c) → F.card ≤ D := by
          intro F hF
          by_contra hgt; push Not at hgt
          let toC : (Fin r → ℝ) → (Fin r → ℂ) := fun x a => (x a : ℂ)
          have htoC_inj : Function.Injective toC := fun x y h => funext fun a =>
            Complex.ofReal_injective (congrFun h a)
          have hmemP := C.vanish_of_card_gt (MvPolynomial.X i₀ - MvPolynomial.C (c : ℂ)) (F.image toC)
            (fun y hy => by
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
              refine ⟨(hF x hx).1, ?_⟩
              simp [toC, (hF x hx).2])
            (by
              rw [Finset.card_image_of_injective F htoC_inj]
              calc _ ≤ 1 * D := Nat.mul_le_mul_right D hdeg_lin
                _ = D := one_mul D
                _ < F.card := hgt)
          exact hnc_c hmemP
        let Fiber : Set (Fin r → ℝ) := {x | x ∈ C.realLocus ∧ x i₀ = c}
        have hfin : Fiber.Finite := by
          by_contra hinf
          obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (D + 1)
          have := hbound_c F fun x hx => hF_sub hx
          omega
        exact ⟨hfin.toFinset, hbound_c hfin.toFinset (fun x hx => hfin.mem_toFinset.mp hx),
          fun x hx1 hx2 => hfin.mem_toFinset.mpr ⟨hx1, hx2⟩⟩
      choose Fcrit hFcrit_card hFcrit_mem using fun c : S_crit => hcrit_fin c.1 c.2
      let allCrit : Finset (Fin r → ℝ) := Finset.univ.biUnion Fcrit
      have hallCrit_card : allCrit.card ≤ D * S_crit.card := by
        calc
          allCrit.card ≤ ∑ c : S_crit, (Fcrit c).card := Finset.card_biUnion_le
          _ ≤ ∑ _c : S_crit, D := Finset.sum_le_sum fun c _ => hFcrit_card c
          _ = D * S_crit.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
      -- 2) Open intervals `I_α` complementing `S_crit`, and `≤ D` continuous root branches on each!
      obtain ⟨I_int, hI_prop, hI_cover⟩ := compl_finset_real_eq_union_open_intervals S_crit
      have hbranch : ∀ α : Fin (S_crit.card + 1),
          ∃ (k : ℕ) (_ : k ≤ D) (U : Fin k → Set (Fin r → ℝ)),
            (∀ m, U m ⊆ C.realLocus ∧ IsPreconnected (U m)) ∧
            (∀ x ∈ C.realLocus, x i₀ ∈ I_int α → ∃ m, x ∈ U m) := by
        intro α
        let c_fun : Fin d → ℝ → ℝ := fun j t₀ => (M_mon.coeff j.1).eval t₀
        have hc_cont : ∀ j, Continuous (c_fun j) := fun j => Polynomial.continuous _
        have hP_eq : ∀ t₀ : ℝ,
            Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c_fun j t₀) * Polynomial.X ^ j.1 =
              M_mon.map (Polynomial.evalRingHom t₀) := by
          intro t₀
          ext k
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
            Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_map, Polynomial.coe_evalRingHom, c_fun]
          by_cases hk : k < d
          · rw [if_neg hk.ne, zero_add, Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
            · simp
            · intro j _ hjk
              rw [if_neg (fun h => hjk (Fin.ext h.symm))]
            · intro h; exact absurd (Finset.mem_univ _) h
          · by_cases hkd : k = d
            · rw [if_pos hkd, show M_mon.coeff k = 1 by
                rw [hkd, ← hM_mon_deg]; exact hM_mon_monic.coeff_natDegree,
                Polynomial.eval_one]
              have hzero : ∑ j : Fin d, (if k = j.1 then (M_mon.coeff j.1).eval t₀ else 0) = 0 :=
                Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; omega)
              rw [hzero, add_zero]
            · rw [if_neg hkd, zero_add]
              have h0 : M_mon.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [h0, Polynomial.eval_zero]
              exact Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; omega)
        have hsimple_α : ∀ t₀ ∈ I_int α, ∀ v₀ : ℝ,
            ¬((polyFam c_fun t₀).eval v₀ = 0 ∧ (polyFam c_fun t₀).derivative.eval v₀ = 0) := by
          intro t₀ ht₀ v₀ ⟨hr, hd_ev⟩
          have hB0 : B.eval t₀ ≠ 0 := fun h =>
            (hI_prop α).2.2 t₀ ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hB_ne).mpr h))
          have hdisc0 : disc_poly.eval t₀ ≠ 0 := fun h => hB0 (by simp [B, h])
          change (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c_fun j t₀) * Polynomial.X ^ j.1).eval v₀ = 0 at hr
          change (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c_fun j t₀) * Polynomial.X ^ j.1).derivative.eval v₀ = 0 at hd_ev
          rw [hP_eq t₀] at hr hd_ev
          have h0 := polyDiscr_eq_zero_of_multiple_root (hM_mon_monic.map _)
            (by rw [hM_mon_monic.natDegree_map, hM_mon_deg]) hr hd_ev
          rw [← map_polyDiscr (Polynomial.evalRingHom t₀) d M_mon, ← hdisc_eq] at h0
          exact hdisc0 h0
        obtain ⟨k, hk_le_d, r_fn, hr_cont, hr_root, hr_all⟩ :=
          real_roots_continuous_of_simple c_fun hc_cont (I_int α) (hI_prop α).1 (hI_prop α).2.1 hsimple_α
        let U : Fin k → Set (Fin r → ℝ) := fun m => (fun t₀ => pt t₀ (r_fn m t₀)) '' (I_int α)
        refine ⟨k, le_trans hk_le_d hM_deg_le, U, fun m => ⟨?_, ?_⟩, ?_⟩
        · rintro _ ⟨t₀, ht₀, rfl⟩
          have hB0 : B.eval t₀ ≠ 0 := fun h =>
            (hI_prop α).2.2 t₀ ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hB_ne).mpr h))
          have hM0 : evalTV M_mon t₀ (r_fn m t₀) = 0 := by
            dsimp [evalTV]; rw [← hP_eq t₀]; exact hr_root t₀ ht₀ m
          exact hpt_mem t₀ (r_fn m t₀) hB0 hM0
        · refine (hI_prop α).2.1.image (fun t₀ => pt t₀ (r_fn m t₀)) ?_
          refine continuousOn_pi.mpr fun j => ?_
          have hnum_cont : ContinuousOn (fun t₀ => evalTV (APoly j) t₀ (r_fn m t₀)) (I_int α) := by
            have hev_eq : ∀ t₀, evalTV (APoly j) t₀ (r_fn m t₀) =
                ∑ k ∈ Finset.range ((APoly j).natDegree + 1),
                  ((APoly j).coeff k).eval t₀ * (r_fn m t₀) ^ k := fun t₀ => by
              dsimp [evalTV]
              rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
                (Nat.lt_succ_self _))]
              refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.coeff_map]
            simp_rw [hev_eq]
            refine continuousOn_finsetSum _ fun k _ => ?_
            exact (Polynomial.continuous _).continuousOn.mul ((hr_cont m).pow k)
          have hden_cont : ContinuousOn (fun t₀ => disc_poly.eval t₀ * (bPoly j).eval t₀) (I_int α) :=
            ((Polynomial.continuous _).mul (Polynomial.continuous _)).continuousOn
          refine hnum_cont.div hden_cont fun t₀ ht₀ => ?_
          have hB0 : B.eval t₀ ≠ 0 := fun h =>
            (hI_prop α).2.2 t₀ ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hB_ne).mpr h))
          exact mul_ne_zero (hB_nz_factors t₀ hB0).1 ((hB_nz_factors t₀ hB0).2 j)
        · intro x hx hxI
          have hB0 : B.eval (x i₀) ≠ 0 := fun h =>
            (hI_prop α).2.2 (x i₀) hxI (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hB_ne).mpr h))
          obtain ⟨v₀, hv₀_root, hpt_eq⟩ := hreal_pt_eq x hx hB0
          have hv₀_P : (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c_fun j (x i₀)) * Polynomial.X ^ j.1).eval v₀ = 0 := by
            rw [hP_eq]; exact hv₀_root
          obtain ⟨m, hm⟩ := hr_all (x i₀) hxI v₀ hv₀_P
          exact ⟨m, x i₀, hxI, by dsimp only; rw [hm, hpt_eq]⟩
      choose kα hkα_le Uα hUα_prop hUα_cov using hbranch
      -- Combine singleton sets `{x}` for `x ∈ allCrit ∩ C.realLocus` with `(α, m) ↦ Uα α m`!
      let critPts := allCrit.filter fun x => x ∈ C.realLocus
      let Idx := critPts ⊕ (Σ α : Fin (S_crit.card + 1), Fin (kα α))
      let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
      let Ufam : Fin (Fintype.card Idx) → Set (Fin r → ℝ) := fun idx =>
        match eIdx idx with
        | Sum.inl x => {x.1}
        | Sum.inr ⟨α, m⟩ => Uα α m
      have hcard_Idx : Fintype.card Idx ≤ realCurveCoverBound r D := by
        have h1 : critPts.card ≤ D * S_crit.card :=
          le_trans (Finset.card_filter_le _ _) hallCrit_card
        have h2 : Fintype.card (Σ α : Fin (S_crit.card + 1), Fin (kα α)) ≤ D * (S_crit.card + 1) := by
          rw [Fintype.card_sigma]
          calc
            ∑ α : Fin (S_crit.card + 1), Fintype.card (Fin (kα α))
                = ∑ α : Fin (S_crit.card + 1), kα α := Finset.sum_congr rfl fun _ _ => Fintype.card_fin _
            _ ≤ ∑ _α : Fin (S_crit.card + 1), D := Finset.sum_le_sum fun α _ => hkα_le α
            _ = D * (S_crit.card + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        rw [Fintype.card_sum, Fintype.card_coe]
        have h3 : D * S_crit.card + D * (S_crit.card + 1) = D * (2 * S_crit.card + 1) := by ring
        have h4 : D * (2 * S_crit.card + 1) ≤ D * (2 * (D + D ^ 4 + r * D) + 1) := by gcongr
        unfold realCurveCoverBound
        have := le_max_right (2 * D ^ 2 + 2 * D) (D * (2 * (D + D ^ 4 + r * D) + 1))
        omega
      refine ⟨Fintype.card Idx, hcard_Idx, Ufam, ?_, ?_, ?_⟩
      · intro idx
        dsimp only [Ufam]
        cases h : eIdx idx with
        | inl x =>
          rintro _ rfl
          exact (Finset.mem_filter.mp x.2).2
        | inr p => exact (hUα_prop p.1 p.2).1
      · intro idx
        dsimp only [Ufam]
        cases h : eIdx idx with
        | inl x => exact isPreconnected_singleton
        | inr p => exact (hUα_prop p.1 p.2).2
      · intro x hx
        by_cases hcrit : x i₀ ∈ S_crit
        · have hx_in : x ∈ critPts :=
            Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨x i₀, hcrit⟩, Finset.mem_univ _,
              hFcrit_mem ⟨x i₀, hcrit⟩ x hx rfl⟩, hx⟩
          refine Set.mem_iUnion.mpr ⟨eIdx.symm (Sum.inl ⟨x, hx_in⟩), ?_⟩
          simp [Ufam]
        · obtain ⟨α, hxI⟩ := hI_cover (x i₀) hcrit
          obtain ⟨m, hxm⟩ := hUα_cov α x hx hxI
          refine Set.mem_iUnion.mpr ⟨eIdx.symm (Sum.inr ⟨α, m⟩), ?_⟩
          simp [Ufam, hxm]
    · -- All coordinates are constant mod `C.realIdeal`: `C.realLocus` has at most 1 point!
      push Not at hnc_exists
      choose c_const hc_const using hnc_exists
      have hsub_sing : C.realLocus ⊆ {c_const} := by
        intro x hx
        rw [C.realLocus_eq_zeroLocus_realIdeal hconj, MvPolynomial.mem_zeroLocus_iff] at hx
        ext a
        have hmem : MvPolynomial.X a - MvPolynomial.C (c_const a) ∈ C.realIdeal :=
          Ideal.Quotient.eq.mp (hc_const a)
        have h0 := hx _ hmem
        simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self,
          RingHom.id_apply] at h0
        linarith
      by_cases hne : C.realLocus.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have heq : x₀ = c_const := hsub_sing hx₀
        refine ⟨1, by unfold realCurveCoverBound; omega, fun _ => {c_const}, ?_,
          fun _ => isPreconnected_singleton, ?_⟩
        · intro _; rintro _ rfl; exact heq ▸ hx₀
        · intro x hx; exact Set.mem_iUnion.mpr ⟨0, hsub_sing hx⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, Nat.zero_le _, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by simp [hne]⟩
  · -- Case A (`C.P ≠ C.conj.P`): `C.realLocus` is finite of size `≤ 2 * D^2 + 2 * D`.
    obtain ⟨S, hS_card, hS_eq⟩ := realLocus_finite_of_ne_conj C hconj
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hK_le : S.card ≤ realCurveCoverBound r D := by
      unfold realCurveCoverBound
      have := le_max_left (2 * D ^ 2 + 2 * D) (D * (2 * (D + D ^ 4 + r * D) + 1))
      omega
    refine ⟨S.card, hK_le, fun k => {(eS k).1}, ?_, fun _ => isPreconnected_singleton, ?_⟩
    · intro k; rintro _ rfl; rw [hS_eq]; exact (eS k).2
    · intro x hx
      rw [hS_eq] at hx
      refine Set.mem_iUnion.mpr ⟨eS.symm ⟨x, hx⟩, ?_⟩
      simp

end RealConnectedCover

/-! ### Part 3: Rationality, Positivity of `U_{2m}`, Backward Integrality, and Forward Rigidity -/

section RealRigidity

/-- For every even degree `e` and every real `x`, `U e x = 1 + x + ... + x^e > 0`. -/
lemma U_even_pos_real {e : ℕ} (he : Even e) (x : ℝ) : 0 < U e x := by
  obtain ⟨m, rfl⟩ := he
  by_cases hx0 : 0 ≤ x
  · unfold U
    have h0 : 0 ∈ Finset.range (m + m + 1) := Finset.mem_range.mpr (by omega)
    have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (m + m + 1), x ^ k := by
      simpa using Finset.single_le_sum (f := fun k : ℕ => x ^ k)
        (fun k _ => pow_nonneg hx0 k) h0
    linarith
  · push Not at hx0
    by_cases hx1 : x ≤ -1
    · -- Pair `(2j - 1, 2j)` for `j = 1, ..., m`: `x^(2j-1) * (1 + x) ≥ 0`!
      have hpair : U (m + m) x = 1 + ∑ j ∈ Finset.range m, x ^ (2 * j + 1) * (1 + x) := by
        induction m with
        | zero => simp [U]
        | succ m ihm =>
          have hlen : m + 1 + (m + 1) = (m + m) + 2 := by omega
          rw [hlen, U, Finset.sum_range_succ, Finset.sum_range_succ, ← U, ihm, Finset.sum_range_succ]
          have : 2 * m + 1 = m + m + 1 := by omega
          rw [this]; ring
      rw [hpair]
      have hnn : 0 ≤ ∑ j ∈ Finset.range m, x ^ (2 * j + 1) * (1 + x) := by
        refine Finset.sum_nonneg fun j _ => ?_
        have hodd : x ^ (2 * j + 1) ≤ 0 := by
          rw [pow_succ, pow_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg x) j) hx0.le
        exact mul_nonneg_of_nonpos_of_nonpos hodd (by linarith)
      linarith
    · push Not at hx1
      -- `-1 < x < 0`: pair `(2j, 2j + 1)` gives `x^(2j) * (1 + x) > 0` plus `x^(2m) ≥ 0`!
      have hpair : U (m + m) x = (∑ j ∈ Finset.range m, x ^ (2 * j) * (1 + x)) + x ^ (2 * m) := by
        induction m with
        | zero => simp [U]
        | succ m ihm =>
          have hlen : m + 1 + (m + 1) = (m + m) + 2 := by omega
          rw [hlen, U, Finset.sum_range_succ, Finset.sum_range_succ, ← U, ihm, Finset.sum_range_succ]
          have h1 : m + m = 2 * m := by omega
          have h3 : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [h1, h3]; ring
      rw [hpair]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, x ^ (2 * j) * (1 + x) := by
        refine Finset.sum_nonneg fun j _ => ?_
        rw [pow_mul]
        exact mul_nonneg (pow_nonneg (sq_nonneg x) j) (by linarith)
      have hlast_pos : 0 < x ^ (2 * m) := by
        rw [pow_mul]
        exact pow_pos (by nlinarith) m
      linarith

/-- Rationality of an affine polynomial taking integer values on `> D` integer points of a curve
in its affine span (§7). -/
lemma poly_rational_of_int_samples {r D : ℕ} (C : AffineCurve r D) (hspan : C.InAffineSpan)
    (S : Finset (Fin r → ℤ)) (hS_card : D < S.card)
    (hS_on : ∀ z ∈ S, (fun a => (z a : ℂ)) ∈ MvPolynomial.zeroLocus ℂ C.P)
    (P : MvPolynomial (Fin r) ℂ) (hP_deg : P.totalDegree ≤ 1)
    (hP_int : ∀ z ∈ S, ∃ n : ℤ, MvPolynomial.eval (fun a => (z a : ℂ)) P = (n : ℂ)) :
    ∃ (c₀ : ℚ) (c : Fin r → ℚ),
      P = MvPolynomial.C (c₀ : ℂ) + ∑ a : Fin r, MvPolynomial.C (c a : ℂ) * MvPolynomial.X a := by
  classical
  -- Decompose `P` into its constant and linear coefficients over `ℂ`.
  let d₀ : ℂ := P.coeff 0
  let d_lin : Fin r → ℂ := fun a => P.coeff (Finsupp.single a 1)
  have hP_decomp : P = MvPolynomial.C d₀ + ∑ a : Fin r, MvPolynomial.C (d_lin a) * MvPolynomial.X a := by
    ext m
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, d₀]
      have hzero : ∑ a : Fin r, d_lin a * (if (0 : Fin r →₀ ℕ) = Finsupp.single a 1 then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm, mul_zero]
      rw [hzero, add_zero]
    · rw [if_neg hm0, zero_add]
      by_cases hmem : m ∈ P.support
      · have htd : m.sum (fun _ k => k) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hmem) hP_deg
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at htd
        have hex : ∃ a₀ : Fin r, m = Finsupp.single a₀ 1 := by
          have hex_nz : ∃ a₀ : Fin r, m a₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
          obtain ⟨a₀, ha₀⟩ := hex_nz
          refine ⟨a₀, Finsupp.ext fun a => ?_⟩
          by_cases ha : a = a₀
          · subst ha
            have hle := Finset.single_le_sum (f := fun b : Fin r => m b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
            simp [Finsupp.single_eq_same]; omega
          · have hpair : m a + m a₀ ≤ ∑ b : Fin r, m b := by
              have hsub : ({a, a₀} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun b : Fin r => m b) hsub (fun _ _ _ => Nat.zero_le _)
              rwa [Finset.sum_pair ha] at this
            rw [Finsupp.single_apply, if_neg ha]; omega
        obtain ⟨a₀, rfl⟩ := hex
        rw [Finset.sum_eq_single a₀]
        · simp [d_lin]
        · intro a _ ha
          rw [if_neg (fun h => ha (by
            have := congrArg (fun u : Fin r →₀ ℕ => u a) h
            simp [ha] at this)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      · have h0 : P.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hmem
        rw [h0]
        refine (Finset.sum_eq_zero fun a _ => ?_).symm
        by_cases heq : Finsupp.single a 1 = m
        · simp only [d_lin, heq, h0, zero_mul]
        · rw [if_neg (Ne.symm heq), mul_zero]
  -- Consider the vectors `v z : Option (Fin r) → ℚ` defined by `none ↦ 1`, `some a ↦ (z a : ℚ)`.
  let vQ : (Fin r → ℤ) → (Option (Fin r) → ℚ) := fun z o => match o with | none => 1 | some a => (z a : ℚ)
  have hspanQ : Submodule.span ℚ (vQ '' (S : Set (Fin r → ℤ))) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    let w : Option (Fin r) → ℚ := fun o => φ (Pi.single o 1)
    let f : MvPolynomial (Fin r) ℂ :=
      MvPolynomial.C (w none : ℂ) + ∑ a : Fin r, MvPolynomial.C (w (some a) : ℂ) * MvPolynomial.X a
    have hf_deg : f.totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
      refine MvPolynomial.totalDegree_finsetSum_le fun a _ =>
        le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_X])
    have hf_van : ∀ z ∈ S, MvPolynomial.eval (fun a => (z a : ℂ)) f = 0 := by
      intro z hz
      have hφz : φ (vQ z) = 0 :=
        (Submodule.mem_bot ℚ).mp (hφ_ker ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨z, hz, rfl⟩))
      have hvQ_eq : vQ z = ∑ o : Option (Fin r), vQ z o • Pi.single o (1 : ℚ) := by
        ext o'; simp [Pi.single_apply]
      rw [hvQ_eq, map_sum] at hφz
      simp only [map_smul, smul_eq_mul] at hφz
      rw [Fintype.sum_option] at hφz
      simp only [vQ, one_mul] at hφz
      have hcast := congrArg (Rat.castHom ℂ) hφz
      simp only [map_add, map_sum, map_mul, map_intCast, map_zero, Rat.coe_castHom] at hcast
      simp only [f, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [← hcast]; congr 1
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    let toC : (Fin r → ℤ) → (Fin r → ℂ) := fun z a => (z a : ℂ)
    have htoC_inj : Function.Injective toC := fun z₁ z₂ h => funext fun a =>
      Int.cast_injective (congrFun h a)
    have hf_mem : f ∈ C.P := C.vanish_of_card_gt f (S.image toC) (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨hS_on z hz, hf_van z hz⟩) (by
        rw [Finset.card_image_of_injective S htoC_inj]
        calc f.totalDegree * D ≤ 1 * D := Nat.mul_le_mul_right D hf_deg
          _ = D := one_mul D
          _ < S.card := hS_card)
    have hf0 : f = 0 := hspan f hf_deg hf_mem
    apply hφ_ne
    refine LinearMap.ext fun u => ?_
    have hu : u = ∑ o : Option (Fin r), u o • Pi.single o (1 : ℚ) := by ext o'; simp [Pi.single_apply]
    rw [hu, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [map_smul, smul_eq_mul]
    have hwo : w o = 0 := by
      cases o with
      | none =>
        have hc := congrArg (fun p : MvPolynomial (Fin r) ℂ => p.coeff 0) hf0
        simp only [f, MvPolynomial.coeff_add, MvPolynomial.coeff_C, ↓reduceIte, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_zero] at hc
        have hzero : ∑ a : Fin r, (w (some a) : ℂ) * (if (0 : Fin r →₀ ℕ) = Finsupp.single a 1 then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm, mul_zero]
        rw [hzero, add_zero] at hc
        exact Rat.cast_injective (α := ℂ) (by simpa using hc)
      | some a =>
        have hc := congrArg (fun p : MvPolynomial (Fin r) ℂ => p.coeff (Finsupp.single a 1)) hf0
        simp only [f, MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_zero,
          if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), zero_add] at hc
        rw [Finset.sum_eq_single a] at hc
        · simp only [↓reduceIte, mul_one] at hc
          exact Rat.cast_injective (α := ℂ) (by simpa using hc)
        · intro b _ hba
          rw [if_neg (fun h => hba (by
            have := congrArg (fun u : Fin r →₀ ℕ => u b) h
            simp [hba] at this)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ a) h
    change u o * w o = 0
    rw [hwo, mul_zero]
  -- Extract a `ℚ`-basis `pts : Option (Fin r) → (Fin r → ℤ)` from `S`!
  obtain ⟨Bset, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℚ (vQ '' (S : Set (Fin r → ℤ)))
  have hBtop : Submodule.span ℚ Bset = ⊤ := hBspan.trans hspanQ
  have : Fintype Bset := (Set.Finite.subset (S.finite_toSet.image vQ) hBsub).fintype
  let bQ : Module.Basis Bset ℚ (Option (Fin r) → ℚ) :=
    Module.Basis.mk hBli (by rw [Subtype.range_coe_subtype]; exact le_of_eq hBtop.symm)
  have hcardB : Fintype.card Bset = Fintype.card (Option (Fin r)) := by
    have := Module.finrank_eq_card_basis bQ
    rw [Module.finrank_pi] at this
    exact this.symm
  let eB : Option (Fin r) ≃ Bset := (Fintype.equivOfCardEq hcardB).symm
  choose zpt hzpt_mem hzpt_eq using fun o : Option (Fin r) => hBsub (eB o).2
  -- Build the invertible rational matrix `M : Matrix (Option (Fin r)) (Option (Fin r)) ℚ` with rows `vQ (zpt o)`!
  let M : Matrix (Option (Fin r)) (Option (Fin r)) ℚ := Matrix.of fun o j => vQ (zpt o) j
  have hM_li : LinearIndependent ℚ (fun o : Option (Fin r) => M o) := by
    have heq : (fun o : Option (Fin r) => M o) = (fun o => (eB o).1) := funext fun o => by
      ext j; simp [M, hzpt_eq o]
    rw [heq]
    exact hBli.comp eB eB.injective
  have hM_det : M.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hM_li))
  -- Solve `M *ᵥ cQ = n_vec` over `ℚ`, where `n_vec o` is the integer value of `P` at `zpt o`!
  choose n_val hn_val using fun o : Option (Fin r) => hP_int (zpt o) (hzpt_mem o)
  let cQ : Option (Fin r) → ℚ := Matrix.mulVec M⁻¹ (fun o => (n_val o : ℚ))
  have hMcQ : Matrix.mulVec M cQ = fun o => (n_val o : ℚ) := by
    dsimp [cQ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det), Matrix.one_mulVec]
  -- Compare over `ℂ`: both `d_vec` and `Rat.cast ∘ cQ` satisfy `M_C *ᵥ vec = n_vec_C`, and `M_C` is invertible!
  let d_vec : Option (Fin r) → ℂ := fun o => match o with | none => d₀ | some a => d_lin a
  let M_C : Matrix (Option (Fin r)) (Option (Fin r)) ℂ := (Rat.castHom ℂ).mapMatrix M
  have hMC_det : M_C.det ≠ 0 := by
    rw [← RingHom.map_det (Rat.castHom ℂ)]
    exact (map_ne_zero_iff _ (Rat.castHom ℂ).injective).mpr hM_det
  have hMC_eq : Matrix.mulVec M_C d_vec = Matrix.mulVec M_C (fun o => (cQ o : ℂ)) := by
    ext o
    have hlhs : Matrix.mulVec M_C d_vec o = MvPolynomial.eval (fun a => (zpt o a : ℂ)) P := by
      conv_rhs => rw [hP_decomp]
      simp only [Matrix.mulVec, dotProduct, M_C, RingHom.mapMatrix_apply, Matrix.map_apply, M,
        Matrix.of_apply, Fintype.sum_option, vQ, d_vec, map_add, map_sum, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, map_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => by simp [mul_comm]
    have hrhs : Matrix.mulVec M_C (fun o => (cQ o : ℂ)) o = (n_val o : ℂ) := by
      have h1 := congrArg (Rat.cast (K := ℂ)) (congrFun hMcQ o)
      simpa [Matrix.mulVec, dotProduct, M_C, map_sum, map_mul] using h1
    rw [hlhs, hrhs, hn_val o]
  have hd_eq : d_vec = fun o => (cQ o : ℂ) := by
    have := congrArg (Matrix.mulVec M_C⁻¹) hMC_eq
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M_C (isUnit_iff_ne_zero.mpr hMC_det),
      Matrix.one_mulVec, Matrix.one_mulVec] at this
  refine ⟨cQ none, fun a => cQ (some a), ?_⟩
  rw [hP_decomp]
  have h0 : d₀ = (cQ none : ℂ) := congrFun hd_eq none
  have h1 : ∀ a, d_lin a = (cQ (some a) : ℂ) := fun a => congrFun hd_eq (some a)
  simp [h0, h1]

/-- Elementary Rational Root Theorem for monic `U e X - C N`: if `q : ℚ` satisfies `U e q = (N : ℚ)`,
then `q` is an integer! -/
private lemma rat_isInt_of_U_eq_nat {e N : ℕ} (he : 1 ≤ e) {q : ℚ}
    (hq : U e q = (N : ℚ)) : ∃ m : ℤ, q = (m : ℚ) := by
  -- Clear denominator `q.den ^ e`!
  have hd_pos : 0 < q.den := q.pos
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hclear : ∑ k ∈ Finset.range (e + 1), q.num ^ k * (q.den : ℤ) ^ (e - k) = (N : ℤ) * (q.den : ℤ) ^ e := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hmul := congrArg (· * (q.den : ℚ) ^ e) hq
    rw [U, Finset.sum_mul] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_d : (q.den : ℚ) ^ e = (q.den : ℚ) ^ k * (q.den : ℚ) ^ (e - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk_le]
    conv_rhs => rw [hpow_d]; arg 1; rw [hq_eq]
    rw [div_pow]
    field_simp [hd_ne]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hclear
  have hd_dvd_sum : (q.den : ℤ) ∣ ∑ k ∈ Finset.range e, q.num ^ k * (q.den : ℤ) ^ (e - k) := by
    refine Finset.dvd_sum fun k hk => ?_
    have hk_lt : k < e := Finset.mem_range.mp hk
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hd_dvd_rhs : (q.den : ℤ) ∣ (N : ℤ) * (q.den : ℤ) ^ e :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hd_dvd_pow : (q.den : ℤ) ∣ q.num ^ e := by
    have : q.num ^ e = (N : ℤ) * (q.den : ℤ) ^ e - ∑ k ∈ Finset.range e, q.num ^ k * (q.den : ℤ) ^ (e - k) := by
      linarith
    rw [this]; exact dvd_sub hd_dvd_rhs hd_dvd_sum
  have hd_dvd_nat : q.den ∣ q.num.natAbs ^ e := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow]
    simpa [Int.dvd_natAbs] using Int.dvd_natAbs.mpr hd_dvd_pow
  have hcop_pow : Nat.Coprime q.den (q.num.natAbs ^ e) := hcop.symm.pow_right e
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop_pow.dvd_of_dvd_mul_left (by simpa using hd_dvd_nat))
  exact ⟨q.num, by rw [hq_eq, hden1]; simp⟩

/-- Mutually inverse nonnegative integer matrices must be square permutation matrices (§7). -/
lemma nonneg_int_matrix_inv_is_perm {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℕ) (B : Matrix (Fin m) (Fin n) ℕ)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    ∃ (e : Fin n ≃ Fin m),
      (∀ i j, A i j = if j = e i then 1 else 0) ∧
      (∀ j i, B j i = if i = e.symm j then 1 else 0) := by
  -- For every `i`, `∑ k, A i k * B k i = 1`, so there is a unique `k = f i` with `A i k = 1, B k i = 1`.
  have hrowA : ∀ i : Fin n, ∃ k : Fin m, A i k = 1 ∧ B k i = 1 ∧
      ∀ k' : Fin m, k' ≠ k → A i k' * B k' i = 0 := by
    intro i
    have hdiag : ∑ k : Fin m, A i k * B k i = 1 := by
      have := congrFun (congrFun hAB i) i
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    obtain ⟨k, _, hk_pos⟩ : ∃ k ∈ (Finset.univ : Finset (Fin m)), 0 < A i k * B k i := by
      by_contra h0; push Not at h0
      have hsum0 : ∑ k : Fin m, A i k * B k i = 0 :=
        Finset.sum_eq_zero fun k hk => Nat.eq_zero_of_le_zero (h0 k hk)
      omega
    have hk_le : A i k * B k i ≤ 1 := by
      rw [← hdiag]
      exact Finset.single_le_sum (f := fun k' => A i k' * B k' i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have hk_eq1 : A i k * B k i = 1 := by omega
    have hA1 : A i k = 1 := (mul_eq_one.mp hk_eq1).1
    have hB1 : B k i = 1 := (mul_eq_one.mp hk_eq1).2
    refine ⟨k, hA1, hB1, fun k' hk' => ?_⟩
    have hpair : A i k * B k i + A i k' * B k' i ≤ 1 := by
      rw [← hdiag]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => A i r * B r i)
        (show ({k, k'} : Finset (Fin m)) ⊆ Finset.univ from Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair hk'.symm] at this
    omega
  choose f hfA hfB _ using hrowA
  -- Same for `B * A = 1`: for every `j`, `∃ i = g j` with `B j i = 1, A i j = 1`!
  have hrowB : ∀ j : Fin m, ∃ i : Fin n, B j i = 1 ∧ A i j = 1 := by
    intro j
    have hdiag : ∑ i : Fin n, B j i * A i j = 1 := by
      have := congrFun (congrFun hBA j) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    obtain ⟨i, _, hi_pos⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), 0 < B j i * A i j := by
      by_contra h0; push Not at h0
      have hsum0 : ∑ i : Fin n, B j i * A i j = 0 :=
        Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (h0 i hi)
      omega
    have hi_le : B j i * A i j ≤ 1 := by
      rw [← hdiag]
      exact Finset.single_le_sum (f := fun i' => B j i' * A i' j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hi_eq1 : B j i * A i j = 1 := by omega
    exact ⟨i, (mul_eq_one.mp hi_eq1).1, (mul_eq_one.mp hi_eq1).2⟩
  choose g hgB hgA using hrowB
  -- Show `A i j = 0` whenever `j ≠ f i`: if `A i j > 0`, then `(A * B) i (g j) ≥ A i j * B j (g j) ≥ 1`,
  -- forcing `g j = i`; yet `(B * A) j (f i) ≥ B j i * A i (f i) ≥ 1`, forcing `j = f i`!
  have hA_zero : ∀ i j, j ≠ f i → A i j = 0 := by
    intro i j hj
    by_contra hne
    have hpos : 0 < A i j := Nat.pos_of_ne_zero hne
    have hAB_pos : 0 < (A * B) i (g j) := by
      rw [Matrix.mul_apply]
      have hterm : 0 < A i j * B j (g j) := by rw [hgB j, mul_one]; exact hpos
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun k => A i k * B k (g j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    have hgi : g j = i := by
      rw [hAB, Matrix.one_apply] at hAB_pos
      by_contra hneq; rw [if_neg (Ne.symm hneq)] at hAB_pos; omega
    have hBA_pos : 0 < (B * A) j (f i) := by
      rw [Matrix.mul_apply]
      have hterm : 0 < B j i * A i (f i) := by rw [hfA i, ← hgi, hgB j]; norm_num
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun i' => B j i' * A i' (f i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [hBA, Matrix.one_apply] at hBA_pos
    rw [if_neg hj] at hBA_pos; omega
  have hB_zero : ∀ j i, i ≠ g j → B j i = 0 := by
    intro j i hi
    by_contra hne
    have hpos : 0 < B j i := Nat.pos_of_ne_zero hne
    have hBA_pos : 0 < (B * A) j (f i) := by
      rw [Matrix.mul_apply]
      have hterm : 0 < B j i * A i (f i) := by rw [hfA i, mul_one]; exact hpos
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun i' => B j i' * A i' (f i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have hfj : f i = j := by
      rw [hBA, Matrix.one_apply] at hBA_pos
      by_contra hneq; rw [if_neg (Ne.symm hneq)] at hBA_pos; omega
    have hAB_pos : 0 < (A * B) i (g j) := by
      rw [Matrix.mul_apply]
      have hterm : 0 < A i j * B j (g j) := by rw [hgB j, ← hfj, hfA i]; norm_num
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun k => A i k * B k (g j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    rw [hAB, Matrix.one_apply] at hAB_pos
    rw [if_neg hi] at hAB_pos; omega
  have hgf : ∀ i, g (f i) = i := fun i => by
    by_contra hne
    have h0 := hB_zero (f i) i (Ne.symm hne)
    have h1 := hfB i; omega
  have hfg : ∀ j, f (g j) = j := fun j => by
    by_contra hne
    have h0 := hA_zero (g j) j (Ne.symm hne)
    have h1 := hgA j; omega
  refine ⟨⟨f, g, hgf, hfg⟩, fun i j => ?_, fun j i => ?_⟩
  · by_cases hj : j = f i
    · simpa [hj] using hfA i
    · simpa [hj] using hA_zero i j hj
  · by_cases hi : i = g j
    · simpa [hi] using hgB j
    · simpa [hi] using hB_zero j i hi

/-- Sample count threshold for §7 word recovery on a connected subset. -/
def realCurveSampleThreshold (r D b : ℕ) : ℕ :=
  (b + 1) ^ b * (b * D + 1) + D + 1 + r * 0

/-- Helper: evaluate a rational affine polynomial at a real point. -/
private def evalRatAff {r : ℕ} (c₀ : ℚ) (c : Fin r → ℚ) (x : Fin r → ℝ) : ℝ :=
  (c₀ : ℝ) + ∑ a : Fin r, (c a : ℝ) * x a

private lemma eval_ratAff_eq_ofReal {r : ℕ} (c₀ : ℚ) (c : Fin r → ℚ) (x : Fin r → ℝ) :
    MvPolynomial.eval (fun a => (x a : ℂ))
      (MvPolynomial.C (c₀ : ℂ) + ∑ a : Fin r, MvPolynomial.C (c a : ℂ) * MvPolynomial.X a) =
      (evalRatAff c₀ c x : ℂ) := by
  simp [evalRatAff, map_add, map_sum, map_mul]

/-- **Main Rigidity Theorem of §7 (`recover_unlabelled_word_of_fixed_map`):**
Given a fixed curve `C_plus` in its affine span, a fixed affine isomorphism `φ`, fixed boundary
lists, and a preconnected subset `U ⊆ C_plus.realLocus`, any two middle word candidates
`(W_A, R_A)` and `(W_B, R_B)` each having `> realCurveSampleThreshold r_plus D b` integer
rough samples in `U` represent the same unlabelled word (`WordEquiv W_A W_B`). -/
theorem recover_unlabelled_word_of_fixed_map {r_minus r_plus D b l X : ℕ}
    (_hb : 2 ≤ b) (_hX : 2 ≤ X)
    (_C_minus : AffineCurve r_minus D) (C_plus : AffineCurve r_plus D)
    (hspan : C_plus.InAffineSpan)
    (φ : AffineIsoC r_plus r_minus)
    (w_init : ℕ) (e_init : Fin w_init → ℕ) (poly_init : Fin w_init → MvPolynomial (Fin r_minus) ℂ)
    (w_fin : ℕ) (e_fin : Fin w_fin → ℕ) (poly_fin : Fin w_fin → MvPolynomial (Fin r_plus) ℂ)
    (Uset : Set (Fin r_plus → ℝ)) (hU_sub : Uset ⊆ C_plus.realLocus) (hU_conn : IsPreconnected Uset)
    {W_A W_B : OrderedWord b l} (R_A : CurveWordRep C_plus W_A) (R_B : CurveWordRep C_plus W_B)
    (hw0A : W_A.w 0 = w_init) (hw0B : W_B.w 0 = w_init)
    (hinitA : ∀ i, W_A.e 0 i = e_init (Fin.cast hw0A i) ∧
      Ideal.Quotient.mk C_plus.P (R_A.poly 0 i) =
        Ideal.Quotient.mk C_plus.P (φ.toFun.pullback (poly_init (Fin.cast hw0A i))))
    (hinitB : ∀ i, W_B.e 0 i = e_init (Fin.cast hw0B i) ∧
      Ideal.Quotient.mk C_plus.P (R_B.poly 0 i) =
        Ideal.Quotient.mk C_plus.P (φ.toFun.pullback (poly_init (Fin.cast hw0B i))))
    (hwlA : W_A.w (Fin.last l) = w_fin) (hwlB : W_B.w (Fin.last l) = w_fin)
    (hfinA : ∀ j, W_A.e (Fin.last l) j = e_fin (Fin.cast hwlA j) ∧
      Ideal.Quotient.mk C_plus.P (R_A.poly (Fin.last l) j) =
        Ideal.Quotient.mk C_plus.P (poly_fin (Fin.cast hwlA j)))
    (hfinB : ∀ j, W_B.e (Fin.last l) j = e_fin (Fin.cast hwlB j) ∧
      Ideal.Quotient.mk C_plus.P (R_B.poly (Fin.last l) j) =
        Ideal.Quotient.mk C_plus.P (poly_fin (Fin.cast hwlB j)))
    (S_A S_B : Finset (Fin r_plus → ℤ))
    (hSA_card : realCurveSampleThreshold r_plus D b < S_A.card)
    (hSB_card : realCurveSampleThreshold r_plus D b < S_B.card)
    (hSA_mem : ∀ z ∈ S_A, (fun a => (z a : ℝ)) ∈ Uset ∧ ∃ s : Realization X b l W_A, R_A.MatchesIntRealization z s)
    (hSB_mem : ∀ z ∈ S_B, (fun a => (z a : ℝ)) ∈ Uset ∧ ∃ s : Realization X b l W_B, R_B.MatchesIntRealization z s) :
    OrderedWord.WordEquiv W_A W_B := by
  classical
  have hSA_gt_D : D < S_A.card := by unfold realCurveSampleThreshold at hSA_card; omega
  have hSB_gt_D : D < S_B.card := by unfold realCurveSampleThreshold at hSB_card; omega
  have hSA_ne : S_A.Nonempty := Finset.card_pos.mp (by omega)
  have hSB_ne : S_B.Nonempty := Finset.card_pos.mp (by omega)
  choose sA hsA_match using fun z : S_A => (hSA_mem z.1 z.2).2
  choose sB hsB_match using fun z : S_B => (hSB_mem z.1 z.2).2
  -- Step 1: Every polynomial of `R_A` and `R_B` has rational affine coefficients!
  have hratA : ∀ t i, ∃ (c₀ : ℚ) (c : Fin r_plus → ℚ),
      R_A.poly t i = MvPolynomial.C (c₀ : ℂ) + ∑ a : Fin r_plus, MvPolynomial.C (c a : ℂ) * MvPolynomial.X a :=
    fun t i => poly_rational_of_int_samples C_plus hspan S_A hSA_gt_D
      (fun z hz => (hsA_match ⟨z, hz⟩).1) (R_A.poly t i) (R_A.deg_le t i)
      (fun z hz => ⟨((sA ⟨z, hz⟩).P t i : ℤ), by simpa using (hsA_match ⟨z, hz⟩).2 t i⟩)
  have hratB : ∀ t i, ∃ (c₀ : ℚ) (c : Fin r_plus → ℚ),
      R_B.poly t i = MvPolynomial.C (c₀ : ℂ) + ∑ a : Fin r_plus, MvPolynomial.C (c a : ℂ) * MvPolynomial.X a :=
    fun t i => poly_rational_of_int_samples C_plus hspan S_B hSB_gt_D
      (fun z hz => (hsB_match ⟨z, hz⟩).1) (R_B.poly t i) (R_B.deg_le t i)
      (fun z hz => ⟨((sB ⟨z, hz⟩).P t i : ℤ), by simpa using (hsB_match ⟨z, hz⟩).2 t i⟩)
  choose c0A cA hpolyA using hratA
  choose c0B cB hpolyB using hratB
  -- Helper: evaluate `R_A.poly t i` and `R_B.poly t i` as reals on `x : Fin r_plus → ℝ` and rationals on `z : Fin r_plus → ℤ`.
  let valA_R (t : Fin (l + 1)) (i : Fin (W_A.w t)) (x : Fin r_plus → ℝ) : ℝ := evalRatAff (c0A t i) (cA t i) x
  let valB_R (t : Fin (l + 1)) (i : Fin (W_B.w t)) (x : Fin r_plus → ℝ) : ℝ := evalRatAff (c0B t i) (cB t i) x
  let valA_Q (t : Fin (l + 1)) (i : Fin (W_A.w t)) (z : Fin r_plus → ℤ) : ℚ :=
    c0A t i + ∑ a : Fin r_plus, cA t i a * (z a : ℚ)
  let valB_Q (t : Fin (l + 1)) (i : Fin (W_B.w t)) (z : Fin r_plus → ℤ) : ℚ :=
    c0B t i + ∑ a : Fin r_plus, cB t i a * (z a : ℚ)
  have hvalA_C : ∀ t i x, MvPolynomial.eval (fun a => (x a : ℂ)) (R_A.poly t i) = (valA_R t i x : ℂ) :=
    fun t i x => by rw [hpolyA t i]; exact eval_ratAff_eq_ofReal _ _ x
  have hvalB_C : ∀ t i x, MvPolynomial.eval (fun a => (x a : ℂ)) (R_B.poly t i) = (valB_R t i x : ℂ) :=
    fun t i x => by rw [hpolyB t i]; exact eval_ratAff_eq_ofReal _ _ x
  have hvalA_QR : ∀ t i z, (valA_Q t i z : ℝ) = valA_R t i (fun a => (z a : ℝ)) :=
    fun t i z => by simp [valA_Q, valA_R, evalRatAff]
  have hvalB_QR : ∀ t i z, (valB_Q t i z : ℝ) = valB_R t i (fun a => (z a : ℝ)) :=
    fun t i z => by simp [valB_Q, valB_R, evalRatAff]
  -- Step 2: Every output function (`t.succ`) of `R_A` and `R_B` is strictly positive on ALL of `U`!
  have hpos_output : ∀ {W : OrderedWord b l} (R : CurveWordRep C_plus W)
      (c0 : ∀ t, Fin (W.w t) → ℚ) (c : ∀ t, Fin (W.w t) → Fin r_plus → ℚ)
      (hp : ∀ t i, R.poly t i = MvPolynomial.C (c0 t i : ℂ) + ∑ a, MvPolynomial.C (c t i a : ℂ) * MvPolynomial.X a)
      (z₀ : Fin r_plus → ℤ) (hz₀U : (fun a => (z₀ a : ℝ)) ∈ Uset) (s₀ : Realization X b l W)
      (hs₀ : R.MatchesIntRealization z₀ s₀),
      ∀ (t : Fin l) (j : Fin (W.w t.succ)) (x : Fin r_plus → ℝ), x ∈ Uset →
        0 < evalRatAff (c0 t.succ j) (c t.succ j) x := by
    intro W R c0 c hp z₀ hz₀U s₀ hs₀ t j x hxU
    have hcont : Continuous (fun y : Fin r_plus → ℝ => evalRatAff (c0 t.succ j) (c t.succ j) y) :=
      continuous_const.add (continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_apply a))
    have hnz : ∀ y ∈ C_plus.realLocus, evalRatAff (c0 t.succ j) (c t.succ j) y ≠ 0 := by
      intro y hy h0
      obtain ⟨i, hij⟩ := W.col_nonempty t j
      have hteq : U (W.e t.castSucc i) (MvPolynomial.eval (fun a => (y a : ℂ)) (R.poly t.castSucc i)) =
          ∏ k : Fin (W.w t.succ), (MvPolynomial.eval (fun a => (y a : ℂ)) (R.poly t.succ k)) ^ W.m t i k := by
        have hmem : U (W.e t.castSucc i) (R.poly t.castSucc i) -
            ∏ k : Fin (W.w t.succ), (R.poly t.succ k) ^ W.m t i k ∈ C_plus.P := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
          have h1 : Ideal.Quotient.mk C_plus.P (U (W.e t.castSucc i) (R.poly t.castSucc i)) =
              U (W.e t.castSucc i) (Ideal.Quotient.mk C_plus.P (R.poly t.castSucc i)) := by
            simp [U]
          have h2 : Ideal.Quotient.mk C_plus.P (∏ k : Fin (W.w t.succ), (R.poly t.succ k) ^ W.m t i k) =
              ∏ k : Fin (W.w t.succ), (Ideal.Quotient.mk C_plus.P (R.poly t.succ k)) ^ W.m t i k := by
            simp [map_prod, map_pow]
          rw [h1, h2, R.transfer_eq t i, sub_self]
        have hev0 := (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mp hy _ hmem
        simp only [map_sub, map_prod, map_pow] at hev0
        have hU_ev : MvPolynomial.aeval (fun a => (y a : ℂ)) (U (W.e t.castSucc i) (R.poly t.castSucc i)) =
            U (W.e t.castSucc i) (MvPolynomial.eval (fun a => (y a : ℂ)) (R.poly t.castSucc i)) := by
          simp [U]
        rw [hU_ev] at hev0
        simpa using sub_eq_zero.mp hev0
      rw [hp t.castSucc i, eval_ratAff_eq_ofReal] at hteq
      have hU_real : U (W.e t.castSucc i) ((evalRatAff (c0 t.castSucc i) (c t.castSucc i) y : ℂ)) =
          ((U (W.e t.castSucc i) (evalRatAff (c0 t.castSucc i) (c t.castSucc i) y) : ℝ) : ℂ) := by
        simp [U, Complex.ofReal_sum, Complex.ofReal_pow]
      rw [hU_real] at hteq
      have hprod0 : (∏ k : Fin (W.w t.succ), (MvPolynomial.eval (fun a => (y a : ℂ)) (R.poly t.succ k)) ^ W.m t i k) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [hp t.succ j, eval_ratAff_eq_ofReal, h0, Complex.ofReal_zero, zero_pow hij.ne']
      rw [hprod0] at hteq
      have hU0 := Complex.ofReal_injective hteq
      exact (U_even_pos_real (W.e_even t i) _).ne' hU0
    have hpos0 : 0 < evalRatAff (c0 t.succ j) (c t.succ j) (fun a => (z₀ a : ℝ)) := by
      have h1 : (evalRatAff (c0 t.succ j) (c t.succ j) (fun a => (z₀ a : ℝ)) : ℂ) = (s₀.P t.succ j : ℂ) := by
        rw [← eval_ratAff_eq_ofReal, ← hp t.succ j]; exact hs₀.2 t.succ j
      have h2 : evalRatAff (c0 t.succ j) (c t.succ j) (fun a => (z₀ a : ℝ)) = (s₀.P t.succ j : ℝ) :=
        Complex.ofReal_injective (by simpa using h1)
      rw [h2]; exact Nat.cast_pos.mpr (s₀.prime t.succ j).pos
    by_contra hle; push Not at hle
    have hlt : evalRatAff (c0 t.succ j) (c t.succ j) x < 0 :=
      lt_of_le_of_ne hle (hnz x (hU_sub hxU))
    have hconn_im : IsPreconnected ((fun y => evalRatAff (c0 t.succ j) (c t.succ j) y) '' Uset) :=
      hU_conn.image _ hcont.continuousOn
    have h0_mem : (0 : ℝ) ∈ (fun y => evalRatAff (c0 t.succ j) (c t.succ j) y) '' Uset :=
      hconn_im.Icc_subset ⟨x, hxU, rfl⟩ ⟨fun a => (z₀ a : ℝ), hz₀U, rfl⟩ ⟨hlt.le, hpos0.le⟩
    obtain ⟨y, hyU, hy0⟩ := h0_mem
    exact hnz y (hU_sub hyU) hy0
  -- Step 3: Backward integrality!
  have hback_int : ∀ {W₁ W₂ : OrderedWord b l}
      (R₁ : CurveWordRep C_plus W₁) (R₂ : CurveWordRep C_plus W₂)
      (c0₁ : ∀ t, Fin (W₁.w t) → ℚ) (c₁ : ∀ t, Fin (W₁.w t) → Fin r_plus → ℚ)
      (hp₁ : ∀ t i, R₁.poly t i = MvPolynomial.C (c0₁ t i : ℂ) + ∑ a, MvPolynomial.C (c₁ t i a : ℂ) * MvPolynomial.X a)
      (hwl₁ : W₁.w (Fin.last l) = w_fin) (hwl₂ : W₂.w (Fin.last l) = w_fin)
      (hf₁ : ∀ j, W₁.e (Fin.last l) j = e_fin (Fin.cast hwl₁ j) ∧
        Ideal.Quotient.mk C_plus.P (R₁.poly (Fin.last l) j) = Ideal.Quotient.mk C_plus.P (poly_fin (Fin.cast hwl₁ j)))
      (hf₂ : ∀ j, W₂.e (Fin.last l) j = e_fin (Fin.cast hwl₂ j) ∧
        Ideal.Quotient.mk C_plus.P (R₂.poly (Fin.last l) j) = Ideal.Quotient.mk C_plus.P (poly_fin (Fin.cast hwl₂ j)))
      (z₀ : Fin r_plus → ℤ) (hz₀U : (fun a => (z₀ a : ℝ)) ∈ Uset) (s₀ : Realization X b l W₁)
      (hs₀ : R₁.MatchesIntRealization z₀ s₀)
      (z : Fin r_plus → ℤ) (hzU : (fun a => (z a : ℝ)) ∈ Uset) (s₂ : Realization X b l W₂)
      (hs₂ : R₂.MatchesIntRealization z s₂),
      ∀ (t : Fin l) (j : Fin (W₁.w t.succ)),
        ∃ N : ℕ, 0 < N ∧ c0₁ t.succ j + ∑ a, c₁ t.succ j a * (z a : ℚ) = (N : ℚ) := by
    intro W₁ W₂ R₁ R₂ c0₁ c₁ hp₁ hwl₁ hwl₂ hf₁ hf₂ z₀ hz₀U s₀ hs₀ z hzU s₂ hs₂
    have hfun_z : (fun a => (z a : ℂ)) = (fun a => (((z a : ℝ) : ℂ))) := funext fun a => by simp
    have hgen : ∀ (d : ℕ) (t : Fin (l + 1)), l - t.1 = d → 1 ≤ t.1 →
        ∀ j : Fin (W₁.w t), ∃ N : ℕ, 0 < N ∧ c0₁ t j + ∑ a, c₁ t j a * (z a : ℚ) = (N : ℚ) := by
      intro d
      induction d with
      | zero =>
        intro t ht _ j
        have ht_last : t = Fin.last l := Fin.ext (by dsimp; omega)
        subst ht_last
        let j' : Fin (W₂.w (Fin.last l)) := Fin.cast (hwl₁.trans hwl₂.symm) j
        have heq_mod : R₁.poly (Fin.last l) j - R₂.poly (Fin.last l) j' ∈ C_plus.P := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, (hf₁ j).2, (hf₂ j').2]
          congr 2
        have hev0 := (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mp hs₂.1 _ heq_mod
        simp only [map_sub] at hev0
        have hev_eq : MvPolynomial.eval (fun a => (z a : ℂ)) (R₁.poly (Fin.last l) j) = (s₂.P (Fin.last l) j' : ℂ) := by
          have := sub_eq_zero.mp hev0
          simpa [hs₂.2 (Fin.last l) j'] using this
        rw [hp₁, hfun_z, eval_ratAff_eq_ofReal] at hev_eq
        have hq_eq : c0₁ (Fin.last l) j + ∑ a, c₁ (Fin.last l) j a * (z a : ℚ) = (s₂.P (Fin.last l) j' : ℚ) := by
          apply Rat.cast_injective (α := ℂ)
          push_cast
          simpa [evalRatAff] using hev_eq
        exact ⟨s₂.P (Fin.last l) j', (s₂.prime _ _).pos, hq_eq⟩
      | succ d ih =>
        intro t ht ht1 i
        have ht_lt : t.1 < l := by omega
        let t' : Fin l := ⟨t.1, ht_lt⟩
        have hteq : t'.castSucc = t := Fin.ext rfl
        have hgoal : ∀ i' : Fin (W₁.w t'.castSucc),
            ∃ N : ℕ, 0 < N ∧ c0₁ t'.castSucc i' + ∑ a, c₁ t'.castSucc i' a * (z a : ℚ) = (N : ℚ) := by
          intro i'
          have hnext : ∀ k : Fin (W₁.w t'.succ),
              ∃ N : ℕ, 0 < N ∧ c0₁ t'.succ k + ∑ a, c₁ t'.succ k a * (z a : ℚ) = (N : ℚ) :=
            ih t'.succ (by dsimp [t']; omega) (by dsimp [t']; omega)
          choose Nk hNk_pos hNk_eq using hnext
          have hU_eq : U (W₁.e t'.castSucc i') (c0₁ t'.castSucc i' + ∑ a, c₁ t'.castSucc i' a * (z a : ℚ)) =
              ((∏ k : Fin (W₁.w t'.succ), Nk k ^ W₁.m t' i' k : ℕ) : ℚ) := by
            apply Rat.cast_injective (α := ℂ)
            have hmem : U (W₁.e t'.castSucc i') (R₁.poly t'.castSucc i') -
                ∏ k : Fin (W₁.w t'.succ), (R₁.poly t'.succ k) ^ W₁.m t' i' k ∈ C_plus.P := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
              have h1 : Ideal.Quotient.mk C_plus.P (U (W₁.e t'.castSucc i') (R₁.poly t'.castSucc i')) =
                  U (W₁.e t'.castSucc i') (Ideal.Quotient.mk C_plus.P (R₁.poly t'.castSucc i')) := by simp [U]
              have h2 : Ideal.Quotient.mk C_plus.P (∏ k, (R₁.poly t'.succ k) ^ W₁.m t' i' k) =
                  ∏ k, (Ideal.Quotient.mk C_plus.P (R₁.poly t'.succ k)) ^ W₁.m t' i' k := by simp [map_prod, map_pow]
              rw [h1, h2, R₁.transfer_eq t' i', sub_self]
            have hev0 := (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mp hs₂.1 _ hmem
            have hteq' : U (W₁.e t'.castSucc i') (MvPolynomial.eval (fun a => (z a : ℂ)) (R₁.poly t'.castSucc i')) =
                ∏ k, (MvPolynomial.eval (fun a => (z a : ℂ)) (R₁.poly t'.succ k)) ^ W₁.m t' i' k := by
              simp only [map_sub, map_prod, map_pow] at hev0
              have hU_ev : MvPolynomial.aeval (fun a => (z a : ℂ)) (U (W₁.e t'.castSucc i') (R₁.poly t'.castSucc i')) =
                  U (W₁.e t'.castSucc i') (MvPolynomial.eval (fun a => (z a : ℂ)) (R₁.poly t'.castSucc i')) := by
                simp [U]
              rw [hU_ev] at hev0; simpa using sub_eq_zero.mp hev0
            have hlhs : ((U (W₁.e t'.castSucc i') (c0₁ t'.castSucc i' + ∑ a, c₁ t'.castSucc i' a * (z a : ℚ)) : ℚ) : ℂ) =
                U (W₁.e t'.castSucc i') (MvPolynomial.eval (fun a => (z a : ℂ)) (R₁.poly t'.castSucc i')) := by
              rw [hp₁, hfun_z, eval_ratAff_eq_ofReal]
              simp [U, evalRatAff]
            have hrhs : ((((∏ k : Fin (W₁.w t'.succ), Nk k ^ W₁.m t' i' k : ℕ) : ℚ) : ℂ)) =
                ∏ k, (MvPolynomial.eval (fun a => (z a : ℂ)) (R₁.poly t'.succ k)) ^ W₁.m t' i' k := by
              push_cast
              refine Finset.prod_congr rfl fun k _ => ?_
              rw [hp₁, hfun_z, eval_ratAff_eq_ofReal]
              congr 1
              have hcast := congrArg (Rat.cast (K := ℂ)) (hNk_eq k)
              simpa [evalRatAff] using hcast.symm
            rw [hlhs, hrhs, hteq']
          obtain ⟨m_int, hm_eq⟩ := rat_isInt_of_U_eq_nat (W₁.e_pos t'.castSucc i') hU_eq
          have ht'_val : t'.1 = t.1 := rfl
          let t_prev : Fin l := ⟨t'.1 - 1, by omega⟩
          have hprev_eq : t'.castSucc = t_prev.succ := Fin.ext (by dsimp [t_prev]; omega)
          have hpos_r : 0 < evalRatAff (c0₁ t'.castSucc i') (c₁ t'.castSucc i') (fun a => (z a : ℝ)) := by
            have := hpos_output R₁ c0₁ c₁ hp₁ z₀ hz₀U s₀ hs₀ t_prev (Fin.cast (by rw [hprev_eq]) i')
              (fun a => (z a : ℝ)) hzU
            have hcongr : ∀ (t₁ t₂ : Fin (l + 1)) (h : t₁ = t₂) (r' : Fin (W₁.w t₁)),
                evalRatAff (c0₁ t₁ r') (c₁ t₁ r') (fun a => (z a : ℝ)) =
                  evalRatAff (c0₁ t₂ (Fin.cast (by rw [h]) r')) (c₁ t₂ (Fin.cast (by rw [h]) r')) (fun a => (z a : ℝ)) := by
              intro t₁ t₂ h; subst h; intro _; rfl
            rwa [hcongr t'.castSucc t_prev.succ hprev_eq i']
          have hm_pos : 0 < m_int := by
            have hcast : (m_int : ℝ) = evalRatAff (c0₁ t'.castSucc i') (c₁ t'.castSucc i') (fun a => (z a : ℝ)) := by
              have := congrArg (Rat.cast (K := ℝ)) hm_eq
              simpa [evalRatAff] using this.symm
            exact_mod_cast hcast.symm ▸ hpos_r
          refine ⟨m_int.toNat, by omega, ?_⟩
          rw [hm_eq]; exact_mod_cast (Int.toNat_of_nonneg hm_pos.le).symm
        have htrans : ∀ (t₁ t₂ : Fin (l + 1)) (h : t₁ = t₂)
            (h1 : ∀ i' : Fin (W₁.w t₁), ∃ N : ℕ, 0 < N ∧ c0₁ t₁ i' + ∑ a, c₁ t₁ i' a * (z a : ℚ) = (N : ℚ)),
            ∀ j' : Fin (W₁.w t₂), ∃ N : ℕ, 0 < N ∧ c0₁ t₂ j' + ∑ a, c₁ t₂ j' a * (z a : ℚ) = (N : ℚ) := by
          intro t₁ t₂ h; subst h; exact id
        exact htrans t'.castSucc t hteq hgoal i
    intro t j
    exact hgen (l - t.succ.1) t.succ rfl (by simp) j
  -- Step 4: Forward induction on `t : Fin (l + 1)` matching `W_A` and `W_B` up to per-date permutations!
  let MatchAt (t : Fin (l + 1)) :=
    { perm : Fin (W_A.w t) ≃ Fin (W_B.w t) //
      (∀ i, W_B.e t (perm i) = W_A.e t i) ∧
      (∀ i, Ideal.Quotient.mk C_plus.P (R_B.poly t (perm i)) = Ideal.Quotient.mk C_plus.P (R_A.poly t i)) }
  have hmatch0 : MatchAt 0 :=
    ⟨Fin.castOrderIso (hw0A.trans hw0B.symm) |>.toEquiv,
      fun i => by rw [(hinitB _).1, (hinitA i).1]; congr 1,
      fun i => by rw [(hinitB _).2, (hinitA i).2]; congr 3⟩
  -- Key step: given `M : MatchAt t.castSucc`, construct `M' : MatchAt t.succ` with `W_B.m t (M.1 i) (M'.1 j) = W_A.m t i j`!
  have hstep : ∀ (t : Fin l) (M : MatchAt t.castSucc),
      ∃ M' : MatchAt t.succ, ∀ i j, W_B.m t (M.1 i) (M'.1 j) = W_A.m t i j := by
    intro t M
    -- On any point `x ∈ V(C_plus.P)`, `∏ j, (R_B.poly t.succ j)^(W_B.e t.succ j) = ∏ i, (R_A.poly t.succ i)^(W_A.e t.succ i)`!
    have hprod_eq_mod : ∏ j : Fin (W_B.w t.succ), (Ideal.Quotient.mk C_plus.P (R_B.poly t.succ j)) ^ W_B.e t.succ j =
        ∏ i : Fin (W_A.w t.succ), (Ideal.Quotient.mk C_plus.P (R_A.poly t.succ i)) ^ W_A.e t.succ i := by
      have hB_prod : ∏ j : Fin (W_B.w t.succ), (Ideal.Quotient.mk C_plus.P (R_B.poly t.succ j)) ^ W_B.e t.succ j =
          ∏ k : Fin (W_B.w t.castSucc), U (W_B.e t.castSucc k) (Ideal.Quotient.mk C_plus.P (R_B.poly t.castSucc k)) := by
        calc
          _ = ∏ j, (Ideal.Quotient.mk C_plus.P (R_B.poly t.succ j)) ^ (∑ k, W_B.m t k j) :=
                Finset.prod_congr rfl fun j _ => by rw [W_B.col_sum t j]
          _ = ∏ j, ∏ k, (Ideal.Quotient.mk C_plus.P (R_B.poly t.succ j)) ^ W_B.m t k j :=
                Finset.prod_congr rfl fun j _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
          _ = ∏ k, ∏ j, (Ideal.Quotient.mk C_plus.P (R_B.poly t.succ j)) ^ W_B.m t k j := Finset.prod_comm
          _ = _ := Finset.prod_congr rfl fun k _ => (R_B.transfer_eq t k).symm
      have hA_prod : ∏ i : Fin (W_A.w t.succ), (Ideal.Quotient.mk C_plus.P (R_A.poly t.succ i)) ^ W_A.e t.succ i =
          ∏ k : Fin (W_A.w t.castSucc), U (W_A.e t.castSucc k) (Ideal.Quotient.mk C_plus.P (R_A.poly t.castSucc k)) := by
        calc
          _ = ∏ i, (Ideal.Quotient.mk C_plus.P (R_A.poly t.succ i)) ^ (∑ k, W_A.m t k i) :=
                Finset.prod_congr rfl fun i _ => by rw [W_A.col_sum t i]
          _ = ∏ i, ∏ k, (Ideal.Quotient.mk C_plus.P (R_A.poly t.succ i)) ^ W_A.m t k i :=
                Finset.prod_congr rfl fun i _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
          _ = ∏ k, ∏ i, (Ideal.Quotient.mk C_plus.P (R_A.poly t.succ i)) ^ W_A.m t k i := Finset.prod_comm
          _ = _ := Finset.prod_congr rfl fun k _ => (R_A.transfer_eq t k).symm
      rw [hB_prod, hA_prod]
      exact (Equiv.prod_comp M.1 _).symm.trans (Finset.prod_congr rfl fun k _ => by rw [M.2.1 k, M.2.2 k])
    -- Helper: extract nonnegative exponent matrix expressing `R_1`'s outputs as monomials in `R_2`'s outputs!
    have hex_monom : ∀ {W₁ W₂ : OrderedWord b l}
        (R₁ : CurveWordRep C_plus W₁) (R₂ : CurveWordRep C_plus W₂)
        (c0₁ : ∀ s, Fin (W₁.w s) → ℚ) (c₁ : ∀ s, Fin (W₁.w s) → Fin r_plus → ℚ)
        (hp₁ : ∀ s i, R₁.poly s i = MvPolynomial.C (c0₁ s i : ℂ) + ∑ a, MvPolynomial.C (c₁ s i a : ℂ) * MvPolynomial.X a)
        (hprod : ∏ j : Fin (W₁.w t.succ), (Ideal.Quotient.mk C_plus.P (R₁.poly t.succ j)) ^ W₁.e t.succ j =
          ∏ i : Fin (W₂.w t.succ), (Ideal.Quotient.mk C_plus.P (R₂.poly t.succ i)) ^ W₂.e t.succ i)
        (S₂ : Finset (Fin r_plus → ℤ)) (hS₂_card : realCurveSampleThreshold r_plus D b < S₂.card)
        (s₂ : S₂ → Realization X b l W₂) (hs₂ : ∀ z : S₂, R₂.MatchesIntRealization z.1 (s₂ z))
        (hint : ∀ (z : S₂) (j : Fin (W₁.w t.succ)),
          ∃ N : ℕ, 0 < N ∧ c0₁ t.succ j + ∑ a, c₁ t.succ j a * (z.1 a : ℚ) = (N : ℚ)),
        ∃ Mat : Matrix (Fin (W₁.w t.succ)) (Fin (W₂.w t.succ)) ℕ,
          ∀ j : Fin (W₁.w t.succ),
            Ideal.Quotient.mk C_plus.P (R₁.poly t.succ j) =
              ∏ i : Fin (W₂.w t.succ), (Ideal.Quotient.mk C_plus.P (R₂.poly t.succ i)) ^ Mat j i := by
      intro W₁ W₂ R₁ R₂ c0₁ c₁ hp₁ hprod S₂ hS₂_card s₂ hs₂ hint
      -- For each `j : Fin (W₁.w t.succ)`, find an exponent vector `β : Fin (W₂.w t.succ) → Fin (b + 1)` occurring on `> b * D` points!
      have hper : ∀ j : Fin (W₁.w t.succ), ∃ β : Fin (W₂.w t.succ) → ℕ,
          Ideal.Quotient.mk C_plus.P (R₁.poly t.succ j) =
            ∏ i : Fin (W₂.w t.succ), (Ideal.Quotient.mk C_plus.P (R₂.poly t.succ i)) ^ β i := by
        intro j
        -- For every `z : S₂`, `N_z ∣ ∏ i, (s₂ z).P t.succ i ^ W₂.e t.succ i`, so `N_z = ∏ i, P_i ^ β_z i` with `β_z i ≤ b`!
        have hfact : ∀ z : S₂, ∃ β : Fin (W₂.w t.succ) → Fin (b + 1),
            (∑ i, (β i).1 ≤ b) ∧
            MvPolynomial.eval (fun a => (z.1 a : ℂ)) (R₁.poly t.succ j) =
              ∏ i : Fin (W₂.w t.succ), (MvPolynomial.eval (fun a => (z.1 a : ℂ)) (R₂.poly t.succ i)) ^ (β i).1 := by
          intro z
          obtain ⟨Nz, hNz_pos, hNz_eq⟩ := hint z j
          -- Evaluate `hprod` at `z`: `∏ k, N_k^{e_k} = ∏ i, (s₂ z).P_i^{e'_i}`!
          choose Nall hNall_pos hNall_eq using fun k : Fin (W₁.w t.succ) => hint z k
          have hprod_nat : ∏ k : Fin (W₁.w t.succ), Nall k ^ W₁.e t.succ k =
              ∏ i : Fin (W₂.w t.succ), (s₂ z).P t.succ i ^ W₂.e t.succ i := by
            apply Nat.cast_injective (R := ℂ)
            push_cast
            have hmem : (∏ k : Fin (W₁.w t.succ), (R₁.poly t.succ k) ^ W₁.e t.succ k) -
                (∏ i : Fin (W₂.w t.succ), (R₂.poly t.succ i) ^ W₂.e t.succ i) ∈ C_plus.P := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_prod, map_prod]
              simp only [map_pow, hprod, sub_self]
            have hev0 := (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mp (hs₂ z).1 _ hmem
            have hev_eq := sub_eq_zero.mp (by simpa [map_sub, map_prod, map_pow] using hev0)
            have hfun_z : (fun a => (z.1 a : ℂ)) = (fun a => (((z.1 a : ℝ) : ℂ))) := funext fun a => by simp
            have hL : ∀ k, MvPolynomial.eval (fun a => (z.1 a : ℂ)) (R₁.poly t.succ k) = (Nall k : ℂ) := fun k => by
              rw [hp₁, hfun_z, eval_ratAff_eq_ofReal]
              have hc := congrArg (Rat.cast (K := ℂ)) (hNall_eq k)
              simpa [evalRatAff] using hc
            have hR : ∀ i, MvPolynomial.eval (fun a => (z.1 a : ℂ)) (R₂.poly t.succ i) = ((s₂ z).P t.succ i : ℂ) :=
              fun i => (hs₂ z).2 t.succ i
            simpa [hL, hR] using hev_eq
          have hNz_eq_Nall : Nz = Nall j := by
            have := hNz_eq.symm.trans (hNall_eq j)
            exact_mod_cast this
          have hdvd : Nz ∣ ∏ i : Fin (W₂.w t.succ), (s₂ z).P t.succ i ^ W₂.e t.succ i := by
            rw [← hprod_nat, hNz_eq_Nall]
            refine dvd_trans (dvd_pow_self _ (W₁.e_pos t.succ j).ne') ?_
            exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
          -- By unique factorization, `Nz = ∏ i, ((s₂ z).P t.succ i) ^ (Nz.factorization ((s₂ z).P t.succ i))`!
          have hfac_le : ∀ i : Fin (W₂.w t.succ), Nz.factorization ((s₂ z).P t.succ i) ≤ W₂.e t.succ i := by
            intro i
            have hfac_dvd := Nat.factorization_le_iff_dvd hNz_pos.ne'
              (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ ((s₂ z).prime _ k).ne_zero) |>.mpr hdvd
            have hle := hfac_dvd ((s₂ z).P t.succ i)
            rw [Nat.factorization_prod (fun k _ => pow_ne_zero _ ((s₂ z).prime _ k).ne_zero),
              Finsupp.finsetSum_apply] at hle
            have hsum_eq' : ∑ k : Fin (W₂.w t.succ), ((s₂ z).P t.succ k ^ W₂.e t.succ k).factorization ((s₂ z).P t.succ i) =
                W₂.e t.succ i := by
              rw [Finset.sum_eq_single i]
              · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  ((s₂ z).prime t.succ i).factorization_self, mul_one]
              · intro k _ hki
                have hp_ne : (s₂ z).P t.succ k ≠ (s₂ z).P t.succ i := fun h => hki ((s₂ z).inj t.succ h)
                rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  Nat.Prime.factorization ((s₂ z).prime t.succ k), Finsupp.single_eq_of_ne hp_ne.symm, mul_zero]
              · intro h; exact absurd (Finset.mem_univ i) h
            rwa [hsum_eq'] at hle
          have hNz_eq_prod : Nz = ∏ i : Fin (W₂.w t.succ), (s₂ z).P t.succ i ^ (Nz.factorization ((s₂ z).P t.succ i)) := by
            conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hNz_pos.ne', Finsupp.prod]
            have hsub : Nz.factorization.support ⊆ Finset.univ.image (fun i => (s₂ z).P t.succ i) := by
              intro p hp
              have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization Nz ▸ hp)
              have hpd : p ∣ ∏ i : Fin (W₂.w t.succ), (s₂ z).P t.succ i ^ W₂.e t.succ i :=
                dvd_trans (Nat.dvd_of_mem_primeFactors (Nat.support_factorization Nz ▸ hp)) hdvd
              obtain ⟨i, _, hi⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hpd
              have hpeq := (Nat.prime_dvd_prime_iff_eq hpr ((s₂ z).prime t.succ i)).mp (hpr.dvd_of_dvd_pow hi)
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hpeq.symm⟩
            rw [Finset.prod_subset hsub (fun p _ hp => by
              have h0 : Nz.factorization p = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hp
              rw [h0, pow_zero])]
            rw [Finset.prod_image (fun i₁ _ i₂ _ h => (s₂ z).inj t.succ h)]
          let β : Fin (W₂.w t.succ) → Fin (b + 1) := fun i =>
            ⟨Nz.factorization ((s₂ z).P t.succ i), Nat.lt_succ_of_le (le_trans (hfac_le i)
              (le_trans (Finset.single_le_sum (f := W₂.e t.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
                (W₂.e_sum_le t.succ)))⟩
          refine ⟨β, le_trans (Finset.sum_le_sum fun i _ => hfac_le i) (W₂.e_sum_le t.succ), ?_⟩
          have hfun_z : (fun a => (z.1 a : ℂ)) = (fun a => (((z.1 a : ℝ) : ℂ))) := funext fun a => by simp
          have hL : MvPolynomial.eval (fun a => (z.1 a : ℂ)) (R₁.poly t.succ j) = (Nz : ℂ) := by
            rw [hp₁, hfun_z, eval_ratAff_eq_ofReal]
            have hc := congrArg (Rat.cast (K := ℂ)) hNz_eq
            simpa [evalRatAff] using hc
          rw [hL, hNz_eq_prod]
          push_cast
          refine Finset.prod_congr rfl fun i _ => by rw [(hs₂ z).2 t.succ i]
        choose βz hβz_sum hβz_eq using hfact
        -- Pigeonhole over `β : Fin (W₂.w t.succ) → Fin (b + 1)` (at most `(b + 1)^b` choices)!
        have hcard_cod : Fintype.card (Fin (W₂.w t.succ) → Fin (b + 1)) ≤ (b + 1) ^ b := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          exact Nat.pow_le_pow_right (Nat.succ_pos b) (W₂.w_le t.succ)
        have hex_fiber : ∃ β₀ : Fin (W₂.w t.succ) → Fin (b + 1),
            b * D < (Finset.univ.filter fun z : S₂ => βz z = β₀).card := by
          by_contra hnone; push Not at hnone
          have hsum := Finset.card_eq_sum_card_fiberwise
            (f := βz) (s := (Finset.univ : Finset S₂)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
          rw [Finset.card_univ, Fintype.card_coe] at hsum
          have hle : S₂.card ≤ (b + 1) ^ b * (b * D) := by
            calc
              S₂.card = ∑ β₀, (Finset.univ.filter fun z : S₂ => βz z = β₀).card := hsum
              _ ≤ ∑ _β₀ : Fin (W₂.w t.succ) → Fin (b + 1), (b * D) := Finset.sum_le_sum fun β₀ _ => hnone β₀
              _ = Fintype.card (Fin (W₂.w t.succ) → Fin (b + 1)) * (b * D) := by simp
              _ ≤ (b + 1) ^ b * (b * D) := Nat.mul_le_mul_right _ hcard_cod
          unfold realCurveSampleThreshold at hS₂_card
          have h1 : (b + 1) ^ b * (b * D) ≤ (b + 1) ^ b * (b * D + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
          omega
        obtain ⟨β₀, hβ₀_card⟩ := hex_fiber
        let F_β := Finset.univ.filter fun z : S₂ => βz z = β₀
        have hF_ne : F_β.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hβ₀_card)
        obtain ⟨z₁, hz₁⟩ := hF_ne
        have hβ₀_sum : ∑ i : Fin (W₂.w t.succ), (β₀ i).1 ≤ b := by
          have := (Finset.mem_filter.mp hz₁).2; rw [← this]; exact hβz_sum z₁
        let diffP : MvPolynomial (Fin r_plus) ℂ :=
          R₁.poly t.succ j - ∏ i : Fin (W₂.w t.succ), (R₂.poly t.succ i) ^ (β₀ i).1
        have hdiffP_deg : diffP.totalDegree ≤ b := by
          refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (le_trans (R₁.deg_le _ _) (by omega)) ?_)
          refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
          calc
            ∑ i, ((R₂.poly t.succ i) ^ (β₀ i).1).totalDegree
                ≤ ∑ i, (β₀ i).1 * (R₂.poly t.succ i).totalDegree :=
                  Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
            _ ≤ ∑ i, (β₀ i).1 := Finset.sum_le_sum fun i _ => by
                  have hle1 := R₂.deg_le t.succ i
                  nlinarith
            _ ≤ b := hβ₀_sum
        let toC : S₂ → (Fin r_plus → ℂ) := fun z a => (z.1 a : ℂ)
        have htoC_inj : Function.Injective toC := fun z₁ z₂ h => Subtype.ext (funext fun a =>
          Int.cast_injective (congrFun h a))
        have hdiffP_mem : diffP ∈ C_plus.P := C_plus.vanish_of_card_gt diffP (F_β.image toC) (fun x hx => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
          have hβeq : βz z = β₀ := (Finset.mem_filter.mp hz).2
          refine ⟨(hs₂ z).1, ?_⟩
          simp only [diffP, map_sub, map_prod, map_pow, toC]
          rw [← hβeq, hβz_eq z, sub_self]) (by
            rw [Finset.card_image_of_injective F_β htoC_inj]
            exact lt_of_le_of_lt (Nat.mul_le_mul_right D hdiffP_deg) hβ₀_card)
        refine ⟨fun i => (β₀ i).1, ?_⟩
        have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdiffP_mem
        simp only [diffP, map_sub, map_prod, map_pow] at h0
        exact sub_eq_zero.mp h0
      choose Mat hMat using hper
      exact ⟨Mat, hMat⟩
    obtain ⟨zA₀, hzA₀⟩ := hSA_ne
    obtain ⟨zB₀, hzB₀⟩ := hSB_ne
    obtain ⟨MatBA, hMatBA⟩ := hex_monom R_B R_A c0B cB hpolyB hprod_eq_mod S_A hSA_card sA hsA_match
      (fun z j => hback_int R_B R_A c0B cB hpolyB hwlB hwlA hfinB hfinA
        zB₀ (hSB_mem zB₀ hzB₀).1 (sB ⟨zB₀, hzB₀⟩) (hsB_match ⟨zB₀, hzB₀⟩)
        z.1 (hSA_mem z.1 z.2).1 (sA z) (hsA_match z) t j)
    obtain ⟨MatAB, hMatAB⟩ := hex_monom R_A R_B c0A cA hpolyA hprod_eq_mod.symm S_B hSB_card sB hsB_match
      (fun z i => hback_int R_A R_B c0A cA hpolyA hwlA hwlB hfinA hfinB
        zA₀ (hSA_mem zA₀ hzA₀).1 (sA ⟨zA₀, hzA₀⟩) (hsA_match ⟨zA₀, hzA₀⟩)
        z.1 (hSB_mem z.1 z.2).1 (sB z) (hsB_match z) t i)
    -- Show `MatAB * MatBA = 1` and `MatBA * MatAB = 1` by evaluating on an actual sample `sA zA₀` (resp. `sB zB₀`)!
    have hinv_check : ∀ {W₁ W₂ : OrderedWord b l}
        (R₁ : CurveWordRep C_plus W₁) (R₂ : CurveWordRep C_plus W₂)
        (M₁ : Matrix (Fin (W₁.w t.succ)) (Fin (W₂.w t.succ)) ℕ)
        (M₂ : Matrix (Fin (W₂.w t.succ)) (Fin (W₁.w t.succ)) ℕ)
        (hM₁ : ∀ i, Ideal.Quotient.mk C_plus.P (R₁.poly t.succ i) =
          ∏ j, (Ideal.Quotient.mk C_plus.P (R₂.poly t.succ j)) ^ M₁ i j)
        (hM₂ : ∀ j, Ideal.Quotient.mk C_plus.P (R₂.poly t.succ j) =
          ∏ k, (Ideal.Quotient.mk C_plus.P (R₁.poly t.succ k)) ^ M₂ j k)
        (z₁ : Fin r_plus → ℤ) (s₁ : Realization X b l W₁) (hs₁ : R₁.MatchesIntRealization z₁ s₁),
        M₁ * M₂ = 1 := by
      intro W₁ W₂ R₁ R₂ M₁ M₂ hM₁ hM₂ z₁ s₁ hs₁
      ext i k
      have hcomp_mod : Ideal.Quotient.mk C_plus.P (R₁.poly t.succ i) =
          ∏ r' : Fin (W₁.w t.succ), (Ideal.Quotient.mk C_plus.P (R₁.poly t.succ r')) ^ (M₁ * M₂) i r' := by
        rw [hM₁ i]
        calc
          ∏ j, (Ideal.Quotient.mk C_plus.P (R₂.poly t.succ j)) ^ M₁ i j
              = ∏ j, (∏ r', (Ideal.Quotient.mk C_plus.P (R₁.poly t.succ r')) ^ M₂ j r') ^ M₁ i j :=
                Finset.prod_congr rfl fun j _ => by rw [hM₂ j]
          _ = ∏ j, ∏ r', (Ideal.Quotient.mk C_plus.P (R₁.poly t.succ r')) ^ (M₁ i j * M₂ j r') :=
                Finset.prod_congr rfl fun j _ => by
                  rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun r' _ => by rw [← pow_mul, mul_comm]
          _ = ∏ r', ∏ j, (Ideal.Quotient.mk C_plus.P (R₁.poly t.succ r')) ^ (M₁ i j * M₂ j r') := Finset.prod_comm
          _ = ∏ r', (Ideal.Quotient.mk C_plus.P (R₁.poly t.succ r')) ^ (∑ j, M₁ i j * M₂ j r') :=
                Finset.prod_congr rfl fun r' _ => Finset.prod_pow_eq_pow_sum _ _ _
          _ = _ := rfl
      -- Evaluate at `z₁`: `s₁.P t.succ i = ∏ r', (s₁.P t.succ r') ^ ((M₁ * M₂) i r')`!
      have hnat_eq : s₁.P t.succ i = ∏ r' : Fin (W₁.w t.succ), (s₁.P t.succ r') ^ (M₁ * M₂) i r' := by
        apply Nat.cast_injective (R := ℂ)
        push_cast
        have hmem : R₁.poly t.succ i - ∏ r', (R₁.poly t.succ r') ^ (M₁ * M₂) i r' ∈ C_plus.P := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_prod]
          simp only [map_pow, ← hcomp_mod, sub_self]
        have hev0 := (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mp hs₁.1 _ hmem
        have heq := sub_eq_zero.mp (by simpa [map_sub, map_prod, map_pow] using hev0)
        simpa [hs₁.2] using heq
      -- Take `factorization (s₁.P t.succ k)` of both sides!
      have hfac := congrArg (fun n : ℕ => n.factorization (s₁.P t.succ k)) hnat_eq
      rw [Nat.factorization_prod (fun r' _ => pow_ne_zero _ (s₁.prime _ r').ne_zero),
        Finsupp.finsetSum_apply] at hfac
      have hrhs : ∑ r' : Fin (W₁.w t.succ), (s₁.P t.succ r' ^ (M₁ * M₂) i r').factorization (s₁.P t.succ k) =
          (M₁ * M₂) i k := by
        rw [Finset.sum_eq_single k]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (s₁.prime t.succ k).factorization_self, mul_one]
        · intro r' _ hr'
          have hne : s₁.P t.succ r' ≠ s₁.P t.succ k := fun h => hr' (s₁.inj t.succ h)
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization (s₁.prime t.succ r'), Finsupp.single_eq_of_ne hne.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hrhs] at hfac
      rw [← hfac, Matrix.one_apply]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl, (s₁.prime t.succ i).factorization_self]
      · have hne : s₁.P t.succ i ≠ s₁.P t.succ k := fun h => hik (s₁.inj t.succ h)
        rw [if_neg hik, Nat.Prime.factorization (s₁.prime t.succ i), Finsupp.single_eq_of_ne hne.symm]
    have hAB_id : MatAB * MatBA = 1 :=
      hinv_check R_A R_B MatAB MatBA hMatAB hMatBA zA₀ (sA ⟨zA₀, hzA₀⟩) (hsA_match ⟨zA₀, hzA₀⟩)
    have hBA_id : MatBA * MatAB = 1 :=
      hinv_check R_B R_A MatBA MatAB hMatBA hMatAB zB₀ (sB ⟨zB₀, hzB₀⟩) (hsB_match ⟨zB₀, hzB₀⟩)
    obtain ⟨perm', hMatAB_eq, hMatBA_eq⟩ := nonneg_int_matrix_inv_is_perm MatAB MatBA hAB_id hBA_id
    -- Therefore `R_B.poly t.succ (perm' j) ≡ R_A.poly t.succ j [mod C_plus.P]`!
    have hpoly_eq' : ∀ j : Fin (W_A.w t.succ),
        Ideal.Quotient.mk C_plus.P (R_B.poly t.succ (perm' j)) =
          Ideal.Quotient.mk C_plus.P (R_A.poly t.succ j) := by
      intro j
      rw [hMatAB j]
      symm
      rw [Finset.prod_eq_single (perm' j)]
      · rw [hMatAB_eq j (perm' j), if_pos rfl, pow_one]
      · intro k _ hk; rw [hMatAB_eq j k, if_neg hk, pow_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Now compare row transfer equations at `zA₀` to match `W_B.m t (M.1 i) (perm' j) = W_A.m t i j`!
    have hm_eq' : ∀ (i : Fin (W_A.w t.castSucc)) (j : Fin (W_A.w t.succ)),
        W_B.m t (M.1 i) (perm' j) = W_A.m t i j := by
      intro i j
      have hrow_mod : ∏ k : Fin (W_A.w t.succ), (Ideal.Quotient.mk C_plus.P (R_A.poly t.succ k)) ^ W_B.m t (M.1 i) (perm' k) =
          ∏ k : Fin (W_A.w t.succ), (Ideal.Quotient.mk C_plus.P (R_A.poly t.succ k)) ^ W_A.m t i k := by
        have h1 : ∏ k : Fin (W_A.w t.succ), (Ideal.Quotient.mk C_plus.P (R_A.poly t.succ k)) ^ W_B.m t (M.1 i) (perm' k) =
            ∏ k : Fin (W_A.w t.succ), (Ideal.Quotient.mk C_plus.P (R_B.poly t.succ (perm' k))) ^ W_B.m t (M.1 i) (perm' k) :=
          Finset.prod_congr rfl fun k _ => by rw [hpoly_eq' k]
        rw [h1, Equiv.prod_comp perm' (fun k' => (Ideal.Quotient.mk C_plus.P (R_B.poly t.succ k')) ^ W_B.m t (M.1 i) k'),
          ← R_B.transfer_eq t (M.1 i), M.2.1 i, M.2.2 i, R_A.transfer_eq t i]
      -- Evaluate at `zA₀` and take `factorization ((sA ⟨zA₀, hzA₀⟩).P t.succ j)`!
      let s₀ := sA ⟨zA₀, hzA₀⟩
      have hnat_eq : ∏ k : Fin (W_A.w t.succ), (s₀.P t.succ k) ^ W_B.m t (M.1 i) (perm' k) =
          ∏ k : Fin (W_A.w t.succ), (s₀.P t.succ k) ^ W_A.m t i k := by
        apply Nat.cast_injective (R := ℂ)
        push_cast
        have hmem : (∏ k, (R_A.poly t.succ k) ^ W_B.m t (M.1 i) (perm' k)) -
            (∏ k, (R_A.poly t.succ k) ^ W_A.m t i k) ∈ C_plus.P := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_prod, map_prod]
          simp only [map_pow, hrow_mod, sub_self]
        have hev0 := (MvPolynomial.mem_zeroLocus_iff (K := ℂ)).mp (hsA_match ⟨zA₀, hzA₀⟩).1 _ hmem
        have heq := sub_eq_zero.mp (by simpa [map_sub, map_prod, map_pow] using hev0)
        simpa [(hsA_match ⟨zA₀, hzA₀⟩).2] using heq
      have hfac := congrArg (fun n : ℕ => n.factorization (s₀.P t.succ j)) hnat_eq
      rw [Nat.factorization_prod (fun k _ => pow_ne_zero _ (s₀.prime _ k).ne_zero),
        Nat.factorization_prod (fun k _ => pow_ne_zero _ (s₀.prime _ k).ne_zero),
        Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hfac
      have hsum_single : ∀ f : Fin (W_A.w t.succ) → ℕ,
          ∑ k : Fin (W_A.w t.succ), (s₀.P t.succ k ^ f k).factorization (s₀.P t.succ j) = f j := fun f => by
        rw [Finset.sum_eq_single j]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (s₀.prime t.succ j).factorization_self, mul_one]
        · intro k _ hkj
          have hne : s₀.P t.succ k ≠ s₀.P t.succ j := fun h => hkj (s₀.inj t.succ h)
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization (s₀.prime t.succ k), Finsupp.single_eq_of_ne hne.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rwa [hsum_single, hsum_single] at hfac
    -- Column sums immediately match `W_B.e t.succ (perm' j) = W_A.e t.succ j`!
    have he_eq' : ∀ j : Fin (W_A.w t.succ), W_B.e t.succ (perm' j) = W_A.e t.succ j := by
      intro j
      rw [← W_B.col_sum t (perm' j), ← W_A.col_sum t j]
      exact (Equiv.sum_comp M.1 _).symm.trans (Finset.sum_congr rfl fun i _ => hm_eq' i j)
    exact ⟨⟨perm', he_eq', hpoly_eq'⟩, hm_eq'⟩
  -- Chain `hmatch0` and `hstep` across `t : Fin (l + 1)` to build `WordIso W_A W_B`!
  let nextM (t : Fin l) (M : MatchAt t.castSucc) : MatchAt t.succ :=
    Classical.choose (hstep t M)
  have hnextM_m (t : Fin l) (M : MatchAt t.castSucc) :
      ∀ i j, W_B.m t (M.1 i) ((nextM t M).1 j) = W_A.m t i j :=
    Classical.choose_spec (hstep t M)
  let go : (k : ℕ) → (hk : k ≤ l) → MatchAt ⟨k, by omega⟩ :=
    Nat.rec (motive := fun k => (hk : k ≤ l) → MatchAt ⟨k, by omega⟩)
      (fun _ => hmatch0)
      (fun k ih hk => nextM ⟨k, by omega⟩ (ih (by omega)))
  let M_all : ∀ t : Fin (l + 1), MatchAt t := fun t => go t.1 (by omega)
  exact ⟨{
    perm := fun t => (M_all t).1
    e_eq := fun t i => (M_all t).2.1 i
    m_eq := fun t i j => hnextM_m t (go t.1 (by omega)) i j
  }⟩

/-- **Corollary (§7 Finite Word Count per Fixed Map):**
For fixed curve `C_plus` in its affine span, fixed affine isomorphism `φ`, and fixed boundary lists,
at most `realCurveCoverBound r_plus D` distinct unlabelled middle words admit a representation with
`> realCurveCoverBound r_plus D * realCurveSampleThreshold r_plus D b` integer rough samples on `C_plus`. -/
theorem card_unlabelled_words_of_fixed_map_le {r_minus r_plus D b l X : ℕ}
    (hb : 2 ≤ b) (hX : 2 ≤ X)
    (C_minus : AffineCurve r_minus D) (C_plus : AffineCurve r_plus D)
    (hspan : C_plus.InAffineSpan)
    (φ : AffineIsoC r_plus r_minus)
    (w_init : ℕ) (e_init : Fin w_init → ℕ) (poly_init : Fin w_init → MvPolynomial (Fin r_minus) ℂ)
    (w_fin : ℕ) (e_fin : Fin w_fin → ℕ) (poly_fin : Fin w_fin → MvPolynomial (Fin r_plus) ℂ)
    (Ω : Finset (OrderedWord.UnlabelledWord b l))
    (hΩ : ∀ u ∈ Ω, ∃ (W : OrderedWord b l), Quotient.mk (OrderedWord.wordSetoid b l) W = u ∧
      ∃ (R : CurveWordRep C_plus W) (hw0 : W.w 0 = w_init) (hwl : W.w (Fin.last l) = w_fin),
        (∀ i, W.e 0 i = e_init (Fin.cast hw0 i) ∧
          Ideal.Quotient.mk C_plus.P (R.poly 0 i) =
            Ideal.Quotient.mk C_plus.P (φ.toFun.pullback (poly_init (Fin.cast hw0 i)))) ∧
        (∀ j, W.e (Fin.last l) j = e_fin (Fin.cast hwl j) ∧
          Ideal.Quotient.mk C_plus.P (R.poly (Fin.last l) j) =
            Ideal.Quotient.mk C_plus.P (poly_fin (Fin.cast hwl j))) ∧
        ∃ (S : Finset (Fin r_plus → ℤ)),
          realCurveCoverBound r_plus D * realCurveSampleThreshold r_plus D b < S.card ∧
          ∀ z ∈ S, ∃ s : Realization X b l W, R.MatchesIntRealization z s) :
    Ω.card ≤ realCurveCoverBound r_plus D := by
  classical
  obtain ⟨K, hK_le, U, hU_sub, hU_conn, hU_cov⟩ := realLocus_connected_cover C_plus
  -- For each `u ∈ Ω`, pick a component `k(u) : Fin K` containing `> realCurveSampleThreshold r_plus D b` samples!
  have hex_comp : ∀ u ∈ Ω, ∃ k : Fin K, ∃ (W : OrderedWord b l), Quotient.mk (OrderedWord.wordSetoid b l) W = u ∧
      ∃ (R : CurveWordRep C_plus W) (hw0 : W.w 0 = w_init) (hwl : W.w (Fin.last l) = w_fin),
        (∀ i, W.e 0 i = e_init (Fin.cast hw0 i) ∧
          Ideal.Quotient.mk C_plus.P (R.poly 0 i) =
            Ideal.Quotient.mk C_plus.P (φ.toFun.pullback (poly_init (Fin.cast hw0 i)))) ∧
        (∀ j, W.e (Fin.last l) j = e_fin (Fin.cast hwl j) ∧
          Ideal.Quotient.mk C_plus.P (R.poly (Fin.last l) j) =
            Ideal.Quotient.mk C_plus.P (poly_fin (Fin.cast hwl j))) ∧
        ∃ (Sk : Finset (Fin r_plus → ℤ)),
          realCurveSampleThreshold r_plus D b < Sk.card ∧
          ∀ z ∈ Sk, (fun a => (z a : ℝ)) ∈ U k ∧ ∃ s : Realization X b l W, R.MatchesIntRealization z s := by
    intro u hu
    obtain ⟨W, hWu, R, hw0, hwl, hinit, hfin, S, hS_card, hS_mem⟩ := hΩ u hu
    -- Every `z ∈ S` lies in `C_plus.realLocus ⊆ ⋃ k, U k`!
    have hS_sub : S ⊆ Finset.univ.biUnion fun k : Fin K => S.filter fun z => (fun a => (z a : ℝ)) ∈ U k := by
      intro z hz
      obtain ⟨s, hs⟩ := hS_mem z hz
      have hz_real : (fun a => (z a : ℝ)) ∈ C_plus.realLocus := hs.1
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hU_cov hz_real)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hz, hk⟩⟩
    have hex_k : ∃ k : Fin K, realCurveSampleThreshold r_plus D b < (S.filter fun z => (fun a => (z a : ℝ)) ∈ U k).card := by
      by_contra hnone; push Not at hnone
      have hle : S.card ≤ K * realCurveSampleThreshold r_plus D b := by
        calc
          S.card ≤ (Finset.univ.biUnion fun k : Fin K => S.filter fun z => (fun a => (z a : ℝ)) ∈ U k).card :=
                Finset.card_le_card hS_sub
          _ ≤ ∑ k : Fin K, (S.filter fun z => (fun a => (z a : ℝ)) ∈ U k).card := Finset.card_biUnion_le
          _ ≤ ∑ _k : Fin K, realCurveSampleThreshold r_plus D b := Finset.sum_le_sum fun k _ => hnone k
          _ = K * realCurveSampleThreshold r_plus D b := by simp
      have hle2 := Nat.mul_le_mul_right (realCurveSampleThreshold r_plus D b) hK_le
      omega
    obtain ⟨k, hk⟩ := hex_k
    exact ⟨k, W, hWu, R, hw0, hwl, hinit, hfin, S.filter fun z => (fun a => (z a : ℝ)) ∈ U k, hk,
      fun z hz => ⟨(Finset.mem_filter.mp hz).2, hS_mem z (Finset.mem_filter.mp hz).1⟩⟩
  choose compOf W_of hWu R_of hw0_of hwl_of hinit_of hfin_of Sk_of hSk_card hSk_mem using fun u : Ω => hex_comp u.1 u.2
  have hinj : Function.Injective compOf := by
    intro u₁ u₂ heq
    have hweq : OrderedWord.WordEquiv (W_of u₁) (W_of u₂) :=
      recover_unlabelled_word_of_fixed_map hb hX C_minus C_plus hspan φ w_init e_init poly_init
        w_fin e_fin poly_fin (U (compOf u₁)) (hU_sub _) (hU_conn _)
        (R_of u₁) (R_of u₂) (hw0_of u₁) (hw0_of u₂) (hinit_of u₁) (hinit_of u₂)
        (hwl_of u₁) (hwl_of u₂) (hfin_of u₁) (hfin_of u₂)
        (Sk_of u₁) (Sk_of u₂) (hSk_card u₁) (hSk_card u₂)
        (hSk_mem u₁) (heq ▸ hSk_mem u₂)
    apply Subtype.ext
    rw [← hWu u₁, ← hWu u₂]
    exact Quotient.sound hweq
  have hcard := Fintype.card_le_of_injective compOf hinj
  rw [Fintype.card_coe, Fintype.card_fin] at hcard
  exact le_trans hcard hK_le

end RealRigidity

end Research410.CP238
