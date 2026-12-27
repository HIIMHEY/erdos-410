module

public import Erdos410.CP238Exact

@[expose] public section

/-!
# CP238 §4 (Completion): Curve projection, full-future reachability, and affine span

Completes Section 4 of `SUPERPOLYNOMIAL.md` on top of `CP238Exact`:
- Decomposition of degree-≤ 1 multivariate polynomials into `AffineMapC`.
- Connecting `Realization.reachability` over `b` step-disjoint connected segments to
  `VarWordRep.FullFuture`.
- `exact_prefix_varDim_eq_one`: projecting an exact `VarWordRep` onto coordinates with
  `FullFuture` yields a prime ideal `Q` of dimension `1` and degree `≤ varDeg P`.
- `VarWordRep.projectSubword`: packages the projected curve `AffineCurve`, `CurveWordRep`,
  exactness descent, and preservation of integer realizations.
- `AffineCurve.toAffineSpan`, affine span rank, and `affineIso_of_fullRank_projections`
  for the shared-end-curve identification in §8.
-/

noncomputable section
namespace Research410.CP238

open MvPolynomial

/-! ### 1. Affine Polynomial Decomposition and Helper Lemmas -/

@[simp]
lemma AffineMapC.pullback_C {r₁ r₂ : ℕ} (φ : AffineMapC r₁ r₂) (c : ℂ) :
    φ.pullback (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [AffineMapC.pullback]

@[simp]
lemma AffineMapC.pullback_X {r₁ r₂ : ℕ} (φ : AffineMapC r₁ r₂) (i : Fin r₂) :
    φ.pullback (MvPolynomial.X i) = φ.coordPoly i := by
  simp [AffineMapC.pullback]

private lemma mk_C_eq_smul_one {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) (c : ℂ) :
    Ideal.Quotient.mk P (MvPolynomial.C c) = c • (1 : Coord P) := by
  change algebraMap ℂ (Coord P) c = c • (1 : Coord P)
  exact (mul_one _).symm.trans (Algebra.smul_def c (1 : Coord P)).symm

private lemma mk_C_mul_eq_smul {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) (c : ℂ)
    (f : MvPolynomial (Fin r) ℂ) :
    Ideal.Quotient.mk P (MvPolynomial.C c * f) = c • Ideal.Quotient.mk P f := by
  rw [map_mul]
  change algebraMap ℂ (Coord P) c * Ideal.Quotient.mk P f = c • Ideal.Quotient.mk P f
  exact (Algebra.smul_def c (Ideal.Quotient.mk P f)).symm

private lemma isAlgebraic_algHom_map {E₁ E₂ : Type*} [CommRing E₁] [CommRing E₂]
    [Algebra ℂ E₁] [Algebra ℂ E₂] (f : E₁ →ₐ[ℂ] E₂) {x : E₁} (h : IsAlgebraic ℂ x) :
    IsAlgebraic ℂ (f x) := by
  obtain ⟨p, hp_ne, hp_ev⟩ := h
  refine ⟨p, hp_ne, ?_⟩
  rw [Polynomial.aeval_algHom_apply, hp_ev, map_zero]

lemma eq_affine_of_totalDegree_le_one {r : ℕ} (p : MvPolynomial (Fin r) ℂ)
    (hp : p.totalDegree ≤ 1) :
    p = MvPolynomial.C (p.coeff 0) +
      ∑ j : Fin r, MvPolynomial.C (p.coeff (Finsupp.single j 1)) * MvPolynomial.X j := by
  ext d
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
  have hterm : ∀ j : Fin r,
      (MvPolynomial.C (p.coeff (Finsupp.single j 1)) * MvPolynomial.X j).coeff d =
        if d = Finsupp.single j 1 then p.coeff (Finsupp.single j 1) else 0 := fun j => by
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases h : d = Finsupp.single j 1
    · simp [h]
    · simp [h]
  simp_rw [hterm]
  by_cases hd0 : d = 0
  · subst hd0
    have hsum0 : ∑ j : Fin r, (if (0 : Fin r →₀ ℕ) = Finsupp.single j 1
        then p.coeff (Finsupp.single j 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro h
      have := congrArg (fun f : Fin r →₀ ℕ => f j) h
      simp at this
    rw [if_pos rfl, hsum0, add_zero]
  · rw [if_neg hd0, zero_add]
    by_cases hex : ∃ j₀ : Fin r, d = Finsupp.single j₀ 1
    · obtain ⟨j₀, rfl⟩ := hex
      rw [Finset.sum_eq_single j₀]
      · rw [if_pos rfl]
      · intro j _ hjne
        rw [if_neg]
        intro h
        have := congrArg (fun f : Fin r →₀ ℕ => f j₀) h
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hjne)] at this
        exact one_ne_zero this
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · push Not at hex
      have hsum0 : ∑ j : Fin r, (if d = Finsupp.single j 1
          then p.coeff (Finsupp.single j 1) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => if_neg (hex j)
      rw [hsum0]
      by_contra hne
      have hd_supp : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
      have hdeg_le : d.sum (fun _ n => n) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hd_supp) hp
      have hsum_eq : ∑ j : Fin r, d j = d.sum (fun _ n => n) :=
        (Finsupp.sum_fintype d (fun _ n => n) (fun _ => rfl)).symm
      have hex_pos : ∃ j₀ : Fin r, d j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hd0 (Finsupp.ext hall)
      obtain ⟨j₀, hj₀⟩ := hex_pos
      have hj0_le : d j₀ ≤ 1 := by
        have hle := Finset.single_le_sum (f := fun j : Fin r => d j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j₀)
        omega
      have hj0_eq : d j₀ = 1 := by omega
      have hrest0 : ∀ j : Fin r, j ≠ j₀ → d j = 0 := by
        intro j hjne
        have hpair : d j₀ + d j ≤ ∑ k : Fin r, d k := by
          have hsub : ({j₀, j} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin r => d k) hsub
            (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_pair (Ne.symm hjne)] at hs
          exact hs
        omega
      refine hex j₀ (Finsupp.ext fun j => ?_)
      by_cases hj : j = j₀
      · subst hj; simp [hj0_eq]
      · rw [hrest0 j hj, Finsupp.single_eq_of_ne hj]

/-- Build an `AffineMapC r s` from `s` affine polynomials in `r` variables. -/
def affineMapOfPolys {r s : ℕ} (g : Fin s → MvPolynomial (Fin r) ℂ) : AffineMapC r s where
  const a := (g a).coeff 0
  lin a j := (g a).coeff (Finsupp.single j 1)

lemma affineMapOfPolys_coordPoly {r s : ℕ} (g : Fin s → MvPolynomial (Fin r) ℂ)
    (hg : ∀ a, (g a).totalDegree ≤ 1) (a : Fin s) :
    (affineMapOfPolys g).coordPoly a = g a :=
  (eq_affine_of_totalDegree_le_one (g a) (hg a)).symm

lemma affineMapOfPolys_pullback_X {r s : ℕ} (g : Fin s → MvPolynomial (Fin r) ℂ)
    (hg : ∀ a, (g a).totalDegree ≤ 1) (a : Fin s) :
    (affineMapOfPolys g).pullback (X a) = g a := by
  rw [AffineMapC.pullback_X]
  exact affineMapOfPolys_coordPoly g hg a

lemma affineMapOfPolys_eval {r s : ℕ} (g : Fin s → MvPolynomial (Fin r) ℂ)
    (hg : ∀ a, (g a).totalDegree ≤ 1) (x : Fin r → ℂ) (a : Fin s) :
    (affineMapOfPolys g).eval x a = MvPolynomial.eval x (g a) := by
  rw [← AffineMapC.eval_coordPoly, affineMapOfPolys_coordPoly g hg a]

/-! ### 2. Lifting Reachability and `FullFuture` from `b` Disjoint Connected Segments -/

private lemma sigma_fin_cast_eq {b L : ℕ} (W : OrderedWord b L)
    {t₁ t₂ : Fin (L + 1)} (h : t₁ = t₂) (i : Fin (W.w t₂)) :
    (⟨t₁, (congrArg W.w h.symm) ▸ i⟩ : W.Vertex) = ⟨t₂, i⟩ := by
  subst h; rfl

private lemma orderedWord_m_congr {b L : ℕ} (W : OrderedWord b L)
    {t₁ t₂ : Fin L} (ht : t₁ = t₂)
    {i₁ : Fin (W.w t₁.castSucc)} {i₂ : Fin (W.w t₂.castSucc)}
    {j₁ : Fin (W.w t₁.succ)} {j₂ : Fin (W.w t₂.succ)}
    (hi : i₁.1 = i₂.1) (hj : j₁.1 = j₂.1) :
    W.m t₁ i₁ j₁ = W.m t₂ i₂ j₂ := by
  subst ht
  congr 1 <;> exact Fin.ext ‹_›

private lemma orderedWord_fwdAdj_of_eq {b L : ℕ} (W : OrderedWord b L)
    {t : Fin L} {t₀ t₁ : Fin (L + 1)} (h₀ : t₀ = t.castSucc) (h₁ : t₁ = t.succ)
    {i : Fin (W.w t₀)} {j : Fin (W.w t₁)}
    (hm : 0 < W.m t ⟨i.1, by rw [← h₀]; exact i.2⟩ ⟨j.1, by rw [← h₁]; exact j.2⟩) :
    W.FwdAdj ⟨t₀, i⟩ ⟨t₁, j⟩ := by
  subst h₀; subst h₁
  exact ⟨t, i, j, rfl, rfl, hm⟩

lemma orderedWord_reaches_of_slice {b L lo hi : ℕ} (W : OrderedWord b L)
    (hlo : lo ≤ hi) (hhi : hi ≤ L)
    {u v : (W.slice lo hi hlo hhi).Vertex}
    (h : (W.slice lo hi hlo hhi).Reaches u v) :
    W.Reaches ⟨⟨lo + u.1.1, by have := u.1.2; omega⟩, u.2⟩
              ⟨⟨lo + v.1.1, by have := v.1.2; omega⟩, v.2⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hstep ih =>
    rcases hstep with ⟨t, i, j, hy, hz, hm⟩
    have hlift : W.FwdAdj
        ⟨⟨lo + y.1.1, by have := y.1.2; omega⟩, y.2⟩
        ⟨⟨lo + z.1.1, by have := z.1.2; omega⟩, z.2⟩ := by
      subst hy; subst hz
      let tW : Fin L := ⟨lo + t.1, by have := t.2; omega⟩
      have h₀ : (⟨lo + t.castSucc.1, by have := t.2; omega⟩ : Fin (L + 1)) = tW.castSucc := by
        ext; simp [tW]
      have h₁ : (⟨lo + t.succ.1, by have := t.2; omega⟩ : Fin (L + 1)) = tW.succ := by
        ext; simp [tW]; omega
      refine orderedWord_fwdAdj_of_eq W h₀ h₁ ?_
      have heq : W.m tW ⟨i.1, by rw [← h₀]; exact i.2⟩ ⟨j.1, by rw [← h₁]; exact j.2⟩ =
          (W.slice lo hi hlo hhi).m t i j :=
        orderedWord_m_congr W rfl rfl rfl
      rwa [heq]
    exact ih.tail hlift

lemma orderedWord_isConnected_of_eq {b L₁ L₂ : ℕ} (hL : L₁ = L₂)
    (W₁ : OrderedWord b L₁) (W₂ : OrderedWord b L₂)
    (hw : ∀ t : Fin (L₁ + 1), W₁.w t = W₂.w ⟨t.1, by omega⟩)
    (hm : ∀ (t : Fin L₁) (i : Fin (W₁.w t.castSucc)) (j : Fin (W₁.w t.succ)),
      W₁.m t i j = W₂.m ⟨t.1, by omega⟩
        ⟨i.1, by have := hw t.castSucc; exact lt_of_lt_of_eq i.2 this⟩
        ⟨j.1, by have := hw t.succ; exact lt_of_lt_of_eq j.2 this⟩)
    (h₂ : W₂.IsConnected) : W₁.IsConnected := by
  subst hL
  intro u v
  let toW2 (x : W₁.Vertex) : W₂.Vertex := ⟨x.1, ⟨x.2.1, lt_of_lt_of_eq x.2.2 (hw x.1)⟩⟩
  let toW1 (x : W₂.Vertex) : W₁.Vertex := ⟨x.1, ⟨x.2.1, lt_of_lt_of_eq x.2.2 (hw x.1).symm⟩⟩
  have h12 : ∀ x : W₁.Vertex, toW1 (toW2 x) = x := fun ⟨_, _⟩ => rfl
  have hrel := h₂ (toW2 u) (toW2 v)
  have hmap : ∀ {x y : W₂.Vertex}, W₂.ConnectedRel x y → W₁.ConnectedRel (toW1 x) (toW1 y) := by
    intro x y h
    induction h with
    | refl => exact .refl
    | @tail a c _ hstep ih =>
      refine ih.tail ?_
      rcases hstep with ⟨t, i, j, rfl, rfl, hij⟩ | ⟨t, i, j, rfl, rfl, hij⟩
      · left
        refine ⟨t, ⟨i.1, lt_of_lt_of_eq i.2 (hw t.castSucc).symm⟩,
          ⟨j.1, lt_of_lt_of_eq j.2 (hw t.succ).symm⟩, rfl, rfl, ?_⟩
        rw [hm t]; exact hij
      · right
        refine ⟨t, ⟨i.1, lt_of_lt_of_eq i.2 (hw t.castSucc).symm⟩,
          ⟨j.1, lt_of_lt_of_eq j.2 (hw t.succ).symm⟩, rfl, rfl, ?_⟩
        rw [hm t]; exact hij
  simpa only [h12] using hmap hrel

/-- Any vertex at date `t₀` followed by `b` step-disjoint connected segments inside `[t₀, L]`
satisfies `VarWordRep.FullFuture W ⟨t₀, i₀⟩`. -/
theorem fullFuture_of_b_connected_segments {X b L : ℕ} {W : OrderedWord b L}
    (hX : 1 ≤ X) (s : Realization X b L W) (t₀ : Fin (L + 1))
    (seg : Fin b → ℕ × ℕ)
    (hseg_ge : ∀ k, t₀.1 ≤ (seg k).1)
    (hseg_lt : ∀ k, (seg k).1 < (seg k).2)
    (hseg_le : ∀ k, (seg k).2 ≤ L)
    (hseg_disj : ∀ k₁ k₂ : Fin b, k₁ < k₂ → (seg k₁).2 ≤ (seg k₂).1)
    (hseg_conn : ∀ k, (W.slice (seg k).1 (seg k).2 (hseg_lt k).le (hseg_le k)).IsConnected)
    (i₀ : Fin (W.w t₀)) :
    VarWordRep.FullFuture W ⟨t₀, i₀⟩ := by
  intro j_end
  let W_suf := W.slice t₀.1 L (by omega) le_rfl
  let s_suf := s.slice t₀.1 L (by omega) le_rfl
  let seg' : Fin b → ℕ × ℕ := fun k => ((seg k).1 - t₀.1, (seg k).2 - t₀.1)
  have hseg'_lt : ∀ k, (seg' k).1 < (seg' k).2 := fun k => by
    have := hseg_ge k; have := hseg_lt k; dsimp [seg']; omega
  have hseg'_le : ∀ k, (seg' k).2 ≤ L - t₀.1 := fun k => by
    have := hseg_le k; dsimp [seg']; omega
  have hseg'_disj : ∀ k₁ k₂ : Fin b, k₁ < k₂ → (seg' k₁).2 ≤ (seg' k₂).1 := fun k₁ k₂ hlt => by
    have := hseg_disj k₁ k₂ hlt; have := hseg_ge k₁; have := hseg_ge k₂; dsimp [seg']; omega
  have hseg'_conn : ∀ k,
      (W_suf.slice (seg' k).1 (seg' k).2 (hseg'_lt k).le (hseg'_le k)).IsConnected := fun k => by
    have hL : (seg' k).2 - (seg' k).1 = (seg k).2 - (seg k).1 := by
      have := hseg_ge k; have := hseg_lt k; dsimp [seg']; omega
    refine orderedWord_isConnected_of_eq hL _ (W.slice (seg k).1 (seg k).2 (hseg_lt k).le (hseg_le k))
      (fun t => ?_) (fun t i j => ?_) (hseg_conn k)
    · dsimp [OrderedWord.slice, W_suf, seg']
      congr 1; ext; dsimp; have := hseg_ge k; omega
    · dsimp [OrderedWord.slice, W_suf, seg']
      refine orderedWord_m_congr W ?_ rfl rfl
      ext; dsimp; have := hseg_ge k; omega
  have h0_eq : (⟨t₀.1 + (0 : Fin (L - t₀.1 + 1)).1, by omega⟩ : Fin (L + 1)) = t₀ := by
    ext; simp
  have hlast_eq : (⟨t₀.1 + (Fin.last (L - t₀.1)).1, by omega⟩ : Fin (L + 1)) = Fin.last L := by
    ext; simp; omega
  let i₀' : Fin (W_suf.w 0) := (congrArg W.w h0_eq.symm) ▸ i₀
  let j_end' : Fin (W_suf.w (Fin.last (L - t₀.1))) := (congrArg W.w hlast_eq.symm) ▸ j_end
  have hreach_suf : W_suf.Reaches ⟨0, i₀'⟩ ⟨Fin.last (L - t₀.1), j_end'⟩ :=
    s_suf.reachability hX seg' hseg'_lt hseg'_le hseg'_disj hseg'_conn i₀' j_end'
  have hlifted := orderedWord_reaches_of_slice W (by omega : t₀.1 ≤ L) le_rfl hreach_suf
  have hsrc : (⟨⟨t₀.1 + (0 : Fin (L - t₀.1 + 1)).1, by omega⟩, i₀'⟩ : W.Vertex) = ⟨t₀, i₀⟩ :=
    sigma_fin_cast_eq W h0_eq i₀
  have hdst : (⟨⟨t₀.1 + (Fin.last (L - t₀.1)).1, by omega⟩, j_end'⟩ : W.Vertex) = ⟨Fin.last L, j_end⟩ :=
    sigma_fin_cast_eq W hlast_eq j_end
  rwa [hsrc, hdst] at hlifted

/-! ### 3. Pullback Homomorphisms on Coordinate Rings and Function Fields -/

section PullbackHoms

variable {r₁ r₂ : ℕ} (P : Ideal (MvPolynomial (Fin r₁) ℂ)) (φ : AffineMapC r₁ r₂)

instance isPrime_comap_pullback [P.IsPrime] : (P.comap φ.pullback.toRingHom).IsPrime :=
  Ideal.IsPrime.comap φ.pullback.toRingHom

/-- Coordinate-ring embedding `ℂ[V(Q)] →ₐ[ℂ] ℂ[V(P)]` for `Q = P.comap φ.pullback`. -/
def projCoordHom : Coord (P.comap φ.pullback.toRingHom) →ₐ[ℂ] Coord P :=
  Ideal.Quotient.liftₐ (P.comap φ.pullback.toRingHom) ((Ideal.Quotient.mkₐ ℂ P).comp φ.pullback)
    fun _ hf => by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hf

lemma projCoordHom_mk (f : MvPolynomial (Fin r₂) ℂ) :
    projCoordHom P φ (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk P (φ.pullback f) := rfl

lemma projCoordHom_injective : Function.Injective (projCoordHom P φ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [projCoordHom_mk] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change φ.pullback f ∈ P
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx

lemma projFuncHom_comp_inj [P.IsPrime] :
    Function.Injective ((IsScalarTower.toAlgHom ℂ (Coord P) (Func P)).comp (projCoordHom P φ)) :=
  fun _ _ h => projCoordHom_injective P φ (IsFractionRing.injective (Coord P) (Func P) h)

/-- Function-field embedding `ℂ(V(Q)) →ₐ[ℂ] ℂ(V(P))` for `Q = P.comap φ.pullback`. -/
def projFuncHom [P.IsPrime] : Func (P.comap φ.pullback.toRingHom) →ₐ[ℂ] Func P :=
  IsFractionRing.liftAlgHom (R := ℂ) (A := Coord (P.comap φ.pullback.toRingHom))
    (K := Func (P.comap φ.pullback.toRingHom))
    (g := (IsScalarTower.toAlgHom ℂ (Coord P) (Func P)).comp (projCoordHom P φ))
    (projFuncHom_comp_inj P φ)

lemma projFuncHom_injective [P.IsPrime] : Function.Injective (projFuncHom P φ) :=
  (projFuncHom P φ).toRingHom.injective

lemma projFuncHom_algebraMap [P.IsPrime] (z : Coord (P.comap φ.pullback.toRingHom)) :
    projFuncHom P φ (algebraMap (Coord (P.comap φ.pullback.toRingHom))
      (Func (P.comap φ.pullback.toRingHom)) z) =
      algebraMap (Coord P) (Func P) (projCoordHom P φ z) := by
  change IsFractionRing.liftAlgHom (projFuncHom_comp_inj P φ) (algebraMap _ _ z) = _
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

lemma projFuncHom_onVar [P.IsPrime] (f : MvPolynomial (Fin r₂) ℂ) :
    projFuncHom P φ (onVar (P.comap φ.pullback.toRingHom) f) = onVar P (φ.pullback f) :=
  projFuncHom_algebraMap P φ (Ideal.Quotient.mk _ f)

end PullbackHoms

/-! ### 4. Curve Dimension `= 1` Under Full-Future Projection (`exact_prefix_varDim_eq_one`) -/

private lemma mul_prod_div_helper {E : Type*} [Field E] {a b p y : E} (hb : b ≠ 0) :
    a * p * y = b * p * (a / b * y) := by
  field_simp [hb]

/-- Polymorphic denominator clearing: if `E` is algebraic over `IntermediateField.adjoin ℂ {g₀}`,
then `E` is algebraic over the subalgebra `Algebra.adjoin ℂ (Set.range (fun _ : Fin 1 => g₀))`. -/
private lemma isAlgebraic_adjoin_range_of_intermediateField {E : Type*} [Field E] [Algebra ℂ E]
    {g₀ : E} (hE_alg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({g₀} : Set E)) E) :
    Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun _ : Fin 1 => g₀)) E := by
  classical
  let K₀ : IntermediateField ℂ E := IntermediateField.adjoin ℂ ({g₀} : Set E)
  let R₀ := Algebra.adjoin ℂ (Set.range fun _ : Fin 1 => g₀)
  have hK₀_frac : ∀ z : K₀, ∃ a b : R₀, (b : E) ≠ 0 ∧ (z : E) = (a : E) / (b : E) := by
    let Fsub : IntermediateField ℂ E :=
      { carrier := {y : E | ∃ a b : R₀, (b : E) ≠ 0 ∧ y = (a : E) / (b : E)}
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ * b₂ + b₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
            rw [div_add_div _ _ hb₁ hb₂]; simp only [Subalgebra.coe_add, Subalgebra.coe_mul]⟩
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by simp [div_mul_div_comm]⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        algebraMap_mem' := fun c => ⟨algebraMap ℂ R₀ c, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro _ ⟨a, b, hb, rfl⟩
          by_cases ha : (a : E) = 0
          · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
          · exact ⟨b, a, ha, by simp [inv_div]⟩ }
    have hle : K₀ ≤ Fsub := IntermediateField.adjoin_le_iff.mpr (by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨⟨g₀, Algebra.subset_adjoin ⟨0, rfl⟩⟩, 1, one_ne_zero, by simp⟩)
    intro z; exact hle z.2
  refine ⟨fun y => ?_⟩
  obtain ⟨f, hf_ne, hf_ev⟩ := hE_alg.isAlgebraic y
  choose af bf hbf hfrac using fun j : Fin (f.natDegree + 1) => hK₀_frac (f.coeff j.1)
  let D_R : R₀ := ∏ j : Fin (f.natDegree + 1), bf j
  let f_R : Polynomial R₀ := ∑ j : Fin (f.natDegree + 1),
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
      have hprod_ne : (∏ k ∈ Finset.univ.erase jtop, (bf k : E)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ => hbf k
      have ha0 : (af jtop : E) = 0 := (mul_eq_zero.mp hval).resolve_right hprod_ne
      have hlc0 : ((f.coeff f.natDegree : K₀) : E) = 0 := by
        change ((f.coeff jtop.1 : K₀) : E) = 0
        rw [hfrac jtop, ha0, zero_div]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne (Subtype.ext hlc0)
    · intro j _ hne; exact if_neg (fun h => hne (Fin.ext h.symm))
    · intro h; exact absurd (Finset.mem_univ jtop) h
  · simp only [f_R, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    have hterm : ∀ j : Fin (f.natDegree + 1),
        algebraMap R₀ E (af j) * algebraMap R₀ E (∏ k ∈ Finset.univ.erase j, bf k) * y ^ j.1 =
        (D_R : E) * (((f.coeff j.1 : K₀) : E) * y ^ j.1) := fun j => by
      have hprod_eq : algebraMap R₀ E (∏ k ∈ Finset.univ.erase j, bf k) =
          ∏ k ∈ Finset.univ.erase j, (bf k : E) := SubmonoidClass.coe_finsetProd _ _
      rw [hprod_eq]
      change ((af j : E) * ∏ k ∈ Finset.univ.erase j, (bf k : E)) * y ^ j.1 = _
      rw [hfrac j]
      have hD_split : (D_R : E) = (bf j : E) * ∏ k ∈ Finset.univ.erase j, (bf k : E) := by
        simp only [D_R, SubmonoidClass.coe_finsetProd]
        exact (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
      rw [hD_split]
      exact mul_prod_div_helper (hbf j)
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
    have hsum0 : ∑ j : Fin (f.natDegree + 1), ((f.coeff j.1 : K₀) : E) * y ^ j.1 = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ((f.coeff j : K₀) : E) * y ^ j)]
      simpa [Polynomial.aeval_eq_sum_range, Algebra.smul_def] using hf_ev
    rw [hsum0, mul_zero]

/-- If `x` is algebraic over `Algebra.adjoin ℂ S`, it is algebraic over `IntermediateField.adjoin ℂ S`. -/
private lemma isAlgebraic_intermediateField_of_adjoin {E : Type*} [Field E] [Algebra ℂ E]
    {S : Set E} {x : E} (h : IsAlgebraic (Algebra.adjoin ℂ S) x) :
    IsAlgebraic (IntermediateField.adjoin ℂ S) x := by
  let R := Algebra.adjoin ℂ S
  let K := IntermediateField.adjoin ℂ S
  have hle : R ≤ K.toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin ℂ S)
  let emb : R →+* K :=
    { toFun := fun r => ⟨r.1, hle r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hemb_inj : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (Subtype.val : K → E) h)
  obtain ⟨p, hp_ne, hp_ev⟩ := h
  refine ⟨p.map emb, (Polynomial.map_ne_zero_iff hemb_inj).mpr hp_ne, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hp_ev

/-- **§4 Key Projection Theorem (`exact_prefix_varDim_eq_one`):**
If `R : VarWordRep P W` is exact and `vert : Fin s → W.Vertex` (`0 < s`) is any nonempty
family of vertices satisfying `VarWordRep.FullFuture W`, then the prime ideal `Q` cut out
on `ℂ^s` by pulling back `P` along the coordinates `R.poly (vert a)` has `varDim Q = 1`. -/
theorem exact_prefix_varDim_eq_one {r b L s : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
    {W : OrderedWord b L} (R : VarWordRep P W) (hEx : R.Exact)
    (hs : 0 < s) (vert : Fin s → W.Vertex) (hff : ∀ a : Fin s, VarWordRep.FullFuture W (vert a)) :
    let φ := affineMapOfPolys (fun a : Fin s => R.poly (vert a).1 (vert a).2)
    varDim (P.comap φ.pullback.toRingHom) = 1 := by
  classical
  intro φ
  set Q : Ideal (MvPolynomial (Fin s) ℂ) := P.comap φ.pullback.toRingHom
  let ι : Func Q →ₐ[ℂ] Func P := projFuncHom P φ
  have hι_inj : Function.Injective ι := projFuncHom_injective P φ
  have hcoord : ∀ a : Fin s, ι (onVar Q (X a)) = R.f (vert a).1 (vert a).2 := fun a => by
    rw [projFuncHom_onVar, affineMapOfPolys_pullback_X _ (fun j => R.deg _ _)]
    rfl
  let a₀ : Fin s := ⟨0, hs⟩
  let g₀ : Func Q := onVar Q (X a₀)
  have hg₀_trans : Transcendental ℂ g₀ := by
    intro halg
    have hmap : IsAlgebraic ℂ (ι g₀) := isAlgebraic_algHom_map ι halg
    rw [hcoord a₀] at hmap
    exact R.trans (vert a₀).1 (vert a₀).2 hmap
  have hg₀_ind : AlgebraicIndependent ℂ (fun _ : Fin 1 => g₀) :=
    algebraicIndependent_unique_type_iff.mpr hg₀_trans
  let K₀ : IntermediateField ℂ (Func Q) := IntermediateField.adjoin ℂ ({g₀} : Set (Func Q))
  -- Every coordinate `onVar Q (X a)` is algebraic over `K₀`, else `{a₀, a}` gives an independent pair!
  have hall_alg : ∀ a : Fin s, IsAlgebraic K₀ (onVar Q (X a)) := by
    intro a
    refine isAlgebraic_intermediateField_of_adjoin ?_
    by_contra htr_R
    let pairQ : Fin 2 → Func Q := ![g₀, onVar Q (X a)]
    have hpair_ind : AlgebraicIndependent ℂ pairQ := by
      rw [AlgebraicIndependent.iff_transcendental_adjoin_image (1 : Fin 2)]
      have hset : pairQ '' ({(1 : Fin 2)}ᶜ) = {g₀} := by
        ext x
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          fin_cases i
          · rfl
          · exact absurd rfl hi
        · rintro rfl
          exact ⟨0, by decide, rfl⟩
      rw [hset]
      refine ⟨?_, htr_R⟩
      have hsub : (fun j : {j : Fin 2 // j ≠ 1} => pairQ j) =
          (fun _ : Fin 1 => g₀) ∘ (fun _ => 0) := by
        ext ⟨j, hj⟩
        fin_cases j
        · rfl
        · exact absurd rfl hj
      rw [hsub]
      refine hg₀_ind.comp (fun _ => 0) fun ⟨j₁, h₁⟩ ⟨j₂, h₂⟩ _ => ?_
      fin_cases j₁ <;> fin_cases j₂
      · rfl
      · exact absurd rfl h₂
      · exact absurd rfl h₁
      · exact absurd rfl h₁
    have hpair_P : AlgebraicIndependent ℂ (fun i : Fin 2 => ι (pairQ i)) :=
      hpair_ind.map' (f := ι) hι_inj
    let idxPair : Fin 2 → W.Vertex := ![vert a₀, vert a]
    have heq_f : (fun i : Fin 2 => ι (pairQ i)) = (fun i : Fin 2 => R.f (idxPair i).1 (idxPair i).2) := by
      ext i
      fin_cases i
      · exact hcoord a₀
      · exact hcoord a
    rw [heq_f] at hpair_P
    exact R.no_independent_pair hEx idxPair (fun i => by fin_cases i <;> exact hff _) hpair_P
  -- Therefore `Func Q` is finite (hence algebraic) over `K₀`.
  have hE_alg : Algebra.IsAlgebraic K₀ (Func Q) := by
    let Sgen : Set (Func Q) := Set.range fun a : Fin s => onVar Q (X a)
    have htop : IntermediateField.adjoin K₀ Sgen = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := Coord Q) y
      obtain ⟨fu, rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨fv, rfl⟩ := Ideal.Quotient.mk_surjective v
      have hmem : ∀ f : MvPolynomial (Fin s) ℂ, onVar Q f ∈ IntermediateField.adjoin K₀ Sgen := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c =>
          have hc : onVar Q (MvPolynomial.C c) = algebraMap K₀ (Func Q) (algebraMap ℂ K₀ c) := by
            rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
          rw [hc]
          exact IntermediateField.algebraMap_mem _ _
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | mul_X p a hp =>
          rw [map_mul]
          exact mul_mem hp (IntermediateField.subset_adjoin K₀ Sgen ⟨a, rfl⟩)
      exact div_mem (hmem fu) (hmem fv)
    have : Module.Finite K₀ (IntermediateField.adjoin K₀ Sgen) :=
      IntermediateField.finiteDimensional_adjoin fun x hx => by
        obtain ⟨a, rfl⟩ := hx
        exact (hall_alg a).isIntegral
    have : Module.Finite K₀ (Func Q) :=
      Module.Finite.equiv ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
    exact Algebra.IsAlgebraic.of_finite K₀ (Func Q)
  have htb : IsTranscendenceBasis ℂ (fun _ : Fin 1 => g₀) := by
    rw [AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic hg₀_ind]
    exact isAlgebraic_adjoin_range_of_intermediateField hE_alg
  have hcard := htb.cardinalMk_eq_trdeg
  rw [trdeg_funcField_eq_varDim Q, Cardinal.mk_fintype, Fintype.card_fin] at hcard
  exact_mod_cast hcard.symm

/-! ### 5. Bridging `VarWordRep` to `CurveWordRep` and Subword Projection -/

/-- Package a `VarWordRep Q W` on a dimension-1 prime `Q` with `varDeg Q ≤ D` as a `CurveWordRep`. -/
def VarWordRep.toCurveWordRep {r b L D : ℕ} {Q : Ideal (MvPolynomial (Fin r) ℂ)} [Q.IsPrime]
    {W : OrderedWord b L} (R : VarWordRep Q W) (h1 : varDim Q = 1) (hd : varDeg Q ≤ D) :
    CurveWordRep (toAffineCurve Q h1 hd) W where
  poly := R.poly
  deg_le := R.deg
  nonconst t i := (onVar_transcendental_iff (P := Q) (R.poly t i)).mp (R.trans t i)
  transfer_eq t i := by
    change U (W.e t.castSucc i) (Ideal.Quotient.mk Q (R.poly t.castSucc i)) =
      ∏ j, Ideal.Quotient.mk Q (R.poly t.succ j) ^ W.m t i j
    apply IsFractionRing.injective (Coord Q) (Func Q)
    have hU : algebraMap (Coord Q) (Func Q)
        (U (W.e t.castSucc i) (Ideal.Quotient.mk Q (R.poly t.castSucc i))) =
        U (W.e t.castSucc i) (onVar Q (R.poly t.castSucc i)) := by
      simp [U, onVar, map_sum, map_pow]
    rw [hU, R.row t i]
    simp [onVar, map_prod, map_pow]

lemma VarWordRep.toCurveWordRep_isExact_iff {r b L D : ℕ}
    {Q : Ideal (MvPolynomial (Fin r) ℂ)} [Q.IsPrime] {W : OrderedWord b L}
    (R : VarWordRep Q W) (h1 : varDim Q = 1) (hd : varDeg Q ≤ D) :
    (R.toCurveWordRep h1 hd).IsExact ↔ R.Exact := by
  constructor
  · intro h t v i; exact h v t i
  · intro h v t i; exact h t v i

/-- Convert any `CurveWordRep C W` back to a `VarWordRep C.P W`. -/
def CurveWordRep.toVarWordRep {r D b L : ℕ} {C : AffineCurve r D} {W : OrderedWord b L}
    (R : CurveWordRep C W) : @VarWordRep r b L C.P C.isPrime W := by
  letI : C.P.IsPrime := C.isPrime
  exact
    { poly := R.poly
      deg := R.deg_le
      trans := fun t i => (onVar_transcendental_iff (P := C.P) (R.poly t i)).mpr (R.nonconst t i)
      row := fun t i => R.transfer_eq_func t i }

/-- Project an exact `VarWordRep P W` onto a contiguous subword `W' = W.slice lo hi hlo hhi`
whose vertices all satisfy `FullFuture W`, yielding an `AffineCurve` of degree `≤ D` and an
exact `CurveWordRep` whose coordinates are literally the subword's prime variables `X a`. -/
theorem VarWordRep.projectSubword {r b L D lo hi : ℕ} {P : Ideal (MvPolynomial (Fin r) ℂ)}
    [P.IsPrime] {W : OrderedWord b L}
    (R : VarWordRep P W) (hEx : R.Exact) (hD : varDeg P ≤ D)
    (hlo : lo ≤ hi) (hhi : hi ≤ L)
    (hff : ∀ (t : Fin (hi - lo + 1)) (i : Fin ((W.slice lo hi hlo hhi).w t)),
      VarWordRep.FullFuture W ⟨⟨lo + t.1, by have := t.2; omega⟩, i⟩) :
    let W' := W.slice lo hi hlo hhi
    let s := Fintype.card W'.Vertex
    let eV : W'.Vertex ≃ Fin s := Fintype.equivFin W'.Vertex
    let vert : Fin s → W.Vertex := fun a =>
      let v := eV.symm a
      ⟨⟨lo + v.1.1, by have := v.1.2; omega⟩, v.2⟩
    let φ : AffineMapC r s := affineMapOfPolys (fun a => R.poly (vert a).1 (vert a).2)
    ∃ (C : AffineCurve s D) (R' : CurveWordRep C W'),
      C.P = P.comap φ.pullback.toRingHom ∧
      R'.IsExact ∧
      (∀ t i, R'.poly t i = X (eV ⟨t, i⟩)) ∧
      (∀ {X_n : ℕ} (x : Fin r → ℂ) (sr : Realization X_n b L W),
        x ∈ MvPolynomial.zeroLocus ℂ P →
        (∀ t i, MvPolynomial.eval x (R.poly t i) = (sr.P t i : ℂ)) →
        R'.MatchesIntRealization (fun a => (sr.P (vert a).1 (vert a).2 : ℤ))
          (sr.slice lo hi hlo hhi)) := by
  classical
  intro W' s eV vert φ
  have hs_pos : 0 < s := by
    have : Nonempty W'.Vertex := ⟨⟨0, ⟨0, W'.w_pos 0⟩⟩⟩
    exact Fintype.card_pos
  have hff_vert : ∀ a : Fin s, VarWordRep.FullFuture W (vert a) := fun a =>
    hff (eV.symm a).1 (eV.symm a).2
  set Q : Ideal (MvPolynomial (Fin s) ℂ) := P.comap φ.pullback.toRingHom
  have hdimQ : varDim Q = 1 := exact_prefix_varDim_eq_one R hEx hs_pos vert hff_vert
  have hdegQ : varDeg Q ≤ varDeg P := ag3_linear_projection_curve φ Q rfl hdimQ
  let C : AffineCurve s D := toAffineCurve Q hdimQ (hdegQ.trans hD)
  let ι : Func Q →ₐ[ℂ] Func P := projFuncHom P φ
  have hι_inj : Function.Injective ι := projFuncHom_injective P φ
  let R_slice : VarWordRep P W' := R.slice lo hi hlo hhi
  have hR_slice_ex : R_slice.Exact := R.slice_exact hlo hhi (fun t _ _ => hEx t)
  have hvert_eq : ∀ (t : Fin (hi - lo + 1)) (i : Fin (W'.w t)),
      vert (eV ⟨t, i⟩) = ⟨⟨lo + t.1, by have := t.2; omega⟩, i⟩ := fun t i => by
    have h := eV.symm_apply_apply ⟨t, i⟩
    exact congrArg (fun v : W'.Vertex => (⟨⟨lo + v.1.1, by have := v.1.2; omega⟩, v.2⟩ : W.Vertex)) h
  have hpull : ∀ (t : Fin (hi - lo + 1)) (i : Fin (W'.w t)),
      φ.pullback (X (eV ⟨t, i⟩)) = R_slice.poly t i := fun t i => by
    rw [affineMapOfPolys_pullback_X _ (fun a => R.deg _ _), hvert_eq t i]
    rfl
  let Rvar : VarWordRep Q W' :=
    { poly := fun t i => X (eV ⟨t, i⟩)
      deg := fun _ _ => by simp [MvPolynomial.totalDegree_X]
      trans := fun t i halg => by
        have hmap := isAlgebraic_algHom_map ι halg
        rw [projFuncHom_onVar, hpull t i] at hmap
        exact R_slice.trans t i hmap
      row := fun t i => by
        apply hι_inj
        have hU : ι (U (W'.e t.castSucc i) (onVar Q (X (eV ⟨t.castSucc, i⟩)))) =
            U (W'.e t.castSucc i) (ι (onVar Q (X (eV ⟨t.castSucc, i⟩)))) := by
          simp [U, map_sum, map_pow]
        rw [hU, map_prod]
        have hprod : ∏ j : Fin (W'.w t.succ), ι (onVar Q (X (eV ⟨t.succ, j⟩)) ^ W'.m t i j) =
            ∏ j : Fin (W'.w t.succ), onVar P (R_slice.poly t.succ j) ^ W'.m t i j := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [map_pow, projFuncHom_onVar, hpull]
        rw [hprod, projFuncHom_onVar, hpull]
        exact R_slice.row t i }
  have hRvar_ex : Rvar.Exact :=
    R_slice.exactness_descends_projection Rvar ι
      (fun t i => by change ι (onVar Q (X (eV ⟨t, i⟩))) = _; rw [projFuncHom_onVar, hpull]; rfl)
      hR_slice_ex
  let R' : CurveWordRep C W' := Rvar.toCurveWordRep hdimQ (hdegQ.trans hD)
  refine ⟨C, R', rfl, (Rvar.toCurveWordRep_isExact_iff hdimQ (hdegQ.trans hD)).mpr hRvar_ex,
    fun _ _ => rfl, ?_⟩
  intro X_n x sr hx_zero hx_match
  have hφ_eq : φ.eval x = fun a => ((sr.P (vert a).1 (vert a).2 : ℤ) : ℂ) := by
    ext a
    rw [affineMapOfPolys_eval _ (fun j => R.deg _ _), hx_match]
    simp
  constructor
  · rw [← hφ_eq, MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    change MvPolynomial.eval (φ.eval x) f = 0
    rw [← AffineMapC.eval_pullback]
    exact (MvPolynomial.mem_zeroLocus_iff.mp hx_zero) (φ.pullback f) hf
  · intro t i
    change MvPolynomial.eval (fun a => ((sr.P (vert a).1 (vert a).2 : ℤ) : ℂ)) (X (eV ⟨t, i⟩)) = _
    rw [MvPolynomial.eval_X, hvert_eq t i]
    simp [Realization.slice]

/-! ### 6. Affine Span Submodule, Rank, `AffineCurve.toAffineSpan`, and Full-Rank Isomorphisms -/

/-- The `ℂ`-linear span of `1` and a finite family of affine coordinate classes in `Coord P`. -/
def affineSpanOfFamily {r m : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ))
    (g : Fin m → MvPolynomial (Fin r) ℂ) : Submodule ℂ (Coord P) :=
  Submodule.span ℂ (insert (1 : Coord P) (Set.range fun a : Fin m => Ideal.Quotient.mk P (g a)))

/-- The `ℂ`-linear span of `1` and all ambient coordinate functions `X_0, ..., X_{r-1}` in `Coord P`. -/
def ambientAffineSpan {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) : Submodule ℂ (Coord P) :=
  affineSpanOfFamily P (fun a : Fin r => X a)

/-- The `ℂ`-linear span of `1` and all word prime functions of a `CurveWordRep`. -/
def CurveWordRep.spanSubmodule {r D b L : ℕ} {C : AffineCurve r D} {W : OrderedWord b L}
    (R : CurveWordRep C W) : Submodule ℂ (Coord C.P) :=
  Submodule.span ℂ (insert (1 : Coord C.P) (Set.range fun v : W.Vertex => Ideal.Quotient.mk C.P (R.poly v.1 v.2)))

/-- Affine span rank of a `CurveWordRep` (`dim_ℂ span{1, P_{t,i}}` in `Coord C.P`). -/
def CurveWordRep.rank {r D b L : ℕ} {C : AffineCurve r D} {W : OrderedWord b L}
    (R : CurveWordRep C W) : ℕ :=
  Module.finrank ℂ R.spanSubmodule

lemma affineSpanOfFamily_finiteDimensional {r m : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ))
    (g : Fin m → MvPolynomial (Fin r) ℂ) :
    FiniteDimensional ℂ (affineSpanOfFamily P g) :=
  FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).insert 1)

lemma ambientAffineSpan_finrank_le {r : ℕ} (P : Ideal (MvPolynomial (Fin r) ℂ)) :
    Module.finrank ℂ (ambientAffineSpan P) ≤ r + 1 := by
  classical
  let s : Finset (Coord P) := insert 1 (Finset.univ.image fun a : Fin r => Ideal.Quotient.mk P (X a))
  have hs_span : ambientAffineSpan P = Submodule.span ℂ (s : Set (Coord P)) := by
    unfold ambientAffineSpan affineSpanOfFamily
    congr 1
    ext x
    simp [s]
  rw [hs_span]
  refine le_trans (finrank_span_le_card (s : Set (Coord P))) ?_
  have hcard : s.card ≤ r + 1 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    have himg : (Finset.univ.image fun a : Fin r => Ideal.Quotient.mk P (X a)).card ≤ r := by
      simpa using Finset.card_image_le (f := fun a : Fin r => Ideal.Quotient.mk P (X a)) (s := Finset.univ)
    omega
  simpa using hcard

lemma CurveWordRep.spanSubmodule_le_ambient {r D b L : ℕ} {C : AffineCurve r D} {W : OrderedWord b L}
    (R : CurveWordRep C W) :
    R.spanSubmodule ≤ ambientAffineSpan C.P := by
  refine Submodule.span_le.mpr ?_
  rintro x (hx | ⟨v, rfl⟩)
  · rw [hx]; exact Submodule.subset_span (Set.mem_insert 1 _)
  · dsimp only
    rw [eq_affine_of_totalDegree_le_one (R.poly v.1 v.2) (R.deg_le v.1 v.2), map_add, map_sum,
      mk_C_eq_smul_one]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert 1 _)))
      (Submodule.sum_mem _ fun j _ => ?_)
    rw [mk_C_mul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨j, rfl⟩))

lemma CurveWordRep.rank_le {r D b L : ℕ} {C : AffineCurve r D} {W : OrderedWord b L}
    (R : CurveWordRep C W) : R.rank ≤ r + 1 := by
  have : FiniteDimensional ℂ (ambientAffineSpan C.P) := affineSpanOfFamily_finiteDimensional C.P _
  exact le_trans (Submodule.finrank_mono R.spanSubmodule_le_ambient) (ambientAffineSpan_finrank_le C.P)

lemma CurveWordRep.two_le_rank {r D b L : ℕ} {C : AffineCurve r D} {W : OrderedWord b L}
    (R : CurveWordRep C W) : 2 ≤ R.rank := by
  have : FiniteDimensional ℂ (ambientAffineSpan C.P) := affineSpanOfFamily_finiteDimensional C.P _
  have : FiniteDimensional ℂ R.spanSubmodule := Submodule.finiteDimensional_of_le R.spanSubmodule_le_ambient
  let v₀ : W.Vertex := ⟨0, ⟨0, W.w_pos 0⟩⟩
  let u₀ : R.spanSubmodule := ⟨1, Submodule.subset_span (Set.mem_insert 1 _)⟩
  let u₁ : R.spanSubmodule := ⟨Ideal.Quotient.mk C.P (R.poly v₀.1 v₀.2),
    Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨v₀, rfl⟩)⟩
  have hli : LinearIndependent ℂ (![u₀, u₁] : Fin 2 → R.spanSubmodule) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : c 0 • (1 : Coord C.P) + c 1 • Ideal.Quotient.mk C.P (R.poly v₀.1 v₀.2) = 0 := by
      have h := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two, u₀, u₁] using h
    have hc1 : c 1 = 0 := by
      by_contra hne
      have hmk : Ideal.Quotient.mk C.P (R.poly v₀.1 v₀.2) =
          Ideal.Quotient.mk C.P (MvPolynomial.C (-(c 0 / c 1))) := by
        rw [mk_C_eq_smul_one]
        have h2 : c 1 • Ideal.Quotient.mk C.P (R.poly v₀.1 v₀.2) = (-c 0) • (1 : Coord C.P) := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hval
        have h3 := congrArg (fun z : Coord C.P => (c 1)⁻¹ • z) h2
        simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3
        rw [h3]; congr 1; field_simp [hne]
      exact R.nonconst v₀.1 v₀.2 (-(c 0 / c 1)) hmk
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero] at hval
      by_contra hne0
      have h10 : (1 : Coord C.P) = 0 := by
        have := congrArg (fun z : Coord C.P => (c 0)⁻¹ • z) hval
        simp [smul_smul, inv_mul_cancel₀ hne0] at this
      have : C.P.IsPrime := C.isPrime
      exact one_ne_zero h10
    intro i; fin_cases i <;> assumption
  unfold CurveWordRep.rank
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

/-- Inductive extraction of a maximal subset `idx : Fin s' → Fin m` such that
`1` together with `{g (idx b)}` is a `ℂ`-basis of `span ({1} ∪ {g a})`. -/
private lemma exists_affine_coord_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v₀ : V) (hv₀ : v₀ ≠ 0) :
    ∀ {m : ℕ} (g : Fin m → V),
      ∃ (s' : ℕ) (_ : s' ≤ m) (idx : Fin s' → Fin m),
        Function.Injective idx ∧
        LinearIndependent ℂ (Option.elim' v₀ (fun b => g (idx b))) ∧
        Submodule.span ℂ (insert v₀ (Set.range g)) =
          Submodule.span ℂ (insert v₀ (Set.range fun b => g (idx b))) := by
  intro m
  induction m with
  | zero =>
    intro g
    refine ⟨0, le_rfl, Fin.elim0, fun a => a.elim0, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc x
      cases x with
      | none =>
        have h0 : c none • v₀ = 0 := by
          rw [Fintype.sum_option] at hc
          simpa using hc
        exact (smul_eq_zero.mp h0).resolve_right hv₀
      | some b => exact b.elim0
    · congr 1
      ext x; simp
  | succ m ih =>
    intro g
    let g_init : Fin m → V := fun a => g a.castSucc
    obtain ⟨s', hs'_le, idx, hidx_inj, hli, hspan⟩ := ih g_init
    let S' := Submodule.span ℂ (insert v₀ (Set.range fun b => g_init (idx b)))
    by_cases hmem : g (Fin.last m) ∈ S'
    · refine ⟨s', Nat.le_succ_of_le hs'_le, fun b => (idx b).castSucc,
        (Fin.castSucc_injective m).comp hidx_inj, hli, ?_⟩
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro x (hx | ⟨a, rfl⟩)
        · rw [hx]; exact Submodule.subset_span (Set.mem_insert v₀ _)
        · refine Fin.lastCases hmem (fun a' => ?_) a
          dsimp only [S']
          rw [← hspan]
          exact Submodule.subset_span (Set.mem_insert_of_mem v₀ ⟨a', rfl⟩)
      · refine Submodule.span_mono ?_
        rintro x (hx | ⟨b, rfl⟩)
        · rw [hx]; exact Set.mem_insert v₀ _
        · exact Set.mem_insert_of_mem v₀ ⟨(idx b).castSucc, rfl⟩
    · let idx' : Fin (s' + 1) → Fin (m + 1) := Fin.snoc (fun b => (idx b).castSucc) (Fin.last m)
      have hidx'_inj : Function.Injective idx' := by
        intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · simp only [idx', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd (congrArg Fin.val hab) (by have := (idx b').2; simp; omega)
        · simp only [idx', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd (congrArg Fin.val hab) (by have := (idx a').2; simp; omega)
        · simp only [idx', Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hidx_inj (Fin.castSucc_injective m hab))
      have hli' : LinearIndependent ℂ (Option.elim' v₀ (fun b => g (idx' b))) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsplit : c none • v₀ +
            (∑ b : Fin s', c (some b.castSucc) • g_init (idx b)) +
            c (some (Fin.last s')) • g (Fin.last m) = 0 := by
          have h1 : ∑ x : Option (Fin (s' + 1)), c x • Option.elim' v₀ (fun b => g (idx' b)) x = 0 := hc
          rw [Fintype.sum_option, Fin.sum_univ_castSucc] at h1
          simpa only [Option.elim', idx', Fin.snoc_castSucc, Fin.snoc_last, g_init, add_assoc] using h1
        have hclast : c (some (Fin.last s')) = 0 := by
          by_contra hne
          have hmem' : g (Fin.last m) ∈ S' := by
            have h1 : c (some (Fin.last s')) • g (Fin.last m) =
                -(c none • v₀ + ∑ b : Fin s', c (some b.castSucc) • g_init (idx b)) :=
              eq_neg_of_add_eq_zero_right hsplit
            have h2 := congrArg (fun z : V => (c (some (Fin.last s')))⁻¹ • z) h1
            simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
            rw [h2]
            refine Submodule.smul_mem _ _ (neg_mem (add_mem ?_ ?_))
            · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert v₀ _))
            · exact Submodule.sum_mem _ fun b _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem v₀ ⟨b, rfl⟩))
          exact hmem hmem'
        rw [hclast, zero_smul, add_zero] at hsplit
        have hprev : ∀ x : Option (Fin s'),
            (Option.elim' (c none) (fun b => c (some b.castSucc)) x) = 0 := by
          refine (Fintype.linearIndependent_iff.mp hli) _ ?_
          rw [Fintype.sum_option]
          simpa [Option.elim'] using hsplit
        intro x
        cases x with
        | none => exact hprev none
        | some b =>
          refine Fin.lastCases hclast (fun b' => hprev (some b')) b
      refine ⟨s' + 1, Nat.succ_le_succ hs'_le, idx', hidx'_inj, hli', ?_⟩
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro x (hx | ⟨a, rfl⟩)
        · rw [hx]; exact Submodule.subset_span (Set.mem_insert v₀ _)
        · refine Fin.lastCases ?_ (fun a' => ?_) a
          · exact Submodule.subset_span (Set.mem_insert_of_mem v₀ ⟨Fin.last s', by simp [idx']⟩)
          · have hmem_a : g_init a' ∈ S' := by
              dsimp only [S']; rw [← hspan]
              exact Submodule.subset_span (Set.mem_insert_of_mem v₀ ⟨a', rfl⟩)
            refine (Submodule.span_mono ?_) hmem_a
            rintro y (hy | ⟨b, rfl⟩)
            · rw [hy]; exact Set.mem_insert v₀ _
            · exact Set.mem_insert_of_mem v₀ ⟨b.castSucc, by simp [idx', g_init]⟩
      · refine Submodule.span_mono ?_
        rintro x (hx | ⟨b, rfl⟩)
        · rw [hx]; exact Set.mem_insert v₀ _
        · exact Set.mem_insert_of_mem v₀ ⟨idx' b, rfl⟩

private lemma insert_range_eq_range_option {V : Type*} {s : ℕ} (v₀ : V) (g : Fin s → V) :
    insert v₀ (Set.range g) = Set.range (Option.elim' v₀ g) := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_range, Option.exists, Option.elim']
  exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

/-- Express any vector in `span ({v₀} ∪ {g b})` as an explicit `ℂ`-linear combination. -/
private lemma exists_affine_coords_of_mem_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    {s : ℕ} (v₀ : V) (g : Fin s → V) {x : V}
    (hx : x ∈ Submodule.span ℂ (insert v₀ (Set.range g))) :
    ∃ (c₀ : ℂ) (c : Fin s → ℂ), x = c₀ • v₀ + ∑ b : Fin s, c b • g b := by
  rw [insert_range_eq_range_option, Finsupp.mem_span_range_iff_exists_finsupp] at hx
  obtain ⟨f, rfl⟩ := hx
  refine ⟨f none, fun b => f (some b), ?_⟩
  rw [Finsupp.sum_fintype f (fun i a => a • Option.elim' v₀ g i) (fun _ => zero_smul ℂ _),
    Fintype.sum_option]
  rfl

/-- Pullback along an invertible pair `(φ, ψ)` modulo `(P₁, P₂)` yields an algebra equivalence
on coordinate rings and function fields, and transfers `AffineCurve`. -/
lemma affineCurve_of_bijective_proj {r₁ r₂ D : ℕ} (C₁ : AffineCurve r₁ D)
    (φ : AffineMapC r₁ r₂) (ψ : AffineMapC r₂ r₁)
    (hleft : ∀ a : Fin r₁, X a - φ.pullback (ψ.coordPoly a) ∈ C₁.P) :
    let Q := C₁.P.comap φ.pullback.toRingHom
    (∀ f : MvPolynomial (Fin r₁) ℂ, f - φ.pullback (ψ.pullback f) ∈ C₁.P) ∧
    (∀ g : MvPolynomial (Fin r₂) ℂ, g - ψ.pullback (φ.pullback g) ∈ Q) ∧
    (∀ x : Fin r₁ → ℂ, x ∈ MvPolynomial.zeroLocus ℂ C₁.P → ψ.eval (φ.eval x) = x) ∧
    (∀ y : Fin r₂ → ℂ, y ∈ MvPolynomial.zeroLocus ℂ Q →
      ψ.eval y ∈ MvPolynomial.zeroLocus ℂ C₁.P ∧ φ.eval (ψ.eval y) = y) := by
  intro Q
  have hleft_all : ∀ f : MvPolynomial (Fin r₁) ℂ, f - φ.pullback (ψ.pullback f) ∈ C₁.P := by
    intro f
    have hmk : Ideal.Quotient.mk C₁.P (φ.pullback (ψ.pullback f)) = Ideal.Quotient.mk C₁.P f := by
      induction f using MvPolynomial.induction_on with
      | C c =>
        rw [AffineMapC.pullback_C, AffineMapC.pullback_C]
      | add p q hp hq =>
        rw [map_add, map_add, map_add, map_add, hp, hq]
      | mul_X p a hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp, AffineMapC.pullback_X]
        congr 1
        exact (Ideal.Quotient.eq.mpr (hleft a)).symm
    exact Ideal.Quotient.eq.mp hmk.symm
  have hright_all : ∀ g : MvPolynomial (Fin r₂) ℂ, g - ψ.pullback (φ.pullback g) ∈ Q := by
    intro g
    change φ.pullback (g - ψ.pullback (φ.pullback g)) ∈ C₁.P
    rw [map_sub]
    exact hleft_all (φ.pullback g)
  have heval_left : ∀ x : Fin r₁ → ℂ, x ∈ MvPolynomial.zeroLocus ℂ C₁.P → ψ.eval (φ.eval x) = x := by
    intro x hx
    ext a
    have h0 : MvPolynomial.eval x (X a - φ.pullback (ψ.coordPoly a)) = 0 :=
      (MvPolynomial.mem_zeroLocus_iff.mp hx) _ (hleft a)
    rw [map_sub, MvPolynomial.eval_X, AffineMapC.eval_pullback, AffineMapC.eval_coordPoly] at h0
    exact (sub_eq_zero.mp h0).symm
  have heval_right : ∀ y : Fin r₂ → ℂ, y ∈ MvPolynomial.zeroLocus ℂ Q →
      ψ.eval y ∈ MvPolynomial.zeroLocus ℂ C₁.P ∧ φ.eval (ψ.eval y) = y := by
    intro y hy
    constructor
    · rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      have hψf : ψ.pullback f ∈ Q := by
        change φ.pullback (ψ.pullback f) ∈ C₁.P
        have hsub := hleft_all f
        have := C₁.P.sub_mem hf hsub
        simpa using this
      change MvPolynomial.eval (ψ.eval y) f = 0
      rw [← AffineMapC.eval_pullback]
      exact (MvPolynomial.mem_zeroLocus_iff.mp hy) _ hψf
    · ext b
      have hXb : X b - ψ.pullback (φ.pullback (X b)) ∈ Q := hright_all (X b)
      have h0 : MvPolynomial.eval y (X b - ψ.pullback (φ.pullback (X b))) = 0 :=
        (MvPolynomial.mem_zeroLocus_iff.mp hy) _ hXb
      rw [map_sub, MvPolynomial.eval_X, AffineMapC.eval_pullback, AffineMapC.eval_pullback,
        MvPolynomial.eval_X] at h0
      exact (sub_eq_zero.mp h0).symm
  exact ⟨hleft_all, hright_all, heval_left, heval_right⟩

/-- Build the `ℂ`-algebra equivalence `Func Q ≃ₐ[ℂ] Func P₁`
from an invertible affine projection pair `(φ, ψ)`. -/
def projFuncEquiv {r₁ r₂ : ℕ} (P₁ : Ideal (MvPolynomial (Fin r₁) ℂ)) [P₁.IsPrime]
    (φ : AffineMapC r₁ r₂) (ψ : AffineMapC r₂ r₁)
    (hleft : ∀ f : MvPolynomial (Fin r₁) ℂ, f - φ.pullback (ψ.pullback f) ∈ P₁) :
    Func (P₁.comap φ.pullback.toRingHom) ≃ₐ[ℂ] Func P₁ := by
  let Q := P₁.comap φ.pullback.toRingHom
  have hcoord_surj : Function.Surjective (projCoordHom P₁ φ) := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨Ideal.Quotient.mk Q (ψ.pullback f), ?_⟩
    rw [projCoordHom_mk]
    exact (Ideal.Quotient.eq.mpr (hleft f)).symm
  let eCoord : Coord Q ≃ₐ[ℂ] Coord P₁ :=
    AlgEquiv.ofBijective (projCoordHom P₁ φ) ⟨projCoordHom_injective P₁ φ, hcoord_surj⟩
  let fwd : Func Q →ₐ[ℂ] Func P₁ := projFuncHom P₁ φ
  have hinv_inj : Function.Injective ((IsScalarTower.toAlgHom ℂ (Coord Q) (Func Q)).comp eCoord.symm.toAlgHom) :=
    fun _ _ h => eCoord.symm.injective (IsFractionRing.injective (Coord Q) (Func Q) h)
  let bwd : Func P₁ →ₐ[ℂ] Func Q :=
    IsFractionRing.liftAlgHom (R := ℂ) (A := Coord P₁) (K := Func P₁) hinv_inj
  have hbwd_alg : ∀ z : Coord P₁, bwd (algebraMap (Coord P₁) (Func P₁) z) =
      algebraMap (Coord Q) (Func Q) (eCoord.symm z) := fun z => by
    change IsFractionRing.liftAlgHom hinv_inj (algebraMap (Coord P₁) (Func P₁) z) = _
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro y
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := Coord P₁) y
    simp only [AlgHom.comp_apply, AlgHom.id_apply, map_div₀]
    have h1 : ∀ z : Coord P₁, fwd (bwd (algebraMap (Coord P₁) (Func P₁) z)) =
        algebraMap (Coord P₁) (Func P₁) z := fun z => by
      rw [hbwd_alg z, projFuncHom_algebraMap]
      change algebraMap (Coord P₁) (Func P₁) (eCoord (eCoord.symm z)) = _
      rw [AlgEquiv.apply_symm_apply]
    rw [h1 u, h1 v]
  · apply AlgHom.ext; intro y
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := Coord Q) y
    simp only [AlgHom.comp_apply, AlgHom.id_apply, map_div₀]
    have h1 : ∀ z : Coord Q, bwd (fwd (algebraMap (Coord Q) (Func Q) z)) =
        algebraMap (Coord Q) (Func Q) z := fun z => by
      change bwd (projFuncHom P₁ φ (algebraMap (Coord Q) (Func Q) z)) = _
      rw [projFuncHom_algebraMap, hbwd_alg]
      change algebraMap (Coord Q) (Func Q) (eCoord.symm (eCoord z)) = _
      rw [AlgEquiv.symm_apply_apply]
    rw [h1 u, h1 v]

lemma projFuncEquiv_onVar {r₁ r₂ : ℕ} (P₁ : Ideal (MvPolynomial (Fin r₁) ℂ)) [P₁.IsPrime]
    (φ : AffineMapC r₁ r₂) (ψ : AffineMapC r₂ r₁)
    (hleft : ∀ f : MvPolynomial (Fin r₁) ℂ, f - φ.pullback (ψ.pullback f) ∈ P₁)
    (g : MvPolynomial (Fin r₂) ℂ) :
    projFuncEquiv P₁ φ ψ hleft (onVar (P₁.comap φ.pullback.toRingHom) g) =
      onVar P₁ (φ.pullback g) :=
  projFuncHom_onVar P₁ φ g

/-- Transfer an `AffineCurve` along an invertible affine projection `(φ, ψ)`. -/
def AffineCurve.projectOfInverse {r₁ r₂ D : ℕ} (C₁ : AffineCurve r₁ D)
    (φ : AffineMapC r₁ r₂) (ψ : AffineMapC r₂ r₁)
    (hleft : ∀ a : Fin r₁, X a - φ.pullback (ψ.coordPoly a) ∈ C₁.P) :
    AffineCurve r₂ D where
  P := C₁.P.comap φ.pullback.toRingHom
  isPrime := by
    have : C₁.P.IsPrime := C₁.isPrime
    exact inferInstance
  D_pos := C₁.D_pos
  exists_nonconst := by
    classical
    have : C₁.P.IsPrime := C₁.isPrime
    by_contra hall
    push Not at hall
    choose c hc using hall
    obtain ⟨a, ha_nc⟩ := C₁.exists_nonconst
    have hXa : Ideal.Quotient.mk C₁.P (X a) =
        Ideal.Quotient.mk C₁.P (MvPolynomial.C (ψ.const a + ∑ b : Fin r₂, ψ.lin a b * c b)) := by
      have h1 : Ideal.Quotient.mk C₁.P (X a) = Ideal.Quotient.mk C₁.P (φ.pullback (ψ.coordPoly a)) :=
        Ideal.Quotient.eq.mpr (hleft a)
      rw [h1]
      unfold AffineMapC.coordPoly
      rw [map_add, map_sum, AffineMapC.pullback_C, map_add, map_sum, map_add, map_sum, map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, AffineMapC.pullback_C, map_mul, map_mul, map_mul]
      have hXb : Ideal.Quotient.mk C₁.P (φ.pullback (X b)) = Ideal.Quotient.mk C₁.P (MvPolynomial.C (c b)) := by
        have hq := congrArg (projCoordHom C₁.P φ) (hc b)
        rwa [projCoordHom_mk, projCoordHom_mk, AffineMapC.pullback_C] at hq
      rw [hXb]
    exact ha_nc _ hXa
  vanish_of_card_gt := by
    classical
    obtain ⟨_, _, _, heval_right⟩ := affineCurve_of_bijective_proj C₁ φ ψ hleft
    intro f S hS hcard
    have hinj : Set.InjOn ψ.eval (S : Set (Fin r₂ → ℂ)) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (heval_right y₁ (hS y₁ hy₁).1).2
      have h2 := (heval_right y₂ (hS y₂ hy₂).1).2
      rw [← h1, ← h2, heq]
    let S' : Finset (Fin r₁ → ℂ) := S.image ψ.eval
    have hS'_card : S'.card = S.card := Finset.card_image_of_injOn hinj
    have hS'_mem : ∀ x ∈ S', x ∈ MvPolynomial.zeroLocus ℂ C₁.P ∧
        MvPolynomial.eval x (φ.pullback f) = 0 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy_zero, hy_f⟩ := hS y hy
      obtain ⟨hψ_zero, hφψ⟩ := heval_right y hy_zero
      refine ⟨hψ_zero, ?_⟩
      rw [AffineMapC.eval_pullback, hφψ, hy_f]
    have hdeg_le : (φ.pullback f).totalDegree ≤ f.totalDegree := φ.totalDegree_pullback_le f
    exact C₁.vanish_of_card_gt (φ.pullback f) S' hS'_mem
      (lt_of_le_of_lt (Nat.mul_le_mul_right D hdeg_le) (hS'_card.symm ▸ hcard))
  finrank_le := by
    classical
    have : C₁.P.IsPrime := C₁.isPrime
    let Q := C₁.P.comap φ.pullback.toRingHom
    obtain ⟨hleft_all, _, _, _⟩ := affineCurve_of_bijective_proj C₁ φ ψ hleft
    let eF : Func Q ≃ₐ[ℂ] Func C₁.P := projFuncEquiv C₁.P φ ψ hleft_all
    have heF_onVar : ∀ g, eF (onVar Q g) = onVar C₁.P (φ.pullback g) :=
      projFuncEquiv_onVar C₁.P φ ψ hleft_all
    intro g hg_deg hg_nc
    have hφg_deg : (φ.pullback g).totalDegree ≤ 1 := le_trans (φ.totalDegree_pullback_le g) hg_deg
    have hφg_nc : ∀ c : ℂ, Ideal.Quotient.mk C₁.P (φ.pullback g) ≠ Ideal.Quotient.mk C₁.P (MvPolynomial.C c) := by
      intro c hc
      apply hg_nc c
      apply projCoordHom_injective C₁.P φ
      rw [projCoordHom_mk, projCoordHom_mk, AffineMapC.pullback_C]
      exact hc
    obtain ⟨hfin, hrank⟩ := C₁.finrank_le (φ.pullback g) hφg_deg hφg_nc
    let gQ : Func Q := onVar Q g
    let gP : Func C₁.P := onVar C₁.P (φ.pullback g)
    let KQ : IntermediateField ℂ (Func Q) := IntermediateField.adjoin ℂ ({gQ} : Set (Func Q))
    let KP : IntermediateField ℂ (Func C₁.P) := IntermediateField.adjoin ℂ ({gP} : Set (Func C₁.P))
    have hmap_K : KQ.map eF.toAlgHom = KP := by
      rw [IntermediateField.adjoin_map]
      simp [KP, gQ, gP, heF_onVar]
    let eK : KQ ≃+* KP :=
      (IntermediateField.equivMap KQ eF.toAlgHom).toRingEquiv.trans (IntermediateField.equivOfEq hmap_K).toRingEquiv
    have : Module.Finite KP (Func C₁.P) := hfin
    have hrankQ : Module.finrank KQ (Func Q) = Module.finrank KP (Func C₁.P) :=
      Algebra.finrank_eq_of_equiv_equiv eK eF.toRingEquiv (RingHom.ext fun _ => rfl)
    have hfinQ : Module.Finite KQ (Func Q) :=
      Module.finite_of_finrank_pos (by rw [hrankQ]; exact Module.finrank_pos)
    exact ⟨hfinQ, hrankQ.le.trans hrank⟩
  pole_card_le := by
    classical
    have : C₁.P.IsPrime := C₁.isPrime
    let Q := C₁.P.comap φ.pullback.toRingHom
    obtain ⟨hleft_all, _, _, _⟩ := affineCurve_of_bijective_proj C₁ φ ψ hleft
    let eF : Func Q ≃ₐ[ℂ] Func C₁.P := projFuncEquiv C₁.P φ ψ hleft_all
    have heF_onVar : ∀ g, eF (onVar Q g) = onVar C₁.P (φ.pullback g) :=
      projFuncEquiv_onVar C₁.P φ ψ hleft_all
    intro g hg_deg hg_nc
    have hφg_deg : (φ.pullback g).totalDegree ≤ 1 := le_trans (φ.totalDegree_pullback_le g) hg_deg
    have hφg_nc : ∀ c : ℂ, Ideal.Quotient.mk C₁.P (φ.pullback g) ≠ Ideal.Quotient.mk C₁.P (MvPolynomial.C c) := by
      intro c hc
      apply hg_nc c
      apply projCoordHom_injective C₁.P φ
      rw [projCoordHom_mk, projCoordHom_mk, AffineMapC.pullback_C]
      exact hc
    obtain ⟨hord, Vs, hVs_card, hVs_mem⟩ := C₁.pole_card_le (φ.pullback g) hφg_deg hφg_nc
    refine ⟨fun v => ?_, Vs.image (fun val => val.comap eF.toRingHom),
      le_trans Finset.card_image_le hVs_card, fun v hv => ?_⟩
    · change v.poleOrder (onVar Q g) ≤ D
      have h1 : v.poleOrder (onVar Q g) = (v.comapEquiv eF.symm).poleOrder (onVar C₁.P (φ.pullback g)) := by
        rw [CurveVal.poleOrder_comapEquiv, ← heF_onVar, AlgEquiv.symm_apply_apply]
      rw [h1]
      exact hord (v.comapEquiv eF.symm)
    · have hv' : 0 < (v.comapEquiv eF.symm).poleOrder (onVar C₁.P (φ.pullback g)) := by
        rwa [CurveVal.poleOrder_comapEquiv, ← heF_onVar, AlgEquiv.symm_apply_apply]
      refine Finset.mem_image.mpr ⟨(v.comapEquiv eF.symm).val, hVs_mem _ hv', ?_⟩
      ext x
      change v.val (eF.symm (eF x)) = v.val x
      rw [AlgEquiv.symm_apply_apply]

lemma AffineCurve.projectOfInverse_P {r₁ r₂ D : ℕ} (C₁ : AffineCurve r₁ D)
    (φ : AffineMapC r₁ r₂) (ψ : AffineMapC r₂ r₁)
    (hleft : ∀ a : Fin r₁, X a - φ.pullback (ψ.coordPoly a) ∈ C₁.P) :
    (C₁.projectOfInverse φ ψ hleft).P = C₁.P.comap φ.pullback.toRingHom := rfl

/-- **§4 Affine-Span Projection (`AffineCurve.toAffineSpan`):**
Any `C : AffineCurve r D` admits a coordinate projection onto `s' ≤ r` ambient coordinates
yielding `C' : AffineCurve s' D` with `C'.InAffineSpan`, an explicit affine right inverse `ψ`
on `C'`, and preservation of integer sample points. -/
theorem AffineCurve.toAffineSpan {r D : ℕ} (C : AffineCurve r D) :
    ∃ (s' : ℕ) (_ : s' ≤ r) (idx : Fin s' → Fin r)
      (φ : AffineMapC r s') (ψ : AffineMapC s' r) (C' : AffineCurve s' D),
      Function.Injective idx ∧
      (∀ b : Fin s', φ.coordPoly b = X (idx b)) ∧
      (∀ x : Fin r → ℂ, φ.eval x = fun b => x (idx b)) ∧
      C'.P = C.P.comap φ.pullback.toRingHom ∧
      C'.InAffineSpan ∧
      (∀ f : MvPolynomial (Fin r) ℂ, f - φ.pullback (ψ.pullback f) ∈ C.P) ∧
      (∀ g : MvPolynomial (Fin s') ℂ, g - ψ.pullback (φ.pullback g) ∈ C'.P) ∧
      s' + 1 = Module.finrank ℂ (ambientAffineSpan C.P) := by
  classical
  have : C.P.IsPrime := C.isPrime
  obtain ⟨s', hs'_le, idx, hidx_inj, hli, hspan⟩ :=
    exists_affine_coord_basis (1 : Coord C.P) one_ne_zero (fun a : Fin r => Ideal.Quotient.mk C.P (X a))
  let φ : AffineMapC r s' := affineMapOfPolys (fun b => X (idx b))
  have hφ_coord : ∀ b : Fin s', φ.coordPoly b = X (idx b) := fun b =>
    affineMapOfPolys_coordPoly _ (fun _ => by simp [MvPolynomial.totalDegree_X]) b
  have hφ_eval : ∀ x : Fin r → ℂ, φ.eval x = fun b => x (idx b) := fun x => by
    ext b; rw [← AffineMapC.eval_coordPoly, hφ_coord b, MvPolynomial.eval_X]
  -- Express each `mk C.P (X a)` in the basis `{1} ∪ {mk C.P (X (idx b))}` to build `ψ`.
  have hex_ψ : ∀ a : Fin r, ∃ (c₀ : ℂ) (c : Fin s' → ℂ),
      Ideal.Quotient.mk C.P (X a) =
        c₀ • (1 : Coord C.P) + ∑ b : Fin s', c b • Ideal.Quotient.mk C.P (X (idx b)) := fun a => by
    have hmem : Ideal.Quotient.mk C.P (X a) ∈
        Submodule.span ℂ (insert (1 : Coord C.P) (Set.range fun b => Ideal.Quotient.mk C.P (X (idx b)))) := by
      rw [← hspan]
      exact Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨a, rfl⟩)
    exact exists_affine_coords_of_mem_span (1 : Coord C.P) (fun b => Ideal.Quotient.mk C.P (X (idx b))) hmem
  choose c₀ c hc using hex_ψ
  let ψ : AffineMapC s' r := ⟨c₀, c⟩
  have hleft_X : ∀ a : Fin r, X a - φ.pullback (ψ.coordPoly a) ∈ C.P := fun a => by
    apply Ideal.Quotient.eq.mp
    rw [hc a]
    change _ = Ideal.Quotient.mk C.P (φ.pullback (MvPolynomial.C (c₀ a) + ∑ b : Fin s', MvPolynomial.C (c a b) * X b))
    rw [map_add, map_sum, AffineMapC.pullback_C, map_add, map_sum, mk_C_eq_smul_one]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, AffineMapC.pullback_C, AffineMapC.pullback_X, hφ_coord b, mk_C_mul_eq_smul]
  let C' : AffineCurve s' D := C.projectOfInverse φ ψ hleft_X
  have hC'P : C'.P = C.P.comap φ.pullback.toRingHom := C.projectOfInverse_P φ ψ hleft_X
  obtain ⟨hleft_all, hright_all, _, _⟩ := affineCurve_of_bijective_proj C φ ψ hleft_X
  have hspan' : C'.InAffineSpan := by
    intro f hf_deg hf_mem
    have hf_eq := eq_affine_of_totalDegree_le_one f hf_deg
    have hf_mem' : φ.pullback f ∈ C.P := hf_mem
    have h0 : Ideal.Quotient.mk C.P (φ.pullback f) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hf_mem'
    rw [hf_eq, map_add, map_sum, AffineMapC.pullback_C, map_add, map_sum, mk_C_eq_smul_one] at h0
    have hcomb : ∑ x : Option (Fin s'),
        Option.elim' (f.coeff 0) (fun b => f.coeff (Finsupp.single b 1)) x •
          Option.elim' (1 : Coord C.P) (fun b => Ideal.Quotient.mk C.P (X (idx b))) x = 0 := by
      rw [Fintype.sum_option]
      simp only [Option.elim']
      rw [← h0]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, AffineMapC.pullback_C, AffineMapC.pullback_X, hφ_coord b, mk_C_mul_eq_smul]
    have hzero := (Fintype.linearIndependent_iff.mp hli) _ hcomb
    have hc0 : f.coeff 0 = 0 := hzero none
    have hcb : ∀ b : Fin s', f.coeff (Finsupp.single b 1) = 0 := fun b => hzero (some b)
    rw [hf_eq, hc0, map_zero, zero_add]
    exact Finset.sum_eq_zero fun b _ => by rw [hcb b, map_zero, zero_mul]
  have hrank : s' + 1 = Module.finrank ℂ (ambientAffineSpan C.P) := by
    change s' + 1 = Module.finrank ℂ (Submodule.span ℂ (insert (1 : Coord C.P)
      (Set.range fun a : Fin r => Ideal.Quotient.mk C.P (X a))))
    rw [hspan, insert_range_eq_range_option, finrank_span_eq_card hli,
      Fintype.card_option, Fintype.card_fin]
  exact ⟨s', hs'_le, idx, φ, ψ, C', hidx_inj, hφ_coord, hφ_eval, hC'P, hspan', hleft_all,
    hC'P ▸ hright_all, hrank⟩

/-- Transport a `CurveWordRep` along an invertible affine projection `(φ, ψ)` from `C₁` to `C₂`. -/
def CurveWordRep.transportProj {r₁ r₂ D₁ D₂ b L : ℕ}
    {C₁ : AffineCurve r₁ D₁} {C₂ : AffineCurve r₂ D₂} {W : OrderedWord b L}
    (φ : AffineMapC r₁ r₂) (ψ : AffineMapC r₂ r₁)
    (hP : C₂.P = C₁.P.comap φ.pullback.toRingHom)
    (hleft : ∀ f : MvPolynomial (Fin r₁) ℂ, f - φ.pullback (ψ.pullback f) ∈ C₁.P)
    (R₁ : CurveWordRep C₁ W) : CurveWordRep C₂ W := by
  letI : C₁.P.IsPrime := C₁.isPrime
  letI : C₂.P.IsPrime := C₂.isPrime
  have hpull_eq : ∀ f : MvPolynomial (Fin r₁) ℂ,
      Ideal.Quotient.mk C₁.P (φ.pullback (ψ.pullback f)) = Ideal.Quotient.mk C₁.P f := fun f =>
    (Ideal.Quotient.eq.mpr (hleft f)).symm
  refine
    { poly := fun t i => ψ.pullback (R₁.poly t i)
      deg_le := fun t i => le_trans (ψ.totalDegree_pullback_le _) (R₁.deg_le t i)
      nonconst := fun t i c hc => by
        apply R₁.nonconst t i c
        have hmem : ψ.pullback (R₁.poly t i) - MvPolynomial.C c ∈ C₂.P := Ideal.Quotient.eq.mp hc
        rw [hP] at hmem
        have h1 : φ.pullback (ψ.pullback (R₁.poly t i)) - MvPolynomial.C c ∈ C₁.P := by
          have : φ.pullback (ψ.pullback (R₁.poly t i) - MvPolynomial.C c) ∈ C₁.P := hmem
          rwa [map_sub, AffineMapC.pullback_C] at this
        have h2 : R₁.poly t i - MvPolynomial.C c ∈ C₁.P := by
          have := C₁.P.add_mem (hleft (R₁.poly t i)) h1
          simpa [sub_add_sub_cancel] using this
        exact Ideal.Quotient.eq.mpr h2
      transfer_eq := fun t i => by
        have hU_mk : U (W.e t.castSucc i) (Ideal.Quotient.mk C₂.P (ψ.pullback (R₁.poly t.castSucc i))) =
            Ideal.Quotient.mk C₂.P (U (W.e t.castSucc i) (ψ.pullback (R₁.poly t.castSucc i))) := by
          simp [U, map_sum, map_pow]
        have hP_mk : ∏ j : Fin (W.w t.succ), (Ideal.Quotient.mk C₂.P (ψ.pullback (R₁.poly t.succ j))) ^ W.m t i j =
            Ideal.Quotient.mk C₂.P (∏ j : Fin (W.w t.succ), (ψ.pullback (R₁.poly t.succ j)) ^ W.m t i j) := by
          simp [map_prod, map_pow]
        rw [hU_mk, hP_mk]
        apply Ideal.Quotient.eq.mpr
        rw [hP]
        change φ.pullback (U (W.e t.castSucc i) (ψ.pullback (R₁.poly t.castSucc i)) -
          ∏ j, (ψ.pullback (R₁.poly t.succ j)) ^ W.m t i j) ∈ C₁.P
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        have hU1 : φ.pullback (U (W.e t.castSucc i) (ψ.pullback (R₁.poly t.castSucc i))) =
            U (W.e t.castSucc i) (φ.pullback (ψ.pullback (R₁.poly t.castSucc i))) := by
          simp [U, map_sum, map_pow]
        have hU2 : Ideal.Quotient.mk C₁.P (U (W.e t.castSucc i) (φ.pullback (ψ.pullback (R₁.poly t.castSucc i)))) =
            U (W.e t.castSucc i) (Ideal.Quotient.mk C₁.P (φ.pullback (ψ.pullback (R₁.poly t.castSucc i)))) := by
          simp [U, map_sum, map_pow]
        rw [map_sub, hU1, map_prod, map_sub, hU2, hpull_eq, map_prod]
        simp_rw [map_pow, hpull_eq]
        rw [R₁.transfer_eq t i, sub_self] }

lemma CurveWordRep.transportProj_matches {r₁ r₂ D₁ D₂ b L X : ℕ}
    {C₁ : AffineCurve r₁ D₁} {C₂ : AffineCurve r₂ D₂} {W : OrderedWord b L}
    (φ : AffineMapC r₁ r₂) (ψ : AffineMapC r₂ r₁)
    (hP : C₂.P = C₁.P.comap φ.pullback.toRingHom)
    (hleft : ∀ f : MvPolynomial (Fin r₁) ℂ, f - φ.pullback (ψ.pullback f) ∈ C₁.P)
    (R₁ : CurveWordRep C₁ W) {x : Fin r₁ → ℂ} {s : Realization X b L W}
    (hm : R₁.MatchesRealization x s) :
    (R₁.transportProj φ ψ hP hleft).MatchesRealization (φ.eval x) s := by
  constructor
  · rw [MvPolynomial.mem_zeroLocus_iff]
    intro g hg
    rw [hP] at hg
    change MvPolynomial.eval (φ.eval x) g = 0
    rw [← AffineMapC.eval_pullback]
    exact (MvPolynomial.mem_zeroLocus_iff.mp hm.1) _ hg
  · intro t i
    change MvPolynomial.eval (φ.eval x) (ψ.pullback (R₁.poly t i)) = (s.P t i : ℂ)
    rw [← AffineMapC.eval_pullback]
    have h0 : MvPolynomial.eval x (R₁.poly t i - φ.pullback (ψ.pullback (R₁.poly t i))) = 0 :=
      (MvPolynomial.mem_zeroLocus_iff.mp hm.1) _ (hleft (R₁.poly t i))
    rw [map_sub] at h0
    rw [← sub_eq_zero.mp h0]
    exact hm.2 t i

lemma CurveWordRep.transportProj_isExact {r₁ r₂ D₁ D₂ b L : ℕ}
    {C₁ : AffineCurve r₁ D₁} {C₂ : AffineCurve r₂ D₂} {W : OrderedWord b L}
    (φ : AffineMapC r₁ r₂) (ψ : AffineMapC r₂ r₁)
    (hP : C₂.P = C₁.P.comap φ.pullback.toRingHom)
    (hleft : ∀ f : MvPolynomial (Fin r₁) ℂ, f - φ.pullback (ψ.pullback f) ∈ C₁.P)
    (R₁ : CurveWordRep C₁ W) (hEx : R₁.IsExact) :
    (R₁.transportProj φ ψ hP hleft).IsExact := by
  have : C₁.P.IsPrime := C₁.isPrime
  have : C₂.P.IsPrime := C₂.isPrime
  let eF_raw : Func (C₁.P.comap φ.pullback.toRingHom) ≃ₐ[ℂ] Func C₁.P := projFuncEquiv C₁.P φ ψ hleft
  have hcast : ∀ (Q : Ideal (MvPolynomial (Fin r₂) ℂ)) [Q.IsPrime] (hQ : Q = C₁.P.comap φ.pullback.toRingHom),
      ∃ e : Func Q ≃ₐ[ℂ] Func C₁.P, ∀ g : MvPolynomial (Fin r₂) ℂ, e (onVar Q g) = onVar C₁.P (φ.pullback g) := by
    intro Q _ hQ
    subst hQ
    exact ⟨eF_raw, projFuncEquiv_onVar C₁.P φ ψ hleft⟩
  obtain ⟨eF, heF⟩ := hcast C₂.P hP
  intro v t i
  let v₁ : CurveVal C₁.FuncField := v.comapEquiv eF.symm
  have hfunc : ∀ (t' : Fin (L + 1)) (i' : Fin (W.w t')),
      v.poleOrder ((R₁.transportProj φ ψ hP hleft).func t' i') = v₁.poleOrder (R₁.func t' i') := by
    intro t' i'
    have h1 : eF ((R₁.transportProj φ ψ hP hleft).func t' i') = R₁.func t' i' := by
      change eF (onVar C₂.P (ψ.pullback (R₁.poly t' i'))) = onVar C₁.P (R₁.poly t' i')
      rw [heF]
      have hmk : Ideal.Quotient.mk C₁.P (φ.pullback (ψ.pullback (R₁.poly t' i'))) =
          Ideal.Quotient.mk C₁.P (R₁.poly t' i') := (Ideal.Quotient.eq.mpr (hleft _)).symm
      exact congrArg (algebraMap (Coord C₁.P) (Func C₁.P)) hmk
    have h2 : v₁.poleOrder (R₁.func t' i') = v.poleOrder (eF.symm (R₁.func t' i')) :=
      CurveVal.poleOrder_comapEquiv eF.symm v (R₁.func t' i')
    rw [h2, ← h1, AlgEquiv.symm_apply_apply]
  simp_rw [hfunc]
  exact hEx v₁ t i

/-- **§8 Shared-End-Curves Affine Identification (`affineIso_of_fullRank_projections`):**
Suppose a curve `C_W` projects via `φ_minus` onto `C_minus` (in its affine span) and via
`φ_plus` onto `C_plus` (in its affine span), and both projections span the full ambient
affine space `ambientAffineSpan C_W.P`. Then:
1. There is an `AffineIsoC r_plus r_minus` `Φ` with `C_minus.P = C_plus.P.comap Φ.toFun.pullback`
   and `φ_plus.pullback (Φ.toFun.coordPoly i) ≡ φ_minus.coordPoly i [mod C_W.P]`.
2. `φ_plus` admits an affine right inverse `ψ_plus : AffineMapC r_plus r_W` on `C_W`. -/
theorem affineIso_of_fullRank_projections {r_W r_minus r_plus D_W D : ℕ}
    (C_W : AffineCurve r_W D_W) (C_minus : AffineCurve r_minus D) (C_plus : AffineCurve r_plus D)
    (hspan_m : C_minus.InAffineSpan) (hspan_p : C_plus.InAffineSpan)
    (φ_m : AffineMapC r_W r_minus) (φ_p : AffineMapC r_W r_plus)
    (hPm : C_minus.P = C_W.P.comap φ_m.pullback.toRingHom)
    (hPp : C_plus.P = C_W.P.comap φ_p.pullback.toRingHom)
    (hfull_m : affineSpanOfFamily C_W.P φ_m.coordPoly = ambientAffineSpan C_W.P)
    (hfull_p : affineSpanOfFamily C_W.P φ_p.coordPoly = ambientAffineSpan C_W.P) :
    ∃ (Φ : AffineIsoC r_plus r_minus) (ψ_p : AffineMapC r_plus r_W),
      C_minus.P = C_plus.P.comap Φ.toFun.pullback.toRingHom ∧
      (∀ i : Fin r_minus, φ_p.pullback (Φ.toFun.coordPoly i) - φ_m.coordPoly i ∈ C_W.P) ∧
      (∀ f : MvPolynomial (Fin r_W) ℂ, f - φ_p.pullback (ψ_p.pullback f) ∈ C_W.P) := by
  classical
  -- Step 1: Express each `φ_m.coordPoly i` in `{1} ∪ {φ_p.coordPoly j}` modulo `C_W.P` → `Φ_fwd`.
  have hex_fwd : ∀ i : Fin r_minus, ∃ (c₀ : ℂ) (c : Fin r_plus → ℂ),
      Ideal.Quotient.mk C_W.P (φ_m.coordPoly i) =
        c₀ • (1 : Coord C_W.P) + ∑ j : Fin r_plus, c j • Ideal.Quotient.mk C_W.P (φ_p.coordPoly j) := by
    intro i
    have hmem : Ideal.Quotient.mk C_W.P (φ_m.coordPoly i) ∈ affineSpanOfFamily C_W.P φ_p.coordPoly := by
      rw [hfull_p, ← hfull_m]
      exact Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨i, rfl⟩)
    exact exists_affine_coords_of_mem_span (1 : Coord C_W.P)
      (fun j => Ideal.Quotient.mk C_W.P (φ_p.coordPoly j)) hmem
  choose cf₀ cf hcf using hex_fwd
  let Φ_fwd : AffineMapC r_plus r_minus := ⟨cf₀, cf⟩
  have hfwd_mod : ∀ i : Fin r_minus, φ_p.pullback (Φ_fwd.coordPoly i) - φ_m.coordPoly i ∈ C_W.P := by
    intro i
    apply Ideal.Quotient.eq.mp
    rw [hcf i]
    change Ideal.Quotient.mk C_W.P (φ_p.pullback (MvPolynomial.C (cf₀ i) +
      ∑ j : Fin r_plus, MvPolynomial.C (cf i j) * X j)) = _
    rw [map_add, map_sum, AffineMapC.pullback_C, map_add, map_sum, mk_C_eq_smul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, AffineMapC.pullback_C, AffineMapC.pullback_X, mk_C_mul_eq_smul]
  -- Step 2: Symmetrically express each `φ_p.coordPoly j` in `{1} ∪ {φ_m.coordPoly i}` → `Φ_bwd`.
  have hex_bwd : ∀ j : Fin r_plus, ∃ (c₀ : ℂ) (c : Fin r_minus → ℂ),
      Ideal.Quotient.mk C_W.P (φ_p.coordPoly j) =
        c₀ • (1 : Coord C_W.P) + ∑ i : Fin r_minus, c i • Ideal.Quotient.mk C_W.P (φ_m.coordPoly i) := by
    intro j
    have hmem : Ideal.Quotient.mk C_W.P (φ_p.coordPoly j) ∈ affineSpanOfFamily C_W.P φ_m.coordPoly := by
      rw [hfull_m, ← hfull_p]
      exact Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨j, rfl⟩)
    exact exists_affine_coords_of_mem_span (1 : Coord C_W.P)
      (fun i => Ideal.Quotient.mk C_W.P (φ_m.coordPoly i)) hmem
  choose cb₀ cb hcb using hex_bwd
  let Φ_bwd : AffineMapC r_minus r_plus := ⟨cb₀, cb⟩
  have hbwd_mod : ∀ j : Fin r_plus, φ_m.pullback (Φ_bwd.coordPoly j) - φ_p.coordPoly j ∈ C_W.P := by
    intro j
    apply Ideal.Quotient.eq.mp
    rw [hcb j]
    change Ideal.Quotient.mk C_W.P (φ_m.pullback (MvPolynomial.C (cb₀ j) +
      ∑ i : Fin r_minus, MvPolynomial.C (cb j i) * X i)) = _
    rw [map_add, map_sum, AffineMapC.pullback_C, map_add, map_sum, mk_C_eq_smul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, AffineMapC.pullback_C, AffineMapC.pullback_X, mk_C_mul_eq_smul]
  -- Step 3: Lift mod-`C_W.P` congruence to all polynomials for `Φ_fwd` and `Φ_bwd`.
  have hfwd_all : ∀ g : MvPolynomial (Fin r_minus) ℂ,
      φ_p.pullback (Φ_fwd.pullback g) - φ_m.pullback g ∈ C_W.P := by
    intro g
    apply Ideal.Quotient.eq.mp
    induction g using MvPolynomial.induction_on with
    | C c => rw [AffineMapC.pullback_C, AffineMapC.pullback_C, AffineMapC.pullback_C]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, hp, AffineMapC.pullback_X, AffineMapC.pullback_X]
      congr 1
      exact Ideal.Quotient.eq.mpr (hfwd_mod i)
  have hbwd_all : ∀ g : MvPolynomial (Fin r_plus) ℂ,
      φ_m.pullback (Φ_bwd.pullback g) - φ_p.pullback g ∈ C_W.P := by
    intro g
    apply Ideal.Quotient.eq.mp
    induction g using MvPolynomial.induction_on with
    | C c => rw [AffineMapC.pullback_C, AffineMapC.pullback_C, AffineMapC.pullback_C]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, hp, AffineMapC.pullback_X, AffineMapC.pullback_X]
      congr 1
      exact Ideal.Quotient.eq.mpr (hbwd_mod j)
  -- Step 4: `InAffineSpan` forces `Φ_bwd ∘ Φ_fwd = id` and `Φ_fwd ∘ Φ_bwd = id` identically!
  have hleft_inv : ∀ x : Fin r_plus → ℂ, Φ_bwd.eval (Φ_fwd.eval x) = x := by
    intro x; ext j
    have hdiff_mem : (Φ_bwd.comp Φ_fwd).coordPoly j - X j ∈ C_plus.P := by
      rw [hPp]
      change φ_p.pullback ((Φ_bwd.comp Φ_fwd).coordPoly j - X j) ∈ C_W.P
      have hcomp_X : (Φ_bwd.comp Φ_fwd).coordPoly j = Φ_fwd.pullback (Φ_bwd.coordPoly j) := by
        rw [← AffineMapC.pullback_X (Φ_bwd.comp Φ_fwd) j, AffineMapC.pullback_comp]
        simp
      rw [map_sub, hcomp_X, AffineMapC.pullback_X]
      have := C_W.P.add_mem (hfwd_all (Φ_bwd.coordPoly j)) (hbwd_mod j)
      simpa [sub_add_sub_cancel] using this
    have hdiff_deg : ((Φ_bwd.comp Φ_fwd).coordPoly j - X j).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_sub _ _)
        (max_le ((Φ_bwd.comp Φ_fwd).coordPoly_totalDegree_le j) (by simp [MvPolynomial.totalDegree_X]))
    have hzero : (Φ_bwd.comp Φ_fwd).coordPoly j - X j = 0 := hspan_p _ hdiff_deg hdiff_mem
    have heq := congrArg (MvPolynomial.eval x) (sub_eq_zero.mp hzero)
    simpa [AffineMapC.eval_coordPoly, AffineMapC.eval_comp] using heq
  have hright_inv : ∀ y : Fin r_minus → ℂ, Φ_fwd.eval (Φ_bwd.eval y) = y := by
    intro y; ext i
    have hdiff_mem : (Φ_fwd.comp Φ_bwd).coordPoly i - X i ∈ C_minus.P := by
      rw [hPm]
      change φ_m.pullback ((Φ_fwd.comp Φ_bwd).coordPoly i - X i) ∈ C_W.P
      have hcomp_X : (Φ_fwd.comp Φ_bwd).coordPoly i = Φ_bwd.pullback (Φ_fwd.coordPoly i) := by
        rw [← AffineMapC.pullback_X (Φ_fwd.comp Φ_bwd) i, AffineMapC.pullback_comp]
        simp
      rw [map_sub, hcomp_X, AffineMapC.pullback_X]
      have := C_W.P.add_mem (hbwd_all (Φ_fwd.coordPoly i)) (hfwd_mod i)
      simpa [sub_add_sub_cancel] using this
    have hdiff_deg : ((Φ_fwd.comp Φ_bwd).coordPoly i - X i).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_sub _ _)
        (max_le ((Φ_fwd.comp Φ_bwd).coordPoly_totalDegree_le i) (by simp [MvPolynomial.totalDegree_X]))
    have hzero : (Φ_fwd.comp Φ_bwd).coordPoly i - X i = 0 := hspan_m _ hdiff_deg hdiff_mem
    have heq := congrArg (MvPolynomial.eval y) (sub_eq_zero.mp hzero)
    simpa [AffineMapC.eval_coordPoly, AffineMapC.eval_comp] using heq
  -- Step 5: Build `ψ_p : AffineMapC r_plus r_W` expressing each ambient coordinate `X a` in `φ_p`.
  have hex_ψ : ∀ a : Fin r_W, ∃ (c₀ : ℂ) (c : Fin r_plus → ℂ),
      Ideal.Quotient.mk C_W.P (X a) =
        c₀ • (1 : Coord C_W.P) + ∑ j : Fin r_plus, c j • Ideal.Quotient.mk C_W.P (φ_p.coordPoly j) := by
    intro a
    have hmem : Ideal.Quotient.mk C_W.P (X a) ∈ affineSpanOfFamily C_W.P φ_p.coordPoly := by
      rw [hfull_p]
      exact Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨a, rfl⟩)
    exact exists_affine_coords_of_mem_span (1 : Coord C_W.P)
      (fun j => Ideal.Quotient.mk C_W.P (φ_p.coordPoly j)) hmem
  choose cψ₀ cψ hcψ using hex_ψ
  let ψ_p : AffineMapC r_plus r_W := ⟨cψ₀, cψ⟩
  have hψ_X : ∀ a : Fin r_W, X a - φ_p.pullback (ψ_p.coordPoly a) ∈ C_W.P := by
    intro a
    apply Ideal.Quotient.eq.mp
    rw [hcψ a]
    change _ = Ideal.Quotient.mk C_W.P (φ_p.pullback (MvPolynomial.C (cψ₀ a) +
      ∑ j : Fin r_plus, MvPolynomial.C (cψ a j) * X j))
    rw [map_add, map_sum, AffineMapC.pullback_C, map_add, map_sum, mk_C_eq_smul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, AffineMapC.pullback_C, AffineMapC.pullback_X, mk_C_mul_eq_smul]
  obtain ⟨hψ_all, _, _, _⟩ := affineCurve_of_bijective_proj C_W φ_p ψ_p hψ_X
  -- Step 6: Verify `C_minus.P = C_plus.P.comap Φ_fwd.pullback.toRingHom`.
  have hP_comap : C_minus.P = C_plus.P.comap Φ_fwd.pullback.toRingHom := by
    ext g
    simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hPm, hPp]
    have hdiff := hfwd_all g
    constructor
    · intro hg
      have := C_W.P.add_mem hdiff hg
      simpa using this
    · intro hg
      have := C_W.P.sub_mem hg hdiff
      simpa using this
  exact ⟨⟨Φ_fwd, Φ_bwd, hleft_inv, hright_inv⟩, ψ_p, hP_comap, hfwd_mod, hψ_all⟩

end Research410.CP238
