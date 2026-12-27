module

public import Erdos410.CP238Exact
public import Erdos410.CP238Rank

@[expose] public section

/-!
# CP238 §§3–4. From matched integer samples to an affine component

The assignments below apply to *indexed* samples. The same sample may
occur with different indices. Two coordinatewise distinct samples in
one fibre suffice for nonconstancy of every affine coordinate on it.
-/

noncomputable section
namespace Research410.CP238

open MvPolynomial

variable {r b L X D : ℕ} {W : OrderedWord b L} {ι : Type}

def VarWordRep.Matches {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]
    (R : VarWordRep P W) (s : Realization X b L W) : Prop :=
  ∃ z : Fin r → ℤ, (fun j => (z j : ℂ)) ∈ zeroLocus ℂ P ∧
    ∀ t i, eval (fun j => (z j : ℂ)) (R.poly t i) = (s.P t i : ℂ)

/-- A common finite list of components for all samples of one chart.
Only occupied colours require a component. -/
lemma colour_zero_locus (hb : 1 ≤ b) (hD : b ^ Nat.choose (r + b) b ≤ D)
    (T : Set (MvPolynomial (Fin r) ℂ)) (hT : ∀ f ∈ T, f.totalDegree ≤ b)
    (z : ι → Fin r → ℂ) (hz : ∀ a f, f ∈ T → eval (z a) f = 0) :
    ∃ c : ι → Fin D, ∀ a, ∃ (P : Ideal (MvPolynomial (Fin r) ℂ)) (_ : P.IsPrime),
      varDeg P ≤ D ∧ T ⊆ P ∧ ∀ u, c u = c a → z u ∈ zeroLocus ℂ P := by
  classical
  let M := (Ideal.finite_minimalPrimes_of_isNoetherianRing
    (R := MvPolynomial (Fin r) ℂ) (Ideal.span T)).toFinset
  have hp : ∀ P : ↥M, P.val.IsPrime := fun P =>
    ((Set.Finite.mem_toFinset _).mp P.property).1.1
  let deg := fun P : ↥M => @varDeg r P.val (hp P)
  have hsum : ∑ P ∈ M.attach, deg P ≤ D :=
    (ag2_component_decomposition hb T hT).trans hD
  have hcard : Fintype.card ↥M ≤ D := by
    calc
      _ = ∑ _P ∈ M.attach, 1 := by simp
      _ ≤ ∑ P ∈ M.attach, deg P :=
        Finset.sum_le_sum fun P _ => @varDeg_pos r P.val (hp P)
      _ ≤ D := hsum
  have hpc : ∀ a, ∃ P : ↥M, P.val ≤ RingHom.ker (eval (z a)) := by
    intro a
    have hsub : Ideal.span T ≤ RingHom.ker (eval (z a)) :=
      Ideal.span_le.mpr (fun f hf => RingHom.mem_ker.mpr (hz a f hf))
    have : (RingHom.ker (eval (z a))).IsPrime := RingHom.ker_isPrime _
    obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le hsub
    exact ⟨⟨P, (Set.Finite.mem_toFinset _).mpr hP⟩, hle⟩
  choose p hple using hpc
  let emb : ↥M ↪ Fin D := (Fintype.equivFin ↥M).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨fun a => emb (p a), fun a => ⟨(p a).val, hp (p a), ?_, ?_, ?_⟩⟩
  · exact (Finset.single_le_sum (f := deg) (fun _ _ => Nat.zero_le _)
      (M.mem_attach (p a))).trans hsum
  · exact fun _ hf => ((Set.Finite.mem_toFinset _).mp (p a).property).1.2 (Ideal.subset_span hf)
  · intro u hu
    rw [← emb.injective hu, mem_zeroLocus_iff]
    exact fun f hf => RingHom.mem_ker.mp (hple u hf)

namespace SampleChart

abbrev Polys (W : OrderedWord b L) (r : ℕ) :=
  ∀ t, Fin (W.w t) → MvPolynomial (Fin r) ℂ

def equation (p : Polys W r) (t : Fin L) (i : Fin (W.w t.castSucc)) :=
  U (W.e t.castSucc i) (p t.castSucc i) -
    ∏ j, p t.succ j ^ W.m t i j

lemma degree (p : Polys W r) (hp : ∀ t i, (p t i).totalDegree ≤ 1)
    (t : Fin L) (i : Fin (W.w t.castSucc)) :
    (equation p t i).totalDegree ≤ b := by
  apply (totalDegree_sub _ _).trans
  refine max_le ?_ ?_
  · refine totalDegree_finsetSum_le fun k hk => ?_
    have he : W.e t.castSucc i ≤ b :=
      (Finset.single_le_sum (f := W.e t.castSucc) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans (W.e_sum_le _)
    refine (totalDegree_pow _ _).trans ?_
    exact (Nat.mul_le_mul_left k (hp _ _)).trans (by
      rw [mul_one]
      exact (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans he)
  · refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (W.row_sum_le t i))
    refine Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans ?_
    simpa using Nat.mul_le_mul_left (W.m t i j) (hp t.succ j)

lemma vanishes (p : Polys W r) (s : Realization X b L W) (x : Fin r → ℂ)
    (hx : ∀ t i, eval x (p t i) = (s.P t i : ℂ))
    (t : Fin L) (i : Fin (W.w t.castSucc)) :
    eval x (equation p t i) = 0 := by
  have h := congrArg (Nat.cast : ℕ → ℂ) (s.eq_transfer t i)
  simp only [equation, U, map_sub, map_sum, map_pow, map_prod, hx, sub_eq_zero]
  simpa only [U, Nat.cast_sum, Nat.cast_pow, Nat.cast_prod] using h

lemma colour (hb : 1 ≤ b) (hD : b ^ Nat.choose (r + b) b ≤ D)
    (p : Polys W r) (hp : ∀ t i, (p t i).totalDegree ≤ 1)
    (S : ι → Realization X b L W) (z : ι → Fin r → ℤ)
    (hz : ∀ a t i, eval (fun j => (z a j : ℂ)) (p t i) = ((S a).P t i : ℂ)) :
    ∃ c : ι → Fin D, ∀ a a', c a' = c a →
      (∀ t i, (S a).P t i ≠ (S a').P t i) →
      ∃ (P : Ideal (MvPolynomial (Fin r) ℂ)) (_ : P.IsPrime) (R : VarWordRep P W),
        varDeg P ≤ D ∧ ∀ u, c u = c a → R.Matches (S u) := by
  let T := {f | ∃ t i, f = equation p t i}
  let x := fun a j => (z a j : ℂ)
  have hdeg : ∀ f ∈ T, f.totalDegree ≤ b := by
    rintro _ ⟨t, i, rfl⟩
    exact degree p hp t i
  have hval : ∀ a f, f ∈ T → eval (x a) f = 0 := by
    rintro a _ ⟨t, i, rfl⟩
    exact vanishes p (S a) (x a) (hz a) t i
  obtain ⟨c, hc⟩ := colour_zero_locus hb hD T hdeg x hval
  refine ⟨c, ?_⟩
  intro a a' ha' hne
  obtain ⟨P, hprime, hPd, hTP, hzero⟩ := hc a
  have ht : ∀ t i, Transcendental ℂ (onVar P (p t i)) := by
    intro t i
    refine (onVar_transcendental_iff _).mpr ?_
    intro d he
    have hv : ∀ u, c u = c a → ((S u).P t i : ℂ) = d := by
      intro u hu
      have hv' : eval (x u) (p t i - C d) = 0 :=
        (mem_zeroLocus_iff.mp (hzero u hu)) _ (Ideal.Quotient.eq.mp he)
      rw [map_sub, eval_C, sub_eq_zero] at hv'
      exact (hz u t i).symm.trans hv'
    exact hne t i (Nat.cast_injective (R := ℂ) ((hv a rfl).trans (hv a' ha').symm))
  have hrow : ∀ (t : Fin L) i, U (W.e t.castSucc i) (onVar P (p t.castSucc i)) =
      ∏ j, onVar P (p t.succ j) ^ W.m t i j := by
    intro t i
    have he : onVar P (equation p t i) = 0 :=
      (onVar_zero_iff _).mpr (hTP ⟨t, i, rfl⟩)
    simpa only [equation, map_sub, U, map_sum, map_prod, map_pow, sub_eq_zero] using he
  exact ⟨P, hprime, ⟨p, hp, ht, hrow⟩, hPd, fun u hu => ⟨z u, hzero u hu, hz u⟩⟩

end SampleChart

open Filter

/-- A common terminal box gives a uniformly bounded set of colours. Two
samples distinct in each coordinate certify the entire occupied fibre. -/
def ComponentBound (b R X : ℕ) (κ : ℝ) : Prop :=
  ∀ (L : ℕ), L ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 8)⌋₊ →
    ∀ (W : OrderedWord b L) {ι : Type} (S : ι → Realization X b L W),
    (∀ u v : ι, ∀ j : Fin (W.w (Fin.last L)),
      |Real.log ((S u).P (Fin.last L) j : ℝ) - Real.log ((S v).P (Fin.last L) j : ℝ)| ≤
        (X : ℝ) ^ (-κ)) →
    ∃ r < R, ∃ c : ι → Fin (b ^ Nat.choose (R+b) b), ∀ a a', c a' = c a →
      (∀ t i, (S a).P t i ≠ (S a').P t i) →
      ∃ (P : Ideal (MvPolynomial (Fin r) ℂ)) (_ : P.IsPrime) (V : VarWordRep P W),
        varDeg P ≤ b ^ Nat.choose (R+b) b ∧ ∀ u, c u = c a → V.Matches (S u)

theorem component_bound (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ᶠ X : ℕ in atTop, ComponentBound b R X κ := by
  obtain ⟨R, X₀, hR, h⟩ := real_taylor_rank_bound b hb κ hκ
  refine ⟨R, hR, ?_⟩
  filter_upwards [eventually_ge_atTop X₀] with X hX
  intro L hL W ι S hbox
  obtain ⟨r, hr, v, c₀, c, hc⟩ := h X L hX hL W S hbox
  let z := fun a (j : Fin r) => ((S a).P (v j).1 (v j).2 : ℤ)
  let p : SampleChart.Polys W r := fun t i =>
    C (c₀ ⟨t,i⟩ : ℂ) + ∑ j, C (c ⟨t,i⟩ j : ℂ) * MvPolynomial.X j
  have hp : ∀ t i, (p t i).totalDegree ≤ 1 := by
    intro t i
    apply (totalDegree_add _ _).trans
    refine max_le (by simp) (totalDegree_finsetSum_le fun j _ => ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  have hz : ∀ a t i, eval (fun j => (z a j : ℂ)) (p t i) = ((S a).P t i : ℂ) := by
    intro a t i
    have hh := congrArg (Rat.cast : ℚ → ℂ) (hc ⟨t,i⟩ a)
    simpa [p, z] using hh.symm
  refine ⟨r, hr, SampleChart.colour (by omega) ?_ p hp S z hz⟩
  exact Nat.pow_le_pow_right (by omega) (Nat.choose_le_choose b (Nat.add_le_add_right hr.le b))

end Research410.CP238
