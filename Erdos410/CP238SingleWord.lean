module

public import Erdos410.CP238Boxes
public import Erdos410.CP238WeightedLen

@[expose] public section

/-!
# CP238 §5. One long word cannot have many disjoint realizations

The component bound is uniform up to length X^(1/8). This allows the
power of log X to be fixed *after* bounding the number of exceptional
edges and all possible slot totals.
-/

noncomputable section
namespace Research410.CP238

open Filter

variable {b L X R J S : ℕ} {W : OrderedWord b L}

/-- A bounded set of edges misses one of any larger family of
step-disjoint blocks. End dates may coincide. -/
lemma exists_uncut_block (cuts : Finset (Fin L)) (hc : cuts.card ≤ J)
    (lo hi : Fin (J+1) → ℕ)
    (hdis : ∀ i j, i < j → hi i ≤ lo j) :
    ∃ i, ∀ t : Fin L, lo i ≤ t.val → t.val < hi i → t ∉ cuts := by
  by_contra! h
  choose t ht ht' hm using h
  have hmono : StrictMono t := fun i j hij =>
    show (t i).val < (t j).val from (ht' i).trans_le ((hdis i j hij).trans (ht j))
  have hle := Fintype.card_le_of_injective (fun i => (⟨t i, hm i⟩ : ↥cuts))
    (fun _ _ he => hmono.injective (congrArg Subtype.val he))
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

lemma exists_long_uncut_block (cuts : Finset (Fin L)) (hc : cuts.card ≤ J)
    {N : ℕ} (hL : (J+1) * N ≤ L) :
    ∃ a : ℕ, a + N ≤ L ∧ ∀ t : Fin L, a ≤ t.val → t.val < a + N → t ∉ cuts := by
  obtain ⟨i, hi⟩ := exists_uncut_block cuts hc (fun i => i.val * N)
    (fun i => i.val * N + N) (fun i j hij => by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hij)
  exact ⟨i.val * N, by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ i.isLt).trans hL, hi⟩

/-- A common threshold for all possible positive slot totals. -/
lemma uniform_slot_bound (hb : 2 ≤ b) (hS : 1 ≤ S) :
    ∀ᶠ X : ℕ in atTop, ∀ s, 1 ≤ s → s ≤ S → ∀ N ≥ logLength (Dexp S S) X,
      IsEmpty (SlotData X b S s (Finset.Icc 1 S) N) := by
  have hf : ∀ᶠ X : ℕ in atTop, ∀ a : Fin (S+1), 1 ≤ a.val →
      ∀ N ≥ logLength (Dexp S S) X, IsEmpty (SlotData X b S a.val (Finset.Icc 1 S) N) := by
    apply eventually_all.mpr
    intro a
    by_cases ha : 1 ≤ a.val
    · have haS : a.val ≤ S := Nat.le_of_lt_succ a.isLt
      obtain ⟨X₀, h⟩ := weighted_slot_length_bound b S hb hS _ a.val
        (Finset.Icc 1 S) rfl ha haS (Finset.Subset.refl _)
      filter_upwards [eventually_ge_atTop X₀,
        log_nat_atTop.eventually (eventually_ge_atTop 1)] with X hX hlog
      intro _ N hN
      apply h X hX N
      refine le_trans (Nat.ceil_mono (pow_le_pow_right₀ hlog ?_)) hN
      simpa using (Dexp_mono_left (k := S) haS)
    · exact Eventually.of_forall fun _ ha' => (ha ha').elim
  filter_upwards [hf] with X hx
  exact fun s hs hle => hx ⟨s, Nat.lt_succ_of_le hle⟩ hs

lemma eventually_logLength_mul (A K : ℕ) :
    ∀ᶠ X : ℕ in atTop, K * logLength A X ≤ logLength (A+1) X := by
  filter_upwards [log_nat_atTop.eventually (eventually_ge_atTop 1),
    log_nat_atTop.eventually (eventually_ge_atTop (2 * (K : ℝ)))] with X h1 hK
  have hpos : 1 ≤ Real.log (X : ℝ) ^ A := one_le_pow₀ h1
  have hceil : (logLength A X : ℝ) ≤ 2 * Real.log (X : ℝ) ^ A := by
    unfold logLength
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hpos)]
  have hl : (K : ℝ) * (logLength A X : ℝ) ≤ (logLength (A+1) X : ℝ) := by
    calc
      _ ≤ (K : ℝ) * (2 * Real.log (X : ℝ) ^ A) := by gcongr
      _ = Real.log (X : ℝ) ^ A * (2 * (K : ℝ)) := by ring
      _ ≤ Real.log (X : ℝ) ^ A * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_left hK (by linarith)
      _ ≤ _ := by rw [← pow_succ]; exact Nat.le_ceil _
  exact_mod_cast hl

/-- This part needs one realization of the abstract word. It need not
be one of the samples that produced its affine component. -/
theorem eventually_no_long_component (hb : 2 ≤ b) (R : ℕ) :
    ∃ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ L ≥ logLength A X, ∀ W : OrderedWord b L,
      Realization X b L W → ∀ r < R, ∀ (P : Ideal (MvPolynomial (Fin r) ℂ))
        [P.IsPrime], varDeg P ≤ chartDegree b R → IsEmpty (VarWordRep P W) := by
  let J := Nat.choose (R+b) b
  let S := b^2 * chartDegree b R
  have hS : 1 ≤ S := by
    have hb' : 0 < b := by omega
    show 0 < S
    unfold S chartDegree
    positivity
  let E := Dexp S S
  refine ⟨E+1, ?_⟩
  filter_upwards [eventually_ge_atTop 2, uniform_slot_bound hb hS,
    eventually_logLength_mul E (J+1)] with X hX hslot hlen
  intro L hL W s r hr P hP hdeg
  constructor
  intro V
  obtain ⟨cuts, hc, hg⟩ := V.simultaneous_exact_cuts
  have hc' : cuts.card ≤ J :=
    hc.trans (Nat.choose_le_choose b (Nat.add_le_add_right hr.le b))
  obtain ⟨a, ha, hgap⟩ := exists_long_uncut_block cuts hc' (hlen.trans hL)
  let N := logLength E X
  have hle : a ≤ a + N := Nat.le_add_right _ _
  have he := V.slice_exact hle ha (fun t ht ht' => hg t (hgap t ht ht'))
  obtain ⟨wt, hw, heq, htot⟩ :=
    (V.slice a (a+N) hle ha).exact_interval_weights he hdeg
  let s' := s.slice a (a+N) hle ha
  let W' := W.slice a (a+N) hle ha
  let tot := ∑ i, W'.e 0 i * wt 0 i
  have hpos : 1 ≤ tot := by
    let i₀ : Fin (W'.w 0) := ⟨0, W'.w_pos 0⟩
    exact (Nat.mul_pos (W'.e_pos 0 i₀) (hw 0 i₀)).trans_le
      (Finset.single_le_sum (f := fun i => W'.e 0 i * wt 0 i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
  have hempty := hslot tot hpos htot (a+N-a) (by rw [Nat.add_sub_cancel_left])
  exact hempty.false (s'.toSlotData hX wt hw heq htot)

lemma Realization.ne_of_disjoint {s u : Realization X b L W}
    (h : Disjoint s.primeSet u.primeSet) (t : Fin (L+1)) (i : Fin (W.w t)) :
    s.P t i ≠ u.P t i := by
  intro he
  exact Finset.disjoint_left.mp h ((s.mem_primeSet_iff _).mpr ⟨t,i,he⟩)
    ((u.mem_primeSet_iff _).mpr ⟨t,i,rfl⟩)

/-- Uniform single-word corollary. The length exponent is independent of
the height, word, sample index type and choice of realizations. -/
theorem single_word_corollary (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ W : OrderedWord b (logLength A X),
      ∀ {ι : Type} [Fintype ι] (s : ι → Realization X b (logLength A X) W),
      (∀ i j, i ≠ j → Disjoint (s i).primeSet (s j).primeSet) →
      (Fintype.card ι : ℝ) < (X : ℝ) ^ ξ := by
  obtain ⟨R, _, hcol⟩ := component_colouring hb (half_pos hξ)
  obtain ⟨A, hno⟩ := eventually_no_long_component hb R
  refine ⟨A, ?_⟩
  filter_upwards [hcol, hno, eventually_logLength_le A (by norm_num : (0 : ℝ) < 1 / 8),
    eventually_gt_atTop 1] with X hc hn hlen hX
  intro W ι _ s hd
  obtain ⟨c, h⟩ := hc _ (Nat.le_floor hlen) W
  have hi : Function.Injective (c ∘ s) := by
    intro i j he
    by_contra hne
    obtain ⟨r, hr, P, hp, V, hv, _⟩ := h (s i) (s j) he.symm
      (Realization.ne_of_disjoint (hd i j hne))
    exact (hn _ le_rfl W (s i) r hr P hv).false V
  have hcard := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin] at hcard
  refine lt_of_le_of_lt (le_trans (Nat.cast_le.mpr hcard)
    (Nat.floor_le (by positivity))) ?_
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hX) (half_lt_self hξ)

end Research410.CP238
