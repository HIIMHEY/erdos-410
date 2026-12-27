module

public import Erdos410.CP238MarkedCount
public import Erdos410.CP238RunLength

@[expose] public section

/-!
# CP238 §§8–9. The width and rank inductions
-/

noncomputable section
namespace Research410.CP238
open Filter MvPolynomial OrderedWord Family SamplePack

namespace Family

variable {b w R D k A J Rc Dc : ℕ} {ξ η ε δ : ℝ}

lemma markedCost_eventually (hf : Few A (endClass b w R D k J ξ)) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ L ≤ logLength A X,
      (markedCost L A X b w R D k J Rc Dc ξ η ε : ℝ) ≤ (X : ℝ)^(δ+η+η+ε) := by
  let f := fun X => ((logLength A X+1)^2 *
    ((size A (endClass b w R D k J ξ) X)^2 * ((logLength A X+1)^(J+1+J))^2)) *
    (realCurveCoverBound Rc Dc * frameCost b^3)
  have hlog := (Subpower.log A).add (Subpower.const 1)
  have hsub : Subpower f := ((hlog.pow 2).mul (hf.pow 2 |>.mul ((hlog.pow (J+1+J)).pow 2))).mul
    (Subpower.const (realCurveCoverBound Rc Dc * frameCost b^3))
  filter_upwards [hsub δ hδ, eventually_gt_atTop 0] with X hbound hX
  intro L hL
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hL' : (L : ℝ)+1 ≤ (logLength A X : ℝ)+1 := by gcongr
  let H := ((logLength A X : ℝ)+1)
  calc
    (markedCost L A X b w R D k J Rc Dc ξ η ε : ℝ) ≤
      H^2 * ((size A (endClass b w R D k J ξ) X : ℝ)^2 * (H^(J+1+J))^2 *
        (((X : ℝ)^η * (X : ℝ)^η) * (((realCurveCoverBound Rc Dc : ℝ) * (X : ℝ)^ε) * (frameCost b : ℝ)^3))) := by
      unfold markedCost middleCountCost H
      simp only [Fintype.card_prod,card_colours]
      push_cast
      gcongr <;> exact Nat.floor_le (by positivity)
    _ = (f X : ℝ) * ((X : ℝ)^η * (X : ℝ)^η * (X : ℝ)^ε) := by unfold f H; push_cast; ring
    _ ≤ (X : ℝ)^δ * ((X : ℝ)^η * (X : ℝ)^η * (X : ℝ)^ε) := by gcongr
    _ = (X : ℝ)^(δ+η+η+ε) := by
      rw [Real.rpow_add hx (δ+η+η) ε,Real.rpow_add hx (δ+η) η,Real.rpow_add hx δ η]
      ring

set_option maxHeartbeats 900000 in
lemma few_exact_succ (hb : 2 ≤ b) (hξ : 0 < ξ)
    (hw : Few A (widthClass b w ξ)) (hr : Few A (exactClass b (w+1) R D k ξ)) :
    Few A (exactClass b (w+1) R D (k+1) ξ) := by
  classical
  intro ε hε
  let η := min ξ ε / 16
  have hη : 0 < η := div_pos (lt_min hξ hε) (by norm_num)
  have hηξ : η ≤ ξ/16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hηε : η ≤ ε/16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hgap : η+η+ξ/2 < ξ := by linarith
  have hsum : ε/8 + η+η+ε/4 ≤ ε/2 := by linarith
  obtain ⟨Rc,_,hcol⟩ := component_colouring hb hη
  let J := Nat.choose (Rc+b) b+1
  let Dc := max (max D (chartDegree b Rc)) 1
  have hD : D ≤ Dc := (le_max_left _ _).trans (le_max_left _ _)
  have hChartD : chartDegree b Rc ≤ Dc := (le_max_right _ _).trans (le_max_left _ _)
  have hDc : 1 ≤ Dc := le_max_right _ _
  let goodClass := exactClass b (w+1) R D (k+1) ξ
  let lowClass := either (exactClass b (w+1) R D k ξ)
    (chunks (endPiece b w R D k ξ) ((b+2)*(J+(J+1))))
  have hPiece := few_endPiece hw hr
  have hLow : Few A lowClass := hr.either (hPiece.chunks _)
  have hM : Few A (endClass b w R D k J ξ) := hPiece.chunks _
  have hMarked := markedCost_eventually (Rc := Rc) (Dc := Dc) (η := η) (ε := ε/4) hM
    (show 0 < ε/8 by positivity)
  obtain ⟨N,_,hmap⟩ := middle_word_map_count_bound (D := Dc) A hb (show 0 < ε/4 by positivity) hDc
  have hmass := (rpow_nat_atTop (half_pos hξ)).eventually
    (eventually_gt_atTop ((max (2*Dc*Dc+Dc+Dc) (middleThreshold Rc Dc b) : ℕ) : ℝ))
  filter_upwards [hLow _ (half_pos hε), hMarked, hcol, eventually_ge_atTop N, hmass,
    eventually_gt_atTop 1, (Subpower.const 2) _ (half_pos hε),
    eventually_logLength_le A (by norm_num : (0 : ℝ) < 1/8)] with X hlow hm hc hN hMass hX htwo hLx
  have hMap : MiddleMapBound b Dc A X (ε/4) := hmap hN
  have hn (L : ℕ) (hL : L ≤ logLength A X) : (keys (goodClass X L)).card ≤ ⌊(X : ℝ)^ε⌋₊ := by
    let bad := keys (lowClass X L)
    let all := keys (goodClass X L)
    let keep := all \ bad
    have hex (i : ↥keep) : ∃ W : OrderedWord b L, W.key = i.val ∧ Nonempty (MarkedCandidate W X w R D k J ξ) := by
      have hi := Finset.mem_sdiff.mp i.property
      obtain ⟨W,⟨hw',r,hr',P,hP,V,hd,hk,hE,hs⟩,hW⟩ := mem_keys.mp hi.1
      have hRank : V.rank = k+1 := by
        by_contra hn'
        have hb' : lowClass X L W := Or.inl ⟨hw',r,hr',P,hP,V,hd,by omega,hE,hs⟩
        exact hi.2 (hW ▸ key_mem hb')
      let data : V.RankData X w R D k ξ := ⟨hw',hr',hd,hk,hE,hs⟩
      rcases data.mark_ends J with hfail | ⟨marks⟩
      · exact False.elim (hi.2 (hW ▸ key_mem (show lowClass X L W from Or.inr hfail)))
      · obtain ⟨pack⟩ := SamplePack.of_many hs
        let cand : MarkedCandidate W X w R D k J ξ :=
          { ambient := r
            P := P
            prime := hP
            V := V
            degree := hd
            rank := hRank
            exact := hE
            samples := pack
            marks := Classical.choice marks }
        exact ⟨W,hW,⟨cand⟩⟩
    choose words hkeys candidates using hex
    have hi : Function.Injective fun i : ↥keep => (words i).key := fun u v he =>
      Subtype.ext ((hkeys u).symm.trans (he.trans (hkeys v)))
    have hcount := count_marked words hi (fun i => Classical.choice (candidates i)) hL
      (fun l hl Y => hc l (hl.trans (hL.trans (Nat.le_floor hLx))) Y)
      hChartD hD hDc (Nat.lt_succ_self _) hb hX hgap hMass hMap
    rw [Fintype.card_coe] at hcount
    apply Nat.le_floor
    have hbadd : all.card ≤ bad.card + keep.card := by
      have hsub : all ⊆ bad ∪ keep := fun u hu => if h : u ∈ bad then Finset.mem_union_left _ h
        else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu,h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hbad : (bad.card : ℝ) ≤ (X : ℝ)^(ε/2) :=
      (Nat.cast_le.mpr (keys_le lowClass hL)).trans hlow
    have hk : (keep.card : ℝ) ≤ (X : ℝ)^(ε/2) :=
      (Nat.cast_le.mpr hcount).trans ((hm L hL).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX.le) hsum))
    have hX' : (0 : ℝ) < X := by exact_mod_cast (Nat.zero_lt_of_lt hX)
    calc
      (all.card : ℝ) ≤ (bad.card : ℝ)+(keep.card : ℝ) := by exact_mod_cast hbadd
      _ ≤ (X : ℝ)^(ε/2) + (X : ℝ)^(ε/2) := add_le_add hbad hk
      _ = (2 : ℝ) * (X : ℝ)^(ε/2) := by ring
      _ ≤ (X : ℝ)^(ε/2) * (X : ℝ)^(ε/2) := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = (X : ℝ)^ε := by rw [← Real.rpow_add hX',add_halves]
  exact (Nat.cast_le.mpr (size_le hn)).trans (Nat.floor_le (by positivity))

theorem few_widthClass (hb : 2 ≤ b) (w A : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : Few A (widthClass b w ξ) := by
  induction w generalizing A ξ with
  | zero =>
    apply Few.of_bound (Subpower.const 0)
    refine Eventually.of_forall fun X L _ => ?_
    suffices keys (widthClass b 0 ξ X L) = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨W,⟨h,_⟩,_⟩ := mem_keys.mp hu
    exact (W.w_pos 0).not_ge ((W.w_le_width 0).trans h)
  | succ w ih =>
    apply few_widthClass_of_exact hb hξ
    intro R D k
    induction k with
    | zero => exact few_exact_zero A b (w+1) R D (ξ/2)
    | succ k hRank => exact few_exact_succ hb (half_pos hξ) (ih A _ (half_pos hξ)) hRank

end Family

theorem unlabelled_word_count_bound (b : ℕ) (hb : 2 ≤ b) : WordCount b := by
  intro A ξ ε hξ hε
  filter_upwards [few_widthClass hb b A ξ hξ ε hε] with X hX
  intro L hL Ω hΩ
  have hs : Ω ⊆ keys (widthClass b b ξ X L) := by
    intro u hu
    obtain ⟨W,hW,h⟩ := hΩ u hu
    exact hW ▸ key_mem (show widthClass b b ξ X L W from ⟨W.width_le,h⟩)
  exact (Nat.cast_le.mpr ((Finset.card_le_card hs).trans (keys_le (widthClass b b ξ) hL))).trans hX

theorem window : Window := window_of_wordCount unlabelled_word_count_bound

theorem uniformSuperpolynomial : UniformGrowth := growth_of_window window

end Research410.CP238
