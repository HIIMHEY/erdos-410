module

public import Erdos410.CP238FixedCandidates

@[expose] public section

/-!
# CP238 §8. Counting one class with fixed ends and fixed components
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord Family

def middleCountCost (X R D b : ℕ) (ε : ℝ) :=
  ⌊(realCurveCoverBound R D : ℝ) * (X : ℝ)^ε⌋₊ * frameCost b^3

lemma realCurveCoverBound_dim_mono {r R : ℕ} (D : ℕ) (h : r ≤ R) :
    realCurveCoverBound r D ≤ realCurveCoverBound R D := by
  unfold realCurveCoverBound
  gcongr

lemma middleThreshold_dim_mono {r R : ℕ} (D b : ℕ) (h : r ≤ R) :
    middleThreshold r D b ≤ middleThreshold R D b := by
  unfold middleThreshold
  have h' : realCurveSampleThreshold r D b = realCurveSampleThreshold R D b := by
    simp only [realCurveSampleThreshold,mul_zero]
  rw [h']
  exact max_le_max_left _ (Nat.mul_le_mul_right _ (realCurveCoverBound_dim_mono D h))

variable {b L l u X D R J r_left r_right : ℕ} {ξ μ : ℝ}
  {Y_left : OrderedWord b (l-0)} {Y_right : OrderedWord b (L-u)}
  {F_left : EndRanges Y_left J} {F_right : EndRanges Y_right J}
  {P_left : Ideal (MvPolynomial (Fin r_left) ℂ)} [P_left.IsPrime]
  {P_right : Ideal (MvPolynomial (Fin r_right) ℂ)} [P_right.IsPrime]

abbrev MiddleMapBound (b D A X : ℕ) (ε : ℝ) : Prop :=
  ∀ {L rl rr : ℕ}, 1 ≤ L → L ≤ logLength A X →
    ∀ (C_left : AffineCurve rl D) (C_right : AffineCurve rr D), C_right.InAffineSpan →
    ∀ (E_left : CurveEnd C_left b) (E_right : CurveEnd C_right b) (v : CurveVal C_right.FuncField),
      (∀ j, 0 < v.poleOrder (C_right.toFunc (E_right.poly j))) →
    ∀ Ω : Finset (UnlabelledWord b L × AffineIsoC rr rl),
      (∀ p ∈ Ω, ∃ M : OrderedWord b L, M.key = p.1 ∧ Nonempty (MiddleRep E_left E_right v X p.2 M)) →
      (Ω.card : ℝ) ≤ (realCurveCoverBound rr D : ℝ) * (X : ℝ)^ε

theorem count_fixed_components {I : Type} [Fintype I] (i₀ : I) (W : I → OrderedWord b L)
    (hW : Function.Injective fun i => (W i).key)
    (K : ∀ i, FixedCandidate (W i) X D ξ F_left F_right) (S : ∀ i, SamplePack (K i).V X μ)
    (V_left : VarWordRep P_left Y_left) (V_right : VarWordRep P_right Y_right)
    (hDl : varDeg P_left ≤ D) (hDr : varDeg P_right ≤ D)
    (hleft : ∀ i j, V_left.Matches ((K i).leftView.realization ((S i).sample j)))
    (hright : ∀ i j, V_right.Matches ((K i).rightView.realization ((S i).sample j)))
    (hl : r_left ≤ R) (hr : r_right ≤ R) (hJ : Nat.choose (R+b) b < J)
    (hb : 2 ≤ b) (hD : 1 ≤ D) (hX : 1 ≤ X) (hSep : l ≤ u)
    (hBez : ∀ i, 2*D*D+D+D < (S i).size) (hSize : ∀ i, middleThreshold R D b < (S i).size)
    {A : ℕ} {ε : ℝ} (hLen : L ≤ logLength A X) (hMap : MiddleMapBound b D A X ε) :
    Fintype.card I ≤ middleCountCost X R D b ε := by
  classical
  have htwo : 1 < (S i₀).size := by have := hBez i₀; nlinarith
  let j₀ : Fin (S i₀).size := ⟨0,(Nat.zero_lt_succ 0).trans htwo⟩
  let j₁ : Fin (S i₀).size := ⟨1,htwo⟩
  have hne : j₀ ≠ j₁ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hdis := (S i₀).pairwiseDisjoint j₀ j₁ hne
  have hJl : Nat.choose (r_left+b) b < J := (Nat.choose_le_choose _ (Nat.add_le_add_right hl _)).trans_lt hJ
  have hJr : Nat.choose (r_right+b) b < J := (Nat.choose_le_choose _ (Nat.add_le_add_right hr _)).trans_lt hJ
  obtain ⟨i_left,B_left,hd_left,hm_left⟩ := F_left.common_curve V_left hDl hJl hX _ _
    (hleft i₀ j₀) (hleft i₀ j₁) (hdis.mono ((K i₀).leftView.realization_subset _) ((K i₀).leftView.realization_subset _))
  obtain ⟨i_right,B_right,hd_right,hm_right⟩ := F_right.common_curve V_right hDr hJr hX _ _
    (hright i₀ j₀) (hright i₀ j₁) (hdis.mono ((K i₀).rightView.realization_subset _) ((K i₀).rightView.realization_subset _))
  let a := 0+F_left.lo i_left
  let c := u+F_right.lo i_right
  have ha : a < l := by
    obtain ⟨pad⟩ := F_left.padding i_left
    have h := pad.connected_length (by omega : 0 < b)
    have h' := (F_left.start_le i_left).trans_lt h
    have hb' := F_left.hi_le i_left
    change 0+F_left.lo i_left < l
    rw [Nat.zero_add]
    exact h'.trans_le hb'
  have hac : a < c := ha.trans_le (hSep.trans (Nat.le_add_right _ _))
  have hc : c ≤ L := ((K i₀).rightView.block F_right i_right).le.trans ((K i₀).rightView.block F_right i_right).bound
  let k₀ : Fin B_right.first.width := ⟨0,B_right.first.width_pos⟩
  obtain ⟨v,hv⟩ := B_right.first_has_pole k₀
  have contrib (i : I) : (∀ j, 0 < v.poleOrder (B_right.curve.toFunc (B_right.first.poly j))) ∧
      ∃ (φ : AffineIsoC B_right.dim B_left.dim) (M : OrderedWord b (c-a)),
        M.key = ((W i).slice a c hac.le hc).key ∧ Nonempty (MiddleRep B_left.first B_right.first v X φ M) := by
    let E_left := (K i).leftView.block F_left i_left
    let E_right := (K i).rightView.block F_right i_right
    have hf_left := (K i).leftLink.fit (K i).exact (K i).degree hX (S i) (hBez i) i_left B_left
      (fun j => hm_left _ (hleft i j))
    have hf_right := (K i).rightLink.fit (K i).exact (K i).degree hX (S i) (hBez i) i_right B_right
      (fun j => hm_right _ (hright i j))
    obtain ⟨pad⟩ := (K i).rightLink.padding i_right
    have hh := (middleThreshold_dim_mono D b (hd_right.trans hr)).trans_lt (hSize i)
    exact construct_middle (K i).V (K i).exact hX E_left E_right hac B_left B_right hf_left hf_right
      pad (S i).sample (S i).onVariety (S i).pairwiseDisjoint (by rwa [Fintype.card_fin]) v k₀ hv
  choose φ M hM hrep using fun i => (contrib i).2
  let pairs := Finset.univ.image fun i => ((M i).key,φ i)
  have hPairs : (pairs.card : ℝ) ≤ (realCurveCoverBound B_right.dim D : ℝ) * (X : ℝ)^ε := by
    refine hMap (by omega : 1 ≤ c-a) (le_trans (by omega) hLen) B_left.curve B_right.curve
      B_right.model.span B_left.first B_right.first v (contrib i₀).1 pairs ?_
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨M i,rfl,hrep i⟩
  have hPairs' : pairs.card ≤ ⌊(realCurveCoverBound R D : ℝ) * (X : ℝ)^ε⌋₊ := by
    apply Nat.le_floor (hPairs.trans ?_)
    gcongr
    exact realCurveCoverBound_dim_mono D (hd_right.trans hr)
  let mids := pairs.image Prod.fst
  have hmid (i : I) : ((W i).slice a c hac.le hc).key ∈ mids :=
    hM i ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hOut_left (i j : I) : ((W i).slice 0 a (Nat.zero_le _) (hac.le.trans hc)).key =
      ((W j).slice 0 a (Nat.zero_le _) (hac.le.trans hc)).key :=
    (K i).leftView.slice_key_eq (K j).leftView (Nat.zero_le (F_left.lo i_left))
      ((F_left.start_le i_left).trans (F_left.mid_le i_left))
  have hOut_right (i j : I) : ((W i).slice c L hc le_rfl).key = ((W j).slice c L hc le_rfl).key := by
    have he := (K i).rightView.slice_key_eq (K j).rightView
      ((F_right.start_le i_right).trans (F_right.mid_le i_right)) (le_rfl : L-u ≤ L-u)
    exact OrderedWord.slice_key_eq_of_dates rfl (Nat.add_sub_of_le (K i).rightView.le) he
  exact (three_frame_card_bound W hW hac.le hc hOut_left hOut_right mids hmid).trans
    (Nat.mul_le_mul_right _ (Finset.card_image_le.trans hPairs'))

end Research410.CP238
