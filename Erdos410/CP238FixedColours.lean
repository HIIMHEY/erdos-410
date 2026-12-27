module

public import Erdos410.CP238FixedCount

@[expose] public section

/-!
# CP238 §8. Counting a class with fixed ends before choosing the components
-/

noncomputable section
namespace Research410.CP238
open OrderedWord PrefixMass SamplePack

variable {b L l u X D R J A : ℕ} {ξ μ η ε : ℝ}
  {Y_left : OrderedWord b (l-0)} {Y_right : OrderedWord b (L-u)}
  {F_left : EndRanges Y_left J} {F_right : EndRanges Y_right J}

theorem count_fixed_ends {I : Type} [Fintype I] (W : I → OrderedWord b L)
    (hW : Function.Injective fun i => (W i).key)
    (K : ∀ i, FixedCandidate (W i) X D ξ F_left F_right)
    (hCl : HasComponentColouring Y_left X R η) (hCr : HasComponentColouring Y_right X R η)
    (hChartD : chartDegree b R ≤ D) (hJ : Nat.choose (R+b) b < J)
    (hb : 2 ≤ b) (hD : 1 ≤ D) (hX : 1 < X) (hSep : l ≤ u) (hGap : η+η+μ < ξ)
    (hMass : ((max (2*D*D+D+D) (middleThreshold R D b) : ℕ) : ℝ) < (X : ℝ)^μ)
    (hLen : L ≤ logLength A X) (hMap : MiddleMapBound b D A X ε) :
    Fintype.card I ≤ Fintype.card (Colours X η × Colours X η) * middleCountCost X R D b ε := by
  classical
  obtain ⟨cl,hcl⟩ := hCl
  obtain ⟨cr,hcr⟩ := hCr
  have h (i : I) := (K i).samples.choose_pair hX hGap (cl ∘ (K i).leftView.realization)
    (cr ∘ (K i).rightView.realization)
  choose colour S hS using h
  have hBez (i : I) : 2*D*D+D+D < (S i).size := by
    have hh := (Nat.cast_le.mpr (le_max_left (2*D*D+D+D) (middleThreshold R D b))).trans_lt hMass
    exact_mod_cast hh.trans_le (S i).count
  have hSize (i : I) : middleThreshold R D b < (S i).size := by
    have hh := (Nat.cast_le.mpr (le_max_right (2*D*D+D+D) (middleThreshold R D b))).trans_lt hMass
    exact_mod_cast hh.trans_le (S i).count
  have hBound (i : I) : (fibre colour i).card ≤ middleCountCost X R D b ε := by
    have htwo : 1 < (S i).size := by have := hBez i; nlinarith
    let j₀ : Fin (S i).size := ⟨0,(Nat.zero_lt_succ 0).trans htwo⟩
    let j₁ : Fin (S i).size := ⟨1,htwo⟩
    have hne : j₀ ≠ j₁ := fun he => Nat.zero_ne_one (congrArg Fin.val he)
    have hpair := (hS i j₁).trans (hS i j₀).symm
    have hd := (S i).pairwiseDisjoint j₀ j₁ hne
    obtain ⟨rl,hrl,Pl,hPl,Vl,hDl,hm_left⟩ := hcl _ _ (congrArg Prod.fst hpair)
      (Realization.ne_of_disjoint (hd.mono ((K i).leftView.realization_subset _) ((K i).leftView.realization_subset _)))
    obtain ⟨rr,hrr,Pr,hPr,Vr,hDr,hm_right⟩ := hcr _ _ (congrArg Prod.snd hpair)
      (Realization.ne_of_disjoint (hd.mono ((K i).rightView.realization_subset _) ((K i).rightView.realization_subset _)))
    let i₀ : ↥(fibre colour i) := ⟨i,(mem_fibre (f := colour)).mpr rfl⟩
    have hsame (k : ↥(fibre colour i)) (j : Fin (S (k : I)).size) :=
      (hS (k : I) j).trans (((mem_fibre (f := colour)).mp k.property).trans (hS i j₀).symm)
    have hh := count_fixed_components i₀ (fun k => W k.val)
      (fun k k' he => Subtype.ext (hW he)) (fun k => K k.val) (fun k => S k.val) Vl Vr
      (hDl.trans hChartD) (hDr.trans hChartD) (fun k j => hm_left _ (congrArg Prod.fst (hsame k j)))
      (fun k j => hm_right _ (congrArg Prod.snd (hsame k j))) hrl.le hrr.le hJ hb hD hX.le hSep
      (fun k => hBez k.val) (fun k => hSize k.val) hLen hMap
    simpa only [Fintype.card_coe] using hh
  have hcard := @card_le_fibres I (Colours X η × Colours X η) (Classical.decEq _)
    Finset.univ Finset.univ colour (middleCountCost X R D b ε)
    (fun _ _ => Finset.mem_univ _) (fun i _ => hBound i)
  simpa only [Finset.card_univ] using hcard

end Research410.CP238
