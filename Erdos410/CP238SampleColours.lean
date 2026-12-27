module

public import Erdos410.CP238ExactClass

@[expose] public section

/-!
# CP238 §8. Keeping many samples in one pair of end colours
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial PrefixMass
variable {r b L X : ℕ} {W : OrderedWord b L} {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]

structure SamplePack (V : VarWordRep P W) (X : ℕ) (ξ : ℝ) where
  size : ℕ
  count : (X : ℝ)^ξ ≤ (size : ℝ)
  sample : Fin size → Realization X b L W
  pairwiseDisjoint : ∀ i j, i ≠ j → Disjoint (sample i).primeSet (sample j).primeSet
  onVariety : ∀ i, V.Matches (sample i)

namespace SamplePack
variable {V : VarWordRep P W} {ξ μ η : ℝ}

theorem of_many (h : V.Many X ξ) : Nonempty (SamplePack V X ξ) := by
  obtain ⟨I,hI,s,hc,hd,hm⟩ := h
  let e := (Fintype.equivFin I).symm
  exact ⟨⟨Fintype.card I,hc,s ∘ e,fun i j hij => hd _ _ (fun he => hij (e.injective he)),fun i => hm _⟩⟩

lemma one_lt_size (S : SamplePack V X ξ) (hX : 1 < X) (hξ : 0 < ξ) : 1 < S.size := by
  have h : 1 < (X : ℝ) := by exact_mod_cast hX
  exact_mod_cast (Real.one_lt_rpow h hξ).trans_le S.count

def Colours (X : ℕ) (η : ℝ) := Fin ⌊(X : ℝ)^η⌋₊

instance {X : ℕ} {η : ℝ} : Fintype (Colours X η) := inferInstanceAs (Fintype (Fin _))

lemma card_colours (X : ℕ) (η : ℝ) : Fintype.card (Colours X η) = ⌊(X : ℝ)^η⌋₊ := Fintype.card_fin _

theorem choose_pair (S : SamplePack V X ξ) (hX : 1 < X) (hgap : η+η+μ < ξ)
    (f g : Realization X b L W → Colours X η) :
    ∃ p : Colours X η × Colours X η, ∃ T : SamplePack V X μ, ∀ i, (f (T.sample i),g (T.sample i)) = p := by
  let d := fun i => (f (S.sample i),g (S.sample i))
  have hX' : 1 < (X : ℝ) := by exact_mod_cast hX
  have hx : 0 < (X : ℝ) := by linarith
  have hcard : (Fintype.card (Colours X η × Colours X η) : ℝ) * (X : ℝ)^μ <
      (Fintype.card (Fin S.size) : ℝ) := by
    simp only [Fintype.card_prod,card_colours,Fintype.card_fin,Nat.cast_mul]
    calc
      _ ≤ (X : ℝ)^η * (X : ℝ)^η * (X : ℝ)^μ := by
        gcongr <;> exact Nat.floor_le (by positivity)
      _ = (X : ℝ)^(η+η+μ) := by rw [Real.rpow_add hx (η+η),Real.rpow_add hx η]
      _ < (X : ℝ)^ξ := Real.rpow_lt_rpow_of_exponent_lt hX' hgap
      _ ≤ (S.size : ℝ) := S.count
  obtain ⟨i,hi⟩ := exists_large_fibre d (Real.rpow_nonneg hx.le _) hcard
  let F := fibre d i
  let v := (Fintype.equivFin ↥F).symm
  refine ⟨d i,⟨Fintype.card ↥F,?_,fun j => S.sample (v j).val,?_,fun j => S.onVariety _⟩,?_⟩
  · simpa only [Fintype.card_coe] using hi.le
  · exact fun j k hjk => S.pairwiseDisjoint _ _ (fun he => hjk (v.injective (Subtype.ext he)))
  · exact fun j => (mem_fibre (f := d)).mp (v j).property

end SamplePack
end Research410.CP238
