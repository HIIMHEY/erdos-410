module

public import Erdos410.CP238Boxes

@[expose] public section

/-!
# CP238 §9. A finite mass bound for prefix classes

At level n count all samples currently in a class of size ≤ K. Each
additional such sample was either already counted or comes from a
parent of size > K. This avoids choosing a first stopping level.
-/

noncomputable section
namespace Research410.CP238

open scoped Classical
variable {ι α β : Type}

lemma card_le_fibres [DecidableEq α] (A : Finset ι) (B : Finset α) (f : ι → α) (K : ℕ)
    (h : ∀ i ∈ A, f i ∈ B)
    (hk : ∀ i ∈ A, (A.filter (fun j => f j = f i)).card ≤ K) :
    A.card ≤ B.card * K := by
  calc
    _ = ∑ a ∈ B, (A.filter fun i => f i = a).card := Finset.card_eq_sum_card_fiberwise h
    _ ≤ ∑ _a ∈ B, K := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : ∃ i ∈ A, f i = a
      · obtain ⟨i, hi, rfl⟩ := ha
        exact hk i hi
      · rw [Finset.filter_eq_empty_iff.mpr (fun i hi he => ha ⟨i,hi,he⟩)]
        simp
    _ = _ := by simp

namespace PrefixMass
variable [Fintype ι]

def fibre (f : ι → α) (i : ι) := Finset.univ.filter fun j => f j = f i

def small (f : ι → α) (K : ℕ) := Finset.univ.filter fun i => (fibre f i).card ≤ K

def largeKeys (f : ι → α) (K : ℕ) :=
  (Finset.univ.filter fun i => K < (fibre f i).card).image f

lemma mem_fibre {f : ι → α} {i j : ι} : j ∈ fibre f i ↔ f j = f i := by
  simp [fibre]

lemma mem_largeKeys {f : ι → α} {K : ℕ} {u : α} :
    u ∈ largeKeys f K ↔ ∃ i, K < (fibre f i).card ∧ f i = u := by
  simp [largeKeys]

lemma mem_small {f : ι → α} {K : ℕ} {i : ι} :
    i ∈ small f K ↔ (fibre f i).card ≤ K := by simp [small]

lemma small_le (f : ι → α) (K : ℕ) (B : Finset β) (c : ι → β)
    (h : ∀ i, c i ∈ B) (hc : ∀ i j, c i = c j → f i = f j) :
    (small f K).card ≤ B.card * K := by
  refine card_le_fibres _ B c K (fun i _ => h i) (fun i hi => ?_)
  refine le_trans (Finset.card_le_card ?_) (mem_small.mp hi)
  exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc j i (Finset.mem_filter.mp hj).2⟩

lemma step [Fintype β] {γ : Type} (f : ι → α) (g : ι → γ)
    (c : ι → β) (K : ℕ)
    (h : ∀ i j, f i = f j → c i = c j → g i = g j) :
    (small g K).card ≤ (small f K).card + (largeKeys f K).card * Fintype.card β * K := by
  let A := small g K \ small f K
  let B := (largeKeys f K) ×ˢ (Finset.univ : Finset β)
  have hdiff : A.card ≤ B.card * K := by
    apply card_le_fibres A B (fun i => (f i, c i)) K
    · intro i hi
      have hi' := (Finset.mem_sdiff.mp hi).2
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge (hi' ∘ mem_small.mpr)⟩, rfl⟩,
        Finset.mem_univ _⟩
    · intro i hi
      refine le_trans (Finset.card_le_card ?_) (mem_small.mp (Finset.mem_sdiff.mp hi).1)
      intro j hj
      have he := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j i (congrArg Prod.fst he)
        (congrArg Prod.snd he)⟩
  have hcover : small g K ⊆ small f K ∪ A := by
    intro i hi
    by_cases hm : i ∈ small f K
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hm⟩)
  simp only [B, Finset.card_product, Finset.card_univ] at hdiff
  exact (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hdiff _))

/-- Sum the increase in small-class mass, including the initial level. -/
lemma total {L K M C : ℕ} {T : ℕ → Type} [Fintype β]
    (f : ∀ n, n ≤ L → ι → T n)
    (hinit : (small (f 0 (Nat.zero_le L)) K).card ≤ C * K)
    (hbranch : ∀ n (hn : n < L), ∃ c : ι → β,
      ∀ i j, f n hn.le i = f n hn.le j → c i = c j → f (n+1) hn i = f (n+1) hn j)
    (hm : ∀ n (hn : n ≤ L), (largeKeys (f n hn) K).card ≤ M)
    (hterm : ∀ i, (fibre (f L le_rfl) i).card ≤ K) :
    Fintype.card ι ≤ (C + L * (M * Fintype.card β)) * K := by
  have aux (n : ℕ) (hn : n ≤ L) :
      (small (f n hn) K).card ≤ (C + n * (M * Fintype.card β)) * K := by
    induction n with
    | zero => simpa using hinit
    | succ n ih =>
      obtain ⟨c, hc⟩ := hbranch n hn
      have hnl := Nat.le_of_succ_le hn
      refine (step (f n hnl) (f (n+1) hn) c K hc).trans ?_
      rw [Nat.succ_mul, ← add_assoc, Nat.add_mul (C + _)]
      exact Nat.add_le_add (ih hnl)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hm n hnl)))
  have he : small (f L le_rfl) K = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => mem_small.mpr (hterm i))
  simpa only [he, Finset.card_univ] using aux L le_rfl

end PrefixMass
end Research410.CP238
