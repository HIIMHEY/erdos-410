module

public import Erdos410.CP238WordMass

@[expose] public section

/-!
# CP238 §8. Uniformly subpower classes of words

The maximum is taken over lengths through the logarithmic cutoff. Frame
information costs only a constant depending on b. The join operation
counts an arbitrary cut, including cuts at the first and last date.
-/

noncomputable section
namespace Research410.CP238
open Filter OrderedWord
open scoped Classical

abbrev Family (b : ℕ) := ℕ → ∀ L : ℕ, OrderedWord b L → Prop

namespace Family
variable {b L X A : ℕ}

def keys (P : OrderedWord b L → Prop) : Finset (UnlabelledWord b L) :=
  (Finset.univ.filter P).image key

lemma mem_keys {P : OrderedWord b L → Prop} {u : UnlabelledWord b L} :
    u ∈ keys P ↔ ∃ W, P W ∧ W.key = u := by
  simp [keys]

lemma key_mem {P : OrderedWord b L → Prop} {W : OrderedWord b L} (h : P W) :
    W.key ∈ keys P := mem_keys.mpr ⟨W,h,rfl⟩

def size (A : ℕ) (P : Family b) (X : ℕ) :=
  (Finset.range (logLength A X + 1)).sup fun l => (keys (P X l)).card

def Few (A : ℕ) (P : Family b) : Prop := Subpower (size A P)

lemma size_le {P : Family b} {k : ℕ} (h : ∀ l ≤ logLength A X, (keys (P X l)).card ≤ k) :
    size A P X ≤ k :=
  Finset.sup_le fun l hl => h l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))

lemma keys_le (P : Family b) (h : L ≤ logLength A X) :
    (keys (P X L)).card ≤ size A P X :=
  Finset.le_sup (f := fun l => (keys (P X l)).card)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

lemma Few.of_bound {P : Family b} {f : ℕ → ℕ} (hf : Subpower f)
    (h : ∀ᶠ X : ℕ in atTop, ∀ l ≤ logLength A X, (keys (P X l)).card ≤ f X) :
    Few A P :=
  hf.mono (h.mono fun _ hx => size_le hx)

lemma Few.mono {P Q : Family b} (hq : Few A Q)
    (h : ∀ᶠ X : ℕ in atTop, ∀ l ≤ logLength A X, ∀ W, P X l W → Q X l W) : Few A P := by
  apply Few.of_bound (f := size A Q) hq
  filter_upwards [h] with X hx
  intro l hl
  refine le_trans (Finset.card_le_card ?_) (keys_le Q hl)
  intro u hu
  obtain ⟨W,hW,rfl⟩ := mem_keys.mp hu
  exact key_mem (hx l hl W hW)

lemma Few.sub {P Q : Family b} (hq : Few A Q)
    (h : ∀ X l W, P X l W → Q X l W) : Few A P :=
  hq.mono (Eventually.of_forall fun X l _ W => h X l W)

def either (P Q : Family b) : Family b := fun X L W => P X L W ∨ Q X L W

lemma Few.either {P Q : Family b} (hp : Few A P) (hq : Few A Q) :
    Few A (Family.either P Q) := by
  apply Few.of_bound (Subpower.add hp hq)
  refine Eventually.of_forall fun X l hl => ?_
  have hsub : keys (Family.either P Q X l) ⊆ keys (P X l) ∪ keys (Q X l) := by
    intro u hu
    obtain ⟨W,hW,rfl⟩ := mem_keys.mp hu
    rcases hW with h | h
    · exact Finset.mem_union_left _ (key_mem h)
    · exact Finset.mem_union_right _ (key_mem h)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (keys_le P hl) (keys_le Q hl)))

lemma keys_le_by_code {P : OrderedWord b L → Prop} {α : Type}
    (T : Finset α) (code : OrderedWord b L → α)
    (hc : ∀ W, P W → code W ∈ T)
    (hi : ∀ W V, P W → P V → code W = code V → W.key = V.key) :
    (keys P).card ≤ T.card := by
  have hh : ∀ u : ↥(keys P), ∃ W, P W ∧ W.key = u.val := fun u => mem_keys.mp u.property
  choose W hp hw using hh
  rw [← Finset.card_attach]
  apply Finset.card_le_card_of_injOn (fun u => code (W u))
  · exact fun u _ => hc (W u) (hp u)
  · intro u _ v _ he
    apply Subtype.ext
    exact (hw u).symm.trans ((hi _ _ (hp u) (hp v) he).trans (hw v))

def brief (b : ℕ) : Family b := fun _ l _ => l ≤ 1

lemma few_brief (A b : ℕ) : Few A (brief b) := by
  apply Few.of_bound (Subpower.const
    (Fintype.card (OrderedWord b 0) + Fintype.card (OrderedWord b 1)))
  refine Eventually.of_forall fun X l _ => ?_
  by_cases h : l ≤ 1
  · have hs : (keys (brief b X l)).card ≤ Fintype.card (OrderedWord b l) :=
      le_trans Finset.card_image_le (Finset.card_le_univ _)
    interval_cases l <;> omega
  · have he : keys (brief b X l) = ∅ := by
      ext u
      simp [mem_keys, brief, h]
    simp [he]

def joined (P Q : Family b) : Family b := fun X L W =>
  ∃ c : Fin (L+1), P X c.val (W.firstPart c.val (Nat.le_of_lt_succ c.isLt)) ∧
    Q X (L-c.val) (W.slice c.val L (Nat.le_of_lt_succ c.isLt) le_rfl)

def frameCost (b : ℕ) := Fintype.card (Port b × Port b)

def frames (P : OrderedWord b L → Prop) :=
  keys P ×ˢ (Finset.univ : Finset (Port b × Port b))

lemma frame_mem {P : OrderedWord b L → Prop} {W : OrderedWord b L} (h : P W) :
    W.frame ∈ frames P := Finset.mem_product.mpr ⟨key_mem h, Finset.mem_univ _⟩

lemma frames_card (P : OrderedWord b L → Prop) :
    (frames P).card = (keys P).card * frameCost b := by
  rw [frames, Finset.card_product, Finset.card_univ]; rfl

lemma Few.joined {P Q : Family b} (hp : Few A P) (hq : Few A Q) :
    Few A (Family.joined P Q) := by
  have hcost := ((Subpower.log A).add (Subpower.const 1)).mul
    ((Subpower.mul hp (Subpower.const (frameCost b))).mul
      (Subpower.mul hq (Subpower.const (frameCost b))))
  apply Few.of_bound hcost
  refine Eventually.of_forall fun X l hl => ?_
  let part := fun (c : Fin (l+1)) (W : OrderedWord b l) =>
    P X c.val (W.firstPart c.val (Nat.le_of_lt_succ c.isLt)) ∧
    Q X (l-c.val) (W.slice c.val l (Nat.le_of_lt_succ c.isLt) le_rfl)
  let K := size A P X * frameCost b * (size A Q X * frameCost b)
  have hc : ∀ c, (keys (part c)).card ≤ K := by
    intro c
    have he := Nat.le_of_lt_succ c.isLt
    let T := frames (P X c.val) ×ˢ frames (Q X (l-c.val))
    have hm : T.card ≤ K := by
      unfold T
      rw [Finset.card_product, frames_card, frames_card]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (keys_le P (he.trans hl)))
        (Nat.mul_le_mul_right _ (keys_le Q (by omega)))
    refine le_trans (keys_le_by_code T
      (fun W => ((W.firstPart c.val he).frame, (W.slice c.val l he le_rfl).frame))
      (fun _ hw => Finset.mem_product.mpr ⟨frame_mem hw.1, frame_mem hw.2⟩)
      (fun _ _ _ _ h => key_eq_of_split he (congrArg Prod.fst h) (congrArg Prod.snd h))) hm
  have hsub : keys (Family.joined P Q X l) ⊆ Finset.univ.biUnion (fun c => keys (part c)) := by
    intro u hu
    obtain ⟨W, ⟨c,hp',hq'⟩, rfl⟩ := mem_keys.mp hu
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, key_mem ⟨hp',hq'⟩⟩
  calc
    _ ≤ ∑ c, (keys (part c)).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _c : Fin (l+1), K := Finset.sum_le_sum fun c _ => hc c
    _ = (l+1)*K := by simp
    _ ≤ _ := Nat.mul_le_mul_right K (Nat.succ_le_succ hl)

end Family
end Research410.CP238
