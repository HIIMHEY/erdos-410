module

public import Erdos410.CP238WordKeys
public import Erdos410.CP238PrefixMass
public import Erdos410.CP238SingleWord
public import Erdos410.CP238Subpower

@[expose] public section

/-!
# From a bound on frequent unlabelled words to a packing bound

The frequencies used in the word theorem refer only to disjointness
within each word. The prefix argument starts with a family disjoint
across all its members, obtained from a single rough interval.
-/

noncomputable section
namespace Research410.CP238

open Filter OrderedWord PrefixMass
open scoped Classical
variable {b L X : ℕ} {ι : Type}

def Rich (X : ℕ) (ξ : ℝ) (W : OrderedWord b L) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : I → Realization X b L W),
    (X : ℝ) ^ ξ ≤ (Fintype.card I : ℝ) ∧
    ∀ i j, i ≠ j → Disjoint (s i).primeSet (s j).primeSet

def Frequent (X : ℕ) (ξ : ℝ) (u : UnlabelledWord b L) :=
  ∃ W : OrderedWord b L, W.key = u ∧ Rich X ξ W

/-- The §8 statement at one length, uniformly for all lengths through
the cutoff. Summation over lengths is included in the mass bound. -/
def WordCount (b : ℕ) : Prop :=
  ∀ (A : ℕ) (ξ ε : ℝ), 0 < ξ → 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ L ≤ logLength A X, ∀ Ω : Finset (UnlabelledWord b L),
      (∀ u ∈ Ω, Frequent X ξ u) → (Ω.card : ℝ) ≤ (X : ℝ) ^ ε

lemma Realization.slice_subset {W : OrderedWord b L} (s : Realization X b L W)
    {a c : ℕ} (h : a ≤ c) (e : c ≤ L) :
    (s.slice a c h e).primeSet ⊆ s.primeSet := by
  intro p hp
  obtain ⟨t,i,rfl⟩ := (Realization.mem_primeSet_iff _ p).mp hp
  exact (s.mem_primeSet_iff _).mpr ⟨⟨a+t.val, by omega⟩, i, rfl⟩

lemma Rich.slice {ξ : ℝ} {W : OrderedWord b L} (hw : Rich X ξ W)
    {a c : ℕ} (h : a ≤ c) (e : c ≤ L) : Rich X ξ (W.slice a c h e) := by
  obtain ⟨I, hI, S, hcard, hd⟩ := hw
  exact ⟨I, hI, fun i => (S i).slice a c h e, hcard, fun i j hij =>
    (hd i j hij).mono ((S i).slice_subset h e) ((S j).slice_subset h e)⟩

/-- Align the numbering once inside a fibre. -/
lemma rich_of_class {ξ : ℝ} [Fintype ι] (W : ι → OrderedWord b L)
    (s : ∀ i, Realization X b L (W i))
    (hd : ∀ i j, i ≠ j → Disjoint (s i).primeSet (s j).primeSet)
    (i : ι) (hc : (X : ℝ) ^ ξ ≤ ((fibre (fun j => (W j).key) i).card : ℝ)) :
    Rich X ξ (W i) := by
  let A := fibre (fun j => (W j).key) i
  have hi : ∀ j : ↥A, WordEquiv (W j.val) (W i) :=
    fun j => OrderedWord.key_eq.mp
      ((mem_fibre (f := fun a => (W a).key) (i := i) (j := j.val)).mp j.property)
  let φ := fun j : ↥A => Classical.choice (hi j)
  refine ⟨↥A, inferInstance, fun j => (s j.val).transport (φ j), ?_, ?_⟩
  · rwa [Fintype.card_coe]
  · intro j k hjk
    rw [Realization.transport_primeSet, Realization.transport_primeSet]
    exact hd _ _ (fun h => hjk (Subtype.ext h))

def packingCost (b L K M : ℕ) :=
  (Fintype.card (OrderedWord b 0) + L * (M * Fintype.card (Branch b))) * K

lemma prefix_packing {ξ ε : ℝ} [Fintype ι]
    (W : ι → OrderedWord b L) (s : ∀ i, Realization X b L (W i))
    (hd : ∀ i j, i ≠ j → Disjoint (s i).primeSet (s j).primeSet)
    (hs : ∀ V : OrderedWord b L, ¬ Rich X ξ V)
    (hc : ∀ n ≤ L, ∀ Ω : Finset (UnlabelledWord b n),
      (∀ u ∈ Ω, Frequent X ξ u) → (Ω.card : ℝ) ≤ (X : ℝ) ^ ε) :
    Fintype.card ι ≤ packingCost b L ⌊(X : ℝ) ^ ξ⌋₊ ⌊(X : ℝ) ^ ε⌋₊ := by
  let P := fun n (h : n ≤ L) i => (W i).firstPart n h
  let f := fun n (h : n ≤ L) i => (P n h i).key
  let K := ⌊(X : ℝ) ^ ξ⌋₊
  have rich (n) (h : n ≤ L) (i : ι) (hi : K < (fibre (f n h) i).card) :
      Rich X ξ (P n h i) := by
    have hk : (X : ℝ) ^ ξ < ((fibre (f n h) i).card : ℝ) := by
      exact lt_of_not_ge (fun hh => hi.not_ge (Nat.le_floor hh))
    apply rich_of_class (P n h) (fun j => (s j).slice 0 n (Nat.zero_le _) h) _ i hk.le
    exact fun j k hjk => (hd j k hjk).mono ((s j).slice_subset _ _) ((s k).slice_subset _ _)
  refine PrefixMass.total (β := Branch b) (T := UnlabelledWord b) f ?_ ?_ ?_ ?_
  · have h0 := small_le (f 0 (Nat.zero_le L)) K Finset.univ (P 0 (Nat.zero_le L))
      (fun _ => Finset.mem_univ _) (fun _ _ he => congrArg key he)
    rwa [Finset.card_univ] at h0
  · intro n hn
    exact ⟨fun i => (W i).branch n hn, fun _ _ => key_next hn⟩
  · intro n hn
    apply Nat.le_floor
    apply hc n hn
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_largeKeys.mp hu
    exact ⟨P n hn i, rfl, rich n hn i hi⟩
  · exact fun i => le_of_not_gt fun hi => hs _ (rich _ le_rfl i hi)

lemma packing_cost_bound (b A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop,
      (packingCost b (logLength A X) ⌊(X : ℝ) ^ (δ/3)⌋₊ ⌊(X : ℝ) ^ (δ/3)⌋₊ : ℝ) ≤
      (X : ℝ) ^ δ := by
  let C := Fintype.card (OrderedWord b 0)
  let B := Fintype.card (Branch b)
  have hs := (Subpower.const C).add ((Subpower.log A).mul (Subpower.const B))
  have h3 : 0 < δ/3 := by positivity
  filter_upwards [hs _ h3, eventually_ge_atTop 1] with X hX hx
  let K := ⌊(X : ℝ) ^ (δ/3)⌋₊
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0 : ℝ) < X := by linarith
  have hk : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_rpow hx' h3.le)
  have hk' : (K : ℝ) ≤ (X : ℝ) ^ (δ/3) := Nat.floor_le (by positivity)
  have hu : packingCost b (logLength A X) K K ≤ (C + logLength A X * B) * K * K := by
    apply Nat.mul_le_mul_right
    change C + logLength A X * (K * B) ≤ _
    rw [Nat.add_mul, Nat.mul_comm K B, Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right C hk) _
  refine le_trans (Nat.cast_le.mpr hu) ?_
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (X : ℝ) ^ (δ/3) * (X : ℝ) ^ (δ/3) * (X : ℝ) ^ (δ/3) := by gcongr
    _ = _ := by rw [← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; ring

/-- §9 packing bound, parameterized by the §8 count. -/
theorem disjoint_packing_of_wordCount (hb : 2 ≤ b) (hw : WordCount b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ {I : Type} [Fintype I]
      (W : I → OrderedWord b (logLength A X)) (s : ∀ i, Realization X b (logLength A X) (W i)),
      (∀ i j, i ≠ j → Disjoint (s i).primeSet (s j).primeSet) →
      (Fintype.card I : ℝ) ≤ (X : ℝ) ^ δ := by
  have h3 : 0 < δ/3 := by positivity
  obtain ⟨A, hA⟩ := single_word_corollary b hb _ h3
  refine ⟨A, ?_⟩
  filter_upwards [hA, hw A _ _ h3 h3, packing_cost_bound b A hδ] with X hS hC hcost
  intro I _ W s hd
  have hs : ∀ V : OrderedWord b (logLength A X), ¬ Rich X (δ/3) V := by
    rintro V ⟨J, hJ, v, hc, hv⟩
    exact (hS V v hv).not_ge hc
  exact (Nat.cast_le.mpr (prefix_packing W s hd hs hC)).trans hcost

end Research410.CP238
