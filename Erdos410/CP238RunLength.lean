module

public import Erdos410.CP238WordMass
public import Erdos410.CP238Growth

@[expose] public section

/-!
# CP238 §9. Rough intervals from the word count

Induct on width using the actual maximum length at the preceding width.
One more than that maximum is a connectivity length for the next width.
This avoids choosing a fixed power of X to approximate the connectivity
length before using the visit bound.
-/

noncomputable section
namespace Research410.CP238

open Filter
open scoped Classical
variable {X b N L w R : ℕ}

namespace RoughOrbit

lemma length_le_cap (r : RoughOrbit X b N) : N ≤ X ^ b := by
  have hi := Fintype.card_le_of_injective
    (fun t => (⟨r.a t, Nat.lt_succ_of_le (r.le_cap t)⟩ : Fin (X ^ b + 1)))
    (fun _ _ he => r.strictMono.injective (congrArg Fin.val he))
  simp only [Fintype.card_fin] at hi
  omega

def runs (b w X : ℕ) : Finset ℕ :=
  (Finset.range (X^b+1)).filter fun n => ∃ (hx : 2 ≤ X) (r : RoughOrbit X b n),
    (r.toOrderedWord hx).width ≤ w

def longest (b w X : ℕ) := (runs b w X).sup id

lemma le_longest (r : RoughOrbit X b N) (hx : 2 ≤ X)
    (hw : (r.toOrderedWord hx).width ≤ w) : N ≤ longest b w X :=
  Finset.le_sup (f := id) (show N ∈ runs b w X from Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le r.length_le_cap), hx, r, hw⟩)

lemma longest_le {K : ℕ} (h : ∀ n (hx : 2 ≤ X) (r : RoughOrbit X b n),
    (r.toOrderedWord hx).width ≤ w → n ≤ K) : longest b w X ≤ K := by
  refine Finset.sup_le fun n hn => ?_
  obtain ⟨hx,r,hw⟩ := (Finset.mem_filter.mp hn).2
  exact h n hx r hw

lemma connected_after (r : RoughOrbit X b N) (hx : 2 ≤ X)
    (hw : (r.toOrderedWord hx).width ≤ w+1) (hR : longest b w X < R)
    (a : ℕ) (ha : a+R ≤ N) :
    ((r.slice a (a+R) (by omega) ha).toOrderedRealization hx).1.IsConnected := by
  let s := r.slice a (a+R) (Nat.le_add_right _ _) ha
  let W := s.toOrderedWord hx
  have hsmall : W.width ≤ w+1 :=
    ((r.toOrderedWord hx).slice_width_le a (a+R) (Nat.le_add_right _ _) ha).trans hw
  by_contra hd
  let u : W.Vertex := ⟨0, ⟨0, W.w_pos 0⟩⟩
  let y := s.toCanonicalRealization hx
  have hlt : ((y.restrictComponent u).toOrderedWord hx).width < W.width :=
    Realization.restrictComponent_width_lt hx y hd u
  have hle := (y.restrictComponent u).le_longest hx
    (show ((y.restrictComponent u).toOrderedWord hx).width ≤ w by omega)
  omega

def visits (b R : ℕ) :=
  b * R + b * ∑ s ∈ Finset.range (b+1), Nat.choose (b*R) s * (b+1) ^ (b*s)

lemma visits_subpower {f : ℕ → ℕ} (hf : Subpower f) (b : ℕ) :
    Subpower (fun X => visits b (f X)) := by
  have h := (Subpower.const b).mul hf
  exact h.add ((Subpower.const b).mul (Subpower.sum (Finset.range (b+1))
    (fun s X => Nat.choose (b*f X) s * (b+1) ^ (b*s))
    (fun s => (h.choose s).mul (Subpower.const _))))

def Packing (X b L K : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (W : ι → OrderedWord b L) (s : ∀ i, Realization X b L (W i)),
    (∀ i j, i ≠ j → Disjoint (s i).primeSet (s j).primeSet) → Fintype.card ι ≤ K

lemma Packing.reindex {K : ℕ} (hp : Packing X b L K) {ι : Type} [Fintype ι]
    {len : ι → ℕ} (hl : ∀ i, len i = L)
    (p : ∀ i, Σ W : OrderedWord b (len i), Realization X b (len i) W)
    (hd : ∀ i j, i ≠ j → Disjoint (p i).2.primeSet (p j).2.primeSet) :
    Fintype.card ι ≤ K := by
  have h : ∀ i, ∃ (W : OrderedWord b L) (s : Realization X b L W),
      s.primeSet = (p i).2.primeSet := by
    intro i
    generalize he : p i = y
    rw [← hl i]
    exact ⟨y.1, y.2, rfl⟩
  choose W s hs using h
  refine hp W s fun i j hij => ?_
  rw [hs, hs]
  exact hd i j hij

lemma packed_length {K M : ℕ} (r : RoughOrbit X b N) (hx : 2 ≤ X)
    (hp : Packing X b L K)
    (hv : ∀ p, p.Prime → (Finset.univ.filter fun t => p ∣ r.a t).card ≤ M) :
    N ≤ L + (K+1) * (b * (L+1)^2 * M + 1) := by
  by_cases h : L ≤ N
  · obtain ⟨C, hC, hd⟩ := greedy_disjoint_windows hx h r hv
    have hk : C.card ≤ K := by
      rw [← Fintype.card_coe]
      exact hp.reindex (len := fun i : ↥C => i.val.val + L - i.val.val)
        (fun i => Nat.add_sub_cancel_left _ _)
        (fun i => (r.slice i.val.val (i.val.val+L) (by omega)
          (by have := i.val.isLt; omega)).toOrderedRealization hx)
        (fun i j hij => hd i.val i.property j.val j.property (fun he => hij (Subtype.ext he)))
    have ht := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_of_le (hC.trans hk))
    change N - L + 1 < (K+1) * (b * (L+1)^2 * M + 1) at ht
    omega
  · omega

lemma eventually_packing (hb : 2 ≤ b) (hw : WordCount b) {δ : ℝ} (hd : 0 < δ) :
    ∃ A : ℕ, ∀ᶠ X : ℕ in atTop, Packing X b (logLength A X) ⌊(X : ℝ) ^ δ⌋₊ := by
  obtain ⟨A, hA⟩ := disjoint_packing_of_wordCount hb hw hd
  refine ⟨A, ?_⟩
  filter_upwards [hA] with X h
  exact fun W s hs => Nat.le_floor (h W s hs)

private lemma absorb_cost {H K T : ℕ} {δ : ℝ} (hx : 1 ≤ X) (hd : 0 < δ)
    (hc : ((H + 2*T : ℕ) : ℝ) ≤ (X : ℝ) ^ (δ/2))
    (hk : K = ⌊(X : ℝ) ^ (δ/2)⌋₊) :
    H + (K+1)*T ≤ ⌊(X : ℝ) ^ δ⌋₊ := by
  have hx' : 1 ≤ (X : ℝ) := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < X := by linarith
  have hk1 : 1 ≤ K := by
    rw [hk]
    exact Nat.le_floor (by simpa using Real.one_le_rpow hx' (half_pos hd).le)
  have hK : (K : ℝ) ≤ (X : ℝ) ^ (δ/2) := hk.symm ▸ Nat.floor_le (by positivity)
  have hl : H + (K+1)*T ≤ (H + 2*T)*K := by
    calc
      _ ≤ H*K + (2*K)*T :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hk1) (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  refine hl.trans (Nat.le_floor ?_)
  rw [Nat.cast_mul]
  calc
    _ ≤ (X : ℝ) ^ (δ/2) * (X : ℝ) ^ (δ/2) := mul_le_mul hc hK (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0, add_halves]

theorem longest_subpower (hb : 2 ≤ b) (hw : WordCount b) (w : ℕ) :
    Subpower (longest b w) := by
  induction w with
  | zero =>
    refine (Subpower.const 0).smaller fun X => longest_le ?_
    intro n hx r hr
    have hp := (r.toOrderedWord hx).w_pos 0
    exact absurd (((r.toOrderedWord hx).w_le_width 0).trans hr) hp.not_ge
  | succ w ih =>
    intro ε he
    obtain ⟨A, hA⟩ := eventually_packing hb hw (half_pos he)
    let R := fun X => longest b w X + 1
    let M := fun X => visits b (R X)
    have hM : Subpower M := visits_subpower (ih.add (Subpower.const 1)) b
    let T := fun X => b * (logLength A X + 1)^2 * M X + 1
    have hT : Subpower T :=
      (((Subpower.const b).mul (((Subpower.log A).add (Subpower.const 1)).pow 2)).mul hM).add
        (Subpower.const 1)
    have hcost := (Subpower.log A).add ((Subpower.const 2).mul hT)
    filter_upwards [hA, hcost _ (half_pos he)] with X hpack hc
    refine le_trans (Nat.cast_le.mpr (longest_le (K := ⌊(X : ℝ) ^ ε⌋₊) ?_))
      (Nat.floor_le (by positivity))
    intro n hx r hr
    have hv : ∀ p, p.Prime → (Finset.univ.filter fun t => p ∣ r.a t).card ≤ M X :=
      prime_visit_bound hx (Nat.succ_pos (longest b w X)) r
        (r.connected_after hx hr (Nat.lt_succ_self _))
    exact (r.packed_length hx hpack hv).trans
      (absorb_cost (H := logLength A X) (T := T X) (by omega) he hc rfl)

end RoughOrbit
theorem rough_interval_length_bound_of_wordCount (hb : 2 ≤ b) (hw : WordCount b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N, RoughOrbit X b N → (N : ℝ) ≤ (X : ℝ) ^ ε := by
  filter_upwards [RoughOrbit.longest_subpower hb hw b ε he,
    eventually_ge_atTop 2] with X h hx
  intro N r
  exact (Nat.cast_le.mpr (r.le_longest hx (r.toOrderedWord hx).width_le)).trans h

/-- Reduction to the word count for every fixed height parameter. -/
theorem window_of_wordCount (hw : ∀ b : ℕ, 2 ≤ b → WordCount b) : Window := by
  intro B
  let b := max B 2
  have hb : 2 ≤ b := le_max_right _ _
  have ht := (RoughOrbit.longest_subpower hb (hw b hb) b).add (Subpower.const 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht (1/2) (by norm_num))
  refine ⟨max N 2, ?_⟩
  intro X hx m hm hcap
  by_contra! hrough
  have hx2 : 2 ≤ X := by omega
  let r : RoughOrbit X b (X-1) := RoughOrbit.ofNotWindow hx2 hm hcap hrough
  have hle := r.le_longest hx2 (r.toOrderedWord hx2).width_le
  have hlo : (X : ℝ) ≤ ((RoughOrbit.longest b b X + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by omega)
  have hlt : (X : ℝ) ^ ((1 : ℝ) / 2) < (X : ℝ) := by
    have hxp : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hxp (by norm_num : (1 : ℝ) / 2 < 1)
  exact hlt.not_ge (hlo.trans (hN X (by omega)))

end Research410.CP238
