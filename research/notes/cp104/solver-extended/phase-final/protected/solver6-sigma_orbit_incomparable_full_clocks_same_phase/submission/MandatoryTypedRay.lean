import Submission.ClockRounding
import Mathlib.Tactic

namespace Solver6.MandatoryTypedRay

open ArithmeticFunction
open Solver6.ClockRounding

def PhaseClockChain (a : ℕ → ℕ) (h : ℕ) : Prop :=
  ∀ p t u : ℕ, t % h = u % h →
    p ∈ (a t).primeFactors → p ∈ (a u).primeFactors →
    clock (a t) p ∣ clock (a u) p ∨ clock (a u) p ∣ clock (a t) p

def OccupiedSite (a : ℕ → ℕ) (h : ℕ) :=
  {x : Fin h × ℕ // x.2.Prime ∧ ∃ t : ℕ, t % h = x.1.val ∧ x.2 ∣ a t}

def occursAt (a : ℕ → ℕ) {h : ℕ} (x : OccupiedSite a h) (t : ℕ) : Prop :=
  t % h = x.val.1.val ∧ x.val.2 ∣ a t

/-- Fixed prime anchors, one at every phase relative to the start date. -/
def PeriodAnchors (a : ℕ → ℕ) (s k : ℕ) (anchor : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, ∀ j : ℕ, (anchor i).Prime ∧ anchor i ∣ a (s + i.val + j * k)

/-- Same interface as the endpoint-packing theorem's visibility hypothesis. -/
def Visible (a : ℕ → ℕ) (h : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i : Fin h,
    (∃ t : ℕ, t % h = i.val ∧ p ∣ a t) →
    ∃ (phase : ℕ → Fin h) (w : ℕ → ℕ),
      Function.Injective (fun k => (phase k, w k)) ∧
      (∀ k, (phase k).val = (i.val + k) % h) ∧
      (∀ k, (w k).Prime) ∧
      (∀ t : ℕ, t % h = i.val → p ∣ a t → ∀ k, w k ∣ a (t + k))

private theorem exists_mandatory_child
    (a : ℕ → ℕ) (h : ℕ) (hpos : ∀ t, a t ≠ 0)
    (hstep : ∀ t, sigma 1 (a t) = a (t + 1))
    (hchain : PhaseClockChain a h) (x : OccupiedSite a h) :
    ∃ q : ℕ, q.Prime ∧ ∀ t, occursAt a x t → q ∣ a (t + 1) := by
  let I := {t : ℕ // occursAt a x t}
  obtain ⟨t₀, ht₀⟩ := x.property.2
  let _ : Nonempty I := ⟨⟨t₀, ht₀⟩⟩
  let p := x.val.2
  have hp : p.Prime := x.property.1
  let ambient (i : I) := a i.val
  have hpow (i : I) : p ^ 1 ∣ ambient i := by
    simpa only [pow_one] using i.property.2
  have hcomp (i j : I) : clock (ambient i) p ∣ clock (ambient j) p ∨
      clock (ambient j) p ∣ clock (ambient i) p := by
    exact hchain p i.val j.val (i.property.1.trans j.property.1.symm)
      (Nat.mem_primeFactors.mpr ⟨hp, i.property.2, hpos i.val⟩)
      (Nat.mem_primeFactors.mpr ⟨hp, j.property.2, hpos j.val⟩)
  obtain ⟨d, _, hd, hdiv⟩ := common_clock_at_prime ambient p 1 hp
    (fun i => hpos i.val) hpow hcomp
  have hmain : 1 < p ^ (d - 1) := (Nat.one_lt_pow_iff (by omega)).2 hp.one_lt
  have hgrows (m : ℕ) : m ≤ sigma 1 m := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hpkt : sigma 1 (p ^ (d - 1)) ≠ 1 := ne_of_gt (hmain.trans_le (hgrows _))
  obtain ⟨q, hq, hqdiv⟩ := Nat.exists_prime_and_dvd hpkt
  refine ⟨q, hq, fun t ht => hqdiv.trans ?_⟩
  rw [← hstep]
  have hsub : ({p} : Finset ℕ) ⊆ (a t).primeFactors :=
    Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp, ht.2, hpos t⟩)
  have hrow (r : ℕ) (hr : r ∈ ({p} : Finset ℕ)) : d - 1 + 1 ∣ (a t).factorization r + 1 := by
    have hre : r = p := Finset.mem_singleton.mp hr
    subst r
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d), clock] using hdiv ⟨t, ht⟩
  simpa only [Finset.prod_singleton] using
    Solver6.ClockPacketTransport.lower_packets_dvd_sigma (hpos t) {p} (fun _ => d - 1) hsub hrow

private theorem succ_mod_of_occurs
    {a : ℕ → ℕ} {h : ℕ} (x : OccupiedSite a h) {t : ℕ} (ht : occursAt a x t) :
    (t + 1) % h = (x.val.1.val + 1) % h := by
  rw [Nat.add_mod t 1 h, Nat.add_mod x.val.1.val 1 h, ht.1,
    Nat.mod_eq_of_lt x.val.1.isLt]

noncomputable def nextSite
    (a : ℕ → ℕ) (h : ℕ) (hh : 0 < h) (hpos : ∀ t, a t ≠ 0)
    (hstep : ∀ t, sigma 1 (a t) = a (t + 1))
    (hchain : PhaseClockChain a h) (x : OccupiedSite a h) : OccupiedSite a h := by
  let q := Classical.choose (exists_mandatory_child a h hpos hstep hchain x)
  have hq := Classical.choose_spec (exists_mandatory_child a h hpos hstep hchain x)
  let i : Fin h := ⟨(x.val.1.val + 1) % h, Nat.mod_lt _ hh⟩
  refine ⟨(i, q), hq.1, ?_⟩
  obtain ⟨t, ht⟩ := x.property.2
  exact ⟨t + 1, succ_mod_of_occurs x ht, hq.2 t ht⟩

theorem nextSite_propagates
    (a : ℕ → ℕ) (h : ℕ) (hh : 0 < h) (hpos : ∀ t, a t ≠ 0)
    (hstep : ∀ t, sigma 1 (a t) = a (t + 1))
    (hchain : PhaseClockChain a h) (x : OccupiedSite a h) (t : ℕ)
    (ht : occursAt a x t) :
    occursAt a (nextSite a h hh hpos hstep hchain x) (t + 1) := by
  exact ⟨succ_mod_of_occurs x ht,
    (Classical.choose_spec (exists_mandatory_child a h hpos hstep hchain x)).2 t ht⟩

theorem iterate_propagates
    {a : ℕ → ℕ} {h : ℕ} (step : OccupiedSite a h → OccupiedSite a h)
    (hnext : ∀ x t, occursAt a x t → occursAt a (step x) (t + 1))
    (x : OccupiedSite a h) (t : ℕ) (ht : occursAt a x t) (i : ℕ) :
    occursAt a (step^[i] x) (t + i) := by
  induction i with
  | zero => exact ht
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.add_succ]
    exact hnext _ _ ih

theorem repeated_site_gives_period_anchors
    {a : ℕ → ℕ} {h : ℕ} (step : OccupiedSite a h → OccupiedSite a h)
    (hnext : ∀ x t, occursAt a x t → occursAt a (step x) (t + 1))
    (x : OccupiedSite a h) {i j : ℕ} (hij : i < j)
    (hrepeat : step^[i] x = step^[j] x) :
    ∃ s k : ℕ, 0 < k ∧ h ∣ k ∧ ∃ anchor : Fin k → ℕ, PeriodAnchors a s k anchor := by
  let k := j - i
  let v := step^[i] x
  have hk : 0 < k := by dsimp [k]; omega
  have hret : step^[k] v = v := by
    dsimp [v]
    rw [← Function.iterate_add_apply, show k + i = j by dsimp [k]; omega, ← hrepeat]
  obtain ⟨s, hs⟩ := v.property.2
  have hsret : occursAt a v (s + k) := by
    simpa only [hret] using iterate_propagates step hnext v s hs k
  have hmod : s ≡ s + k [MOD h] := hs.1.trans hsret.1.symm
  have hdvd : h ∣ k := by
    simpa only [Nat.add_sub_cancel_left] using
      (Nat.modEq_iff_dvd' (Nat.le_add_right s k)).1 hmod
  have hrepeat_mul (l : ℕ) : step^[l * k] v = v := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hret, ih]
  let anchor (r : Fin k) := ((step^[r.val]) v).val.2
  refine ⟨s, k, hk, hdvd, anchor, fun r l => ⟨((step^[r.val]) v).property.1, ?_⟩⟩
  have hsl : occursAt a v (s + l * k) := by
    simpa only [hrepeat_mul] using iterate_propagates step hnext v s hs (l * k)
  have hsr := (iterate_propagates step hnext v (s + l * k) hsl r.val).2
  change (((step^[r.val]) v).val.2 ∣ a (s + r.val + l * k))
  rw [show s + r.val + l * k = s + l * k + r.val by omega]
  exact hsr

theorem clock_chain_visible
    (a : ℕ → ℕ) (h : ℕ) (hh : 0 < h) (hpos : ∀ t, a t ≠ 0)
    (hstep : ∀ t, sigma 1 (a t) = a (t + 1))
    (hchain : PhaseClockChain a h)
    (hforbid : ∀ s k : ℕ, 0 < k → h ∣ k → ∀ anchor : Fin k → ℕ,
      PeriodAnchors a s k anchor → False) : Visible a h := by
  intro p hp i hex
  let x : OccupiedSite a h := ⟨(i, p), hp, hex⟩
  let step := nextSite a h hh hpos hstep hchain
  have hnext := nextSite_propagates a h hh hpos hstep hchain
  let phase (k : ℕ) := ((step^[k]) x).val.1
  let w (k : ℕ) := ((step^[k]) x).val.2
  have norepeat (l m : ℕ) (hlm : l < m) :
      step^[l] x ≠ step^[m] x := by
    intro heq
    obtain ⟨s, k, hk, hdvd, anchor, ha⟩ :=
      repeated_site_gives_period_anchors step hnext x hlm heq
    exact hforbid s k hk hdvd anchor ha
  refine ⟨phase, w, ?_, ?_, fun k => ((step^[k]) x).property.1, ?_⟩
  · intro l m heq
    have hs : (step^[l]) x = (step^[m]) x := Subtype.ext heq
    rcases lt_trichotomy l m with hlm | he | hml
    · exact False.elim (norepeat l m hlm hs)
    · exact he
    · exact False.elim (norepeat m l hml hs.symm)
  · intro k
    obtain ⟨t, ht, hd⟩ := hex
    have ht' : occursAt a x t := ⟨ht, hd⟩
    calc
      (phase k).val = (t + k) % h := (iterate_propagates step hnext x t ht' k).1.symm
      _ = (i.val + k) % h := by
        rw [Nat.add_mod t k h, Nat.add_mod i.val k h, ht, Nat.mod_eq_of_lt i.isLt]
  · intro t ht hd k
    exact (iterate_propagates step hnext x t ⟨ht, hd⟩ k).2

end Solver6.MandatoryTypedRay

#check @Solver6.MandatoryTypedRay.repeated_site_gives_period_anchors
#print axioms Solver6.MandatoryTypedRay.repeated_site_gives_period_anchors
#check @Solver6.MandatoryTypedRay.clock_chain_visible
#print axioms Solver6.MandatoryTypedRay.clock_chain_visible
