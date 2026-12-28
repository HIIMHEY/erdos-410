import Submission.ClockRounding

namespace Solver6.ClockRounding

open ArithmeticFunction

structure Calendar (Phase : Type*) where
  state : ℕ → ℕ
  phase : ℕ → Phase
  step : Equiv.Perm Phase
  state_ne_zero : ∀ t, state t ≠ 0
  state_succ : ∀ t, state (t + 1) = sigma 1 (state t)
  phase_succ : ∀ t, phase (t + 1) = step (phase t)
  revisit : ∀ s i, ∃ t, s ≤ t ∧ phase t = i

variable {Phase : Type*}

def Calendar.ChainAfter (A : Calendar Phase) (s : ℕ) : Prop :=
  ∀ t u p, s ≤ t → s ≤ u → A.phase t = A.phase u →
    p ∈ (A.state t).primeFactors → p ∈ (A.state u).primeFactors →
    clock (A.state t) p ∣ clock (A.state u) p ∨
    clock (A.state u) p ∣ clock (A.state t) p

def Calendar.Layer (A : Calendar Phase) (s : ℕ) (b : Phase → ℕ) : Prop :=
  (∀ i, b i ≠ 0) ∧ ∀ t, s ≤ t → ClockCompatible (b (A.phase t)) (A.state t)

def Calendar.Dates (A : Calendar Phase) (s : ℕ) (i : Phase) :=
  {t : ℕ // s ≤ t ∧ A.phase t = i}

instance Calendar.dates_nonempty (A : Calendar Phase) (s : ℕ) (i : Phase) :
    Nonempty (A.Dates s i) := by
  obtain ⟨t, ht⟩ := A.revisit s i
  exact ⟨⟨t, ht⟩⟩

theorem Calendar.initial_layer_of_persistent_prime (A : Calendar Phase) (s : ℕ)
    (hchain : A.ChainAfter s) (i : Phase) (p : ℕ) (hp : p.Prime)
    (hseen : ∀ t, s ≤ t → A.phase t = i → p ∣ A.state t) :
    ∃ b : Phase → ℕ, A.Layer s b ∧ 1 < b i := by
  classical
  let a (t : A.Dates s i) := A.state t.1
  have hsites : SiteChain a := by
    intro q t u hq hq'
    exact hchain t.1 u.1 q t.2.1 u.2.1 (t.2.2.trans u.2.2.symm) hq hq'
  obtain ⟨b, hb, hpb, hcomp, _⟩ :=
    common_round a p hp.ne_zero (fun t => A.state_ne_zero t.1)
      (fun t => hseen t.1 t.2.1 t.2.2) hsites
  let init (j : Phase) := if j = i then b else 1
  refine ⟨init, ⟨?_, ?_⟩, ?_⟩
  · intro j
    by_cases hj : j = i <;> simp [init, hj, hb]
  · intro t ht
    by_cases hti : A.phase t = i
    · simpa only [init, if_pos hti] using hcomp ⟨t, ht, hti⟩
    · simp [init, hti, ClockCompatible]
  · simpa only [init, if_pos rfl] using
      hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hpb)

theorem Calendar.synchronous_round (A : Calendar Phase) (s : ℕ)
    (hchain : A.ChainAfter s) (b : Phase → ℕ) (hold : A.Layer s b) :
    ∃ c : Phase → ℕ, A.Layer (s + 1) c ∧
      (∀ i, ClockCompatible (b i) (c i)) ∧
      (∀ i, sigma 1 (b (A.step.symm i)) ∣ c i) := by
  classical
  let a (i : Phase) (t : A.Dates (s + 1) i) := A.state t.1
  let core (i : Phase) := (b i).lcm (sigma 1 (b (A.step.symm i)))
  have hcore_ne (i : Phase) : core i ≠ 0 := by
    exact Nat.ne_of_gt (Nat.lcm_pos (Nat.pos_of_ne_zero (hold.1 i))
      (sigma_pos 1 _ (hold.1 (A.step.symm i))))
  have hcore_dvd (i : Phase) (t : A.Dates (s + 1) i) : core i ∣ a i t := by
    have hdate := t.2.1
    have ht : 1 ≤ t.1 := by omega
    have hnext : t.1 - 1 + 1 = t.1 := Nat.sub_add_cancel ht
    have hpre : s ≤ t.1 - 1 := by omega
    have hphase : A.phase (t.1 - 1) = A.step.symm i := by
      apply A.step.injective
      rw [← A.phase_succ, hnext, A.step.apply_symm_apply]
      exact t.2.2
    have hcur := hold.2 t.1 (show s ≤ t.1 by omega)
    have hprior := hold.2 (t.1 - 1) hpre
    rw [t.2.2] at hcur
    rw [hphase] at hprior
    have hprev_dvd := ClockPacketTransport.sigma_dvd_of_clock_compatible_divisor
      (hold.1 (A.step.symm i)) (A.state_ne_zero (t.1 - 1)) hprior.1 hprior.2
    change (b i).lcm (sigma 1 (b (A.step.symm i))) ∣ A.state t.1
    have hval := A.state_succ (t.1 - 1)
    rw [hnext] at hval
    exact Nat.lcm_dvd hcur.1 (hval ▸ hprev_dvd)
  have hsites (i : Phase) : SiteChain (a i) := by
    intro p t u hp hu
    exact hchain t.1 u.1 p ((Nat.le_succ s).trans t.2.1)
      ((Nat.le_succ s).trans u.2.1) (t.2.2.trans u.2.2.symm) hp hu
  have hrounded (i : Phase) := common_round (a i) (core i) (hcore_ne i)
    (fun t => A.state_ne_zero t.1) (hcore_dvd i) (hsites i)
  choose c hc using hrounded
  have hprev (i : Phase) : b i ∣ c i :=
    (Nat.dvd_lcm_left (b i) _).trans (hc i).2.1
  refine ⟨c, ⟨fun i => (hc i).1, ?_⟩, ?_, ?_⟩
  · intro t ht
    exact (hc (A.phase t)).2.2.1 ⟨t, ht, rfl⟩
  · intro i
    refine ⟨hprev i, ?_⟩
    intro p hp
    obtain ⟨t, hclock⟩ := (hc i).2.2.2 p
      (Nat.primeFactors_mono (hprev i) (hc i).1 hp)
    have holdnow := hold.2 t.1 ((Nat.le_succ s).trans t.2.1)
    rw [t.2.2] at holdnow
    rw [hclock]
    exact holdnow.2 p hp
  · intro i
    exact (Nat.dvd_lcm_right (b i) _).trans (hc i).2.1

theorem Calendar.synchronized_layers (A : Calendar Phase) (s : ℕ)
    (hchain : A.ChainAfter s) (init : Phase → ℕ) (hinit : A.Layer s init) :
    ∃ B : ℕ → Phase → ℕ, B 0 = init ∧ (∀ j, A.Layer (s + j) (B j)) ∧
      (∀ j i, ClockCompatible (B j i) (B (j + 1) i)) ∧
      ∀ j i, sigma 1 (B j (A.step.symm i)) ∣ B (j + 1) i := by
  classical
  let State (j : ℕ) := {b : Phase → ℕ // A.Layer (s + j) b}
  have hext (j : ℕ) (b : State j) :
      ∃ c : Phase → ℕ, A.Layer (s + (j + 1)) c ∧
        (∀ i, ClockCompatible (b.val i) (c i)) ∧
        ∀ i, sigma 1 (b.val (A.step.symm i)) ∣ c i := by
    have hj : A.ChainAfter (s + j) := by
      intro t u p ht hu hphase hp hu'
      exact hchain t u p (by omega) (by omega) hphase hp hu'
    simpa only [Nat.add_assoc] using A.synchronous_round (s + j) hj b.val b.property
  let next (j : ℕ) (b : State j) : State (j + 1) :=
    ⟨Classical.choose (hext j b), (Classical.choose_spec (hext j b)).1⟩
  let layers : (j : ℕ) → State j := Nat.rec ⟨init, by simpa using hinit⟩ next
  let B (j : ℕ) := (layers j).val
  have hstep (j : ℕ) : layers (j + 1) = next j (layers j) := rfl
  refine ⟨B, rfl, fun j => (layers j).property, ?_, ?_⟩
  · intro j i
    change ClockCompatible ((layers j).val i) ((layers (j + 1)).val i)
    rw [hstep]
    exact (Classical.choose_spec (hext j (layers j))).2.1 i
  · intro j i
    change sigma 1 ((layers j).val (A.step.symm i)) ∣ (layers (j + 1)).val i
    rw [hstep]
    exact (Classical.choose_spec (hext j (layers j))).2.2 i

end Solver6.ClockRounding

#check @Solver6.ClockRounding.Calendar.initial_layer_of_persistent_prime
#print axioms Solver6.ClockRounding.Calendar.initial_layer_of_persistent_prime
#check @Solver6.ClockRounding.Calendar.synchronous_round
#print axioms Solver6.ClockRounding.Calendar.synchronous_round
#check @Solver6.ClockRounding.Calendar.synchronized_layers
#print axioms Solver6.ClockRounding.Calendar.synchronized_layers