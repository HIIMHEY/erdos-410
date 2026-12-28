import Submission.RejectPersistentPhase
import Submission.MandatoryTypedRay
import Submission.OrbitVisibility

namespace Solver6.SamePhaseIncomparability

open ArithmeticFunction
open Solver6.OrbitVisibility
open Solver6.MandatoryTypedRay
open Solver6.RejectPersistentPhase

private theorem seed_le_orbit (n t : ℕ) : n ≤ orbit n t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    change n ≤ (sigma 1)^[t + 1] n
    rw [Function.iterate_succ_apply']
    apply ih.trans
    change (sigma 1)^[t] n ≤ sigma 1 ((sigma 1)^[t] n)
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega

/-- Rebase the ordinary sigma orbit at the chosen cutoff. -/
theorem orbit_rebase (n s t : ℕ) : orbit (orbit n s) t = orbit n (s + t) := by
  unfold orbit
  rw [← Function.iterate_add_apply, Nat.add_comm t s]

/-- On every fixed inclusive-sigma orbit, after any cutoff and for every
positive calendar period, some prime occurs in one phase with incomparable
full exponent clocks. -/
theorem sigma_orbit_incomparable_full_clocks_same_phase
    (n s h : ℕ) (hn : 2 ≤ n) (hh : 0 < h) :
    ∃ p t u : ℕ,
      Nat.Prime p ∧ s ≤ t ∧ s ≤ u ∧ t % h = u % h ∧
      p ∣ (sigma 1)^[t] n ∧ p ∣ (sigma 1)^[u] n ∧
      ¬ ((((sigma 1)^[t] n).factorization p + 1) ∣
        (((sigma 1)^[u] n).factorization p + 1)) ∧
      ¬ ((((sigma 1)^[u] n).factorization p + 1) ∣
        (((sigma 1)^[t] n).factorization p + 1)) := by
  classical
  by_contra hnot
  let m := orbit n s
  have hm : 1 < m := (show 1 < n by omega).trans_le (seed_le_orbit n s)
  have hpos (t : ℕ) : orbit m t ≠ 0 := by
    have hseed := seed_le_orbit m t
    omega
  have hstep (t : ℕ) : sigma 1 (orbit m t) = orbit m (t + 1) :=
    (Function.iterate_succ_apply' _ _ _).symm
  have hchain : PhaseClockChain (orbit m) h := by
    intro p t u hphase hpt hpu
    have hprime := Nat.prime_of_mem_primeFactors hpt
    have hd_t : p ∣ orbit m t := Nat.dvd_of_mem_primeFactors hpt
    have hd_u : p ∣ orbit m u := Nat.dvd_of_mem_primeFactors hpu
    have ht : orbit m t = orbit n (s + t) := orbit_rebase n s t
    have hu : orbit m u = orbit n (s + u) := orbit_rebase n s u
    have hmod : (s + t) % h = (s + u) % h :=
      congruent_in_shift_of_period_dvd (s := s) (dvd_refl h) hphase
    by_contra! hbad
    change (¬ ((orbit m t).factorization p + 1) ∣ ((orbit m u).factorization p + 1)) ∧
      (¬ ((orbit m u).factorization p + 1) ∣ ((orbit m t).factorization p + 1)) at hbad
    rw [ht, hu] at hbad
    rw [ht] at hd_t
    rw [hu] at hd_u
    exact hnot ⟨p, s + t, s + u, hprime, by omega, by omega, hmod,
      hd_t, hd_u, hbad.1, hbad.2⟩
  have hvis := clock_chain_visible (orbit m) h hh hpos hstep hchain
    (forbid_persistent_phase (orbit m) h hpos hstep hchain)
  exact (no_total_visibility m h hm hh) hvis

end Solver6.SamePhaseIncomparability

#check @Solver6.SamePhaseIncomparability.orbit_rebase
#print axioms Solver6.SamePhaseIncomparability.orbit_rebase
#check @Solver6.SamePhaseIncomparability.sigma_orbit_incomparable_full_clocks_same_phase
#print axioms Solver6.SamePhaseIncomparability.sigma_orbit_incomparable_full_clocks_same_phase