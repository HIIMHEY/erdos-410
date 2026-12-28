import Submission.CalendarRounding

namespace Solver6.ClockRounding

open ArithmeticFunction

def residueCalendar (h : ℕ) [NeZero h] (a : ℕ → ℕ)
    (ha0 : ∀ t, a t ≠ 0) (ha : ∀ t, a (t + 1) = sigma 1 (a t)) :
    Calendar (Fin h) where
  state := a
  phase := fun t => Fin.ofNat h t
  step := Equiv.addRight (1 : Fin h)
  state_ne_zero := ha0
  state_succ := ha
  phase_succ := by
    intro t
    change Fin.ofNat h (t + 1) = Fin.ofNat h t + (1 : Fin h)
    apply Fin.ext
    change (t + 1) % h = (t % h + 1 % h) % h
    exact Nat.add_mod ..
  revisit := by
    intro s i
    refine ⟨h * s + i.val, ?_, ?_⟩
    · calc
        s = 1 * s := (Nat.one_mul _).symm
        _ ≤ h * s := Nat.mul_le_mul_right s (Nat.one_le_iff_ne_zero.mpr (NeZero.ne h))
        _ ≤ _ := Nat.le_add_right _ _
    · apply Fin.ext
      change (h * s + i.val) % h = i.val
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]

theorem residue_calendar_time (h : ℕ) [NeZero h] (a : ℕ → ℕ)
    (ha0 : ∀ t, a t ≠ 0) (ha : ∀ t, a (t + 1) = sigma 1 (a t))
    (s : ℕ) (i : Fin h) :
    s ≤ h * s + i.val ∧ (residueCalendar h a ha0 ha).phase (h * s + i.val) = i := by
  constructor
  · calc
      s = 1 * s := (Nat.one_mul _).symm
      _ ≤ h * s := Nat.mul_le_mul_right s (Nat.one_le_iff_ne_zero.mpr (NeZero.ne h))
      _ ≤ _ := Nat.le_add_right _ _
  · apply Fin.ext
    change (h * s + i.val) % h = i.val
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]

end Solver6.ClockRounding

#check @Solver6.ClockRounding.residueCalendar
#print axioms Solver6.ClockRounding.residueCalendar
#check @Solver6.ClockRounding.residue_calendar_time
#print axioms Solver6.ClockRounding.residue_calendar_time