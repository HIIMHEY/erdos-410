module

public import Erdos410.CP238Boxes

@[expose] public section

/-!
# Small counting functions in CP238

A natural-valued function of the integer height X has subpower growth
if it is eventually bounded by every fixed positive power of X.
-/

noncomputable section
namespace Research410.CP238
open Filter

def Subpower (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, (f X : ℝ) ≤ (X : ℝ) ^ ε

namespace Subpower

variable {f g : ℕ → ℕ}

theorem const (k : ℕ) : Subpower (fun _ => k) :=
  fun _ he => (rpow_nat_atTop he).eventually (eventually_ge_atTop _)

theorem log (A : ℕ) : Subpower (logLength A) :=
  fun _ he => eventually_logLength_le A he

theorem mono (hg : Subpower g) (h : ∀ᶠ X in atTop, f X ≤ g X) : Subpower f := by
  intro ε he
  filter_upwards [hg ε he,h] with X hx hfg
  exact (Nat.cast_le.mpr hfg).trans hx

theorem smaller (hg : Subpower g) (h : ∀ X, f X ≤ g X) : Subpower f :=
  hg.mono (Eventually.of_forall h)

theorem mul (hf : Subpower f) (hg : Subpower g) : Subpower (fun X => f X * g X) := by
  intro ε he
  filter_upwards [hf _ (half_pos he), hg _ (half_pos he), eventually_gt_atTop 0] with X h k hx
  rw [Nat.cast_mul]
  calc
    _ ≤ (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity : 0 < (X : ℝ)), add_halves]

theorem max (hf : Subpower f) (hg : Subpower g) : Subpower (fun X => Max.max (f X) (g X)) := by
  intro ε he
  filter_upwards [hf _ he, hg _ he] with X h k
  rw [Nat.cast_max]
  exact max_le h k

theorem add (hf : Subpower f) (hg : Subpower g) : Subpower (fun X => f X + g X) :=
  ((const 2).mul (hf.max hg)).smaller fun _ => by omega

theorem pow (hf : Subpower f) (n : ℕ) : Subpower (fun X => f X ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type} (s : Finset ι) (F : ι → ℕ → ℕ)
    (hF : ∀ i, Subpower (F i)) : Subpower (fun X => ∑ i ∈ s, F i X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (hF a).add ih

theorem choose (hf : Subpower f) (n : ℕ) : Subpower (fun X => (f X).choose n) :=
  (hf.pow n).smaller fun _ => Nat.choose_le_pow _ _

end Subpower
end Research410.CP238
