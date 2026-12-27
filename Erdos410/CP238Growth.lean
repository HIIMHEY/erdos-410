module

public import Mathlib

@[expose] public section

/-!
A natural-number reduction for uniform superpolynomial growth.
The second condition is a small-prime assertion for a single finite orbit.
The implication from it to growth uses no asymptotic or logarithmic estimates.
The divisor-pair argument is adapted from CP233Deg16.
-/

open ArithmeticFunction

namespace Research410.CP238

def UniformGrowth : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ n : ℕ, 1 < n → T ^ d < (sigma 1)^[T] n

def Window : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ m : ℕ, 1 < m →
    (sigma 1)^[X] m ≤ X ^ B →
    ∃ i < X, ∃ p : ℕ, p.Prime ∧ p ∣ (sigma 1)^[i] m ∧ p ≤ X

private theorem small_factor {n X p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : p ∣ n) (hle : p ≤ X) : X * n + n ≤ X * sigma 1 n := by
  have hne : n ≠ 0 := by omega
  have hd_mem : n / p ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, hne⟩
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hne⟩
  have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
  have hsub : ({n / p, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => d) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (ne_of_lt hlt)] at hsum
  have he : n + n / p ≤ sigma 1 n := by simpa [sigma_one_apply, add_comm] using hsum
  have hdiv : n ≤ X * (n / p) := by
    calc
      n = p * (n / p) := (Nat.mul_div_cancel' hd).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hle
  calc
    _ ≤ X * n + X * (n / p) := Nat.add_le_add_left hdiv _
    _ = X * (n + n / p) := (Nat.mul_add ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ he

private theorem sum_steps {a : ℕ → ℕ} (ha : Monotone a) {c L T : ℕ}
    (step : ∀ i : ℕ, i + L ≤ T → c * a i + a i ≤ c * a (i + L))
    (i j : ℕ) (h : i + j * L ≤ T) :
    c * a i + j * a i ≤ c * a (i + j * L) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at h
    specialize ih (by omega)
    have hs := step (i + j * L) h
    have hi : a i ≤ a (i + j * L) := ha (by omega)
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc i]
    omega

private theorem amplify {a : ℕ → ℕ} (ha : Monotone a) (h0 : 1 < a 0)
    {X B T : ℕ} (hX : 0 < X) (hT : B * X ^ 3 ≤ T)
    (step : ∀ i : ℕ, i + X ≤ T → X * a i + a i ≤ X * a (i + X)) :
    X ^ B < a T := by
  have dbl : ∀ i : ℕ, i + X ^ 2 ≤ T → 1 * a i + a i ≤ 1 * a (i + X ^ 2) := by
    intro i hi
    rw [sq] at hi ⊢
    have aux := sum_steps ha step i X hi
    rw [← Nat.mul_add] at aux
    simpa only [one_mul] using Nat.le_of_mul_le_mul_left aux hX
  have gain : ∀ i : ℕ, i + X ^ 3 ≤ T → X * a i ≤ a (i + X ^ 3) := by
    intro i hi
    rw [show X ^ 3 = X * X ^ 2 by ring] at hi ⊢
    have aux := sum_steps ha dbl i X hi
    simp only [one_mul] at aux
    omega
  have power : ∀ j : ℕ, j * X ^ 3 ≤ T → X ^ j < a (j * X ^ 3) := by
    intro j
    induction j with
    | zero => simpa using fun _ : 0 ≤ T => h0
    | succ j ih =>
      rw [Nat.succ_mul, pow_succ' X j]
      intro hj
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (ih (by omega)) hX) (gain _ hj)
  exact lt_of_lt_of_le (power B hT) (ha hT)

private theorem fourth (T : ℕ) : ∃ X : ℕ, X ^ 4 ≤ T ∧ T < (X + 1) ^ 4 := by
  induction T with
  | zero => exact ⟨0, by decide⟩
  | succ T ih =>
    obtain ⟨X, hx, ht⟩ := ih
    by_cases h : T + 1 < (X + 1) ^ 4
    · exact ⟨X, by omega, h⟩
    · exact ⟨X + 1, by omega, lt_of_le_of_lt (by omega : T + 1 ≤ (X + 1) ^ 4)
        (Nat.pow_lt_pow_left (by omega) (by decide))⟩

theorem growth_of_window (hw : Window) : UniformGrowth := by
  intro d
  obtain ⟨N, hwin⟩ := hw (8 * d)
  refine ⟨(N + 8 * d + 2) ^ 4, ?_⟩
  intro T ht n hn
  obtain ⟨X, hxt, htx⟩ := fourth T
  have hxmin : N + 8 * d + 2 ≤ X := by
    by_contra! h
    have := Nat.pow_le_pow_left (show X + 1 ≤ N + 8 * d + 2 by omega) 4
    omega
  have hx : 2 ≤ X := by omega
  have hT : T ^ d ≤ X ^ (8 * d) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    calc
      T ≤ (X + 1) ^ 4 := htx.le
      _ ≤ (X ^ 2) ^ 4 := Nat.pow_le_pow_left (by nlinarith) 4
      _ = _ := by ring
  let a : ℕ → ℕ := fun i => (sigma 1)^[i] n
  have grow : ∀ i : ℕ, 1 < a i ∧ a i ≤ a (i + 1) := by
    intro i
    induction i with
    | zero =>
      refine ⟨hn, ?_⟩
      change n ≤ sigma 1 n
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)
    | succ i ih =>
      have h : 1 < a (i + 1) := lt_of_lt_of_le ih.1 ih.2
      refine ⟨h, ?_⟩
      rw [show a (i + 1 + 1) = sigma 1 (a (i + 1)) from Function.iterate_succ_apply' ..,
        sigma_one_apply]
      exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩)
  have ha : Monotone a := monotone_nat_of_le_succ fun i => (grow i).2
  by_contra! hbad
  have cap : a T ≤ X ^ (8 * d) := le_trans hbad hT
  have fit : 8 * d * X ^ 3 ≤ T := calc
    _ ≤ X * X ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = X ^ 4 := by ring
    _ ≤ _ := hxt
  apply (not_lt_of_ge cap)
  apply amplify ha hn (by omega) fit
  intro i hi
  have shift (j : ℕ) : (sigma 1)^[j] (a i) = a (i + j) := by
    unfold a
    rw [add_comm i j, Function.iterate_add_apply]
  have bound : (sigma 1)^[X] (a i) ≤ X ^ (8 * d) := by
    rw [shift]
    exact le_trans (ha hi) cap
  obtain ⟨j, hj, p, hp, hd, hpx⟩ := hwin X (by omega) (a i) (grow i).1 bound
  rw [shift] at hd
  have step := small_factor (grow (i+j)).1 hp hd hpx
  rw [← show a (i + j + 1) = sigma 1 (a (i + j)) from Function.iterate_succ_apply' ..] at step
  exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left X (ha (by omega))) (ha (by omega)))
    (le_trans step (Nat.mul_le_mul_left X (ha (by omega))))

theorem growth_iff_window : UniformGrowth ↔ Window := by
  refine ⟨?_, growth_of_window⟩
  intro h B
  obtain ⟨N, hN⟩ := h B
  exact ⟨N, fun X hX m hm hcap => False.elim ((not_lt_of_ge hcap) (hN X hX m hm))⟩


end Research410.CP238
