import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open ArithmeticFunction
namespace Audit239

/-! Standalone proof of Q1 (quadratic larger-receiver injection + odd-square exponent floor),
Proposition 2 of Q5_WIDTH_AND_ATG.md (quartic larger-receiver injection for Phi_5),
and Theorem 1 of Q5_WIDTH_AND_ATG.md (exact factored receiver inequality + dual LP bounds). -/

private lemma prime_int_dvd_mul {q : ℕ} (hq : q.Prime) {x y : ℤ}
    (h : (q : ℤ) ∣ x * y) : (q : ℤ) ∣ x ∨ (q : ℤ) ∣ y := by
  have hnat : q ∣ x.natAbs * y.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases hq.dvd_mul.mp hnat with hx | hy
  · exact Or.inl (Int.ofNat_dvd_left.mpr hx)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hy)

private lemma not_prime_dvd_factorial {q : ℕ} (hq : q.Prime) :
    ∀ n < q, ¬ q ∣ n.factorial := by
  intro n
  induction n with
  | zero =>
    intro _ h; exact hq.not_dvd_one h
  | succ n ih =>
    intro hlt h
    rw [Nat.factorial_succ] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · have hle := Nat.le_of_dvd (Nat.succ_pos n) h1
      omega
    · exact ih (by omega) h2

private lemma prime_dvd_choose {q k : ℕ} (hq : q.Prime) (hk1 : 1 ≤ k) (hkq : k < q) :
    q ∣ Nat.choose q k := by
  have hmul : Nat.choose q k * k.factorial * (q - k).factorial = q.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkq.le
  have hqfac : q ∣ q.factorial := Nat.dvd_factorial hq.pos le_rfl
  rw [← hmul] at hqfac
  have hnd2 : ¬ q ∣ (q - k).factorial := not_prime_dvd_factorial hq (q - k) (by omega)
  have hnd1 : ¬ q ∣ k.factorial := not_prime_dvd_factorial hq k hkq
  rcases hq.dvd_mul.mp hqfac with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h | h
    · exact h
    · exact (hnd1 h).elim
  · exact (hnd2 h2).elim

private lemma fermat_int {q : ℕ} (hq : q.Prime) : ∀ a : ℕ, (q : ℤ) ∣ (a : ℤ) ^ q - (a : ℤ) := by
  intro a
  induction a with
  | zero =>
    rw [Nat.cast_zero, zero_pow hq.ne_zero, sub_self]
    exact dvd_zero _
  | succ a ih =>
    have hbin : ((a + 1 : ℕ) : ℤ) ^ q =
        ∑ k ∈ Finset.range (q + 1), (a : ℤ) ^ k * (Nat.choose q k : ℤ) := by
      push_cast
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => by simp
    have hsplit : ∑ k ∈ Finset.range (q + 1), (a : ℤ) ^ k * (Nat.choose q k : ℤ) =
        (a : ℤ) ^ q + 1 + ∑ k ∈ Finset.Ico 1 q, (a : ℤ) ^ k * (Nat.choose q k : ℤ) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
      have h0 : 0 < q := hq.pos
      have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hrange, Finset.sum_insert (by simp), pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      ring
    have hmid : (q : ℤ) ∣ ∑ k ∈ Finset.Ico 1 q, (a : ℤ) ^ k * (Nat.choose q k : ℤ) := by
      refine Finset.dvd_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkq : k < q := (Finset.mem_Ico.mp hk).2
      have hd : q ∣ Nat.choose q k := prime_dvd_choose hq hk1 hkq
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hd) _
    have heq : ((a + 1 : ℕ) : ℤ) ^ q - ((a + 1 : ℕ) : ℤ) =
        ((a : ℤ) ^ q - (a : ℤ)) + ∑ k ∈ Finset.Ico 1 q, (a : ℤ) ^ k * (Nat.choose q k : ℤ) := by
      rw [hbin, hsplit]; push_cast; ring
    rw [heq]
    exact dvd_add ih hmid

private lemma mod3_eq_one_of_dvd_quad {q p : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hdvd : q ∣ p ^ 2 + p + 1) : q % 3 = 1 := by
  have hq_int : (q : ℤ) ∣ (p : ℤ) ^ 2 + (p : ℤ) + 1 := by exact_mod_cast hdvd
  have hp3 : (q : ℤ) ∣ (p : ℤ) ^ 3 - 1 := by
    have : (p : ℤ) ^ 3 - 1 = ((p : ℤ) - 1) * ((p : ℤ) ^ 2 + (p : ℤ) + 1) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right hq_int _
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    have : (p ^ 2 + p + 1) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [Nat.add_mod, Nat.pow_mod, h]
    omega
  have hndvd_p1 : ¬ (q : ℤ) ∣ (p : ℤ) - 1 := by
    intro h1
    have h3 : (q : ℤ) ∣ (3 : ℤ) := by
      have : (3 : ℤ) = ((p : ℤ) ^ 2 + (p : ℤ) + 1) - ((p : ℤ) + 2) * ((p : ℤ) - 1) := by ring
      rw [this]
      exact dvd_sub hq_int (dvd_mul_of_dvd_right h1 _)
    have h3n : q ∣ 3 := Int.ofNat_dvd.mp h3
    have hle : q ≤ 3 := Nat.le_of_dvd (by omega) h3n
    have hge : 2 ≤ q := hq.two_le
    omega
  have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
    have hnd : ¬ 3 ∣ q := fun h => hq3 ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by omega)).symm
    omega
  rcases hqmod with h1 | h2
  · exact h1
  · exfalso
    have hk : q = 3 * (q / 3) + 2 := by omega
    have hpow_one : ∀ m : ℕ, (q : ℤ) ∣ ((p : ℤ) ^ 3) ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have : ((p : ℤ) ^ 3) ^ (m + 1) - 1 =
            ((p : ℤ) ^ 3) ^ m * ((p : ℤ) ^ 3 - 1) + (((p : ℤ) ^ 3) ^ m - 1) := by ring
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_right hp3 _) ih
    have hferm := fermat_int hq p
    have hq_pow : (p : ℤ) ^ q = ((p : ℤ) ^ 3) ^ (q / 3) * (p : ℤ) ^ 2 := by
      rw [← pow_mul, ← pow_add, ← hk]
    have hdiff : (q : ℤ) ∣ (p : ℤ) ^ 2 - (p : ℤ) := by
      have h1 : (p : ℤ) ^ 2 - (p : ℤ) =
          ((p : ℤ) ^ q - (p : ℤ)) - (p : ℤ) ^ 2 * (((p : ℤ) ^ 3) ^ (q / 3) - 1) := by
        rw [hq_pow]; ring
      rw [h1]
      exact dvd_sub hferm (dvd_mul_of_dvd_right (hpow_one (q / 3)) _)
    have hprod : (q : ℤ) ∣ (p : ℤ) * ((p : ℤ) - 1) := by
      have : (p : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ 2 - (p : ℤ) := by ring
      rw [this]; exact hdiff
    rcases prime_int_dvd_mul hq hprod with hqp | hqp1
    · have h1 : (q : ℤ) ∣ (1 : ℤ) := by
        have : (1 : ℤ) = ((p : ℤ) ^ 2 + (p : ℤ) + 1) - ((p : ℤ) + 1) * (p : ℤ) := by ring
        rw [this]
        exact dvd_sub hq_int (dvd_mul_of_dvd_right hqp _)
      have : q ∣ 1 := Int.ofNat_dvd.mp h1
      exact hq.not_dvd_one this
    · exact hndvd_p1 hqp1

private lemma quad_larger_receiver_inj {q p1 p2 : ℕ} (hq : q.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (h1lt : p1 < q) (h2lt : p2 < q) (h1m : p1 % 3 = 2) (h2m : p2 % 3 = 2)
    (hd1 : q ∣ p1 ^ 2 + p1 + 1) (hd2 : q ∣ p2 ^ 2 + p2 + 1) : p1 = p2 := by
  have h1z : (q : ℤ) ∣ (p1 : ℤ) ^ 2 + (p1 : ℤ) + 1 := by exact_mod_cast hd1
  have h2z : (q : ℤ) ∣ (p2 : ℤ) ^ 2 + (p2 : ℤ) + 1 := by exact_mod_cast hd2
  have hprod : (q : ℤ) ∣ ((p1 : ℤ) - (p2 : ℤ)) * ((p1 : ℤ) + (p2 : ℤ) + 1) := by
    have : ((p1 : ℤ) - (p2 : ℤ)) * ((p1 : ℤ) + (p2 : ℤ) + 1) =
        ((p1 : ℤ) ^ 2 + (p1 : ℤ) + 1) - ((p2 : ℤ) ^ 2 + (p2 : ℤ) + 1) := by ring
    rw [this]
    exact dvd_sub h1z h2z
  rcases prime_int_dvd_mul hq hprod with hsub | hsum
  · obtain ⟨k, hk⟩ := hsub
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  · have hsum_nat : q ∣ p1 + p2 + 1 := by exact_mod_cast hsum
    obtain ⟨k, hk⟩ := hsum_nat
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk
    have hq3 : q ≠ 3 := by
      have := hp1.two_le; have := hp2.two_le; omega
    have hqmod := mod3_eq_one_of_dvd_quad hq hq3 hd1
    omega

private lemma sigma_prime_sq {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_apply_prime_pow hp]
  simp [Finset.sum_range_succ]
  ring

private lemma three_dvd_quad_of_mod3_eq_one {n : ℕ} (hn : n % 3 = 1) : 3 ∣ n ^ 2 + n + 1 := by
  refine ⟨3 * (n / 3) ^ 2 + 3 * (n / 3) + 1, ?_⟩
  have h : n = 3 * (n / 3) + 1 := by omega
  nlinarith

private lemma sigma_prime_pow_dvd {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    sigma 1 (p ^ (m.factorization p)) ∣ sigma 1 m := by
  have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
  have hcop : Nat.Coprime (p ^ (m.factorization p)) (m / p ^ (m.factorization p)) :=
    (Nat.coprime_ordCompl hp hm).pow_left (m.factorization p)
  have hmul : p ^ (m.factorization p) * (m / p ^ (m.factorization p)) = m :=
    Nat.mul_div_cancel' hdvd
  refine ⟨sigma 1 (m / p ^ (m.factorization p)), ?_⟩
  rw [← (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop, hmul]

private lemma quad_odd_square_floor {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime)
    (hfac : a.factorization p = 2)
    (h3a : ¬ 3 ∣ a) (h3sa : ¬ 3 ∣ sigma 1 a) (h3ssa : ¬ 3 ∣ sigma 1 (sigma 1 a))
    (heven : ∀ r : ℕ, r.Prime → Even ((sigma 1 a).factorization r)) :
    p % 3 = 2 ∧ ∀ q : ℕ, q.Prime → q ∣ sigma 1 (p ^ 2) →
      q % 3 = 1 ∧ q ∣ sigma 1 a ∧ 4 ≤ (sigma 1 a).factorization q := by
  have hsig_dvd : sigma 1 (p ^ 2) ∣ sigma 1 a := by
    rw [← hfac]
    exact sigma_prime_pow_dvd hp ha
  have hp_dvd : p ∣ a := by
    have hord := Nat.ordProj_dvd a p
    rw [hfac] at hord
    exact (dvd_pow_self p (by omega : 2 ≠ 0)).trans hord
  have hp3 : p ≠ 3 := by
    intro h3; subst h3; exact h3a hp_dvd
  have hpm : p % 3 = 2 := by
    have hnd : ¬ 3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by omega)).symm
    have h12 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h12 with h1 | h2
    · exfalso
      have h3sig : 3 ∣ sigma 1 (p ^ 2) := by
        rw [sigma_prime_sq hp]
        exact three_dvd_quad_of_mod3_eq_one h1
      exact h3sa (h3sig.trans hsig_dvd)
    · exact h2
  refine ⟨hpm, fun q hq hqsig => ?_⟩
  have hqa : q ∣ sigma 1 a := hqsig.trans hsig_dvd
  have hq3 : q ≠ 3 := by
    intro h3; subst h3; exact h3sa hqa
  have hqquad : q ∣ p ^ 2 + p + 1 := by
    rwa [sigma_prime_sq hp] at hqsig
  have hqmod : q % 3 = 1 := mod3_eq_one_of_dvd_quad hq hq3 hqquad
  have hsa_ne : sigma 1 a ≠ 0 := by
    intro hz
    have h1 : 1 ≤ sigma 1 a := by
      have : 1 ∈ a.divisors := Nat.mem_divisors.mpr ⟨one_dvd a, ha⟩
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) this
    omega
  have hpos : 1 ≤ (sigma 1 a).factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (Nat.support_factorization (sigma 1 a) ▸ Nat.mem_primeFactors.mpr ⟨hq, hqa, hsa_ne⟩))
  have hev : Even ((sigma 1 a).factorization q) := heven q hq
  have hne2 : (sigma 1 a).factorization q ≠ 2 := by
    intro h2
    have hqdvd : sigma 1 (q ^ 2) ∣ sigma 1 (sigma 1 a) := by
      rw [← h2]
      exact sigma_prime_pow_dvd hq hsa_ne
    have h3q : 3 ∣ sigma 1 (q ^ 2) := by
      rw [sigma_prime_sq hq]
      exact three_dvd_quad_of_mod3_eq_one hqmod
    exact h3ssa (h3q.trans hqdvd)
  obtain ⟨k, hk⟩ := hev
  exact ⟨hqmod, hqa, by omega⟩

private lemma quartic_larger_receiver_inj {q p1 p2 : ℕ} (hq : q.Prime)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (h1lt : p1 ^ 2 < q) (h2lt : p2 ^ 2 < q)
    (hd1 : q ∣ p1 ^ 4 + p1 ^ 3 + p1 ^ 2 + p1 + 1)
    (hd2 : q ∣ p2 ^ 4 + p2 ^ 3 + p2 ^ 2 + p2 + 1) : p1 = p2 := by
  have h1z : (q : ℤ) ∣ (p1 : ℤ) ^ 4 + (p1 : ℤ) ^ 3 + (p1 : ℤ) ^ 2 + (p1 : ℤ) + 1 := by
    exact_mod_cast hd1
  have h2z : (q : ℤ) ∣ (p2 : ℤ) ^ 4 + (p2 : ℤ) ^ 3 + (p2 : ℤ) ^ 2 + (p2 : ℤ) + 1 := by
    exact_mod_cast hd2
  have hprod : (q : ℤ) ∣
      ((p2 : ℤ) - (p1 : ℤ)) * ((p2 : ℤ) - (p1 : ℤ) ^ 2) *
      ((p2 : ℤ) ^ 2 - (p1 : ℤ)) * ((p1 : ℤ) * (p2 : ℤ) - 1) := by
    have hid :
        ((p2 : ℤ) - (p1 : ℤ)) * ((p2 : ℤ) - (p1 : ℤ) ^ 2) *
        ((p2 : ℤ) ^ 2 - (p1 : ℤ)) * ((p1 : ℤ) * (p2 : ℤ) - 1) =
        (p1 : ℤ) * ((p1 : ℤ) ^ 3 + (p2 : ℤ)) *
          ((p2 : ℤ) ^ 4 + (p2 : ℤ) ^ 3 + (p2 : ℤ) ^ 2 + (p2 : ℤ) + 1) -
        (p2 : ℤ) * ((p2 : ℤ) ^ 3 + (p1 : ℤ)) *
          ((p1 : ℤ) ^ 4 + (p1 : ℤ) ^ 3 + (p1 : ℤ) ^ 2 + (p1 : ℤ) + 1) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right h2z _) (dvd_mul_of_dvd_right h1z _)
  have hp1_ge : 2 ≤ p1 := hp1.two_le
  have hp2_ge : 2 ≤ p2 := hp2.two_le
  have hp1_lt_q : p1 < q := by nlinarith
  have hp2_lt_q : p2 < q := by nlinarith
  rcases prime_int_dvd_mul hq hprod with h123 | h4
  · rcases prime_int_dvd_mul hq h123 with h12 | h3
    · rcases prime_int_dvd_mul hq h12 with h1 | h2
      · obtain ⟨k, hk⟩ := h1
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      · obtain ⟨k, hk⟩ := h2
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        have heq : p2 = p1 ^ 2 := by
          have hz : (p2 : ℤ) = (p1 : ℤ) ^ 2 := by linarith
          exact_mod_cast hz
        have hnot : ¬ (p1 ^ 2).Prime := by
          rw [sq]; exact Nat.not_prime_mul hp1.ne_one hp1.ne_one
        exact (hnot (heq ▸ hp2)).elim
    · obtain ⟨k, hk⟩ := h3
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      have heq : p1 = p2 ^ 2 := by
        have hz : (p1 : ℤ) = (p2 : ℤ) ^ 2 := by linarith
        exact_mod_cast hz
      have hnot : ¬ (p2 ^ 2).Prime := by
        rw [sq]; exact Nat.not_prime_mul hp2.ne_one hp2.ne_one
      exact (hnot (heq ▸ hp1)).elim
  · obtain ⟨k, hk⟩ := h4
    have hmul_lt : (p1 : ℤ) * (p2 : ℤ) < (q : ℤ) := by nlinarith
    have hmul_gt : (1 : ℤ) < (p1 : ℤ) * (p2 : ℤ) := by nlinarith
    have hk0 : k = 0 := by nlinarith
    nlinarith

private lemma q5_receiver_ineq (f : ℕ) (K lam sig : ℝ)
    (hf : 4 ≤ f) (hK0 : 0 ≤ K) (hsig : 0 < sig) (hsig1 : sig ≤ 1) (hlam : sig * K ≤ lam) :
    (f : ℝ) * max (K - lam) 0 ≤
      ((1 - sig) / sig) * ((f : ℝ) * lam - 4 * K) + (4 / sig) * max (K - lam) 0 := by
  have hf4 : (4 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  by_cases hK : K ≤ lam
  · have hmax : max (K - lam) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, mul_zero, mul_zero, add_zero]
    have h1 : 0 ≤ (1 - sig) / sig := div_nonneg (by linarith) hsig.le
    have h2 : 0 ≤ (f : ℝ) * lam - 4 * K := by nlinarith
    exact mul_nonneg h1 h2
  · push Not at hK
    have hmax : max (K - lam) 0 = K - lam := max_eq_left (by linarith)
    rw [hmax]
    have hdiff : ((1 - sig) / sig) * ((f : ℝ) * lam - 4 * K) + (4 / sig) * (K - lam) -
        (f : ℝ) * (K - lam) = ((f : ℝ) - 4) * (lam - sig * K) / sig := by
      have hne : sig ≠ 0 := hsig.ne'
      apply mul_right_cancel₀ hne
      calc (((1 - sig) / sig) * ((f : ℝ) * lam - 4 * K) + (4 / sig) * (K - lam) -
              (f : ℝ) * (K - lam)) * sig
          = ((1 - sig) / sig * sig) * ((f : ℝ) * lam - 4 * K) + (4 / sig * sig) * (K - lam) -
              (f : ℝ) * (K - lam) * sig := by ring
        _ = (1 - sig) * ((f : ℝ) * lam - 4 * K) + 4 * (K - lam) - (f : ℝ) * (K - lam) * sig := by
              rw [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]
        _ = ((f : ℝ) - 4) * (lam - sig * K) := by ring
        _ = ((f : ℝ) - 4) * (lam - sig * K) / sig * sig := (div_mul_cancel₀ _ hne).symm
    have hnn : 0 ≤ ((f : ℝ) - 4) * (lam - sig * K) / sig :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hsig.le
    linarith

private lemma q5_lp_bounds (x c b0 sig : ℝ) (hsig : 0 < sig) (_hsig1 : sig ≤ 1)
    (h2c : 2 * c ≤ x) (hx : x ≤ 1 / 2) (h4b : 4 * b0 ≤ 1 - x)
    (hmain : 3 * c + (4 * ((1 - sig) / sig) - 1) * b0 ≤
      (1 - sig) / sig + (1 - (1 - sig) / sig) * x) :
    (1 / 2 ≤ sig → c + b0 ≤ 1 / 3) ∧
    (sig ≤ 1 / 2 → c + b0 ≤ (3 - 4 * sig) / (2 * (4 - 5 * sig))) := by
  set gam := (1 - sig) / sig
  have hsig_ne : sig ≠ 0 := hsig.ne'
  have hgam_eq : gam * sig = 1 - sig := div_mul_cancel₀ (1 - sig) hsig_ne
  constructor
  · intro hge
    have hgam1 : gam ≤ 1 := by
      rw [show gam = (1 - sig) / sig from rfl, div_le_iff₀ hsig]; linarith
    have hcomb : (1 / 3) * (3 * c + (4 * gam - 1) * b0) + ((1 - gam) / 3) * (4 * b0) ≤
        (1 / 3) * (gam + (1 - gam) * x) + ((1 - gam) / 3) * (1 - x) := by
      have h1 : 0 ≤ (1 - gam) / 3 := by linarith
      nlinarith
    linarith
  · intro hle
    have hgam1 : 1 ≤ gam := by
      rw [show gam = (1 - sig) / sig from rfl, le_div_iff₀ hsig]; linarith
    have hstep1 : (2 * gam + 1) * c + (4 * gam - 1) * b0 ≤ gam := by
      nlinarith
    have hstep2 : (4 * gam - 1) * (c + b0) ≤ (3 * gam - 1) / 2 := by
      have h2c_half : 2 * c ≤ 1 / 2 := h2c.trans hx
      nlinarith
    have hden : 0 < 2 * (4 - 5 * sig) := by linarith
    rw [le_div_iff₀ hden]
    have hmul : (c + b0) * (2 * (4 - 5 * sig)) = 2 * sig * ((4 * gam - 1) * (c + b0)) := by
      nlinarith [hgam_eq]
    have hrhs : 3 - 4 * sig = 2 * sig * ((3 * gam - 1) / 2) := by
      nlinarith [hgam_eq]
    rw [hmul, hrhs]
    nlinarith

/-- Independent frozen statement combining:
(1) the Q1 quadratic larger-receiver injection and sigma_1 odd-square exponent floor (QUADRATIC.md),
(2) the new quartic larger-receiver injection for Phi_5 (Q5_WIDTH_AND_ATG.md Prop. 2), and
(3) the exact Q5 factored receiver inequality and dual LP bounds (Q5_WIDTH_AND_ATG.md Thm. 1).
Uses only standard Lean/Mathlib primitives and no custom definitions. -/
theorem largerReceiverAndQ5 :
    (∀ q p1 p2 : ℕ, q.Prime → p1.Prime → p2.Prime → p1 < q → p2 < q →
      p1 % 3 = 2 → p2 % 3 = 2 →
      q ∣ p1 ^ 2 + p1 + 1 → q ∣ p2 ^ 2 + p2 + 1 → p1 = p2) ∧
    (∀ a p : ℕ, a ≠ 0 → p.Prime → a.factorization p = 2 →
      ¬ 3 ∣ a → ¬ 3 ∣ sigma 1 a → ¬ 3 ∣ sigma 1 (sigma 1 a) →
      (∀ r : ℕ, r.Prime → Even ((sigma 1 a).factorization r)) →
      p % 3 = 2 ∧ ∀ q : ℕ, q.Prime → q ∣ sigma 1 (p ^ 2) →
        q % 3 = 1 ∧ q ∣ sigma 1 a ∧ 4 ≤ (sigma 1 a).factorization q) ∧
    (∀ q p1 p2 : ℕ, q.Prime → p1.Prime → p2.Prime → p1 ^ 2 < q → p2 ^ 2 < q →
      q ∣ p1 ^ 4 + p1 ^ 3 + p1 ^ 2 + p1 + 1 →
      q ∣ p2 ^ 4 + p2 ^ 3 + p2 ^ 2 + p2 + 1 → p1 = p2) ∧
    (∀ (f : ℕ) (K lam sig : ℝ), 4 ≤ f → 0 ≤ K → 0 < sig → sig ≤ 1 → sig * K ≤ lam →
      (f : ℝ) * max (K - lam) 0 ≤
        ((1 - sig) / sig) * ((f : ℝ) * lam - 4 * K) + (4 / sig) * max (K - lam) 0) ∧
    (∀ x c b0 sig : ℝ, 0 < sig → sig ≤ 1 →
      2 * c ≤ x → x ≤ 1 / 2 → 4 * b0 ≤ 1 - x →
      3 * c + (4 * ((1 - sig) / sig) - 1) * b0 ≤
        (1 - sig) / sig + (1 - (1 - sig) / sig) * x →
      (1 / 2 ≤ sig → c + b0 ≤ 1 / 3) ∧
      (sig ≤ 1 / 2 → c + b0 ≤ (3 - 4 * sig) / (2 * (4 - 5 * sig)))) := by
  exact ⟨fun _ _ _ hq hp1 hp2 h1 h2 hm1 hm2 hd1 hd2 =>
      quad_larger_receiver_inj hq hp1 hp2 h1 h2 hm1 hm2 hd1 hd2,
    fun _ _ ha hp hf h3a h3sa h3ssa hev =>
      quad_odd_square_floor ha hp hf h3a h3sa h3ssa hev,
    fun _ _ _ hq hp1 hp2 h1 h2 hd1 hd2 =>
      quartic_larger_receiver_inj hq hp1 hp2 h1 h2 hd1 hd2,
    fun f K lam sig hf hK0 hs hs1 hl =>
      q5_receiver_ineq f K lam sig hf hK0 hs hs1 hl,
    fun x c b0 sig hs hs1 h2c hx h4b hm =>
      q5_lp_bounds x c b0 sig hs hs1 h2c hx h4b hm⟩

end Audit239
