import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open ArithmeticFunction
namespace Audit239

/-! Coding all possible terminal values from a finite transversal of short segments.
A copy leaves the unknown cofactor at a collision or at a hit of the transversal.
No coprimality is imposed across dates. -/

private lemma gain {n : ℕ} (hn : 1 < n) : n < sigma 1 n := by
  have hne : n ≠ 0 := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hne⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hne⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => d) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (ne_of_lt hn)] at h
  rw [sigma_one_apply]
  omega

private lemma nondecrease (n i : ℕ) : n ≤ (sigma 1)^[i] n := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    apply ih.trans
    generalize (sigma 1)^[i] n = a
    by_cases h : 1 < a
    · exact (gain h).le
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact Nat.zero_le _
    · exact (isMultiplicative_sigma (k := 1)).map_one.ge

private lemma increasing {n : ℕ} (hn : 1 < n) :
    StrictMono (fun i => (sigma 1)^[i] n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [Function.iterate_succ_apply']
  exact gain (hn.trans_le (nondecrease n i))

private def Good (X b N a : ℕ) : Prop :=
  ∀ i ≤ N, 1 < (sigma 1)^[i] a ∧ (sigma 1)^[i] a ≤ X ^ b ∧
    ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[i] a → X < p

private lemma good_of {X b N a : ℕ} (ha : 1 < a) (hc : (sigma 1)^[N] a ≤ X ^ b)
    (hr : ∀ i ≤ N, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[i] a → X < p) :
    Good X b N a :=
  fun i hi => ⟨ha.trans_le (nondecrease a i), ((increasing ha).monotone hi).trans hc, hr i hi⟩

private lemma Good.shift {X b N a i k : ℕ} (h : Good X b N a) (hi : i + k ≤ N) :
    Good X b k ((sigma 1)^[i] a) := by
  intro j hj
  rw [← Function.iterate_add_apply]
  exact h (j + i) (by omega)

private lemma prime_count {X b a : ℕ} (hX : 2 ≤ X)
    (ha : 1 < a) (hc : a ≤ X ^ b) (hr : ∀ p : ℕ, p.Prime → p ∣ a → X < p) :
    a.primeFactors.card ≤ b := by
  have hpow : X ^ (∑ p ∈ a.primeFactors, a.factorization p) ≤ a := by
    rw [← Finset.prod_pow_eq_pow_sum]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (show a ≠ 0 by omega),
      Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_le_prod' fun p hp => ?_
    exact Nat.pow_le_pow_left
      (hr p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).le _
  have hsum := (Nat.pow_le_pow_iff_right (show 1 < X by omega)).mp (hpow.trans hc)
  refine le_trans ?_ hsum
  rw [show a.primeFactors.card = ∑ _p ∈ a.primeFactors, 1 by simp]
  refine Finset.sum_le_sum fun p hp => ?_
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization a ▸ hp))

private def choices (b : ℕ) (P : Finset ℕ) (d : ℕ) : Finset ℕ :=
  P ∪ if d.primeFactors.card ≤ b then d.primeFactors else ∅

private lemma choices_card (b : ℕ) (P : Finset ℕ) (d : ℕ) :
    (choices b P d).card ≤ P.card + b := by
  unfold choices
  refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ?_ _)
  split
  · assumption
  · simp

private def ends (b L : ℕ) (P : Finset ℕ) : ℕ → ℕ → ℕ → Finset ℕ
  | 0, N, d => {(sigma 1)^[N] d}
  | k + 1, N, d => {(sigma 1)^[N] d} ∪ (Finset.range (L+1)).biUnion fun i =>
      (choices b P ((sigma 1)^[i] d)).biUnion fun p =>
        ends b L P k (N-i) ((sigma 1)^[i] d * p)

private lemma ends_card (b L : ℕ) (P : Finset ℕ) (k N d : ℕ) :
    (ends b L P k N d).card ≤ (1 + (L+1) * (P.card + b)) ^ k := by
  induction k generalizing N d with
  | zero => simp [ends]
  | succ k ih =>
    rw [ends, pow_succ']
    let M := (1 + (L+1) * (P.card + b)) ^ k
    have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by unfold M; positivity)
    refine le_trans (Finset.card_union_le _ _) ?_
    rw [Finset.card_singleton, add_mul, one_mul, mul_assoc]
    refine Nat.add_le_add hM ?_
    refine (Finset.card_biUnion_le_card_mul _ _ ((P.card + b) * M) ?_).trans ?_
    · intro i _
      exact (Finset.card_biUnion_le_card_mul _ _ M (fun p _ => ih _ _)).trans
        (Nat.mul_le_mul_right _ (choices_card b P _))
    · rw [Finset.card_range]


private def Hits (X b L : ℕ) (P : Finset ℕ) : Prop :=
  ∀ m : ℕ, 1 < m → (sigma 1)^[L] m ≤ X ^ b →
    (∀ i ≤ L, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[i] m → X < p) →
    ∃ i ≤ L, ∃ p ∈ P, p.Prime ∧ p ∣ (sigma 1)^[i] m

private lemma progress {X b L N d r : ℕ} {P : Finset ℕ} (hX : 2 ≤ X)
    (hit : Hits X b L P) (hg : Good X b N (d * r)) (ht : L ≤ N) (hr : 1 < r) :
    ∃ i ≤ L, (sigma 1)^[i] (d * r) = (sigma 1)^[i] d * (sigma 1)^[i] r ∧
      ∃ p ∈ choices b P ((sigma 1)^[i] d), p.Prime ∧ p ∣ (sigma 1)^[i] r := by
  by_contra h
  have aux (i : ℕ) (hi : i ≤ L) :
      (sigma 1)^[i] (d * r) = (sigma 1)^[i] d * (sigma 1)^[i] r := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hu := ih (by omega)
      have hc : ((sigma 1)^[i] d).gcd ((sigma 1)^[i] r) = 1 := by
        by_contra hc
        obtain ⟨p,hp,hgcd⟩ := Nat.exists_prime_and_dvd hc
        have hpd := hgcd.trans (Nat.gcd_dvd_left _ _)
        have hpr := hgcd.trans (Nat.gcd_dvd_right _ _)
        obtain ⟨ha,hcap,hrough⟩ := hg i (by omega)
        have hdvd : (sigma 1)^[i] d ∣ (sigma 1)^[i] (d * r) := ⟨_, hu⟩
        have hb := (Finset.card_le_card (Nat.primeFactors_mono hdvd (by omega))).trans
          (prime_count hX ha hcap hrough)
        have hne : (sigma 1)^[i] d ≠ 0 := by
          intro hz
          rw [hu,hz,zero_mul] at ha
          omega
        apply h
        refine ⟨i, by omega, hu, p, ?_, hp, hpr⟩
        rw [choices, if_pos hb]
        exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,hpd,hne⟩)
      rw [Function.iterate_succ_apply', hu,
        (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hdvd (i : ℕ) (hi : i ≤ L) : (sigma 1)^[i] r ∣ (sigma 1)^[i] (d * r) := by
    rw [aux i hi]
    exact dvd_mul_left _ _
  have hl := hg L ht
  obtain ⟨i,hi,p,hp,hprime,hdiv⟩ := hit r hr
    ((Nat.le_of_dvd (by have := hl.1; omega) (hdvd L le_rfl)).trans hl.2.1)
    (fun i hi p hprime hdiv => (hg i (hi.trans ht)).2.2 p hprime (hdiv.trans (hdvd i hi)))
  exact h ⟨i, hi, aux i hi, p, Finset.mem_union_left _ hp, hprime, hdiv⟩

private lemma reach {X b L : ℕ} {P : Finset ℕ} (hX : 2 ≤ X) (hit : Hits X b L P)
    (k N d r : ℕ) (hg : Good X b N (d * r)) (ht : k * L ≤ N)
    (hb : X ^ b ≤ d * X ^ k) :
    (sigma 1)^[N] (d * r) ∈ ends b L P k N d := by
  induction k generalizing N d r with
  | zero =>
    obtain ⟨ha,hcap,_⟩ := hg 0 (Nat.zero_le N)
    simp only [Function.iterate_zero_apply] at ha hcap
    rw [pow_zero, mul_one] at hb
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz, zero_mul] at ha; omega)
    have hr : r ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hcap.trans hb) hd
    have he : r = 1 := by
      by_contra h
      rw [show r = 0 by omega, mul_zero] at ha
      omega
    simp [he, ends]
  | succ k ih =>
    rw [ends, Finset.mem_union, Finset.mem_singleton]
    by_cases hr : r = 1
    · left
      rw [hr, mul_one]
    right
    have hr' : 1 < r := by
      have ha := (hg 0 (Nat.zero_le N)).1
      rw [Function.iterate_zero_apply] at ha
      have : r ≠ 0 := by intro hz; rw [hz, mul_zero] at ha; omega
      omega
    rw [Nat.succ_mul] at ht
    obtain ⟨i,hi,he,p,hp,hprime,hdiv⟩ := progress hX hit hg (by omega) hr'
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr ⟨p,hp,?_⟩⟩
    have hgt := (hg i (by omega)).2.2 p hprime
      (hdiv.trans (by rw [he]; exact dvd_mul_left _ _))
    obtain ⟨r',hr'⟩ := hdiv
    rw [hr', ← mul_assoc] at he
    have hnext : Good X b (N-i) ((sigma 1)^[i] d * p * r') := by
      rw [← he]
      exact hg.shift (by omega)
    have hbudget : X ^ b ≤ (sigma 1)^[i] d * p * X ^ k := by
      rw [pow_succ', ← mul_assoc] at hb
      exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (nondecrease _ _) hgt.le))
    have hm := ih (N-i) _ _ hnext (by omega) hbudget
    rw [← he, ← Function.iterate_add_apply, Nat.sub_add_cancel (show i ≤ N by omega)] at hm
    exact hm

theorem transversalBound (X b L : ℕ) (hX : 2 ≤ X) (P : Finset ℕ)
    (hit : ∀ m : ℕ, 1 < m → (sigma 1)^[L] m ≤ X ^ b →
      (∀ i ≤ L, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[i] m → X < p) →
      ∃ i ≤ L, ∃ p ∈ P, p.Prime ∧ p ∣ (sigma 1)^[i] m) :
    (∃ E : Finset ℕ, E.card ≤ (1 + (L + 1) * (P.card + b)) ^ b ∧
      ∀ m : ℕ, 1 < m → (sigma 1)^[b * L] m ≤ X ^ b →
      (∀ i ≤ b * L, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[i] m → X < p) →
      (sigma 1)^[b * L] m ∈ E) ∧
    (∀ T n : ℕ, 1 < n → (sigma 1)^[T] n ≤ X ^ b →
      (∀ i ≤ T, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[i] n → X < p) →
      T + 1 ≤ b * L + (1 + (L + 1) * (P.card + b)) ^ b) := by
  have hends (m : ℕ) (hg : Good X b (b * L) m) :
      (sigma 1)^[b * L] m ∈ ends b L P b (b * L) 1 := by
    simpa only [one_mul] using reach hX hit b (b * L) 1 m
      (by simpa only [one_mul] using hg) le_rfl (by simp)
  refine ⟨⟨ends b L P b (b * L) 1, ends_card _ _ _ _ _ _, ?_⟩, ?_⟩
  · intro m hm hcap hr
    exact hends m (good_of hm hcap hr)
  · intro T n hn hcap hr
    have hg := good_of hn hcap hr
    let f := fun i : ℕ => (sigma 1)^[i + b * L] n
    have hmono : StrictMono f := fun _ _ h => increasing hn (Nat.add_lt_add_right h _)
    have hcnt : (Finset.range (T + 1 - b * L)).card ≤ (ends b L P b (b * L) 1).card := by
      refine Finset.card_le_card_of_injOn f ?_ hmono.injective.injOn
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hm := hends _ (hg.shift (show i + b * L ≤ T by omega))
      rw [← Function.iterate_add_apply, Nat.add_comm (b * L)] at hm
      exact hm
    rw [Finset.card_range] at hcnt
    have hle := hcnt.trans (ends_card b L P b (b * L) 1)
    omega

end Audit239
