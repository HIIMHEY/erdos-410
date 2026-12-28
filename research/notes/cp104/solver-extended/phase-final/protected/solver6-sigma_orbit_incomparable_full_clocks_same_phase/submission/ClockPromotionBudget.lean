import Mathlib

namespace Solver6.SynchronizedPromotion

open scoped BigOperators

variable {Phase : Type*} [Fintype Phase]

def oldClock (clock : ℕ → Phase → ℕ → ℕ) (phase : ℕ → Phase)
    (label : ℕ → ℕ) (j : ℕ) : ℕ :=
  clock j (phase j) (label j)

def newClock (clock : ℕ → Phase → ℕ → ℕ) (phase : ℕ → Phase)
    (label : ℕ → ℕ) (j : ℕ) : ℕ :=
  clock (j + 1) (phase j) (label j)

def cheapBudget (phases k : ℕ) : ℕ :=
  phases * (2 ^ k + 1) * (k + 1)

theorem cheap_count_le_budget
    (clock : ℕ → Phase → ℕ → ℕ) (phase : ℕ → Phase) (label : ℕ → ℕ)
    (hmono : ∀ j i p, clock j i p ≤ clock (j + 1) i p)
    (hstrict : ∀ j, oldClock clock phase label j < newClock clock phase label j)
    (N k : ℕ) :
    ((Finset.range N).filter
      (fun j => label j ≤ 2 ^ k ∧ oldClock clock phase label j ≤ k)).card ≤
      cheapBudget (Fintype.card Phase) k := by
  classical
  let cheap := (Finset.range N).filter
    (fun j => label j ≤ 2 ^ k ∧ oldClock clock phase label j ≤ k)
  let box : Finset (Phase × ℕ × ℕ) :=
    Finset.univ.product ((Finset.range (2 ^ k + 1)).product (Finset.range (k + 1)))
  let tag (j : ℕ) : Phase × ℕ × ℕ := (phase j, label j, oldClock clock phase label j)
  have htag (i j : ℕ) (hij : i < j) : tag i ≠ tag j := by
    intro heq
    have hp : phase i = phase j := congrArg Prod.fst heq
    have hl : label i = label j := congrArg (fun t => t.2.1) heq
    have hclock : oldClock clock phase label i = oldClock clock phase label j :=
      congrArg (fun t => t.2.2) heq
    have hlate : newClock clock phase label i ≤ oldClock clock phase label j := by
      simpa [newClock, oldClock, hp, hl] using
        monotone_nat_of_le_succ (fun n => hmono n (phase i) (label i))
          (Nat.succ_le_of_lt hij)
    exact (ne_of_lt ((hstrict i).trans_le hlate)) hclock
  have hinj : Set.InjOn tag ↑cheap := by
    intro i _ j _ heq
    rcases lt_trichotomy i j with hij | h | hji
    · exact False.elim (htag i j hij heq)
    · exact h
    · exact False.elim (htag j i hji heq.symm)
  have hmaps : Set.MapsTo tag ↑cheap ↑box := by
    intro j hj
    have hvals := (Finset.mem_filter.mp (show j ∈ cheap from hj)).2
    change tag j ∈ box
    exact Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hvals.1),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hvals.2)⟩⟩
  have hcard := Finset.card_le_card_of_injOn tag hmaps hinj
  simpa [cheap, box, cheapBudget, Nat.mul_assoc] using hcard

theorem log_height_budget
    (clock : ℕ → Phase → ℕ → ℕ) (phase : ℕ → Phase) (label : ℕ → ℕ)
    (height : ℕ → ℝ)
    (hmono : ∀ j i p, clock j i p ≤ clock (j + 1) i p)
    (hstrict : ∀ j, oldClock clock phase label j < newClock clock phase label j)
    (hdouble : ∀ j, 2 * oldClock clock phase label j ≤ newClock clock phase label j)
    (hlabel : ∀ j, 2 ≤ label j)
    (hcharge : ∀ j, ((newClock clock phase label j - oldClock clock phase label j : ℕ) : ℝ) *
      Real.log (label j) ≤ height (j + 1) - height j)
    (N k : ℕ) :
    ((N : ℝ) - cheapBudget (Fintype.card Phase) k) * ((k : ℝ) * Real.log 2) ≤
      height N - height 0 := by
  classical
  let cheap := (Finset.range N).filter
    (fun j => label j ≤ 2 ^ k ∧ oldClock clock phase label j ≤ k)
  let expensive := Finset.range N \ cheap
  let scale := (k : ℝ) * Real.log 2
  have hcheap_sub : cheap ⊆ Finset.range N := Finset.filter_subset _ _
  have hexp_sub : expensive ⊆ Finset.range N := Finset.sdiff_subset
  have hc : cheap.card ≤ cheapBudget (Fintype.card Phase) k :=
    cheap_count_le_budget clock phase label hmono hstrict N k
  have hpartition : expensive.card + cheap.card = N := by
    rw [show expensive = Finset.range N \ cheap from rfl,
      Finset.card_sdiff_add_card_eq_card hcheap_sub, Finset.card_range]
  have hpartitionR : (expensive.card : ℝ) + (cheap.card : ℝ) = (N : ℝ) := by
    exact_mod_cast hpartition
  have hcR : (cheap.card : ℝ) ≤ (cheapBudget (Fintype.card Phase) k : ℝ) := by
    exact_mod_cast hc
  have hscale : 0 ≤ scale := mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by norm_num))
  have hnonneg (j : ℕ) : 0 ≤ height (j + 1) - height j :=
    (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)).trans (hcharge j)
  have hexp_cost (j : ℕ) (hj : j ∈ expensive) : scale ≤ height (j + 1) - height j := by
    let diff := newClock clock phase label j - oldClock clock phase label j
    have hpositive : 1 ≤ diff := by
      have := hstrict j
      omega
    have hjN : j ∈ Finset.range N := hexp_sub hj
    have hncheap : ¬ (label j ≤ 2 ^ k ∧ oldClock clock phase label j ≤ k) := by
      intro hjcheap
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hjN, hjcheap⟩)
    apply le_trans _ (hcharge j)
    change scale ≤ (diff : ℝ) * Real.log (label j)
    by_cases hsmall : label j ≤ 2 ^ k
    · have hclock : k ≤ oldClock clock phase label j := by
        have : ¬ oldClock clock phase label j ≤ k := fun ht => hncheap ⟨hsmall, ht⟩
        omega
      have hdiff : k ≤ diff := by
        have := hdouble j
        omega
      exact mul_le_mul (by exact_mod_cast hdiff)
        (Real.log_le_log (by norm_num) (by exact_mod_cast hlabel j))
        (Real.log_nonneg (by norm_num)) (by positivity)
    · have hp : (2 : ℝ) ^ k ≤ (label j : ℝ) := by
        exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hsmall))
      have hp_log : scale ≤ Real.log (label j) := by
        simpa only [scale, Real.log_pow] using Real.log_le_log (by positivity) hp
      refine hp_log.trans ?_
      calc
        Real.log (label j : ℝ) = 1 * Real.log (label j) := by ring
        _ ≤ (diff : ℝ) * Real.log (label j) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hpositive)
            (Real.log_natCast_nonneg _)
  calc
    ((N : ℝ) - cheapBudget (Fintype.card Phase) k) * scale
        ≤ (expensive.card : ℝ) * scale := mul_le_mul_of_nonneg_right (by linarith) hscale
    _ = ∑ _j ∈ expensive, scale := by simp
    _ ≤ ∑ j ∈ expensive, (height (j + 1) - height j) :=
          Finset.sum_le_sum (fun j hj => hexp_cost j hj)
    _ ≤ ∑ j ∈ Finset.range N, (height (j + 1) - height j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hexp_sub (fun j _ _ => hnonneg j)
    _ = height N - height 0 := Finset.sum_range_sub height N

private theorem add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

theorem dyadic_growth_of_budgets
    (phases : ℕ) (height : ℕ → ℝ)
    (hbudget : ∀ N k : ℕ,
      ((N : ℝ) - cheapBudget phases k) * ((k : ℝ) * Real.log 2) ≤ height N - height 0)
    (k : ℕ) (hlarge : 4 * phases ≤ 2 ^ k) :
    let N : ℕ := (2 ^ k) ^ 3
    (1 / 6 : ℝ) * (N : ℝ) * Real.log N ≤ height N - height 0 := by
  let X : ℕ := 2 ^ k
  let N : ℕ := X ^ 3
  change (1 / 6 : ℝ) * (N : ℝ) * Real.log N ≤ height N - height 0
  have hnext : k + 1 ≤ X := add_one_le_two_pow k
  have hX : 1 ≤ X := by omega
  have hcap : 2 * cheapBudget phases k ≤ N := by
    calc
      2 * cheapBudget phases k = 2 * (phases * (X + 1) * (k + 1)) := rfl
      _ ≤ 2 * (phases * (2 * X) * X) := by
        gcongr
        omega
      _ = (4 * phases) * X ^ 2 := by ring
      _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ hlarge
      _ = N := by simp [N, pow_succ, Nat.mul_comm]
  have hcapR : (2 : ℝ) * (cheapBudget phases k : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hcap
  have hlog : Real.log (N : ℝ) = 3 * (k : ℝ) * Real.log 2 := by
    simp only [N, X, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    ring
  calc
    (1 / 6 : ℝ) * (N : ℝ) * Real.log N = (N : ℝ) / 2 * ((k : ℝ) * Real.log 2) := by
      rw [hlog]
      ring
    _ ≤ ((N : ℝ) - cheapBudget phases k) * ((k : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
    _ ≤ height N - height 0 := hbudget N k

theorem not_small_log_height_of_budgets
    (phases : ℕ) (height : ℕ → ℝ)
    (hbudget : ∀ N k : ℕ,
      ((N : ℝ) - cheapBudget phases k) * ((k : ℝ) * Real.log 2) ≤ height N - height 0)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M,
      height N - height 0 ≤ ε * (N : ℝ) * Real.log N) : False := by
  obtain ⟨M, hM⟩ := hsmall (1 / 12) (by norm_num)
  let k := M + 4 * phases + 1
  let X : ℕ := 2 ^ k
  let N := X ^ 3
  have hnext : k + 1 ≤ X := add_one_le_two_pow k
  have hlarge : 4 * phases ≤ 2 ^ k := by
    change 4 * phases ≤ X
    dsimp [k] at hnext
    omega
  have hX : 1 ≤ X := by
    omega
  have hXN : X ≤ N := by
    have hone : 1 ≤ X ^ 2 := by
      have := Nat.pow_le_pow_left hX 2
      simpa using this
    calc
      X = X * 1 := by simp
      _ ≤ X * X ^ 2 := Nat.mul_le_mul_left _ hone
      _ = N := by simp [N, pow_succ, Nat.mul_comm]
  have hMN : M ≤ N := by
    dsimp [k] at hnext
    omega
  have hNbig : 1 < N := by
    dsimp [k] at hnext
    omega
  have hNR : (1 : ℝ) < N := by exact_mod_cast hNbig
  have hterm : 0 < (N : ℝ) * Real.log N :=
    mul_pos (by linarith) (Real.log_pos hNR)
  have hlo : (1 / 6 : ℝ) * (N : ℝ) * Real.log N ≤ height N - height 0 :=
    dyadic_growth_of_budgets phases height hbudget k hlarge
  have hhi := hM N hMN
  linarith

private theorem log_diff_ge_factorization_diff {m n p : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hdiv : m ∣ n) (hp : p.Prime) :
    ((n.factorization p - m.factorization p : ℕ) : ℝ) *
      Real.log (p : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
  obtain ⟨q, rfl⟩ := hdiv
  have hq : q ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hdiff : (m * q).factorization p - m.factorization p = q.factorization p := by
    simp [Nat.factorization_mul (ne_of_gt hm) hq, Finsupp.add_apply]
  have hpow : p ^ q.factorization p ∣ q :=
    (hp.pow_dvd_iff_le_factorization hq).2 le_rfl
  have hle : (p : ℝ) ^ q.factorization p ≤ (q : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpow
  have hlog : (q.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (q : ℝ) := by
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    simpa only [Real.log_pow] using Real.log_le_log (pow_pos hpR _) hle
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [hdiff, Nat.cast_mul, Real.log_mul hmR hqR]
  linarith

noncomputable def phaseLogHeight (B : ℕ → Phase → ℕ) (j : ℕ) : ℝ :=
  ∑ i, Real.log (B j i : ℝ)

theorem integer_log_height_budget
    (B : ℕ → Phase → ℕ)
    (hpositive : ∀ j i, 0 < B j i)
    (hclock : ∀ j i p, (B j i).factorization p + 1 ∣ (B (j + 1) i).factorization p + 1)
    (hstrict : ∀ j, ∃ site : Phase × ℕ, site.2.Prime ∧
      (B j site.1).factorization site.2 < (B (j + 1) site.1).factorization site.2)
    (N k : ℕ) :
    ((N : ℝ) - cheapBudget (Fintype.card Phase) k) * ((k : ℝ) * Real.log 2) ≤
      phaseLogHeight B N - phaseLogHeight B 0 := by
  classical
  choose site hsite using hstrict
  let clock : ℕ → Phase → ℕ → ℕ := fun j i p => (B j i).factorization p + 1
  let phase : ℕ → Phase := fun j => (site j).1
  let label : ℕ → ℕ := fun j => (site j).2
  have hmono (j : ℕ) (i : Phase) (p : ℕ) : clock j i p ≤ clock (j + 1) i p :=
    Nat.le_of_dvd (Nat.zero_lt_succ _) (hclock j i p)
  have hstep (j : ℕ) : oldClock clock phase label j < newClock clock phase label j :=
    Nat.succ_lt_succ (hsite j).2
  have hdouble (j : ℕ) :
      2 * oldClock clock phase label j ≤ newClock clock phase label j := by
    obtain ⟨d, hd⟩ := hclock j (phase j) (label j)
    change newClock clock phase label j = oldClock clock phase label j * d at hd
    have hd2 : 2 ≤ d := by
      by_contra! h
      have hstep' := hstep j
      have he : d = 0 ∨ d = 1 := by omega
      rcases he with hz | ho
      · rw [hz, Nat.mul_zero] at hd
        omega
      · rw [ho, Nat.mul_one] at hd
        omega
    calc
      2 * oldClock clock phase label j = oldClock clock phase label j * 2 := Nat.mul_comm _ _
      _ ≤ oldClock clock phase label j * d := Nat.mul_le_mul_left _ hd2
      _ = newClock clock phase label j := hd.symm
  have hdvd (j : ℕ) (i : Phase) : B j i ∣ B (j + 1) i := by
    apply (Nat.factorization_le_iff_dvd (ne_of_gt (hpositive j i))
      (ne_of_gt (hpositive (j + 1) i))).1
    intro p
    have hh := hmono j i p
    dsimp [clock] at hh
    omega
  have hlo (j : ℕ) (i : Phase) :
      Real.log (B j i : ℝ) ≤ Real.log (B (j + 1) i : ℝ) := by
    exact Real.log_le_log (by exact_mod_cast hpositive j i)
      (by exact_mod_cast Nat.le_of_dvd (hpositive (j + 1) i) (hdvd j i))
  have hcharge (j : ℕ) :
      ((newClock clock phase label j - oldClock clock phase label j : ℕ) : ℝ) *
          Real.log (label j) ≤ phaseLogHeight B (j + 1) - phaseLogHeight B j := by
    have hdiff : newClock clock phase label j - oldClock clock phase label j =
        (B (j + 1) (phase j)).factorization (label j) -
          (B j (phase j)).factorization (label j) := by
      dsimp [oldClock, newClock, clock]
      omega
    rw [hdiff]
    calc
      _ ≤ Real.log (B (j + 1) (phase j) : ℝ) - Real.log (B j (phase j) : ℝ) :=
        log_diff_ge_factorization_diff (hpositive j (phase j)) (hpositive (j + 1) (phase j))
          (hdvd j (phase j)) (hsite j).1
      _ ≤ ∑ i, (Real.log (B (j + 1) i : ℝ) - Real.log (B j i : ℝ)) :=
        Finset.single_le_sum (fun i _ => sub_nonneg.mpr (hlo j i)) (Finset.mem_univ _)
      _ = phaseLogHeight B (j + 1) - phaseLogHeight B j := by
        rw [Finset.sum_sub_distrib, phaseLogHeight, phaseLogHeight]
  exact log_height_budget clock phase label (phaseLogHeight B) hmono hstep hdouble
    (fun j => (hsite j).1.two_le) hcharge N k

theorem no_small_integer_promotion_system
    (B : ℕ → Phase → ℕ)
    (hpositive : ∀ j i, 0 < B j i)
    (hclock : ∀ j i p, (B j i).factorization p + 1 ∣ (B (j + 1) i).factorization p + 1)
    (hstrict : ∀ j, ∃ site : Phase × ℕ, site.2.Prime ∧
      (B j site.1).factorization site.2 < (B (j + 1) site.1).factorization site.2)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M,
      phaseLogHeight B N - phaseLogHeight B 0 ≤ ε * (N : ℝ) * Real.log N) : False :=
  not_small_log_height_of_budgets _ _
    (integer_log_height_budget B hpositive hclock hstrict) hsmall

private theorem sigma_le_of_dvd_transport {m n : ℕ}
    (hn : 0 < n) (hd : ArithmeticFunction.sigma 1 m ∣ n) :
    ArithmeticFunction.sigma 1 m ≤ n := Nat.le_of_dvd hn hd

private theorem sigma_at_least_self (n : ℕ) : n ≤ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private theorem sigma_strict_of_one_lt (n : ℕ) (hn : 1 < n) :
    n < ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hsum : 1 ≤ ∑ i ∈ n.properDivisors, i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le i)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  omega

theorem strict_site_of_synchronized_transport
    (b c : Phase → ℕ) (pred : Equiv.Perm Phase)
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (hnontrivial : ∃ i, 1 < b i)
    (hdvd : ∀ i, b i ∣ c i)
    (htransport : ∀ i, ArithmeticFunction.sigma 1 (b (pred i)) ∣ c i) :
    ∃ site : Phase × ℕ, site.2.Prime ∧
      (b site.1).factorization site.2 < (c site.1).factorization site.2 := by
  classical
  by_contra hnot
  have heq (i : Phase) : c i = b i := by
    have hrev : c i ∣ b i := by
      apply (Nat.factorization_le_iff_dvd (ne_of_gt (hc i)) (ne_of_gt (hb i))).1
      intro p
      by_cases hp : p.Prime
      · exact le_of_not_gt (fun h => hnot ⟨(i, p), hp, h⟩)
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
          Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.dvd_antisymm hrev (hdvd i)
  obtain ⟨i, hi⟩ := hnontrivial
  have hsigma_lt : (∑ x, b x) < ∑ x, ArithmeticFunction.sigma 1 (b x) := by
    exact Finset.sum_lt_sum (fun j _ => sigma_at_least_self (b j))
      ⟨i, Finset.mem_univ i, sigma_strict_of_one_lt (b i) hi⟩
  have hsum : (∑ x, ArithmeticFunction.sigma 1 (b (pred x))) ≤ ∑ x, b x := by
    apply Finset.sum_le_sum
    intro x _
    rw [← heq x]
    exact sigma_le_of_dvd_transport (hc x) (htransport x)
  have hperm : (∑ x, ArithmeticFunction.sigma 1 (b (pred x))) =
      ∑ x, ArithmeticFunction.sigma 1 (b x) :=
    Equiv.sum_comp pred (fun x : Phase => ArithmeticFunction.sigma 1 (b x))
  rw [hperm] at hsum
  exact (not_lt_of_ge hsum) hsigma_lt

theorem no_small_sigma_synchronized_system
    (B : ℕ → Phase → ℕ) (pred : Equiv.Perm Phase)
    (hpositive : ∀ j i, 0 < B j i)
    (hnontrivial : ∀ j, ∃ i, 1 < B j i)
    (hclock : ∀ j i p, (B j i).factorization p + 1 ∣ (B (j + 1) i).factorization p + 1)
    (htransport : ∀ j i, ArithmeticFunction.sigma 1 (B j (pred i)) ∣ B (j + 1) i)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M,
      phaseLogHeight B N - phaseLogHeight B 0 ≤ ε * (N : ℝ) * Real.log N) : False := by
  apply no_small_integer_promotion_system B hpositive hclock _ hsmall
  intro j
  have hdvd (i : Phase) : B j i ∣ B (j + 1) i := by
    apply (Nat.factorization_le_iff_dvd (ne_of_gt (hpositive j i))
      (ne_of_gt (hpositive (j + 1) i))).1
    intro p
    have h := Nat.le_of_dvd (Nat.zero_lt_succ _) (hclock j i p)
    omega
  exact strict_site_of_synchronized_transport (B j) (B (j + 1)) pred
    (hpositive j) (hpositive (j + 1)) (hnontrivial j) hdvd (htransport j)

end Solver6.SynchronizedPromotion

#check @Solver6.SynchronizedPromotion.cheap_count_le_budget
#print axioms Solver6.SynchronizedPromotion.cheap_count_le_budget
#check @Solver6.SynchronizedPromotion.log_height_budget
#print axioms Solver6.SynchronizedPromotion.log_height_budget
#check Solver6.SynchronizedPromotion.dyadic_growth_of_budgets
#print axioms Solver6.SynchronizedPromotion.dyadic_growth_of_budgets
#check Solver6.SynchronizedPromotion.not_small_log_height_of_budgets
#print axioms Solver6.SynchronizedPromotion.not_small_log_height_of_budgets
#check @Solver6.SynchronizedPromotion.integer_log_height_budget
#print axioms Solver6.SynchronizedPromotion.integer_log_height_budget
#check @Solver6.SynchronizedPromotion.no_small_integer_promotion_system
#print axioms Solver6.SynchronizedPromotion.no_small_integer_promotion_system
#check @Solver6.SynchronizedPromotion.strict_site_of_synchronized_transport
#print axioms Solver6.SynchronizedPromotion.strict_site_of_synchronized_transport
#check @Solver6.SynchronizedPromotion.no_small_sigma_synchronized_system
#print axioms Solver6.SynchronizedPromotion.no_small_sigma_synchronized_system
