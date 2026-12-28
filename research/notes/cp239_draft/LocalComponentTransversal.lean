import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open ArithmeticFunction
namespace Audit239

/-! Restricted-family transversal reconstruction for the local K-component transfer graph
of COMPONENTS.md §5. Standalone proof with no imports of prior cp238/cp239 proof modules. -/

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

private def TransferAdj (R a : ℕ) (x y : ℕ × ℕ) : Prop :=
  (x.1 < R ∧ y.1 = x.1 + 1 ∧ x.2.Prime ∧ y.2.Prime ∧
    x.2 ∣ (sigma 1)^[x.1] a ∧
    y.2 ∣ (sigma 1)^[y.1] a ∧
    y.2 ∣ sigma 1 (x.2 ^ (((sigma 1)^[x.1] a).factorization x.2))) ∨
  (y.1 < R ∧ x.1 = y.1 + 1 ∧ y.2.Prime ∧ x.2.Prime ∧
    y.2 ∣ (sigma 1)^[y.1] a ∧
    x.2 ∣ (sigma 1)^[x.1] a ∧
    x.2 ∣ sigma 1 (y.2 ^ (((sigma 1)^[y.1] a).factorization y.2)))

private def LocalComp (R K N a : ℕ) : Prop :=
  ∀ j : ℕ, j + R ≤ N →
    ∃ Reps : Finset (ℕ × ℕ), Reps.card ≤ K ∧
      ∀ t ≤ R, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[t] ((sigma 1)^[j] a) →
        ∃ u ∈ Reps, Relation.ReflTransGen (TransferAdj R ((sigma 1)^[j] a)) u (t, p)

private lemma LocalComp.shift {R K N a i k : ℕ} (h : LocalComp R K N a) (hi : i + k ≤ N) :
    LocalComp R K k ((sigma 1)^[i] a) := by
  intro j hj
  have hiter : (sigma 1)^[j] ((sigma 1)^[i] a) = (sigma 1)^[j + i] a :=
    (Function.iterate_add_apply (sigma 1) j i a).symm
  rw [hiter]
  exact h (j + i) (by omega)

private lemma sigma_prime_pow_dvd {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    sigma 1 (p ^ (m.factorization p)) ∣ sigma 1 m := by
  have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
  have hcop : Nat.Coprime (p ^ (m.factorization p)) (m / p ^ (m.factorization p)) :=
    (Nat.coprime_ordCompl hp hm).pow_left (m.factorization p)
  have hmul : p ^ (m.factorization p) * (m / p ^ (m.factorization p)) = m :=
    Nat.mul_div_cancel' hdvd
  refine ⟨sigma 1 (m / p ^ (m.factorization p)), ?_⟩
  rw [← (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop, hmul]

private lemma transferStep_forward_right {R d' r' t p q : ℕ}
    (hd : d' ≠ 0) (hr : r' ≠ 0) (ht : t < R)
    (hmul : ∀ k ≤ R, (sigma 1)^[k] (d' * r') = (sigma 1)^[k] d' * (sigma 1)^[k] r')
    (hcop : ∀ k ≤ R, Nat.Coprime ((sigma 1)^[k] d') ((sigma 1)^[k] r'))
    (hp : p.Prime)
    (hpr : p ∣ (sigma 1)^[t] r')
    (hqsig : q ∣ sigma 1 (p ^ (((sigma 1)^[t] (d' * r')).factorization p))) :
    q ∣ (sigma 1)^[t + 1] r' ∧
      q ∣ sigma 1 (p ^ (((sigma 1)^[t] r').factorization p)) := by
  have hdt_ne : (sigma 1)^[t] d' ≠ 0 := by have := nondecrease d' t; omega
  have hrt_ne : (sigma 1)^[t] r' ≠ 0 := by have := nondecrease r' t; omega
  have hnpd : ¬ p ∣ (sigma 1)^[t] d' := by
    intro hpd
    have h1 : p ∣ ((sigma 1)^[t] d').gcd ((sigma 1)^[t] r') := Nat.dvd_gcd hpd hpr
    rw [(hcop t (by omega)).gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hfac : ((sigma 1)^[t] (d' * r')).factorization p = ((sigma 1)^[t] r').factorization p := by
    rw [hmul t (by omega), Nat.factorization_mul hdt_ne hrt_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnpd, zero_add]
  rw [hfac] at hqsig
  refine ⟨?_, hqsig⟩
  rw [Function.iterate_succ_apply']
  exact hqsig.trans (sigma_prime_pow_dvd hp hrt_ne)

private lemma transferStep_split {R d' r' : ℕ} {x y : ℕ × ℕ}
    (hd : d' ≠ 0) (hr : r' ≠ 0)
    (hmul : ∀ k ≤ R, (sigma 1)^[k] (d' * r') = (sigma 1)^[k] d' * (sigma 1)^[k] r')
    (hcop : ∀ k ≤ R, Nat.Coprime ((sigma 1)^[k] d') ((sigma 1)^[k] r'))
    (hstep : x.1 < R ∧ y.1 = x.1 + 1 ∧ x.2.Prime ∧ y.2.Prime ∧
      x.2 ∣ (sigma 1)^[x.1] (d' * r') ∧
      y.2 ∣ (sigma 1)^[y.1] (d' * r') ∧
      y.2 ∣ sigma 1 (x.2 ^ (((sigma 1)^[x.1] (d' * r')).factorization x.2))) :
    (x.2 ∣ (sigma 1)^[x.1] r' ↔ y.2 ∣ (sigma 1)^[y.1] r') ∧
      (x.2 ∣ (sigma 1)^[x.1] r' →
        x.1 < R ∧ y.1 = x.1 + 1 ∧ x.2.Prime ∧ y.2.Prime ∧
        x.2 ∣ (sigma 1)^[x.1] r' ∧
        y.2 ∣ (sigma 1)^[y.1] r' ∧
        y.2 ∣ sigma 1 (x.2 ^ (((sigma 1)^[x.1] r').factorization x.2))) := by
  rcases hstep with ⟨ht, hy1, hxp, hyp, hx_dvd, _, hysig⟩
  have hfwd : x.2 ∣ (sigma 1)^[x.1] r' →
      y.2 ∣ (sigma 1)^[y.1] r' ∧ y.2 ∣ sigma 1 (x.2 ^ (((sigma 1)^[x.1] r').factorization x.2)) := by
    intro hxr
    rw [hy1]
    exact transferStep_forward_right hd hr ht hmul hcop hxp hxr hysig
  have hbwd : y.2 ∣ (sigma 1)^[y.1] r' → x.2 ∣ (sigma 1)^[x.1] r' := by
    intro hyr
    rw [hmul x.1 (by omega)] at hx_dvd
    rcases hxp.dvd_mul.mp hx_dvd with hxd | hxr
    · exfalso
      have hmul_sym : ∀ k ≤ R, (sigma 1)^[k] (r' * d') = (sigma 1)^[k] r' * (sigma 1)^[k] d' := by
        intro k hk
        rw [mul_comm r' d', hmul k hk, mul_comm]
      have hcop_sym : ∀ k ≤ R, Nat.Coprime ((sigma 1)^[k] r') ((sigma 1)^[k] d') :=
        fun k hk => (hcop k hk).symm
      have hysig' : y.2 ∣ sigma 1 (x.2 ^ (((sigma 1)^[x.1] (r' * d')).factorization x.2)) := by
        rwa [mul_comm r' d']
      have hyd : y.2 ∣ (sigma 1)^[x.1 + 1] d' :=
        (transferStep_forward_right hr hd ht hmul_sym hcop_sym hxp hxd hysig').1
      rw [← hy1] at hyd
      have h1 : y.2 ∣ ((sigma 1)^[y.1] d').gcd ((sigma 1)^[y.1] r') := Nat.dvd_gcd hyd hyr
      rw [(hcop y.1 (by omega)).gcd_eq_one] at h1
      exact hyp.not_dvd_one h1
    · exact hxr
  refine ⟨⟨fun h => (hfwd h).1, hbwd⟩, fun hxr => ?_⟩
  obtain ⟨hyr, hysig'⟩ := hfwd hxr
  exact ⟨ht, hy1, hxp, hyp, hxr, hyr, hysig'⟩

private lemma transferAdj_split {R d' r' : ℕ} {x y : ℕ × ℕ}
    (hd : d' ≠ 0) (hr : r' ≠ 0)
    (hmul : ∀ k ≤ R, (sigma 1)^[k] (d' * r') = (sigma 1)^[k] d' * (sigma 1)^[k] r')
    (hcop : ∀ k ≤ R, Nat.Coprime ((sigma 1)^[k] d') ((sigma 1)^[k] r'))
    (hadj : TransferAdj R (d' * r') x y) (hy : y.2 ∣ (sigma 1)^[y.1] r') :
    x.2 ∣ (sigma 1)^[x.1] r' ∧ TransferAdj R r' x y := by
  rcases hadj with hfwd | hbwd
  · obtain ⟨hiff, hstep'⟩ := transferStep_split hd hr hmul hcop hfwd
    have hx : x.2 ∣ (sigma 1)^[x.1] r' := hiff.mpr hy
    exact ⟨hx, Or.inl (hstep' hx)⟩
  · obtain ⟨hiff, hstep'⟩ := transferStep_split hd hr hmul hcop hbwd
    have hx : x.2 ∣ (sigma 1)^[x.1] r' := hiff.mp hy
    exact ⟨hx, Or.inr (hstep' hy)⟩

private lemma transferConn_split {R d' r' : ℕ} {u v : ℕ × ℕ}
    (hd : d' ≠ 0) (hr : r' ≠ 0)
    (hmul : ∀ k ≤ R, (sigma 1)^[k] (d' * r') = (sigma 1)^[k] d' * (sigma 1)^[k] r')
    (hcop : ∀ k ≤ R, Nat.Coprime ((sigma 1)^[k] d') ((sigma 1)^[k] r'))
    (hconn : Relation.ReflTransGen (TransferAdj R (d' * r')) u v)
    (hv : v.2 ∣ (sigma 1)^[v.1] r') :
    u.2 ∣ (sigma 1)^[u.1] r' ∧ Relation.ReflTransGen (TransferAdj R r') u v := by
  induction hconn with
  | refl => exact ⟨hv, Relation.ReflTransGen.refl⟩
  | tail _ hadj ih =>
    have ⟨hx, hadj'⟩ := transferAdj_split hd hr hmul hcop hadj hv
    have ⟨hu, hconn'⟩ := ih hx
    exact ⟨hu, hconn'.tail hadj'⟩

private lemma LocalComp.split {R K L d r : ℕ}
    (hd : d ≠ 0) (hr : r ≠ 0)
    (hmul : ∀ i ≤ L, (sigma 1)^[i] (d * r) = (sigma 1)^[i] d * (sigma 1)^[i] r)
    (hcop : ∀ i ≤ L, Nat.Coprime ((sigma 1)^[i] d) ((sigma 1)^[i] r))
    (hlc : LocalComp R K L (d * r)) :
    LocalComp R K L r := by
  intro j hj
  obtain ⟨Reps, hcard, hreach⟩ := hlc j hj
  have hjmul : (sigma 1)^[j] (d * r) = (sigma 1)^[j] d * (sigma 1)^[j] r := hmul j (by omega)
  rw [hjmul] at hreach
  have hmul' : ∀ k ≤ R, (sigma 1)^[k] ((sigma 1)^[j] d * (sigma 1)^[j] r) =
      (sigma 1)^[k] ((sigma 1)^[j] d) * (sigma 1)^[k] ((sigma 1)^[j] r) := by
    intro k hk
    rw [← hjmul, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
    exact hmul (k + j) (by omega)
  have hcop' : ∀ k ≤ R, Nat.Coprime ((sigma 1)^[k] ((sigma 1)^[j] d))
      ((sigma 1)^[k] ((sigma 1)^[j] r)) := by
    intro k hk
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact hcop (k + j) (by omega)
  have hd' : (sigma 1)^[j] d ≠ 0 := by have := nondecrease d j; omega
  have hr' : (sigma 1)^[j] r ≠ 0 := by have := nondecrease r j; omega
  refine ⟨Reps.filter (fun u => u.2 ∣ (sigma 1)^[u.1] ((sigma 1)^[j] r)),
    (Finset.card_filter_le _ _).trans hcard, ?_⟩
  intro t ht p hp hpr
  have hpa : p ∣ (sigma 1)^[t] ((sigma 1)^[j] d * (sigma 1)^[j] r) := by
    rw [hmul' t ht]
    exact dvd_mul_of_dvd_right hpr _
  obtain ⟨u, huReps, hconn⟩ := hreach t ht p hp hpa
  obtain ⟨hur, hconn'⟩ := transferConn_split hd' hr' hmul' hcop' hconn hpr
  exact ⟨u, Finset.mem_filter.mpr ⟨huReps, hur⟩, hconn'⟩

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

private def RestrictedHits (X b L R K : ℕ) (P : Finset ℕ) : Prop :=
  ∀ m : ℕ, 1 < m → (sigma 1)^[L] m ≤ X ^ b →
    (∀ i ≤ L, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[i] m → X < p) →
    LocalComp R K L m →
    ∃ i ≤ L, ∃ p ∈ P, p.Prime ∧ p ∣ (sigma 1)^[i] m

private lemma progress {X b L R K N d r : ℕ} {P : Finset ℕ} (hX : 2 ≤ X)
    (hit : RestrictedHits X b L R K P) (hg : Good X b N (d * r))
    (hlc : LocalComp R K N (d * r)) (ht : L ≤ N) (hr : 1 < r) :
    ∃ i ≤ L, (sigma 1)^[i] (d * r) = (sigma 1)^[i] d * (sigma 1)^[i] r ∧
      ∃ p ∈ choices b P ((sigma 1)^[i] d), p.Prime ∧ p ∣ (sigma 1)^[i] r := by
  by_contra h
  have aux_cop (i : ℕ) (hi : i ≤ L)
      (hu : (sigma 1)^[i] (d * r) = (sigma 1)^[i] d * (sigma 1)^[i] r) :
      Nat.Coprime ((sigma 1)^[i] d) ((sigma 1)^[i] r) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hc
    obtain ⟨p, hp, hgcd⟩ := Nat.exists_prime_and_dvd hc
    have hpd := hgcd.trans (Nat.gcd_dvd_left _ _)
    have hpr := hgcd.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨ha, hcap, hrough⟩ := hg i (by omega)
    have hdvd : (sigma 1)^[i] d ∣ (sigma 1)^[i] (d * r) := ⟨_, hu⟩
    have hb := (Finset.card_le_card (Nat.primeFactors_mono hdvd (by omega))).trans
      (prime_count hX ha hcap hrough)
    have hne : (sigma 1)^[i] d ≠ 0 := by
      intro hz
      rw [hu, hz, zero_mul] at ha
      omega
    apply h
    refine ⟨i, hi, hu, p, ?_, hp, hpr⟩
    rw [choices, if_pos hb]
    exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpd, hne⟩)
  have aux (i : ℕ) (hi : i ≤ L) :
      (sigma 1)^[i] (d * r) = (sigma 1)^[i] d * (sigma 1)^[i] r := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hu := ih (by omega)
      have hc := aux_cop i (by omega) hu
      rw [Function.iterate_succ_apply', hu,
        (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hcop : ∀ i ≤ L, Nat.Coprime ((sigma 1)^[i] d) ((sigma 1)^[i] r) :=
    fun i hi => aux_cop i hi (aux i hi)
  have hd_ne : d ≠ 0 := by
    have ha := (hg 0 (Nat.zero_le N)).1
    rw [Function.iterate_zero_apply] at ha
    intro hz; rw [hz, zero_mul] at ha; omega
  have hr_ne : r ≠ 0 := by omega
  have hlc_L : LocalComp R K L (d * r) := by
    simpa only [Function.iterate_zero_apply] using hlc.shift (show 0 + L ≤ N by omega)
  have hlc_r : LocalComp R K L r := LocalComp.split hd_ne hr_ne aux hcop hlc_L
  have hdvd (i : ℕ) (hi : i ≤ L) : (sigma 1)^[i] r ∣ (sigma 1)^[i] (d * r) := by
    rw [aux i hi]
    exact dvd_mul_left _ _
  have hl := hg L ht
  obtain ⟨i, hi, p, hp, hprime, hdiv⟩ := hit r hr
    ((Nat.le_of_dvd (by have := hl.1; omega) (hdvd L le_rfl)).trans hl.2.1)
    (fun i hi p hprime hdiv => (hg i (hi.trans ht)).2.2 p hprime (hdiv.trans (hdvd i hi)))
    hlc_r
  exact h ⟨i, hi, aux i hi, p, Finset.mem_union_left _ hp, hprime, hdiv⟩

private lemma reach {X b L R K : ℕ} {P : Finset ℕ} (hX : 2 ≤ X)
    (hit : RestrictedHits X b L R K P)
    (k N d r : ℕ) (hg : Good X b N (d * r)) (hlc : LocalComp R K N (d * r))
    (ht : k * L ≤ N) (hb : X ^ b ≤ d * X ^ k) :
    (sigma 1)^[N] (d * r) ∈ ends b L P k N d := by
  induction k generalizing N d r with
  | zero =>
    obtain ⟨ha, hcap, _⟩ := hg 0 (Nat.zero_le N)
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
    obtain ⟨i, hi, he, p, hp, hprime, hdiv⟩ := progress hX hit hg hlc (by omega) hr'
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩⟩
    have hgt := (hg i (by omega)).2.2 p hprime
      (hdiv.trans (by rw [he]; exact dvd_mul_left _ _))
    obtain ⟨r', hr'⟩ := hdiv
    rw [hr', ← mul_assoc] at he
    have hnext : Good X b (N - i) ((sigma 1)^[i] d * p * r') := by
      rw [← he]
      exact hg.shift (by omega)
    have hlc_next : LocalComp R K (N - i) ((sigma 1)^[i] d * p * r') := by
      rw [← he]
      exact hlc.shift (by omega)
    have hbudget : X ^ b ≤ (sigma 1)^[i] d * p * X ^ k := by
      rw [pow_succ', ← mul_assoc] at hb
      exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (nondecrease _ _) hgt.le))
    have hm := ih (N - i) _ _ hnext hlc_next (by omega) hbudget
    rw [← he, ← Function.iterate_add_apply, Nat.sub_add_cancel (show i ≤ N by omega)] at hm
    exact hm

/-- Independent frozen statement for the restricted-family local-component transversal theorem
of COMPONENTS.md §5. Uses only standard Mathlib primitives and no custom definitions. -/
theorem localComponentTransversalBound (X b L R K : ℕ) (hX : 2 ≤ X) (P : Finset ℕ)
    (hit : ∀ m : ℕ, 1 < m → (sigma 1)^[L] m ≤ X ^ b →
      (∀ i ≤ L, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[i] m → X < p) →
      (∀ j : ℕ, j + R ≤ L →
        ∃ Reps : Finset (ℕ × ℕ), Reps.card ≤ K ∧
          ∀ t ≤ R, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[t] ((sigma 1)^[j] m) →
            ∃ u ∈ Reps,
              Relation.ReflTransGen
                (fun x y : ℕ × ℕ =>
                  (x.1 < R ∧ y.1 = x.1 + 1 ∧ x.2.Prime ∧ y.2.Prime ∧
                    x.2 ∣ (sigma 1)^[x.1] ((sigma 1)^[j] m) ∧
                    y.2 ∣ (sigma 1)^[y.1] ((sigma 1)^[j] m) ∧
                    y.2 ∣ sigma 1 (x.2 ^ (((sigma 1)^[x.1] ((sigma 1)^[j] m)).factorization x.2))) ∨
                  (y.1 < R ∧ x.1 = y.1 + 1 ∧ y.2.Prime ∧ x.2.Prime ∧
                    y.2 ∣ (sigma 1)^[y.1] ((sigma 1)^[j] m) ∧
                    x.2 ∣ (sigma 1)^[x.1] ((sigma 1)^[j] m) ∧
                    x.2 ∣ sigma 1 (y.2 ^ (((sigma 1)^[y.1] ((sigma 1)^[j] m)).factorization y.2))))
                u (t, p)) →
      ∃ i ≤ L, ∃ p ∈ P, p.Prime ∧ p ∣ (sigma 1)^[i] m) :
    (∃ E : Finset ℕ, E.card ≤ (1 + (L + 1) * (P.card + b)) ^ b ∧
      ∀ m : ℕ, 1 < m → (sigma 1)^[b * L] m ≤ X ^ b →
      (∀ i ≤ b * L, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[i] m → X < p) →
      (∀ j : ℕ, j + R ≤ b * L →
        ∃ Reps : Finset (ℕ × ℕ), Reps.card ≤ K ∧
          ∀ t ≤ R, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[t] ((sigma 1)^[j] m) →
            ∃ u ∈ Reps,
              Relation.ReflTransGen
                (fun x y : ℕ × ℕ =>
                  (x.1 < R ∧ y.1 = x.1 + 1 ∧ x.2.Prime ∧ y.2.Prime ∧
                    x.2 ∣ (sigma 1)^[x.1] ((sigma 1)^[j] m) ∧
                    y.2 ∣ (sigma 1)^[y.1] ((sigma 1)^[j] m) ∧
                    y.2 ∣ sigma 1 (x.2 ^ (((sigma 1)^[x.1] ((sigma 1)^[j] m)).factorization x.2))) ∨
                  (y.1 < R ∧ x.1 = y.1 + 1 ∧ y.2.Prime ∧ x.2.Prime ∧
                    y.2 ∣ (sigma 1)^[y.1] ((sigma 1)^[j] m) ∧
                    x.2 ∣ (sigma 1)^[x.1] ((sigma 1)^[j] m) ∧
                    x.2 ∣ sigma 1 (y.2 ^ (((sigma 1)^[y.1] ((sigma 1)^[j] m)).factorization y.2))))
                u (t, p)) →
      (sigma 1)^[b * L] m ∈ E) ∧
    (∀ T n : ℕ, 1 < n → (sigma 1)^[T] n ≤ X ^ b →
      (∀ i ≤ T, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[i] n → X < p) →
      (∀ j : ℕ, j + R ≤ T →
        ∃ Reps : Finset (ℕ × ℕ), Reps.card ≤ K ∧
          ∀ t ≤ R, ∀ p : ℕ, p.Prime → p ∣ (sigma 1)^[t] ((sigma 1)^[j] n) →
            ∃ u ∈ Reps,
              Relation.ReflTransGen
                (fun x y : ℕ × ℕ =>
                  (x.1 < R ∧ y.1 = x.1 + 1 ∧ x.2.Prime ∧ y.2.Prime ∧
                    x.2 ∣ (sigma 1)^[x.1] ((sigma 1)^[j] n) ∧
                    y.2 ∣ (sigma 1)^[y.1] ((sigma 1)^[j] n) ∧
                    y.2 ∣ sigma 1 (x.2 ^ (((sigma 1)^[x.1] ((sigma 1)^[j] n)).factorization x.2))) ∨
                  (y.1 < R ∧ x.1 = y.1 + 1 ∧ y.2.Prime ∧ x.2.Prime ∧
                    y.2 ∣ (sigma 1)^[y.1] ((sigma 1)^[j] n) ∧
                    x.2 ∣ (sigma 1)^[x.1] ((sigma 1)^[j] n) ∧
                    x.2 ∣ sigma 1 (y.2 ^ (((sigma 1)^[y.1] ((sigma 1)^[j] n)).factorization y.2))))
                u (t, p)) →
      T + 1 ≤ b * L + (1 + (L + 1) * (P.card + b)) ^ b) := by
  have hends (m : ℕ) (hg : Good X b (b * L) m) (hlc : LocalComp R K (b * L) m) :
      (sigma 1)^[b * L] m ∈ ends b L P b (b * L) 1 := by
    simpa only [one_mul] using reach hX hit b (b * L) 1 m
      (by simpa only [one_mul] using hg)
      (by simpa only [one_mul] using hlc) le_rfl (by simp)
  refine ⟨⟨ends b L P b (b * L) 1, ends_card _ _ _ _ _ _, ?_⟩, ?_⟩
  · intro m hm hcap hr hlc
    exact hends m (good_of hm hcap hr) hlc
  · intro T n hn hcap hr hlc
    have hg := good_of hn hcap hr
    have hlc' : LocalComp R K T n := hlc
    let f := fun i : ℕ => (sigma 1)^[i + b * L] n
    have hmono : StrictMono f := fun _ _ h => increasing hn (Nat.add_lt_add_right h _)
    have hcnt : (Finset.range (T + 1 - b * L)).card ≤ (ends b L P b (b * L) 1).card := by
      refine Finset.card_le_card_of_injOn f ?_ hmono.injective.injOn
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hm := hends _ (hg.shift (show i + b * L ≤ T by omega))
        (hlc'.shift (show i + b * L ≤ T by omega))
      rw [← Function.iterate_add_apply, Nat.add_comm (b * L)] at hm
      exact hm
    rw [Finset.card_range] at hcnt
    have hle := hcnt.trans (ends_card b L P b (b * L) 1)
    omega

end Audit239
