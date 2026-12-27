module

public import Mathlib

@[expose] public section

/-!
# CP238 §2: Rough orbits, transfer words, reachability, and visit bounds

Formalizes Section 2 of `SUPERPOLYNOMIAL.md`:
- `RoughOrbit`: finite actual `σ`-orbit intervals with terms in `(1, X^b]` and all prime divisors `> X`.
- `OrderedWord` and `Realization`: prime-power transfer equations (1), even source exponents,
  exponent-sum bounds, slicing, and unlabelled equivalence (`WordEquiv`, `UnlabelledWord`).
- Connectivity and component decomposition (splitting a disconnected rough orbit/word into
  strictly smaller-width components).
- Reachability across `b` step-disjoint connected segments.
- Uniform prime-visit bound on a single orbit and greedy extraction of pairwise prime-disjoint windows.
-/

open ArithmeticFunction

namespace Research410.CP238

/-- Cyclotomic / geometric sum `1 + x + ... + x^e` over any semiring. -/
def U {R : Type*} [Semiring R] (e : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (e + 1), x ^ k

lemma U_prime_eq_sigma {p e : ℕ} (hp : p.Prime) :
    U e p = sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp, U]

lemma U_pos_nat (e p : ℕ) : 0 < U e p := by
  unfold U
  have h0 : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (Nat.succ_pos e)
  have h1 : 1 ≤ ∑ k ∈ Finset.range (e + 1), p ^ k := by
    simpa using Finset.single_le_sum (f := fun k => p ^ k) (fun _ _ => Nat.zero_le _) h0
  omega

lemma U_gt_one_of_pos {e p : ℕ} (he : 0 < e) (hp : 0 < p) : 1 < U e p := by
  unfold U
  have h0 : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => p ^ k) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsum
  simp only [pow_zero, pow_one] at hsum
  omega

lemma odd_U_iff_even {p e : ℕ} (hp : Odd p) : Odd (U e p) ↔ Even e := by
  induction e with
  | zero => simp [U]
  | succ e ih =>
    rw [U, Finset.sum_range_succ, ← U]
    have hpow : Odd (p ^ (e + 1)) := hp.pow
    constructor
    · intro h
      have hne : ¬ Odd (U e p) := by
        intro hodd
        have hev : Even (U e p + p ^ (e + 1)) := hodd.add_odd hpow
        exact (Nat.not_even_iff_odd.mpr h) hev
      have hne' : ¬ Even e := mt ih.mpr hne
      rw [Nat.not_even_iff_odd] at hne'
      exact hne'.add_one
    · intro hev
      have hodd_e : Odd e := by
        rw [Nat.even_add_one] at hev
        exact Nat.not_even_iff_odd.mp hev
      have hev_U : Even (U e p) := by
        rw [← Nat.not_odd_iff_even]
        intro hodd
        exact (Nat.not_even_iff_odd.mpr hodd_e) (ih.mp hodd)
      exact hev_U.add_odd hpow

lemma lt_sigma_one {n : ℕ} (hn : 1 < n) : n < sigma 1 n := by
  have hne : n ≠ 0 := by omega
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hne⟩
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hne⟩
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => d) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ n)] at hsum
  rw [sigma_one_apply]
  omega

lemma sigma_one_eq_prod_U {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, U (n.factorization p) p := by
  have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod]
  have hcop : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
      Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) := by
    intro p hp q hq hpq
    exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr fun h =>
      hpq ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mp h)).pow _ _
  have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
  rw [hsupp]
  rw [hmul.map_prod (fun p => p ^ n.factorization p) n.primeFactors hcop]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact (U_prime_eq_sigma (Nat.prime_of_mem_primeFactors hp)).symm

/-- A finite actual `σ`-orbit interval of `L` transitions, all terms in `(1, X^b]`
with every prime divisor strictly greater than `X`. -/
structure RoughOrbit (X b L : ℕ) where
  a : Fin (L + 1) → ℕ
  gt_one : ∀ t, 1 < a t
  le_cap : ∀ t, a t ≤ X ^ b
  rough : ∀ t p, p.Prime → p ∣ a t → X < p
  step : ∀ t : Fin L, a t.succ = sigma 1 (a t.castSucc)

namespace RoughOrbit

variable {X b L : ℕ}

lemma ne_zero (r : RoughOrbit X b L) (t : Fin (L + 1)) : r.a t ≠ 0 := by
  have := r.gt_one t; omega

lemma strictMono (r : RoughOrbit X b L) : StrictMono r.a := by
  refine Fin.strictMono_iff_lt_succ.mpr fun t => ?_
  rw [r.step t]
  exact lt_sigma_one (r.gt_one t.castSucc)

lemma gt_X (r : RoughOrbit X b L) (t : Fin (L + 1)) : X < r.a t := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by have := r.gt_one t; omega : r.a t ≠ 1)
  exact lt_of_lt_of_le (r.rough t p hp hpd) (Nat.le_of_dvd (by have := r.gt_one t; omega) hpd)

lemma odd_term (r : RoughOrbit X b L) (hX : 2 ≤ X) (t : Fin (L + 1)) : Odd (r.a t) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ r.a t := by omega
  have := r.rough t 2 Nat.prime_two h2
  omega

lemma primeFactors_nonempty (r : RoughOrbit X b L) (t : Fin (L + 1)) :
    (r.a t).primeFactors.Nonempty := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by have := r.gt_one t; omega : r.a t ≠ 1)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, r.ne_zero t⟩⟩

lemma sum_factorization_le (r : RoughOrbit X b L) (hX : 2 ≤ X) (t : Fin (L + 1)) :
    ∑ p ∈ (r.a t).primeFactors, (r.a t).factorization p ≤ b := by
  have hpow : X ^ (∑ p ∈ (r.a t).primeFactors, (r.a t).factorization p) ≤ r.a t := by
    rw [← Finset.prod_pow_eq_pow_sum]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (r.ne_zero t), Finsupp.prod,
      Nat.support_factorization]
    refine Finset.prod_le_prod fun p hp => ?_
    have hgt : X < p := r.rough t p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact Nat.pow_le_pow_left hgt.le _
  have hle : X ^ (∑ p ∈ (r.a t).primeFactors, (r.a t).factorization p) ≤ X ^ b :=
    le_trans hpow (r.le_cap t)
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < X)).mp hle

lemma card_primeFactors_le (r : RoughOrbit X b L) (hX : 2 ≤ X) (t : Fin (L + 1)) :
    (r.a t).primeFactors.card ≤ b := by
  calc
    (r.a t).primeFactors.card = ∑ _p ∈ (r.a t).primeFactors, 1 := by simp
    _ ≤ ∑ p ∈ (r.a t).primeFactors, (r.a t).factorization p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpos : 0 < (r.a t).factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization (r.a t) ▸ hp))
      omega
    _ ≤ b := r.sum_factorization_le hX t

lemma even_factorization (r : RoughOrbit X b L) (hX : 2 ≤ X) (t : Fin L) {p : ℕ}
    (hp : p ∈ (r.a t.castSucc).primeFactors) : Even ((r.a t.castSucc).factorization p) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_gt : X < p := r.rough t.castSucc p hp_prime (Nat.dvd_of_mem_primeFactors hp)
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have hodd_next : Odd (r.a t.succ) := r.odd_term hX t.succ
  rw [r.step t, sigma_one_eq_prod_U (r.ne_zero t.castSucc)] at hodd_next
  have hdiv : U ((r.a t.castSucc).factorization p) p ∣
      ∏ q ∈ (r.a t.castSucc).primeFactors, U ((r.a t.castSucc).factorization q) q :=
    Finset.dvd_prod_of_mem _ hp
  have hodd_U : Odd (U ((r.a t.castSucc).factorization p) p) := by
    obtain ⟨k, hk⟩ := hdiv
    rw [hk] at hodd_next
    exact (Nat.odd_mul.mp hodd_next).1
  exact (odd_U_iff_even hp_odd).mp hodd_U

/-- Slice a rough orbit to the subinterval `[t₁, t₂]`. -/
def slice (r : RoughOrbit X b L) (t₁ t₂ : ℕ) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ L) :
    RoughOrbit X b (t₂ - t₁) where
  a i := r.a ⟨t₁ + i.1, by omega⟩
  gt_one i := r.gt_one _
  le_cap i := r.le_cap _
  rough i := r.rough _
  step i := by
    have h := r.step ⟨t₁ + i.1, by omega⟩
    simpa [Fin.succ, Fin.castSucc, Nat.add_assoc] using h

/-- Construct a rough orbit of length `X - 1` from a failure of the `Window` property. -/
def ofNotWindow {B X m : ℕ} (hX : 2 ≤ X) (hm : 1 < m)
    (hcap : (sigma 1)^[X] m ≤ X ^ B)
    (hrough : ∀ i < X, ∀ p, p.Prime → p ∣ (sigma 1)^[i] m → X < p) :
    RoughOrbit X (max B 2) (X - 1) := by
  have grow : ∀ i : ℕ, 1 < (sigma 1)^[i] m ∧ (sigma 1)^[i] m ≤ (sigma 1)^[i + 1] m := by
    intro i
    induction i with
    | zero =>
      refine ⟨hm, ?_⟩
      simpa using (lt_sigma_one hm).le
    | succ i ih =>
      have h1 : 1 < (sigma 1)^[i + 1] m := lt_of_lt_of_le ih.1 ih.2
      refine ⟨h1, ?_⟩
      rw [Function.iterate_succ_apply' (sigma 1) (i + 1) m]
      exact (lt_sigma_one h1).le
  have hmono : Monotone (fun i => (sigma 1)^[i] m) := monotone_nat_of_le_succ fun i => (grow i).2
  refine
    { a := fun t => (sigma 1)^[t.1] m
      gt_one := fun t => (grow t.1).1
      le_cap := fun t => by
        have ht : t.1 ≤ X := by omega
        calc
          (sigma 1)^[t.1] m ≤ (sigma 1)^[X] m := hmono ht
          _ ≤ X ^ B := hcap
          _ ≤ X ^ max B 2 := Nat.pow_le_pow_right (by omega) (le_max_left B 2)
      rough := fun t p hp hpd => hrough t.1 (by omega) p hp hpd
      step := fun t => by
        change (sigma 1)^[t.1 + 1] m = sigma 1 ((sigma 1)^[t.1] m)
        exact Function.iterate_succ_apply' (sigma 1) t.1 m }

end RoughOrbit

/-- An ordered transfer word of length `L` and height parameter `b`. -/
structure OrderedWord (b L : ℕ) where
  w : Fin (L + 1) → ℕ
  w_pos : ∀ t, 0 < w t
  w_le : ∀ t, w t ≤ b
  e : ∀ t, Fin (w t) → ℕ
  e_pos : ∀ t i, 0 < e t i
  e_sum_le : ∀ t, ∑ i, e t i ≤ b
  e_even : ∀ (t : Fin L) i, Even (e t.castSucc i)
  m : ∀ (t : Fin L), Fin (w t.castSucc) → Fin (w t.succ) → ℕ
  row_nonempty : ∀ (t : Fin L) i, ∃ j, 0 < m t i j
  col_sum : ∀ (t : Fin L) j, ∑ i, m t i j = e t.succ j

namespace OrderedWord

variable {b L : ℕ}

/-- Maximum width (number of distinct primes at a date) of an ordered word. -/
def width (W : OrderedWord b L) : ℕ :=
  Finset.univ.sup W.w

lemma w_le_width (W : OrderedWord b L) (t : Fin (L + 1)) : W.w t ≤ W.width :=
  Finset.le_sup (f := W.w) (Finset.mem_univ t)

lemma width_le (W : OrderedWord b L) : W.width ≤ b :=
  Finset.sup_le fun t _ => W.w_le t

lemma col_nonempty (W : OrderedWord b L) (t : Fin L) (j : Fin (W.w t.succ)) :
    ∃ i, 0 < W.m t i j := by
  by_contra h
  push Not at h
  have hzero : ∀ i, W.m t i j = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
  have hsum := W.col_sum t j
  simp [hzero] at hsum
  have := W.e_pos t.succ j
  omega

lemma m_le (W : OrderedWord b L) (t : Fin L) (i : Fin (W.w t.castSucc)) (j : Fin (W.w t.succ)) :
    W.m t i j ≤ b := by
  calc
    W.m t i j ≤ ∑ i', W.m t i' j :=
      Finset.single_le_sum (f := fun i' => W.m t i' j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = W.e t.succ j := W.col_sum t j
    _ ≤ ∑ j', W.e t.succ j' :=
      Finset.single_le_sum (f := fun j' => W.e t.succ j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ b := W.e_sum_le t.succ

lemma row_sum_le (W : OrderedWord b L) (t : Fin L) (i : Fin (W.w t.castSucc)) :
    ∑ j, W.m t i j ≤ b := by
  calc
    ∑ j, W.m t i j ≤ ∑ j, ∑ i', W.m t i' j :=
      Finset.sum_le_sum fun j _ =>
        Finset.single_le_sum (f := fun i' => W.m t i' j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = ∑ j, W.e t.succ j := Finset.sum_congr rfl fun j _ => W.col_sum t j
    _ ≤ b := W.e_sum_le t.succ

/-- Vertices of the layered transfer graph of `W`. -/
abbrev Vertex (W : OrderedWord b L) := Σ t : Fin (L + 1), Fin (W.w t)

/-- Forward directed adjacency in `W`. -/
def FwdAdj (W : OrderedWord b L) (u v : W.Vertex) : Prop :=
  ∃ (t : Fin L) (i : Fin (W.w t.castSucc)) (j : Fin (W.w t.succ)),
    u = ⟨t.castSucc, i⟩ ∧ v = ⟨t.succ, j⟩ ∧ 0 < W.m t i j

/-- Undirected adjacency in `W`. -/
def Adj (W : OrderedWord b L) (u v : W.Vertex) : Prop :=
  W.FwdAdj u v ∨ W.FwdAdj v u

/-- Forward reachability along positive transfer edges. -/
def Reaches (W : OrderedWord b L) : W.Vertex → W.Vertex → Prop :=
  Relation.ReflTransGen W.FwdAdj

/-- Undirected connectivity relation on vertices of `W`. -/
def ConnectedRel (W : OrderedWord b L) : W.Vertex → W.Vertex → Prop :=
  Relation.ReflTransGen W.Adj

/-- `W` is connected if its undirected layered transfer graph is connected. -/
def IsConnected (W : OrderedWord b L) : Prop :=
  ∀ u v : W.Vertex, W.ConnectedRel u v

lemma adj_symm (W : OrderedWord b L) {u v : W.Vertex} (h : W.Adj u v) : W.Adj v u :=
  h.symm

lemma connectedRel_symm (W : OrderedWord b L) {u v : W.Vertex} (h : W.ConnectedRel u v) :
    W.ConnectedRel v u := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact .trans (.single (W.adj_symm hab)) ih

/-- Slice an ordered word to the contiguous subinterval `[t₁, t₂]`. -/
def slice (W : OrderedWord b L) (t₁ t₂ : ℕ) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ L) :
    OrderedWord b (t₂ - t₁) where
  w i := W.w ⟨t₁ + i.1, by omega⟩
  w_pos i := W.w_pos _
  w_le i := W.w_le _
  e i := W.e ⟨t₁ + i.1, by omega⟩
  e_pos i := W.e_pos _
  e_sum_le i := W.e_sum_le _
  e_even i := W.e_even ⟨t₁ + i.1, by omega⟩
  m i := W.m ⟨t₁ + i.1, by omega⟩
  row_nonempty i := W.row_nonempty ⟨t₁ + i.1, by omega⟩
  col_sum i := W.col_sum ⟨t₁ + i.1, by omega⟩

lemma slice_width_le (W : OrderedWord b L) (t₁ t₂ : ℕ) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ L) :
    (W.slice t₁ t₂ h₁₂ h₂).width ≤ W.width := by
  refine Finset.sup_le fun i _ => ?_
  exact W.w_le_width ⟨t₁ + i.1, by omega⟩

/-- Every connected component (equivalence class under `ConnectedRel`) meets every date. -/
lemma exists_connected_at_date (W : OrderedWord b L) (u : W.Vertex) (t : Fin (L + 1)) :
    ∃ i : Fin (W.w t), W.ConnectedRel u ⟨t, i⟩ := by
  have cast_exists : ∀ {t₁ t₂ : Fin (L + 1)}, t₁ = t₂ →
      (∃ i : Fin (W.w t₁), W.ConnectedRel u ⟨t₁, i⟩) →
      (∃ i : Fin (W.w t₂), W.ConnectedRel u ⟨t₂, i⟩) := by
    rintro t₁ _ rfl h; exact h
  have step_right : ∀ (k : Fin L) (i : Fin (W.w k.castSucc)),
      ∃ j : Fin (W.w k.succ), W.ConnectedRel ⟨k.castSucc, i⟩ ⟨k.succ, j⟩ := fun k i => by
    obtain ⟨j, hj⟩ := W.row_nonempty k i
    exact ⟨j, .single (.inl ⟨k, i, j, rfl, rfl, hj⟩)⟩
  have step_left : ∀ (k : Fin L) (j : Fin (W.w k.succ)),
      ∃ i : Fin (W.w k.castSucc), W.ConnectedRel ⟨k.succ, j⟩ ⟨k.castSucc, i⟩ := fun k j => by
    obtain ⟨i, hi⟩ := W.col_nonempty k j
    exact ⟨i, .single (.inr ⟨k, i, j, rfl, rfl, hi⟩)⟩
  have move_right : ∀ (d : ℕ) (s : Fin (L + 1)) (h : s.1 + d ≤ L),
      (∃ i : Fin (W.w s), W.ConnectedRel u ⟨s, i⟩) →
      ∃ j : Fin (W.w ⟨s.1 + d, by omega⟩), W.ConnectedRel u ⟨⟨s.1 + d, by omega⟩, j⟩ := by
    intro d
    induction d with
    | zero => intro s _ h; exact cast_exists (by ext; simp) h
    | succ d ih =>
      intro s h hu
      obtain ⟨j, hj⟩ := ih s (by omega) hu
      let k : Fin L := ⟨s.1 + d, by omega⟩
      have hk_cast : (⟨s.1 + d, by omega⟩ : Fin (L + 1)) = k.castSucc := by ext; simp [k]
      have hk_succ : k.succ = ⟨s.1 + (d + 1), by omega⟩ := by ext; simp [k]; omega
      obtain ⟨j', hj'⟩ := cast_exists hk_cast ⟨j, hj⟩
      obtain ⟨j'', hj''⟩ := step_right k j'
      exact cast_exists hk_succ ⟨j'', hj'.trans hj''⟩
  have move_left : ∀ (d : ℕ) (s : Fin (L + 1)) (h : d ≤ s.1),
      (∃ i : Fin (W.w s), W.ConnectedRel u ⟨s, i⟩) →
      ∃ j : Fin (W.w ⟨s.1 - d, by omega⟩), W.ConnectedRel u ⟨⟨s.1 - d, by omega⟩, j⟩ := by
    intro d
    induction d with
    | zero => intro s _ h; exact cast_exists (by ext; simp) h
    | succ d ih =>
      intro s h hu
      obtain ⟨j, hj⟩ := ih s (by omega) hu
      let k : Fin L := ⟨s.1 - d - 1, by omega⟩
      have hk_succ : (⟨s.1 - d, by omega⟩ : Fin (L + 1)) = k.succ := by ext; simp [k]; omega
      have hk_cast : k.castSucc = ⟨s.1 - (d + 1), by omega⟩ := by ext; simp [k]; omega
      obtain ⟨j', hj'⟩ := cast_exists hk_succ ⟨j, hj⟩
      obtain ⟨i', hi'⟩ := step_left k j'
      exact cast_exists hk_cast ⟨i', hj'.trans hi'⟩
  rcases u with ⟨s, i⟩
  by_cases hle : s.1 ≤ t.1
  · exact cast_exists (by ext; simp; omega)
      (move_right (t.1 - s.1) s (by omega) ⟨i, .refl⟩)
  · exact cast_exists (by ext; simp; omega)
      (move_left (s.1 - t.1) s (by omega) ⟨i, .refl⟩)

/-- Isomorphism of ordered words via per-date permutations. -/
structure WordIso (W₁ W₂ : OrderedWord b L) where
  perm : ∀ t : Fin (L + 1), Fin (W₁.w t) ≃ Fin (W₂.w t)
  e_eq : ∀ t i, W₂.e t (perm t i) = W₁.e t i
  m_eq : ∀ (t : Fin L) i j, W₂.m t (perm t.castSucc i) (perm t.succ j) = W₁.m t i j

/-- Equivalence of ordered words up to per-date relabelling. -/
def WordEquiv (W₁ W₂ : OrderedWord b L) : Prop :=
  Nonempty (WordIso W₁ W₂)

def wordSetoid (b L : ℕ) : Setoid (OrderedWord b L) where
  r := WordEquiv
  iseqv :=
    { refl := fun W => ⟨⟨fun _ => Equiv.refl _, fun _ _ => rfl, fun _ _ _ => rfl⟩⟩
      symm := fun ⟨φ⟩ => ⟨⟨fun t => (φ.perm t).symm,
        fun t i => by
          have := φ.e_eq t ((φ.perm t).symm i)
          simpa using this.symm,
        fun t i j => by
          have := φ.m_eq t ((φ.perm t.castSucc).symm i) ((φ.perm t.succ).symm j)
          simpa using this.symm⟩⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ => ⟨⟨fun t => (φ.perm t).trans (ψ.perm t),
        fun t i => by simp [ψ.e_eq, φ.e_eq],
        fun t i j => by simp [ψ.m_eq, φ.m_eq]⟩⟩ }

/-- Unlabelled transfer words of length `L` and height parameter `b`. -/
abbrev UnlabelledWord (b L : ℕ) := Quotient (wordSetoid b L)

lemma wordIso_width {W₁ W₂ : OrderedWord b L} (φ : WordIso W₁ W₂) :
    W₁.width = W₂.width := by
  have hw : W₁.w = W₂.w := funext fun t => by
    have h := Fintype.card_congr (φ.perm t)
    simpa using h
  simp [width, hw]

lemma wordIso_isConnected {W₁ W₂ : OrderedWord b L} (φ : WordIso W₁ W₂) :
    W₁.IsConnected ↔ W₂.IsConnected := by
  have fwd : ∀ (W₁ W₂ : OrderedWord b L) (φ : WordIso W₁ W₂), W₁.IsConnected → W₂.IsConnected := by
    intro W₁ W₂ φ h₁ u v
    let inv (x : W₂.Vertex) : W₁.Vertex := ⟨x.1, (φ.perm x.1).symm x.2⟩
    have hrel := h₁ (inv u) (inv v)
    have map_adj : ∀ {a c : W₁.Vertex}, W₁.Adj a c →
        W₂.Adj ⟨a.1, φ.perm a.1 a.2⟩ ⟨c.1, φ.perm c.1 c.2⟩ := by
      intro a c h
      rcases h with ⟨t, i, j, rfl, rfl, hij⟩ | ⟨t, i, j, rfl, rfl, hij⟩
      · left; refine ⟨t, φ.perm t.castSucc i, φ.perm t.succ j, rfl, rfl, ?_⟩
        rwa [φ.m_eq]
      · right; refine ⟨t, φ.perm t.castSucc i, φ.perm t.succ j, rfl, rfl, ?_⟩
        rwa [φ.m_eq]
    have hmap : ∀ {a c : W₁.Vertex}, W₁.ConnectedRel a c →
        W₂.ConnectedRel ⟨a.1, φ.perm a.1 a.2⟩ ⟨c.1, φ.perm c.1 c.2⟩ := by
      intro a c h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (map_adj hstep)
    have hres := hmap hrel
    simpa [inv] using hres
  exact ⟨fwd W₁ W₂ φ, fwd W₂ W₁ ⟨fun t => (φ.perm t).symm,
    fun t i => by simpa using (φ.e_eq t ((φ.perm t).symm i)).symm,
    fun t i j => by simpa using (φ.m_eq t ((φ.perm t.castSucc).symm i) ((φ.perm t.succ).symm j)).symm⟩⟩

/-- `OrderedWord b L` is finite for every `b, L`. -/
instance finite_orderedWord (b L : ℕ) : Finite (OrderedWord b L) := by
  let encode (W : OrderedWord b L) :
      (Fin (L + 1) → Fin (b + 1)) ×
      (Fin (L + 1) → Fin b → Fin (b + 1)) ×
      (Fin L → Fin b → Fin b → Fin (b + 1)) :=
    (fun t => ⟨W.w t, Nat.lt_succ_of_le (W.w_le t)⟩,
     fun t i => if h : i.1 < W.w t then
       ⟨W.e t ⟨i.1, h⟩, Nat.lt_succ_of_le (le_trans
         (Finset.single_le_sum (f := W.e t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i.1, h⟩ : Fin (W.w t))))
         (W.e_sum_le t))⟩ else 0,
     fun t i j => if h : i.1 < W.w t.castSucc ∧ j.1 < W.w t.succ then
       ⟨W.m t ⟨i.1, h.1⟩ ⟨j.1, h.2⟩, Nat.lt_succ_of_le (W.m_le t ⟨i.1, h.1⟩ ⟨j.1, h.2⟩)⟩ else 0)
  refine Finite.of_injective encode ?_
  intro W₁ W₂ heq
  have hw : W₁.w = W₂.w := by
    funext t
    have := congrArg (fun x => (x.1 t).1) heq
    simpa [encode] using this
  cases W₁; cases W₂
  dsimp only at hw
  subst hw
  congr 1
  · funext t i
    have hi : i.1 < b := lt_of_lt_of_le i.2 (by exact ‹∀ t, _ ≤ b› t)
    have := congrArg (fun x => (x.2.1 t ⟨i.1, hi⟩).1) heq
    simpa [encode, i.2] using this
  · funext t i j
    have hi : i.1 < b := lt_of_lt_of_le i.2 (by exact ‹∀ t, _ ≤ b› t.castSucc)
    have hj : j.1 < b := lt_of_lt_of_le j.2 (by exact ‹∀ t, _ ≤ b› t.succ)
    have := congrArg (fun x => (x.2.2 t ⟨i.1, hi⟩ ⟨j.1, hj⟩).1) heq
    simpa [encode, i.2, j.2] using this

instance finite_unlabelledWord (b L : ℕ) : Finite (UnlabelledWord b L) :=
  Quotient.finite (wordSetoid b L)

end OrderedWord

/-- A rough realization of an ordered word `W` with threshold `X` and height exponent `b`. -/
structure Realization (X b L : ℕ) (W : OrderedWord b L) where
  P : ∀ t : Fin (L + 1), Fin (W.w t) → ℕ
  prime : ∀ t i, (P t i).Prime
  gt_X : ∀ t i, X < P t i
  inj : ∀ t, Function.Injective (P t)
  cap : ∀ t, ∏ i, P t i ^ W.e t i ≤ X ^ b
  eq_transfer : ∀ (t : Fin L) i,
    U (W.e t.castSucc i) (P t.castSucc i) = ∏ j, P t.succ j ^ W.m t i j

namespace Realization

variable {X b L : ℕ} {W : OrderedWord b L}

/-- The numeric term at date `t` of a realization. -/
def term (s : Realization X b L W) (t : Fin (L + 1)) : ℕ :=
  ∏ i, s.P t i ^ W.e t i

/-- Convert a realization back to a `RoughOrbit`. -/
def toRoughOrbit (s : Realization X b L W) : RoughOrbit X b L where
  a := s.term
  gt_one t := by
    unfold term
    let i0 : Fin (W.w t) := ⟨0, W.w_pos t⟩
    have h1 : 1 < s.P t i0 ^ W.e t i0 :=
      one_lt_pow₀ (s.prime t i0).one_lt (W.e_pos t i0).ne'
    have h2 : s.P t i0 ^ W.e t i0 ≤ ∏ i, s.P t i ^ W.e t i :=
      Finset.single_le_prod (fun i _ => Nat.one_le_pow _ _ (s.prime t i).pos) (Finset.mem_univ i0)
    omega
  le_cap := s.cap
  rough t p hp hpd := by
    unfold term at hpd
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
    have hdiv := hp.dvd_of_dvd_pow hi
    have heq := (Nat.prime_dvd_prime_iff_eq hp (s.prime t i)).mp hdiv
    rw [heq]
    exact s.gt_X t i
  step t := by
    unfold term
    have hcop : ∀ i ∈ Finset.univ, ∀ i' ∈ Finset.univ, i ≠ i' →
        Nat.Coprime (s.P t.castSucc i ^ W.e t.castSucc i)
          (s.P t.castSucc i' ^ W.e t.castSucc i') := by
      intro i _ i' _ hii'
      exact ((s.prime t.castSucc i).coprime_iff_not_dvd.mpr fun h =>
        hii' (s.inj t.castSucc ((Nat.prime_dvd_prime_iff_eq (s.prime t.castSucc i)
          (s.prime t.castSucc i')).mp h))).pow _ _
    rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_prod _ _ hcop]
    calc
      ∏ j, s.P t.succ j ^ W.e t.succ j
          = ∏ j, s.P t.succ j ^ (∑ i, W.m t i j) := by
            refine Finset.prod_congr rfl fun j _ => by rw [W.col_sum t j]
      _ = ∏ j, ∏ i, s.P t.succ j ^ W.m t i j := by
            refine Finset.prod_congr rfl fun j _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ = ∏ i, ∏ j, s.P t.succ j ^ W.m t i j := Finset.prod_comm
      _ = ∏ i, U (W.e t.castSucc i) (s.P t.castSucc i) := by
            refine Finset.prod_congr rfl fun i _ => (s.eq_transfer t i).symm
      _ = ∏ i, sigma 1 (s.P t.castSucc i ^ W.e t.castSucc i) := by
            refine Finset.prod_congr rfl fun i _ => U_prime_eq_sigma (s.prime t.castSucc i)

/-- Slice a realization to `[t₁, t₂]`. -/
def slice (s : Realization X b L W) (t₁ t₂ : ℕ) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ L) :
    Realization X b (t₂ - t₁) (W.slice t₁ t₂ h₁₂ h₂) where
  P i := s.P ⟨t₁ + i.1, by omega⟩
  prime i := s.prime _
  gt_X i := s.gt_X _
  inj i := s.inj _
  cap i := s.cap _
  eq_transfer i := s.eq_transfer ⟨t₁ + i.1, by omega⟩

/-- Transport a realization along a `WordIso`. -/
def transport {W₁ W₂ : OrderedWord b L} (φ : W₁.WordIso W₂) (s : Realization X b L W₁) :
    Realization X b L W₂ where
  P t j := s.P t ((φ.perm t).symm j)
  prime t j := s.prime t _
  gt_X t j := s.gt_X t _
  inj t := (s.inj t).comp (φ.perm t).symm.injective
  cap t := by
    have hprod : ∏ j, s.P t ((φ.perm t).symm j) ^ W₂.e t j = ∏ i, s.P t i ^ W₁.e t i := by
      refine Finset.prod_equiv (φ.perm t).symm (by simp) fun j _ => ?_
      have he := φ.e_eq t ((φ.perm t).symm j)
      simpa using congrArg (s.P t ((φ.perm t).symm j) ^ ·) he
    rw [hprod]
    exact s.cap t
  eq_transfer t i := by
    have he := φ.e_eq t.castSucc ((φ.perm t.castSucc).symm i)
    simp only [Equiv.apply_symm_apply] at he
    rw [he, s.eq_transfer t ((φ.perm t.castSucc).symm i)]
    refine (Finset.prod_equiv (φ.perm t.succ).symm (by simp) fun j _ => ?_).symm
    have hm := φ.m_eq t ((φ.perm t.castSucc).symm i) ((φ.perm t.succ).symm j)
    simp only [Equiv.apply_symm_apply] at hm
    rw [hm]

/-- Set of all primes occurring at any date of the realization. -/
def primeSet (s : Realization X b L W) : Finset ℕ :=
  Finset.univ.biUnion fun t => Finset.univ.image (s.P t)

lemma card_primeSet_le (s : Realization X b L W) :
    s.primeSet.card ≤ b * (L + 1) := by
  calc
    s.primeSet.card ≤ ∑ t : Fin (L + 1), (Finset.univ.image (s.P t)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin (L + 1), b := by
      refine Finset.sum_le_sum fun t _ => ?_
      exact le_trans Finset.card_image_le (by simpa using W.w_le t)
    _ = (L + 1) * b := by simp
    _ = b * (L + 1) := Nat.mul_comm _ _

lemma mem_primeSet_iff (s : Realization X b L W) (p : ℕ) :
    p ∈ s.primeSet ↔ ∃ t i, s.P t i = p := by
  simp [primeSet]

lemma transport_primeSet {W₁ W₂ : OrderedWord b L} (φ : W₁.WordIso W₂)
    (s : Realization X b L W₁) : (s.transport φ).primeSet = s.primeSet := by
  ext p
  simp only [mem_primeSet_iff, transport]
  constructor
  · rintro ⟨t, j, rfl⟩; exact ⟨t, (φ.perm t).symm j, rfl⟩
  · rintro ⟨t, i, rfl⟩; exact ⟨t, φ.perm t i, by simp⟩

end Realization

/-- Canonical `OrderedWord` of a `RoughOrbit` (transparent data fields for fast reduction). -/
noncomputable def RoughOrbit.toOrderedWord {X b L : ℕ} (hX : 2 ≤ X)
    (r : RoughOrbit X b L) : OrderedWord b L where
  w t := (r.a t).primeFactors.card
  w_pos t := (r.primeFactors_nonempty t).card_pos
  w_le t := r.card_primeFactors_le hX t
  e t i := (r.a t).factorization ((r.a t).primeFactors.orderEmbOfFin rfl i)
  e_pos t i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
    rw [Nat.support_factorization]
    exact Finset.orderEmbOfFin_mem (r.a t).primeFactors rfl i))
  e_sum_le t := by
    let emb := (r.a t).primeFactors.orderEmbOfFin rfl
    have heq : ∑ i : Fin (r.a t).primeFactors.card, (r.a t).factorization (emb i) =
        ∑ p ∈ (r.a t).primeFactors, (r.a t).factorization p := by
      refine Finset.sum_bij (fun i _ => emb i)
        (fun i _ => Finset.orderEmbOfFin_mem _ rfl i)
        (fun i₁ _ i₂ _ h => emb.injective h) ?_ (fun _ _ => rfl)
      intro p hp
      have : p ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hp
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, Finset.mem_univ i, rfl⟩
    rw [heq]
    exact r.sum_factorization_le hX t
  e_even t i := r.even_factorization hX t (Finset.orderEmbOfFin_mem _ rfl i)
  m t i j :=
    (U ((r.a t.castSucc).factorization ((r.a t.castSucc).primeFactors.orderEmbOfFin rfl i))
      ((r.a t.castSucc).primeFactors.orderEmbOfFin rfl i)).factorization
      ((r.a t.succ).primeFactors.orderEmbOfFin rfl j)
  row_nonempty t i := by
    let emb₀ := (r.a t.castSucc).primeFactors.orderEmbOfFin rfl
    let emb₁ := (r.a t.succ).primeFactors.orderEmbOfFin rfl
    have hmem₀ : emb₀ i ∈ (r.a t.castSucc).primeFactors := Finset.orderEmbOfFin_mem _ rfl i
    have he_pos : 0 < (r.a t.castSucc).factorization (emb₀ i) :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization]
        exact hmem₀))
    have hu_gt : 1 < U ((r.a t.castSucc).factorization (emb₀ i)) (emb₀ i) :=
      U_gt_one_of_pos he_pos (Nat.prime_of_mem_primeFactors hmem₀).pos
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hu_gt.ne'
    have hq_mem : q ∈ (r.a t.succ).primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨hq_prime, ?_, r.ne_zero t.succ⟩
      rw [r.step t, sigma_one_eq_prod_U (r.ne_zero t.castSucc)]
      exact dvd_trans hq_dvd (Finset.dvd_prod_of_mem _ hmem₀)
    have hq_rng : q ∈ Set.range emb₁ := by rw [Finset.range_orderEmbOfFin]; exact hq_mem
    obtain ⟨j, rfl⟩ := hq_rng
    exact ⟨j, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      rw [Nat.support_factorization, Nat.mem_primeFactors]
      exact ⟨hq_prime, hq_dvd, (U_pos_nat _ _).ne'⟩))⟩
  col_sum t j := by
    let emb₀ := (r.a t.castSucc).primeFactors.orderEmbOfFin rfl
    have hstep : r.a t.succ =
        ∏ i : Fin (r.a t.castSucc).primeFactors.card,
          U ((r.a t.castSucc).factorization (emb₀ i)) (emb₀ i) := by
      rw [r.step t, sigma_one_eq_prod_U (r.ne_zero t.castSucc)]
      symm
      refine Finset.prod_bij (fun i _ => emb₀ i)
        (fun i _ => Finset.orderEmbOfFin_mem _ rfl i)
        (fun i₁ _ i₂ _ h => emb₀.injective h) ?_ (fun _ _ => rfl)
      intro p hp
      have : p ∈ Set.range emb₀ := by rw [Finset.range_orderEmbOfFin]; exact hp
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, Finset.mem_univ i, rfl⟩
    set q := (r.a t.succ).primeFactors.orderEmbOfFin rfl j
    change ∑ i : Fin (r.a t.castSucc).primeFactors.card,
        (U ((r.a t.castSucc).factorization (emb₀ i)) (emb₀ i)).factorization q =
        (r.a t.succ).factorization q
    rw [hstep, Nat.factorization_prod (fun i _ => (U_pos_nat _ _).ne')]
    simp

/-- Canonical `Realization` of a `RoughOrbit` over `r.toOrderedWord hX`. -/
noncomputable def RoughOrbit.toCanonicalRealization {X b L : ℕ} (hX : 2 ≤ X)
    (r : RoughOrbit X b L) : Realization X b L (r.toOrderedWord hX) where
  P t i := (r.a t).primeFactors.orderEmbOfFin rfl i
  prime t i := Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem (r.a t).primeFactors rfl i)
  gt_X t i := r.rough t _
    (Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem (r.a t).primeFactors rfl i))
    (Nat.dvd_of_mem_primeFactors (Finset.orderEmbOfFin_mem (r.a t).primeFactors rfl i))
  inj t := ((r.a t).primeFactors.orderEmbOfFin rfl).injective
  cap t := by
    let emb := (r.a t).primeFactors.orderEmbOfFin rfl
    have hprod : ∏ i : Fin (r.a t).primeFactors.card, emb i ^ (r.a t).factorization (emb i) = r.a t := by
      trans ∏ p ∈ (r.a t).primeFactors, p ^ (r.a t).factorization p
      · refine Finset.prod_bij (fun i _ => emb i)
          (fun i _ => Finset.orderEmbOfFin_mem (r.a t).primeFactors rfl i)
          (fun i₁ _ i₂ _ h => emb.injective h) ?_ (fun _ _ => rfl)
        intro p hp
        have : p ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hp
        obtain ⟨i, rfl⟩ := this
        exact ⟨i, Finset.mem_univ i, rfl⟩
      · conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (r.ne_zero t), Finsupp.prod,
          Nat.support_factorization]
    change (∏ i : Fin (r.a t).primeFactors.card, emb i ^ (r.a t).factorization (emb i)) ≤ X ^ b
    rw [hprod]
    exact r.le_cap t
  eq_transfer t i := by
    let emb₀ := (r.a t.castSucc).primeFactors.orderEmbOfFin rfl
    let emb₁ := (r.a t.succ).primeFactors.orderEmbOfFin rfl
    set u := U ((r.a t.castSucc).factorization (emb₀ i)) (emb₀ i)
    have hu_ne : u ≠ 0 := (U_pos_nat _ _).ne'
    have hsub : u.primeFactors ⊆ (r.a t.succ).primeFactors := by
      intro q hq
      rw [Nat.mem_primeFactors] at hq ⊢
      refine ⟨hq.1, ?_, r.ne_zero t.succ⟩
      rw [r.step t, sigma_one_eq_prod_U (r.ne_zero t.castSucc)]
      exact dvd_trans hq.2.1 (Finset.dvd_prod_of_mem _
        (Finset.orderEmbOfFin_mem (r.a t.castSucc).primeFactors rfl i))
    have h1 : u = ∏ q ∈ (r.a t.succ).primeFactors, q ^ u.factorization q := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hu_ne, Finsupp.prod,
        Nat.support_factorization]
      refine Finset.prod_subset hsub fun q _ hqn => ?_
      have hz : u.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hqn
      simp [hz]
    change u = ∏ j : Fin (r.a t.succ).primeFactors.card, emb₁ j ^ u.factorization (emb₁ j)
    conv_lhs => rw [h1]
    symm
    refine Finset.prod_bij (fun j _ => emb₁ j)
      (fun j _ => Finset.orderEmbOfFin_mem (r.a t.succ).primeFactors rfl j)
      (fun j₁ _ j₂ _ h => emb₁.injective h) ?_ (fun _ _ => rfl)
    intro q hq
    have : q ∈ Set.range emb₁ := by rw [Finset.range_orderEmbOfFin]; exact hq
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, Finset.mem_univ j, rfl⟩

/-- Slicing an orbit commutes definitionally with `toOrderedWord`. -/
lemma RoughOrbit.toOrderedWord_slice_eq {X b L : ℕ} (hX : 2 ≤ X) (r : RoughOrbit X b L)
    (t₁ t₂ : ℕ) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ L) :
    (r.toOrderedWord hX).slice t₁ t₂ h₁₂ h₂ = (r.slice t₁ t₂ h₁₂ h₂).toOrderedWord hX :=
  rfl

/-- Convert any `RoughOrbit` (with `X ≥ 2`) to an `OrderedWord` and its canonical `Realization`. -/
noncomputable def RoughOrbit.toOrderedRealization {X b L : ℕ} (hX : 2 ≤ X)
    (r : RoughOrbit X b L) : Σ W : OrderedWord b L, Realization X b L W :=
  ⟨r.toOrderedWord hX, r.toCanonicalRealization hX⟩

lemma RoughOrbit.toOrderedRealization_term {X b L : ℕ} (hX : 2 ≤ X) (r : RoughOrbit X b L)
    (t : Fin (L + 1)) : (r.toOrderedRealization hX).2.term t = r.a t := by
  dsimp [Realization.term, RoughOrbit.toOrderedRealization, RoughOrbit.toCanonicalRealization,
    RoughOrbit.toOrderedWord]
  trans ∏ p ∈ (r.a t).primeFactors, p ^ (r.a t).factorization p
  · refine Finset.prod_bij (fun i _ => (r.a t).primeFactors.orderEmbOfFin rfl i)
      (fun i _ => Finset.orderEmbOfFin_mem _ rfl i)
      (fun i₁ _ i₂ _ h => ((r.a t).primeFactors.orderEmbOfFin rfl).injective h) ?_ (fun _ _ => rfl)
    intro p hp
    have hrange := Finset.range_orderEmbOfFin (r.a t).primeFactors rfl
    have : p ∈ Set.range ((r.a t).primeFactors.orderEmbOfFin rfl) := by rw [hrange]; exact hp
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (r.ne_zero t), Finsupp.prod,
      Nat.support_factorization]

/-! ### Component Restriction for Disconnected Words (§2) -/

/-- Restrict a realization `s` of `W` to the connected component of a vertex `u₀`,
yielding a `RoughOrbit` whose width is strictly smaller than `W.width` if `W` is disconnected. -/
noncomputable def Realization.restrictComponent {X b L : ℕ} {W : OrderedWord b L}
    (s : Realization X b L W) (u₀ : W.Vertex) : RoughOrbit X b L := by
  classical
  let comp (t : Fin (L + 1)) : Finset (Fin (W.w t)) :=
    Finset.univ.filter fun i => W.ConnectedRel u₀ ⟨t, i⟩
  have hne : ∀ t, (comp t).Nonempty := fun t => by
    obtain ⟨i, hi⟩ := W.exists_connected_at_date u₀ t
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let a (t : Fin (L + 1)) : ℕ := ∏ i ∈ comp t, s.P t i ^ W.e t i
  refine
    { a := a
      gt_one := fun t => by
        obtain ⟨i0, hi0⟩ := hne t
        have h1 : 1 < s.P t i0 ^ W.e t i0 :=
          one_lt_pow₀ (s.prime t i0).one_lt (W.e_pos t i0).ne'
        have h2 : s.P t i0 ^ W.e t i0 ≤ a t :=
          Finset.single_le_prod (fun i _ => Nat.one_le_pow _ _ (s.prime t i).pos) hi0
        omega
      le_cap := fun t => by
        have hle : a t ≤ s.term t := by
          unfold a term
          exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
            (fun i _ _ => Nat.one_le_pow _ _ (s.prime t i).pos)
        exact le_trans hle (s.cap t)
      rough := fun t p hp hpd => by
        obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
        have heq := (Nat.prime_dvd_prime_iff_eq hp (s.prime t i)).mp (hp.dvd_of_dvd_pow hi)
        rw [heq]; exact s.gt_X t i
      step := fun t => by
        have hcop : ∀ i ∈ comp t.castSucc, ∀ i' ∈ comp t.castSucc, i ≠ i' →
            Nat.Coprime (s.P t.castSucc i ^ W.e t.castSucc i)
              (s.P t.castSucc i' ^ W.e t.castSucc i') := by
          intro i _ i' _ hii'
          exact ((s.prime t.castSucc i).coprime_iff_not_dvd.mpr fun h =>
            hii' (s.inj t.castSucc ((Nat.prime_dvd_prime_iff_eq (s.prime t.castSucc i)
              (s.prime t.castSucc i')).mp h))).pow _ _
        change a t.succ = sigma 1 (a t.castSucc)
        unfold a
        rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_prod _ _ hcop]
        have hm_zero : ∀ i j, 0 < W.m t i j → (i ∈ comp t.castSucc ↔ j ∈ comp t.succ) := by
          intro i j hij
          simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi; exact hi.tail (.inl ⟨t, i, j, rfl, rfl, hij⟩)
          · intro hj; exact hj.tail (.inr ⟨t, i, j, rfl, rfl, hij⟩)
        calc
          ∏ j ∈ comp t.succ, s.P t.succ j ^ W.e t.succ j
              = ∏ j ∈ comp t.succ, s.P t.succ j ^ (∑ i ∈ comp t.castSucc, W.m t i j) := by
                refine Finset.prod_congr rfl fun j hj => ?_
                congr 1
                rw [← W.col_sum t j]
                refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
                by_contra hnz
                exact hi ((hm_zero i j (Nat.pos_of_ne_zero hnz)).mpr hj)
          _ = ∏ j ∈ comp t.succ, ∏ i ∈ comp t.castSucc, s.P t.succ j ^ W.m t i j := by
                refine Finset.prod_congr rfl fun j _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
          _ = ∏ i ∈ comp t.castSucc, ∏ j ∈ comp t.succ, s.P t.succ j ^ W.m t i j := Finset.prod_comm
          _ = ∏ i ∈ comp t.castSucc, ∏ j : Fin (W.w t.succ), s.P t.succ j ^ W.m t i j := by
                refine Finset.prod_congr rfl fun i hi => ?_
                refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
                have hz : W.m t i j = 0 := by
                  by_contra hnz
                  exact hj ((hm_zero i j (Nat.pos_of_ne_zero hnz)).mp hi)
                simp [hz]
          _ = ∏ i ∈ comp t.castSucc, U (W.e t.castSucc i) (s.P t.castSucc i) := by
                refine Finset.prod_congr rfl fun i _ => (s.eq_transfer t i).symm
          _ = ∏ i ∈ comp t.castSucc, sigma 1 (s.P t.castSucc i ^ W.e t.castSucc i) := by
                refine Finset.prod_congr rfl fun i _ => U_prime_eq_sigma (s.prime t.castSucc i) }

lemma Realization.restrictComponent_width_lt {X b L : ℕ} {W : OrderedWord b L}
    (hX : 2 ≤ X) (s : Realization X b L W) (hdisc : ¬ W.IsConnected) (u₀ : W.Vertex) :
    ((s.restrictComponent u₀).toOrderedRealization hX).1.width < W.width := by
  classical
  have hex : ∃ v : W.Vertex, ¬ W.ConnectedRel u₀ v := by
    by_contra h
    push Not at h
    apply hdisc
    intro a c
    exact (W.connectedRel_symm (h a)).trans (h c)
  obtain ⟨v, hv⟩ := hex
  have hlt_all : ∀ t : Fin (L + 1),
      ((s.restrictComponent u₀).a t).primeFactors.card < W.w t := by
    intro t
    obtain ⟨j, hj⟩ := W.exists_connected_at_date v t
    have hj_not : ¬ W.ConnectedRel u₀ ⟨t, j⟩ := fun h =>
      hv (h.trans (W.connectedRel_symm hj))
    let comp_t := Finset.univ.filter fun i : Fin (W.w t) => W.ConnectedRel u₀ ⟨t, i⟩
    have hcard_lt : comp_t.card < W.w t := by
      have hsub : comp_t ⊂ Finset.univ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hmem : j ∈ comp_t := heq ▸ Finset.mem_univ j
        exact hj_not (Finset.mem_filter.mp hmem).2
      simpa using Finset.card_lt_card hsub
    have hpf_sub : ((s.restrictComponent u₀).a t).primeFactors ⊆ comp_t.image (s.P t) := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hdiv : p ∣ ∏ i ∈ comp_t, s.P t i ^ W.e t i := hp.2.1
      obtain ⟨i, hi, hid⟩ := (hp.1.prime.dvd_finsetProd_iff _).mp hdiv
      have heq := (Nat.prime_dvd_prime_iff_eq hp.1 (s.prime t i)).mp (hp.1.dvd_of_dvd_pow hid)
      exact Finset.mem_image.mpr ⟨i, hi, heq.symm⟩
    calc
      ((s.restrictComponent u₀).a t).primeFactors.card
          ≤ (comp_t.image (s.P t)).card := Finset.card_le_card hpf_sub
      _ ≤ comp_t.card := Finset.card_image_le
      _ < W.w t := hcard_lt
  have hsup : ((s.restrictComponent u₀).toOrderedRealization hX).1.width < W.width := by
    change Finset.univ.sup (fun t => ((s.restrictComponent u₀).a t).primeFactors.card) < W.width
    refine (Finset.sup_lt_iff ?_).mpr fun t _ => lt_of_lt_of_le (hlt_all t) (W.w_le_width t)
    exact lt_of_lt_of_le (W.w_pos 0) (W.w_le_width 0)
  exact hsup

/-! ### Reachability Across `b` Disjoint Connected Segments (§2) -/

/-- The set of prime indices at date `t` reachable forward from `(0, i₀)`. -/
noncomputable def OrderedWord.reachedSet {b L : ℕ} (W : OrderedWord b L) (i₀ : Fin (W.w 0))
    (t : Fin (L + 1)) : Finset (Fin (W.w t)) := by
  classical
  exact Finset.univ.filter fun j => W.Reaches ⟨0, i₀⟩ ⟨t, j⟩

lemma OrderedWord.mem_reachedSet_iff {b L : ℕ} (W : OrderedWord b L) (i₀ : Fin (W.w 0))
    (t : Fin (L + 1)) (j : Fin (W.w t)) :
    j ∈ W.reachedSet i₀ t ↔ W.Reaches ⟨0, i₀⟩ ⟨t, j⟩ := by
  classical
  simp [reachedSet]

lemma OrderedWord.mem_reachedSet_zero {b L : ℕ} (W : OrderedWord b L) (i₀ : Fin (W.w 0)) :
    i₀ ∈ W.reachedSet i₀ 0 := by
  rw [W.mem_reachedSet_iff]
  exact Relation.ReflTransGen.refl

lemma OrderedWord.mem_reachedSet_succ_iff {b L : ℕ} (W : OrderedWord b L) (i₀ : Fin (W.w 0))
    (t : Fin L) (j : Fin (W.w t.succ)) :
    j ∈ W.reachedSet i₀ t.succ ↔
      ∃ i ∈ W.reachedSet i₀ t.castSucc, 0 < W.m t i j := by
  simp only [W.mem_reachedSet_iff]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with heq | ⟨z, hz, hstep⟩
    · exfalso
      have := congrArg Sigma.fst heq
      simp at this
    · rcases hstep with ⟨k, i, j', rfl, heq, hij⟩
      have hkt : k = t := by
        have := congrArg (fun x : W.Vertex => x.1.1) heq
        ext; simp at this; omega
      subst hkt
      have hjj : j = j' := by
        simpa using heq
      subst hjj
      exact ⟨i, hz, hij⟩
  · rintro ⟨i, hi, hij⟩
    exact hi.tail ⟨t, i, j, rfl, rfl, hij⟩

lemma OrderedWord.reachedSet_nonempty {b L : ℕ} (W : OrderedWord b L) (i₀ : Fin (W.w 0))
    (t : Fin (L + 1)) : (W.reachedSet i₀ t).Nonempty := by
  induction t using Fin.induction with
  | zero => exact ⟨i₀, W.mem_reachedSet_zero i₀⟩
  | succ t ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := W.row_nonempty t i
    exact ⟨j, (W.mem_reachedSet_succ_iff i₀ t j).mpr ⟨i, hi, hj⟩⟩

lemma OrderedWord.reachedSet_univ_succ {b L : ℕ} (W : OrderedWord b L) (i₀ : Fin (W.w 0))
    (t : Fin L) (h : W.reachedSet i₀ t.castSucc = Finset.univ) :
    W.reachedSet i₀ t.succ = Finset.univ := by
  ext j
  simp only [Finset.mem_univ, iff_true, W.mem_reachedSet_succ_iff, h]
  obtain ⟨i, hi⟩ := W.col_nonempty t j
  exact ⟨i, trivial, hi⟩

/-- Product of full prime powers of forward descendants of `(0, i₀)` at date `t`. -/
noncomputable def Realization.descProd {X b L : ℕ} {W : OrderedWord b L}
    (s : Realization X b L W) (i₀ : Fin (W.w 0)) (t : Fin (L + 1)) : ℕ :=
  ∏ i ∈ W.reachedSet i₀ t, s.P t i ^ W.e t i

/-- Extra outside-row contribution `E_t` entering the reached columns at step `t`. -/
noncomputable def Realization.extraFactor {X b L : ℕ} {W : OrderedWord b L}
    (s : Realization X b L W) (i₀ : Fin (W.w 0)) (t : Fin L) : ℕ := by
  classical
  exact ∏ j ∈ W.reachedSet i₀ t.succ,
    s.P t.succ j ^ (∑ i ∈ (W.reachedSet i₀ t.castSucc)ᶜ, W.m t i j)

lemma Realization.descProd_succ {X b L : ℕ} {W : OrderedWord b L}
    (s : Realization X b L W) (i₀ : Fin (W.w 0)) (t : Fin L) :
    s.descProd i₀ t.succ = sigma 1 (s.descProd i₀ t.castSucc) * s.extraFactor i₀ t := by
  classical
  unfold descProd extraFactor
  have hcop : ∀ i ∈ W.reachedSet i₀ t.castSucc, ∀ i' ∈ W.reachedSet i₀ t.castSucc, i ≠ i' →
      Nat.Coprime (s.P t.castSucc i ^ W.e t.castSucc i)
        (s.P t.castSucc i' ^ W.e t.castSucc i') := by
    intro i _ i' _ hii'
    exact ((s.prime t.castSucc i).coprime_iff_not_dvd.mpr fun h =>
      hii' (s.inj t.castSucc ((Nat.prime_dvd_prime_iff_eq (s.prime t.castSucc i)
        (s.prime t.castSucc i')).mp h))).pow _ _
  rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_prod _ _ hcop]
  have hsig : ∏ i ∈ W.reachedSet i₀ t.castSucc, sigma 1 (s.P t.castSucc i ^ W.e t.castSucc i) =
      ∏ j ∈ W.reachedSet i₀ t.succ, s.P t.succ j ^ (∑ i ∈ W.reachedSet i₀ t.castSucc, W.m t i j) := by
    calc
      ∏ i ∈ W.reachedSet i₀ t.castSucc, sigma 1 (s.P t.castSucc i ^ W.e t.castSucc i)
          = ∏ i ∈ W.reachedSet i₀ t.castSucc, U (W.e t.castSucc i) (s.P t.castSucc i) := by
            refine Finset.prod_congr rfl fun i _ => (U_prime_eq_sigma (s.prime t.castSucc i)).symm
      _ = ∏ i ∈ W.reachedSet i₀ t.castSucc, ∏ j : Fin (W.w t.succ), s.P t.succ j ^ W.m t i j := by
            refine Finset.prod_congr rfl fun i _ => s.eq_transfer t i
      _ = ∏ i ∈ W.reachedSet i₀ t.castSucc, ∏ j ∈ W.reachedSet i₀ t.succ, s.P t.succ j ^ W.m t i j := by
            refine Finset.prod_congr rfl fun i hi => ?_
            refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
            have hz : W.m t i j = 0 := by
              by_contra hnz
              exact hj ((W.mem_reachedSet_succ_iff i₀ t j).mpr ⟨i, hi, Nat.pos_of_ne_zero hnz⟩)
            simp [hz]
      _ = ∏ j ∈ W.reachedSet i₀ t.succ, ∏ i ∈ W.reachedSet i₀ t.castSucc, s.P t.succ j ^ W.m t i j :=
            Finset.prod_comm
      _ = ∏ j ∈ W.reachedSet i₀ t.succ, s.P t.succ j ^ (∑ i ∈ W.reachedSet i₀ t.castSucc, W.m t i j) := by
            refine Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum _ _ _
  rw [hsig, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_add, Finset.sum_add_sum_compl, W.col_sum t j]

lemma Realization.descProd_gt_one {X b L : ℕ} {W : OrderedWord b L}
    (s : Realization X b L W) (i₀ : Fin (W.w 0)) (t : Fin (L + 1)) :
    1 < s.descProd i₀ t := by
  obtain ⟨i, hi⟩ := W.reachedSet_nonempty i₀ t
  have h1 : 1 < s.P t i ^ W.e t i := one_lt_pow₀ (s.prime t i).one_lt (W.e_pos t i).ne'
  have h2 : s.P t i ^ W.e t i ≤ s.descProd i₀ t :=
    Finset.single_le_prod (fun j _ => Nat.one_le_pow _ _ (s.prime t j).pos) hi
  omega

lemma Realization.descProd_gt_X {X b L : ℕ} {W : OrderedWord b L}
    (s : Realization X b L W) (i₀ : Fin (W.w 0)) (t : Fin (L + 1)) :
    X < s.descProd i₀ t := by
  obtain ⟨i, hi⟩ := W.reachedSet_nonempty i₀ t
  have h1 : X < s.P t i ^ W.e t i :=
    lt_of_lt_of_le (s.gt_X t i) (Nat.le_self_pow (W.e_pos t i).ne' _)
  have h2 : s.P t i ^ W.e t i ≤ s.descProd i₀ t :=
    Finset.single_le_prod (fun j _ => Nat.one_le_pow _ _ (s.prime t j).pos) hi
  omega

lemma Realization.descProd_le_cap {X b L : ℕ} {W : OrderedWord b L}
    (s : Realization X b L W) (i₀ : Fin (W.w 0)) (t : Fin (L + 1)) :
    s.descProd i₀ t ≤ X ^ b := by
  have hle : s.descProd i₀ t ≤ s.term t :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
      (fun i _ _ => Nat.one_le_pow _ _ (s.prime t i).pos)
  exact le_trans hle (s.cap t)

lemma Realization.extraFactor_pos {X b L : ℕ} {W : OrderedWord b L}
    (s : Realization X b L W) (i₀ : Fin (W.w 0)) (t : Fin L) :
    0 < s.extraFactor i₀ t := by
  classical
  unfold extraFactor
  exact Finset.prod_pos fun j _ => pow_pos (s.prime t.succ j).pos _

lemma Realization.extraFactor_gt_X_of_gt_one {X b L : ℕ} {W : OrderedWord b L}
    (s : Realization X b L W) (i₀ : Fin (W.w 0)) (t : Fin L) (h : 1 < s.extraFactor i₀ t) :
    X < s.extraFactor i₀ t := by
  classical
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h.ne'
  unfold extraFactor at hpd
  obtain ⟨j, _, hj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
  have heq := (Nat.prime_dvd_prime_iff_eq hp (s.prime t.succ j)).mp (hp.dvd_of_dvd_pow hj)
  have hpx : X < p := heq ▸ s.gt_X t.succ j
  exact lt_of_lt_of_le hpx (Nat.le_of_dvd (s.extraFactor_pos i₀ t) hpd)

lemma Realization.card_extraFactor_gt_one_lt {X b L : ℕ} {W : OrderedWord b L}
    (hX : 1 ≤ X) (s : Realization X b L W) (i₀ : Fin (W.w 0)) :
    (Finset.univ.filter fun t : Fin L => 1 < s.extraFactor i₀ t).card < b := by
  have hpow : ∀ t : Fin (L + 1),
      X ^ (1 + (Finset.univ.filter fun k : Fin L => k.1 < t.1 ∧ 1 < s.extraFactor i₀ k).card) <
        s.descProd i₀ t := by
    intro t
    induction t using Fin.induction with
    | zero =>
      have hemp : (Finset.univ.filter fun k : Fin L => k.1 < (0 : Fin (L + 1)).1 ∧ 1 < s.extraFactor i₀ k) = ∅ := by
        ext k; simp
      rw [hemp]; simpa using s.descProd_gt_X i₀ 0
    | succ t ih =>
      let S₁ := Finset.univ.filter fun k : Fin L => k.1 < t.castSucc.1 ∧ 1 < s.extraFactor i₀ k
      let S₂ := Finset.univ.filter fun k : Fin L => k.1 < t.succ.1 ∧ 1 < s.extraFactor i₀ k
      have hsig : s.descProd i₀ t.castSucc < sigma 1 (s.descProd i₀ t.castSucc) :=
        lt_sigma_one (s.descProd_gt_one i₀ t.castSucc)
      rw [s.descProd_succ i₀ t]
      by_cases hE : 1 < s.extraFactor i₀ t
      · have hS₂ : S₂ = insert t S₁ := by
          ext k
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.val_castSucc, Fin.val_succ]
          constructor
          · rintro ⟨hk, hEk⟩
            by_cases hkt : k = t
            · exact Or.inl hkt
            · exact Or.inr ⟨by have : k.1 ≠ t.1 := fun h => hkt (Fin.ext h); omega, hEk⟩
          · rintro (rfl | ⟨hk, hEk⟩)
            · exact ⟨Nat.lt_succ_self _, hE⟩
            · exact ⟨Nat.lt_succ_of_lt hk, hEk⟩
        have hnot : t ∉ S₁ := by simp [S₁]
        rw [show (Finset.univ.filter fun k : Fin L => k.1 < t.succ.1 ∧ 1 < s.extraFactor i₀ k) = S₂ from rfl,
          hS₂, Finset.card_insert_of_notMem hnot, ← Nat.add_assoc, pow_succ]
        have hEX : X < s.extraFactor i₀ t := s.extraFactor_gt_X_of_gt_one i₀ t hE
        calc
          X ^ (1 + S₁.card) * X < s.descProd i₀ t.castSucc * X :=
            Nat.mul_lt_mul_of_pos_right ih (by omega)
          _ ≤ sigma 1 (s.descProd i₀ t.castSucc) * s.extraFactor i₀ t :=
            Nat.mul_le_mul hsig.le hEX.le
      · have hS₂ : S₂ = S₁ := by
          ext k
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.val_castSucc, Fin.val_succ]
          constructor
          · rintro ⟨hk, hEk⟩
            have hkt : k ≠ t := fun h => hE (h ▸ hEk)
            have : k.1 ≠ t.1 := fun h => hkt (Fin.ext h)
            exact ⟨by omega, hEk⟩
          · rintro ⟨hk, hEk⟩
            exact ⟨Nat.lt_succ_of_lt hk, hEk⟩
        rw [show (Finset.univ.filter fun k : Fin L => k.1 < t.succ.1 ∧ 1 < s.extraFactor i₀ k) = S₂ from rfl,
          hS₂]
        have hE1 : 1 ≤ s.extraFactor i₀ t := s.extraFactor_pos i₀ t
        calc
          X ^ (1 + S₁.card) < s.descProd i₀ t.castSucc := ih
          _ ≤ sigma 1 (s.descProd i₀ t.castSucc) := hsig.le
          _ = sigma 1 (s.descProd i₀ t.castSucc) * 1 := (Nat.mul_one _).symm
          _ ≤ sigma 1 (s.descProd i₀ t.castSucc) * s.extraFactor i₀ t :=
            Nat.mul_le_mul_left _ hE1
  have hlast := hpow (Fin.last L)
  have hfilt : (Finset.univ.filter fun k : Fin L => k.1 < (Fin.last L).1 ∧ 1 < s.extraFactor i₀ k) =
      (Finset.univ.filter fun k : Fin L => 1 < s.extraFactor i₀ k) := by
    ext k; simp
  rw [hfilt] at hlast
  have hlt : X ^ (1 + (Finset.univ.filter fun k : Fin L => 1 < s.extraFactor i₀ k).card) < X ^ b :=
    lt_of_lt_of_le hlast (s.descProd_le_cap i₀ (Fin.last L))
  by_cases hX1 : X = 1
  · subst hX1; simp at hlt
  · have hlt_exp := (Nat.pow_lt_pow_iff_right (by omega : 1 < X)).mp hlt
    omega

/-- **Reachability (§2):** In any realized rough word containing `b` step-disjoint connected
segments, every prime at date `0` reaches every prime at the final date `L` along forward edges. -/
theorem Realization.reachability {X b L : ℕ} {W : OrderedWord b L} (hX : 1 ≤ X)
    (s : Realization X b L W)
    (seg : Fin b → ℕ × ℕ)
    (hseg_lt : ∀ k, (seg k).1 < (seg k).2)
    (hseg_le : ∀ k, (seg k).2 ≤ L)
    (hseg_disj : ∀ k₁ k₂ : Fin b, k₁ < k₂ → (seg k₁).2 ≤ (seg k₂).1)
    (hseg_conn : ∀ k, (W.slice (seg k).1 (seg k).2 (hseg_lt k).le (hseg_le k)).IsConnected)
    (i₀ : Fin (W.w 0)) (j_end : Fin (W.w (Fin.last L))) :
    W.Reaches ⟨0, i₀⟩ ⟨Fin.last L, j_end⟩ := by
  classical
  by_contra hnot
  have hnot_univ : ∀ t : Fin (L + 1), (W.reachedSet i₀ t)ᶜ.Nonempty := by
    intro t
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
    have hall : ∀ d : ℕ, ∀ htd : t.1 + d ≤ L, W.reachedSet i₀ ⟨t.1 + d, by omega⟩ = Finset.univ := by
      intro d
      induction d with
      | zero => intro _; simpa using h
      | succ d ih =>
        intro htd
        exact W.reachedSet_univ_succ i₀ ⟨t.1 + d, by omega⟩ (ih (by omega))
    have hlast := hall (L - t.1) (by omega)
    have hfin : (⟨t.1 + (L - t.1), by omega⟩ : Fin (L + 1)) = Fin.last L := by
      ext; simp; omega
    rw [hfin] at hlast
    have hmem : j_end ∈ W.reachedSet i₀ (Fin.last L) := hlast ▸ Finset.mem_univ j_end
    exact hnot ((W.mem_reachedSet_iff i₀ (Fin.last L) j_end).mp hmem)
  have hex_E : ∀ k : Fin b, ∃ t : Fin L, (seg k).1 ≤ t.1 ∧ t.1 < (seg k).2 ∧ 1 < s.extraFactor i₀ t := by
    intro k
    let a := (seg k).1
    let c := (seg k).2
    let Wk := W.slice a c (hseg_lt k).le (hseg_le k)
    let ta : Fin (L + 1) := ⟨a, by have := hseg_lt k; have := hseg_le k; omega⟩
    obtain ⟨i_r, hi_r⟩ := W.reachedSet_nonempty i₀ ta
    obtain ⟨i_u, hi_u⟩ := hnot_univ ta
    -- Embed `Wk.Vertex` cleanly into `W.Vertex` so no dependent membership mismatches occur!
    let embed (v : Wk.Vertex) : W.Vertex :=
      ⟨⟨a + v.1.1, by have h1 := hseg_lt k; have h2 := hseg_le k; have h3 := v.1.2; dsimp [a, c] at h3 ⊢; omega⟩, v.2⟩
    let isR (v : Wk.Vertex) : Prop := W.Reaches ⟨0, i₀⟩ (embed v)
    let i_r0 : Fin (Wk.w 0) := i_r
    let i_u0 : Fin (Wk.w 0) := i_u
    have hpath : Wk.ConnectedRel ⟨0, i_r0⟩ ⟨0, i_u0⟩ := hseg_conn k ⟨0, i_r0⟩ ⟨0, i_u0⟩
    have h_start : isR ⟨0, i_r0⟩ := (W.mem_reachedSet_iff i₀ ta i_r).mp hi_r
    have h_end : ¬ isR ⟨0, i_u0⟩ := by
      change ¬ W.Reaches ⟨0, i₀⟩ ⟨ta, i_u⟩
      rw [← W.mem_reachedSet_iff]; exact Finset.mem_compl.mp hi_u
    have hex_edge : ∃ u v : Wk.Vertex, Wk.Adj u v ∧ isR u ∧ ¬ isR v := by
      suffices ∀ {x y : Wk.Vertex}, Wk.ConnectedRel x y → isR x → ¬ isR y →
          ∃ u v : Wk.Vertex, Wk.Adj u v ∧ isR u ∧ ¬ isR v from
        this hpath h_start h_end
      intro x y hrel hx hy
      induction hrel with
      | refl => exact absurd hx hy
      | @tail y₁ y₂ _ hstep ih =>
        by_cases hy₁ : isR y₁
        · exact ⟨y₁, y₂, hstep, hy₁, hy⟩
        · exact ih hy₁
    obtain ⟨u, v, hadj, hu, hv⟩ := hex_edge
    rcases hadj with ⟨tk, i, j, rfl, rfl, hij⟩ | ⟨tk, i, j, rfl, rfl, hij⟩
    · exfalso
      let t : Fin L := ⟨a + tk.1, by have := hseg_le k; have := tk.2; omega⟩
      have hemb_cast : embed ⟨tk.castSucc, i⟩ = ⟨t.castSucc, i⟩ := rfl
      have hemb_succ : embed ⟨tk.succ, j⟩ = ⟨t.succ, j⟩ := by
        dsimp [embed]; refine Sigma.ext (by ext; simp [t]; omega) (by
          have h1 : (⟨a + tk.succ.1, by have := hseg_le k; have := tk.2; omega⟩ : Fin (L + 1)) = t.succ := by
            ext; simp [t]; omega
          cases h1; rfl)
      have hfwd : W.FwdAdj (embed ⟨tk.castSucc, i⟩) (embed ⟨tk.succ, j⟩) := by
        rw [hemb_cast, hemb_succ]
        exact ⟨t, i, j, rfl, rfl, hij⟩
      exact hv (hu.tail hfwd)
    · let t : Fin L := ⟨a + tk.1, by have := hseg_le k; have := tk.2; omega⟩
      have htk_lt : a + tk.1 < c := by have := tk.2; omega
      refine ⟨t, Nat.le_add_right a tk.1, htk_lt, ?_⟩
      have ht_succ : (⟨a + tk.succ.1, by have := hseg_le k; have := tk.2; omega⟩ : Fin (L + 1)) = t.succ := by
        ext; simp [t]; omega
      let i' : Fin (W.w t.castSucc) := i
      let j' : Fin (W.w t.succ) := (congrArg W.w ht_succ) ▸ j
      have hemb_cast : embed ⟨tk.castSucc, i⟩ = ⟨t.castSucc, i'⟩ := rfl
      have hemb_succ : embed ⟨tk.succ, j⟩ = ⟨t.succ, j'⟩ := by
        dsimp [embed, j']; cases ht_succ; rfl
      have hm_eq : W.m t i' j' = Wk.m tk i j := by
        change W.m t i ((congrArg W.w ht_succ) ▸ j) = W.m t i j
        -- `t.succ` is definitionally `⟨a + (tk.1 + 1), _⟩` while `Wk.w tk.succ` is `W.w ⟨a + tk.succ.1, _⟩`.
        have htriv : (congrArg W.w ht_succ) ▸ j = j := by
          cases ht_succ; rfl
        rw [htriv]
      have hjR : j' ∈ W.reachedSet i₀ t.succ := by
        rw [W.mem_reachedSet_iff, ← hemb_succ]; exact hu
      have hiU : i' ∈ (W.reachedSet i₀ t.castSucc)ᶜ := by
        rw [Finset.mem_compl, W.mem_reachedSet_iff, ← hemb_cast]; exact hv
      have hsum_pos : 0 < ∑ i'' ∈ (W.reachedSet i₀ t.castSucc)ᶜ, W.m t i'' j' := by
        have := Finset.single_le_sum (f := fun i'' => W.m t i'' j') (fun _ _ => Nat.zero_le _) hiU
        rw [hm_eq] at this
        exact lt_of_lt_of_le hij this
      have h1 : 1 < s.P t.succ j' ^ (∑ i'' ∈ (W.reachedSet i₀ t.castSucc)ᶜ, W.m t i'' j') :=
        one_lt_pow₀ (s.prime t.succ j').one_lt hsum_pos.ne'
      have h2 : s.P t.succ j' ^ (∑ i'' ∈ (W.reachedSet i₀ t.castSucc)ᶜ, W.m t i'' j') ≤
          s.extraFactor i₀ t := by
        unfold extraFactor
        exact Finset.single_le_prod
          (f := fun j'' => s.P t.succ j'' ^ (∑ i'' ∈ (W.reachedSet i₀ t.castSucc)ᶜ, W.m t i'' j''))
          (fun j'' _ => Nat.one_le_pow _ _ (s.prime t.succ j'').pos) hjR
      omega
  choose f hf_lo hf_hi hf_E using hex_E
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hf_hi k₁
      have h2 := hf_lo k₂
      have h3 := hseg_disj k₁ k₂ hlt
      rw [heq] at h1; omega
    · have h1 := hf_hi k₂
      have h2 := hf_lo k₁
      have h3 := hseg_disj k₂ k₁ hgt
      rw [heq] at h2; omega
  have hcard : b ≤ (Finset.univ.filter fun t : Fin L => 1 < s.extraFactor i₀ t).card := by
    have hsub : Finset.univ.image f ⊆ Finset.univ.filter fun t : Fin L => 1 < s.extraFactor i₀ t := by
      intro t ht
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_E k⟩
    calc
      b = (Finset.univ : Finset (Fin b)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hlt := s.card_extraFactor_gt_one_lt hX i₀
  omega

/-! ### Uniform Prime-Visit Bound and Greedy Disjoint Windows (§2) -/

/-- One deterministic replay step from `prev` using exponent row `row : Fin b → ℕ`. -/
noncomputable def replayStep (b : ℕ) (row : Fin b → ℕ) (prev : ℕ) : ℕ :=
  let sig := sigma 1 prev
  sig * ∏ r : Fin sig.primeFactors.card,
    (sig.primeFactors.orderEmbOfFin rfl r) ^ (if hr : r.1 < b then row ⟨r.1, hr⟩ else 0)

/-- Recursive replay of the descendant product sequence `D_0, ..., D_l` from its sparse trace. -/
noncomputable def replayTraceGo (b l p e₀ : ℕ) (exps : Fin l → Fin b → ℕ) : ℕ → ℕ
  | 0 => p ^ e₀
  | k + 1 =>
    let prev := replayTraceGo b l p e₀ exps k
    if hk : k < l then replayStep b (exps ⟨k, hk⟩) prev else prev

/-- **Uniform prime-visit bound (§2):** If every subinterval of length `R ≥ 1` of a rough orbit
of length `N` (`X ≥ 2`) is connected, then every prime `p` divides at most
`b * R + b * ∑ s ≤ b, choose (b * R) s * (b + 1)^(b * s)` terms of the orbit. -/
theorem RoughOrbit.prime_visit_bound {X b N R : ℕ} (hX : 2 ≤ X) (hR : 1 ≤ R)
    (r : RoughOrbit X b N)
    (hconn : ∀ t : ℕ, (ht : t + R ≤ N) →
      ((r.slice t (t + R) (by omega) ht).toOrderedRealization hX).1.IsConnected)
    (p : ℕ) (hp : p.Prime) :
    (Finset.univ.filter fun t : Fin (N + 1) => p ∣ r.a t).card ≤
      b * R + b * ∑ s ∈ Finset.range (b + 1), Nat.choose (b * R) s * (b + 1) ^ (b * s) := by
  classical
  let l := b * R
  let V := Finset.univ.filter fun t : Fin (N + 1) => p ∣ r.a t
  let V_early := V.filter fun t => t.1 + l ≤ N
  let V_late := V.filter fun t => ¬ (t.1 + l ≤ N)
  have hsplit : V.card = V_early.card + V_late.card :=
    (Finset.card_filter_add_card_filter_not (s := V) (p := fun t : Fin (N + 1) => t.1 + l ≤ N)).symm
  have hlate_le : V_late.card ≤ l := by
    have hsub : V_late.image (fun t : Fin (N + 1) => N - t.1) ⊆ Finset.range l := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      have ht' := (Finset.mem_filter.mp ht).2
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun t : Fin (N + 1) => N - t.1) V_late := by
      intro t₁ _ t₂ _ heq
      dsimp only at heq
      have h1 : t₁.1 ≤ N := by omega
      have h2 : t₂.1 ≤ N := by omega
      ext; omega
    calc
      V_late.card = (V_late.image (fun t : Fin (N + 1) => N - t.1)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range l).card := Finset.card_le_card hsub
      _ = l := Finset.card_range l
  -- Encode each early visit `t` by `(e₀, S, exps)` where `1 ≤ e₀ ≤ b`, `S ⊆ Fin l` of size ≤ b,
  -- and `exps` supported on `S` with values in `Fin (b + 1)`.
  let Code := Fin b × (Finset (Fin l)) × (Fin l → Fin b → Fin (b + 1))
  let validCodes : Finset Code :=
    Finset.univ.filter fun c => c.2.1.card ≤ b ∧ ∀ j, j ∉ c.2.1 → c.2.2 j = 0
  have hvalid_card : validCodes.card ≤
      b * ∑ s ∈ Finset.range (b + 1), Nat.choose l s * (b + 1) ^ (b * s) := by
    let fiber (S : Finset (Fin l)) : Finset (Fin l → Fin b → Fin (b + 1)) :=
      Finset.univ.filter fun f => ∀ j, j ∉ S → f j = 0
    have hfiber_card : ∀ (S : Finset (Fin l)),
        (fiber S).card = (b + 1) ^ (b * S.card) := by
      intro S
      let equiv : {f : Fin l → Fin b → Fin (b + 1) // ∀ j, j ∉ S → f j = 0} ≃
          (S → Fin b → Fin (b + 1)) :=
        { toFun := fun f j => f.1 j.1
          invFun := fun g => ⟨fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0,
            fun j hj => by simp [hj]⟩
          left_inv := fun f => by
            ext j i
            by_cases hj : j ∈ S
            · simp [hj]
            · simp [hj, f.2 j hj]
          right_inv := fun g => by ext ⟨j, hj⟩ i; simp [hj] }
      have h1 : (fiber S).card = Fintype.card {f : Fin l → Fin b → Fin (b + 1) // ∀ j, j ∉ S → f j = 0} := by
        rw [Fintype.card_subtype]
      rw [h1, Fintype.card_congr equiv]
      simp [← pow_mul]
    have hsum_eq : validCodes.card =
        ∑ _e₀ : Fin b, ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (fun S => S.card ≤ b),
          (fiber S).card := by
      have hbi : validCodes =
          (Finset.univ : Finset (Fin b)).biUnion fun e₀ =>
            ((Finset.univ : Finset (Finset (Fin l))).filter (fun S => S.card ≤ b)).biUnion fun S =>
              (fiber S).image fun f => (e₀, S, f) := by
        ext ⟨e₀, S, f⟩
        simp only [validCodes, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hcard, hsupp⟩
          exact ⟨e₀, S, hcard, f, hsupp, rfl⟩
        · rintro ⟨e₀', S', hcard, f', hsupp, heq⟩
          obtain ⟨rfl, rfl, rfl⟩ : e₀' = e₀ ∧ S' = S ∧ f' = f := by
            exact ⟨congrArg Prod.fst heq, congrArg (fun x => x.2.1) heq, congrArg (fun x => x.2.2) heq⟩
          exact ⟨hcard, hsupp⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun e₀ _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun S _ => Finset.card_image_of_injective _ fun f₁ f₂ h =>
            congrArg (fun x : Code => x.2.2) h
        · intro S₁ _ S₂ _ hne
          change Disjoint ((fiber S₁).image fun f => (e₀, S₁, f)) ((fiber S₂).image fun f => (e₀, S₂, f))
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx₂
          exact hne (congrArg (fun z : Code => z.2.1) heq).symm
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨_, _, hx₁'⟩ := Finset.mem_biUnion.mp hx₁
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁'
        obtain ⟨_, _, hx₂'⟩ := Finset.mem_biUnion.mp hx₂
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx₂'
        exact hne (congrArg Prod.fst heq).symm
    rw [hsum_eq]
    have hinner :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (fun S => S.card ≤ b), (fiber S).card =
        ∑ s ∈ Finset.range (b + 1), Nat.choose l s * (b + 1) ^ (b * s) := by
      have hpart : ((Finset.univ : Finset (Finset (Fin l))).filter (fun S => S.card ≤ b)) =
          (Finset.range (b + 1)).biUnion fun s => (Finset.univ : Finset (Fin l)).powersetCard s := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro h; exact ⟨S.card, Nat.lt_succ_of_le h, rfl⟩
        · rintro ⟨s, hs, rfl⟩; omega
      rw [hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun s _ => ?_
        have hconst : ∀ S ∈ (Finset.univ : Finset (Fin l)).powersetCard s,
            (fiber S).card = (b + 1) ^ (b * s) := by
          intro S hS
          rw [hfiber_card, (Finset.mem_powersetCard.mp hS).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · intro s₁ _ s₂ _ hne
        change Disjoint ((Finset.univ : Finset (Fin l)).powersetCard s₁)
          ((Finset.univ : Finset (Fin l)).powersetCard s₂)
        rw [Finset.disjoint_left]
        intro S h₁ h₂
        exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
    simp [hinner]
  -- Construct an injection from `V_early` into `validCodes`.
  have hex_code : ∀ t : Fin (N + 1), (ht : t ∈ V_early) → ∃ c ∈ validCodes,
      replayTraceGo b l p (c.1.1 + 1) (fun j k => (c.2.2 j k).1) l =
        r.a ⟨t.1 + l, by have := (Finset.mem_filter.mp ht).2; omega⟩ := by
    intro t ht
    have ht_dvd : p ∣ r.a t := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have ht_le : t.1 + l ≤ N := (Finset.mem_filter.mp ht).2
    -- Build `rt : RoughOrbit X b l` directly without dependent cast!
    let rt : RoughOrbit X b l :=
      { a := fun j => r.a ⟨t.1 + j.1, by omega⟩
        gt_one := fun j => r.gt_one _
        le_cap := fun j => r.le_cap _
        rough := fun j => r.rough _
        step := fun j => by
          have h := r.step ⟨t.1 + j.1, by omega⟩
          simpa [Fin.succ, Fin.castSucc, Nat.add_assoc] using h }
    let W := rt.toOrderedWord hX
    let s := rt.toCanonicalRealization hX
    have hp_mem : p ∈ (rt.a 0).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, by simpa [rt] using ht_dvd, rt.ne_zero 0⟩
    have hrange := Finset.range_orderEmbOfFin (rt.a 0).primeFactors rfl
    have hp_range : p ∈ Set.range ((rt.a 0).primeFactors.orderEmbOfFin rfl) := by
      rw [hrange]; exact hp_mem
    obtain ⟨i₀_raw, hi₀⟩ := hp_range
    let i₀ : Fin (W.w 0) := i₀_raw
    have hi₀_eq : s.P 0 i₀ = p := hi₀
    have he₀_pos : 0 < W.e 0 i₀ := W.e_pos 0 i₀
    have he₀_le : W.e 0 i₀ ≤ b := le_trans
      (Finset.single_le_sum (f := W.e 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)) (W.e_sum_le 0)
    let e₀_fin : Fin b := ⟨W.e 0 i₀ - 1, by omega⟩
    let S : Finset (Fin l) := Finset.univ.filter fun j => 1 < s.extraFactor i₀ j
    have hS_card : S.card ≤ b := (s.card_extraFactor_gt_one_lt (by omega) i₀).le
    let exps (j : Fin l) (k : Fin b) : Fin (b + 1) :=
      if hj : j ∈ S then
        let sig := sigma 1 (s.descProd i₀ j.castSucc)
        if hk : k.1 < sig.primeFactors.card then
          let q := sig.primeFactors.orderEmbOfFin rfl ⟨k.1, hk⟩
          let v := (s.extraFactor i₀ j).factorization q
          ⟨v, Nat.lt_succ_of_le (by
            have hE_le : s.extraFactor i₀ j ≤ X ^ b := by
              have hdvd : s.extraFactor i₀ j ∣ s.descProd i₀ j.succ := by
                rw [s.descProd_succ i₀ j]; exact dvd_mul_left _ _
              exact le_trans (Nat.le_of_dvd (lt_trans Nat.zero_lt_one (s.descProd_gt_one i₀ j.succ)) hdvd)
                (s.descProd_le_cap i₀ j.succ)
            have hq_mem : q ∈ sig.primeFactors := Finset.orderEmbOfFin_mem _ rfl _
            have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
            have hq_gt : X < q := by
              have hq_dvd_D : q ∣ s.descProd i₀ j.succ := by
                rw [s.descProd_succ i₀ j]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hq_mem) _
              have hq_dvd_a : q ∣ rt.a j.succ := by
                have hd : s.descProd i₀ j.succ ∣ s.term j.succ :=
                  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
                have htm : s.term j.succ = rt.a j.succ := rt.toOrderedRealization_term hX j.succ
                exact dvd_trans hq_dvd_D (htm ▸ hd)
              exact rt.rough j.succ q hq_prime hq_dvd_a
            have hpow : X ^ v ≤ s.extraFactor i₀ j := by
              calc
                X ^ v ≤ q ^ v := Nat.pow_le_pow_left hq_gt.le v
                _ ≤ s.extraFactor i₀ j :=
                  Nat.le_of_dvd (s.extraFactor_pos i₀ j) (Nat.ordProj_dvd _ q)
            exact (Nat.pow_le_pow_iff_right (by omega : 1 < X)).mp (le_trans hpow hE_le))⟩
        else 0
      else 0
    refine ⟨(e₀_fin, S, exps), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card, fun j hj => by
      funext k; simp [exps, hj]⟩, ?_⟩
    -- Prove by induction on `k ≤ l` that `replayTraceGo ... k = s.descProd i₀ k`.
    have hreplay : ∀ k : Fin (l + 1),
        replayTraceGo b l p (e₀_fin.1 + 1) (fun j r => (exps j r).1) k.1 = s.descProd i₀ k := by
      intro k
      induction k using Fin.induction with
      | zero =>
        have hR0 : W.reachedSet i₀ 0 = {i₀} := by
          ext i
          rw [W.mem_reachedSet_iff, Finset.mem_singleton]
          constructor
          · intro h
            rcases Relation.ReflTransGen.cases_tail h with heq | ⟨_, _, ⟨t', _, _, _, heq, _⟩⟩
            · exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            · exfalso
              have := congrArg (fun x : W.Vertex => x.1.1) heq
              simp at this
          · rintro rfl; exact Relation.ReflTransGen.refl
        dsimp [replayTraceGo, Realization.descProd]
        rw [hR0, Finset.prod_singleton, hi₀_eq]
        congr 1
        change e₀_fin.1 + 1 = W.e 0 i₀
        dsimp [e₀_fin]; omega
      | succ j ih =>
        change replayTraceGo b l p (e₀_fin.1 + 1) (fun j r => (exps j r).1) (j.1 + 1) =
          s.descProd i₀ j.succ
        rw [replayTraceGo]
        simp only [j.2, dite_true, Fin.eta]
        simp only [Fin.val_castSucc] at ih
        rw [ih, replayStep, s.descProd_succ i₀ j]
        dsimp only
        congr 1
        let sig := sigma 1 (s.descProd i₀ j.castSucc)
        have hsig_card_le : sig.primeFactors.card ≤ b := by
          have hsig_dvd : sig ∣ rt.a j.succ := by
            have h1 : sig ∣ s.descProd i₀ j.succ := by
              rw [s.descProd_succ i₀ j]; exact dvd_mul_right _ _
            have h2 : s.descProd i₀ j.succ ∣ rt.a j.succ := by
              have h2' : s.descProd i₀ j.succ ∣ (rt.toOrderedRealization hX).2.term j.succ :=
                Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
              rwa [rt.toOrderedRealization_term hX j.succ] at h2'
            exact dvd_trans h1 h2
          exact le_trans (Finset.card_le_card (Nat.primeFactors_mono hsig_dvd (rt.ne_zero j.succ)))
            (rt.card_primeFactors_le hX j.succ)
        by_cases hjS : j ∈ S
        · have hE_supp : (s.extraFactor i₀ j).primeFactors ⊆ sig.primeFactors := by
            intro q hq
            rw [Nat.mem_primeFactors] at hq ⊢
            refine ⟨hq.1, ?_, by
              have := lt_sigma_one (s.descProd_gt_one i₀ j.castSucc); omega⟩
            have hq_div : q ∣ s.extraFactor i₀ j := hq.2.1
            unfold Realization.extraFactor at hq_div
            obtain ⟨r_idx, hr_mem, hr_dvd⟩ := (hq.1.prime.dvd_finsetProd_iff _).mp hq_div
            have heq := (Nat.prime_dvd_prime_iff_eq hq.1 (s.prime j.succ r_idx)).mp
              (hq.1.dvd_of_dvd_pow hr_dvd)
            rw [heq]
            obtain ⟨i_src, hi_src, hm_pos⟩ := (W.mem_reachedSet_succ_iff i₀ j r_idx).mp hr_mem
            have hcop : ∀ i ∈ W.reachedSet i₀ j.castSucc, ∀ i' ∈ W.reachedSet i₀ j.castSucc, i ≠ i' →
                Nat.Coprime (s.P j.castSucc i ^ W.e j.castSucc i)
                  (s.P j.castSucc i' ^ W.e j.castSucc i') := by
              intro i _ i' _ hii'
              exact ((s.prime j.castSucc i).coprime_iff_not_dvd.mpr fun h =>
                hii' (s.inj j.castSucc ((Nat.prime_dvd_prime_iff_eq (s.prime j.castSucc i)
                  (s.prime j.castSucc i')).mp h))).pow _ _
            change s.P j.succ r_idx ∣ sigma 1 (∏ i ∈ W.reachedSet i₀ j.castSucc,
              s.P j.castSucc i ^ W.e j.castSucc i)
            rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_prod _ _ hcop]
            refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hi_src)
            rw [← U_prime_eq_sigma (s.prime j.castSucc i_src), s.eq_transfer j i_src]
            exact dvd_trans (dvd_pow_self _ hm_pos.ne')
              (Finset.dvd_prod_of_mem _ (Finset.mem_univ r_idx))
          have hE_eq : s.extraFactor i₀ j =
              ∏ q ∈ sig.primeFactors, q ^ (s.extraFactor i₀ j).factorization q := by
            conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (s.extraFactor_pos i₀ j).ne',
              Finsupp.prod, Nat.support_factorization]
            refine Finset.prod_subset hE_supp fun q _ hqn => ?_
            have hz : (s.extraFactor i₀ j).factorization q = 0 := by
              rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hqn
            simp [hz]
          rw [hE_eq]
          refine Finset.prod_bij (fun r _ => sig.primeFactors.orderEmbOfFin rfl r)
            (fun r _ => Finset.orderEmbOfFin_mem _ rfl r)
            (fun r₁ _ r₂ _ h => (sig.primeFactors.orderEmbOfFin rfl).injective h) ?_ ?_
          · intro q hq
            have hr := Finset.range_orderEmbOfFin sig.primeFactors rfl
            have : q ∈ Set.range (sig.primeFactors.orderEmbOfFin rfl) := by rw [hr]; exact hq
            obtain ⟨r, rfl⟩ := this
            exact ⟨r, Finset.mem_univ r, rfl⟩
          · intro r _
            have hrb : r.1 < b := lt_of_lt_of_le r.2 hsig_card_le
            simp only [hrb, dite_true, exps, hjS, r.2, Fin.eta]
            rfl
        · have hE1 : s.extraFactor i₀ j = 1 := by
            have hp_pos := s.extraFactor_pos i₀ j
            have hnot : ¬ (1 < s.extraFactor i₀ j) := by
              simpa [S] using hjS
            omega
          rw [hE1]
          refine Finset.prod_eq_one fun r _ => ?_
          by_cases hrb : r.1 < b
          · simp [hrb, exps, hjS]
          · simp [hrb]
    have hrep_last := hreplay (Fin.last l)
    simp only [Fin.val_last] at hrep_last
    rw [hrep_last]
    -- By reachability over `b` consecutive segments of length `R`, `descProd (Fin.last l) = rt.a (Fin.last l)`.
    have hreach_all : W.reachedSet i₀ (Fin.last l) = Finset.univ := by
      ext j_end
      rw [W.mem_reachedSet_iff]
      simp only [Finset.mem_univ, iff_true]
      let seg (k : Fin b) : ℕ × ℕ := (k.1 * R, (k.1 + 1) * R)
      have hseg_lt : ∀ k : Fin b, (seg k).1 < (seg k).2 := fun k =>
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k.1) hR
      have hseg_end : ∀ k : Fin b, (seg k).2 ≤ l := fun k =>
        Nat.mul_le_mul_right R k.2
      have hseg_ord : ∀ k₁ k₂ : Fin b, k₁ < k₂ → (seg k₁).2 ≤ (seg k₂).1 := fun k₁ k₂ hlt =>
        Nat.mul_le_mul_right R (Fin.lt_def.mp hlt)
      refine s.reachability (by omega) seg hseg_lt hseg_end hseg_ord (fun k => ?_) i₀ j_end
      have hkt : t.1 + k.1 * R + R ≤ N := by
        have h1 : (k.1 + 1) * R ≤ l := hseg_end k
        have h2 : (k.1 + 1) * R = k.1 * R + R := Nat.succ_mul k.1 R
        omega
      have hc := hconn (t.1 + k.1 * R) hkt
      have hlen1 : (k.1 + 1) * R - k.1 * R = R := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      have hlen2 : t.1 + k.1 * R + R - (t.1 + k.1 * R) = R := Nat.add_sub_cancel_left _ _
      have hconn_of_orbit_eq : ∀ {L₁ L₂ : ℕ} (hL : L₁ = L₂)
          (r₁ : RoughOrbit X b L₁) (r₂ : RoughOrbit X b L₂),
          (∀ j : Fin (L₁ + 1), r₁.a j = r₂.a ⟨j.1, by omega⟩) →
          (r₂.toOrderedWord hX).IsConnected →
          (r₁.toOrderedWord hX).IsConnected := by
        intro L₁ L₂ hL r₁ r₂ ha h2
        subst hL
        have hr_eq : r₁ = r₂ := by
          cases r₁; cases r₂; congr; funext j; exact ha j
        rwa [hr_eq]
      rw [rt.toOrderedWord_slice_eq hX (seg k).1 (seg k).2 (hseg_lt k).le (hseg_end k)]
      refine hconn_of_orbit_eq (hlen1.trans hlen2.symm) _ _ (fun j => ?_) hc
      dsimp [RoughOrbit.slice, rt, seg]
      congr 1; ext; dsimp; omega
    have hD_eq : s.descProd i₀ (Fin.last l) = rt.a (Fin.last l) := by
      unfold Realization.descProd
      rw [hreach_all]
      exact rt.toOrderedRealization_term hX (Fin.last l)
    rw [hD_eq]
    rfl
  choose code hcode_mem hcode_eq using hex_code
  have hcode_inj : Set.InjOn (fun t : {x // x ∈ V_early} => code t.1 t.2) Set.univ := by
    intro t₁ _ t₂ _ heq
    have hval := hcode_eq t₁.1 t₁.2
    have hval2 := hcode_eq t₂.1 t₂.2
    dsimp only at heq
    rw [heq] at hval
    have ha_eq : r.a ⟨t₁.1.1 + l, by have := (Finset.mem_filter.mp t₁.2).2; omega⟩ =
        r.a ⟨t₂.1.1 + l, by have := (Finset.mem_filter.mp t₂.2).2; omega⟩ :=
      hval.symm.trans hval2
    have hidx := r.strictMono.injective ha_eq
    have hnat : t₁.1.1 + l = t₂.1.1 + l := congrArg Fin.val hidx
    ext; omega
  have hearly_le : V_early.card ≤ validCodes.card := by
    have h1 : V_early.card = Fintype.card {x // x ∈ V_early} := (Fintype.card_coe V_early).symm
    have h2 : validCodes.card = Fintype.card {c // c ∈ validCodes} := (Fintype.card_coe validCodes).symm
    rw [h1, h2]
    refine Fintype.card_le_of_injective (fun t => ⟨code t.1 t.2, hcode_mem t.1 t.2⟩) ?_
    intro t₁ t₂ h
    exact hcode_inj trivial trivial (congrArg Subtype.val h)
  calc
    V.card = V_early.card + V_late.card := hsplit
    _ ≤ validCodes.card + l := Nat.add_le_add hearly_le hlate_le
    _ = l + validCodes.card := Nat.add_comm _ _
    _ ≤ b * R + b * ∑ s ∈ Finset.range (b + 1), Nat.choose l s * (b + 1) ^ (b * s) :=
      Nat.add_le_add_left hvalid_card _

/-- **Greedy extraction of pairwise prime-disjoint windows (§2):**
Given a rough orbit of length `N` (`X ≥ 2`), window length `L ≤ N`, and a uniform bound `M`
on the number of dates divisible by any single prime, there exist at least
`(N - L + 1) / (b * (L + 1)^2 * M + 1)` starting dates whose length-`L` slices have pairwise
disjoint prime sets. -/
theorem RoughOrbit.greedy_disjoint_windows {X b N L M : ℕ} (hX : 2 ≤ X) (hLN : L ≤ N)
    (r : RoughOrbit X b N)
    (hvisit : ∀ p, p.Prime → (Finset.univ.filter fun t : Fin (N + 1) => p ∣ r.a t).card ≤ M) :
    ∃ C : Finset (Fin (N - L + 1)),
      (N - L + 1) / (b * (L + 1) ^ 2 * M + 1) ≤ C.card ∧
      ∀ s₁ ∈ C, ∀ s₂ ∈ C, s₁ ≠ s₂ →
        Disjoint
          ((r.slice s₁.1 (s₁.1 + L) (by omega) (by omega)).toOrderedRealization hX).2.primeSet
          ((r.slice s₂.1 (s₂.1 + L) (by omega) (by omega)).toOrderedRealization hX).2.primeSet := by
  classical
  let Pset (s : Fin (N - L + 1)) : Finset ℕ :=
    ((r.slice s.1 (s.1 + L) (by omega) (by omega)).toOrderedRealization hX).2.primeSet
  let K := b * (L + 1) ^ 2 * M + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  -- Bound the number of windows overlapping a given window `s` in at least one prime.
  have hoverlap : ∀ s : Fin (N - L + 1),
      (Finset.univ.filter fun s' : Fin (N - L + 1) => ¬ Disjoint (Pset s) (Pset s')).card ≤ K := by
    intro s
    have hP_card : (Pset s).card ≤ b * (L + 1) := by
      have h := ((r.slice s.1 (s.1 + L) (by omega) (by omega)).toOrderedRealization hX).2.card_primeSet_le
      have hlen : s.1 + L - s.1 = L := Nat.add_sub_cancel_left s.1 L
      simpa [Pset, hlen] using h
    have hP_mem_prime : ∀ s' p, p ∈ Pset s' →
        p.Prime ∧ ∃ k : Fin (L + 1), p ∣ r.a ⟨s'.1 + k.1, by omega⟩ := by
      intro s' p hp
      rw [Realization.mem_primeSet_iff] at hp
      obtain ⟨t, i, rfl⟩ := hp
      have hpr := ((r.slice s'.1 (s'.1 + L) (by omega) (by omega)).toOrderedRealization hX).2.prime t i
      refine ⟨hpr, ⟨t.1, by have := t.2; omega⟩, ?_⟩
      have hdvd : ((r.slice s'.1 (s'.1 + L) (by omega) (by omega)).toOrderedRealization hX).2.P t i ∣
          ((r.slice s'.1 (s'.1 + L) (by omega) (by omega)).toOrderedRealization hX).2.term t := by
        refine dvd_trans (dvd_pow_self _ (((r.slice s'.1 (s'.1 + L) (by omega) (by omega)).toOrderedRealization hX).1.e_pos t i).ne') ?_
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rw [RoughOrbit.toOrderedRealization_term] at hdvd
      exact hdvd
    have hsub : (Finset.univ.filter fun s' : Fin (N - L + 1) => ¬ Disjoint (Pset s) (Pset s')) ⊆
        (Pset s).biUnion fun p =>
          (Finset.univ.filter fun d : Fin (N + 1) => p ∣ r.a d).biUnion fun d =>
            Finset.univ.filter fun s' : Fin (N - L + 1) => s'.1 ≤ d.1 ∧ d.1 ≤ s'.1 + L := by
      intro s' hs'
      have hnd := (Finset.mem_filter.mp hs').2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨p, hp1, hp2⟩ := hnd
      obtain ⟨_, k, hk⟩ := hP_mem_prime s' p hp2
      refine Finset.mem_biUnion.mpr ⟨p, hp1, Finset.mem_biUnion.mpr ⟨⟨s'.1 + k.1, by omega⟩, ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp; omega⟩
    have hcard_d : ∀ d : Fin (N + 1),
        (Finset.univ.filter fun s' : Fin (N - L + 1) => s'.1 ≤ d.1 ∧ d.1 ≤ s'.1 + L).card ≤ L + 1 := by
      intro d
      have hinj : Set.InjOn (fun s' : Fin (N - L + 1) => d.1 - s'.1)
          (Finset.univ.filter fun s' : Fin (N - L + 1) => s'.1 ≤ d.1 ∧ d.1 ≤ s'.1 + L) := by
        intro s₁ hs₁ s₂ hs₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hs₁).2
        have h2 := (Finset.mem_filter.mp hs₂).2
        ext; omega
      have hsub_r : ((Finset.univ.filter fun s' : Fin (N - L + 1) => s'.1 ≤ d.1 ∧ d.1 ≤ s'.1 + L).image
          fun s' => d.1 - s'.1) ⊆ Finset.range (L + 1) := by
        intro x hx
        obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hx
        have h1 := (Finset.mem_filter.mp hs').2
        exact Finset.mem_range.mpr (by omega)
      calc
        _ = ((Finset.univ.filter fun s' : Fin (N - L + 1) => s'.1 ≤ d.1 ∧ d.1 ≤ s'.1 + L).image
            fun s' => d.1 - s'.1).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (L + 1)).card := Finset.card_le_card hsub_r
        _ = L + 1 := Finset.card_range (L + 1)
    calc
      (Finset.univ.filter fun s' : Fin (N - L + 1) => ¬ Disjoint (Pset s) (Pset s')).card
          ≤ ∑ p ∈ Pset s,
              ∑ d ∈ Finset.univ.filter (fun d : Fin (N + 1) => p ∣ r.a d),
                (Finset.univ.filter fun s' : Fin (N - L + 1) => s'.1 ≤ d.1 ∧ d.1 ≤ s'.1 + L).card := by
            refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
            exact Finset.sum_le_sum fun p _ => Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Pset s, ∑ _d ∈ Finset.univ.filter (fun d : Fin (N + 1) => p ∣ r.a d), (L + 1) :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun d _ => hcard_d d
      _ ≤ ∑ p ∈ Pset s, M * (L + 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (hvisit p (hP_mem_prime s p hp).1)
      _ = (Pset s).card * (M * (L + 1)) := by simp
      _ ≤ (b * (L + 1)) * (M * (L + 1)) := Nat.mul_le_mul_right _ hP_card
      _ ≤ K := by dsimp [K]; nlinarith
  -- Greedy induction on any subset `S` of available starting dates.
  have hgreedy : ∀ (n : ℕ) (S : Finset (Fin (N - L + 1))), S.card ≤ n →
      ∃ C : Finset (Fin (N - L + 1)), C ⊆ S ∧ S.card ≤ K * C.card ∧
        ∀ s₁ ∈ C, ∀ s₂ ∈ C, s₁ ≠ s₂ → Disjoint (Pset s₁) (Pset s₂) := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
      exact ⟨∅, by simp [hS0], by simp [hS0], by simp⟩
    | succ n ih =>
      intro S hS
      by_cases hne : S.Nonempty
      · obtain ⟨s, hs⟩ := hne
        let S' := S.filter fun s' => Disjoint (Pset s) (Pset s')
        have hlt : S'.card < S.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩)
          have hmem : s ∈ S' := heq ▸ hs
          have hdisj : Disjoint (Pset s) (Pset s) := (Finset.mem_filter.mp hmem).2
          have hnonemp : (Pset s).Nonempty := by
            let W := ((r.slice s.1 (s.1 + L) (by omega) (by omega)).toOrderedRealization hX).1
            let P := ((r.slice s.1 (s.1 + L) (by omega) (by omega)).toOrderedRealization hX).2.P
            exact ⟨P 0 ⟨0, W.w_pos 0⟩, (Realization.mem_primeSet_iff _ _).mpr ⟨0, ⟨0, W.w_pos 0⟩, rfl⟩⟩
          exact hnonemp.ne_empty (disjoint_self.mp hdisj)
        obtain ⟨C', hC'sub, hC'card, hC'disj⟩ := ih S' (by omega)
        have hs_not : s ∉ C' := fun h => by
          have hmem := hC'sub h
          have hdisj : Disjoint (Pset s) (Pset s) := (Finset.mem_filter.mp hmem).2
          have hnonemp : (Pset s).Nonempty := by
            let W := ((r.slice s.1 (s.1 + L) (by omega) (by omega)).toOrderedRealization hX).1
            let P := ((r.slice s.1 (s.1 + L) (by omega) (by omega)).toOrderedRealization hX).2.P
            exact ⟨P 0 ⟨0, W.w_pos 0⟩, (Realization.mem_primeSet_iff _ _).mpr ⟨0, ⟨0, W.w_pos 0⟩, rfl⟩⟩
          exact hnonemp.ne_empty (disjoint_self.mp hdisj)
        refine ⟨insert s C', Finset.insert_subset_iff.mpr ⟨hs, hC'sub.trans (Finset.filter_subset _ _)⟩, ?_, ?_⟩
        · have hrem : (S.filter fun s' => ¬ Disjoint (Pset s) (Pset s')).card ≤ K :=
            le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))) (hoverlap s)
          have hpart : S'.card + (S.filter fun s' => ¬ Disjoint (Pset s) (Pset s')).card = S.card :=
            Finset.card_filter_add_card_filter_not (s := S) (p := fun s' => Disjoint (Pset s) (Pset s'))
          rw [Finset.card_insert_of_notMem hs_not, Nat.mul_add, Nat.mul_one]
          omega
        · intro s₁ h₁ s₂ h₂ hne'
          simp only [Finset.mem_insert] at h₁ h₂
          rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
          · exact absurd rfl hne'
          · exact (Finset.mem_filter.mp (hC'sub h₂)).2
          · exact (Finset.mem_filter.mp (hC'sub h₁)).2.symm
          · exact hC'disj s₁ h₁ s₂ h₂ hne'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨∅, by simp [hne], by simp [hne], by simp⟩
  obtain ⟨C, _, hCcard, hCdisj⟩ := hgreedy (N - L + 1) Finset.univ (by simp)
  refine ⟨C, ?_, hCdisj⟩
  rw [Finset.card_univ, Fintype.card_fin] at hCcard
  have hcomm : N - L + 1 ≤ C.card * K := by rwa [Nat.mul_comm]
  exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm] at hcomm)

end Research410.CP238
