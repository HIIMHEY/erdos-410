import Submission.EndpointTypedWalk
import Submission.SigmaOrbitHeight


namespace Solver6.OrbitVisibility
open ArithmeticFunction Filter
open Solver6.SigmaHeight
open scoped BigOperators

noncomputable section

def orbit (n t : ℕ) : ℕ := (sigma 1)^[t] n
def seen (n T : ℕ) : Finset ℕ :=
  (Finset.range T).biUnion (fun t => (orbit n t).primeFactors)
def occurs (n T p : ℕ) : Finset ℕ := (Finset.range T).filter (fun t => p ∣ orbit n t)

private theorem weight_nonnegative (p : ℕ) : 0 ≤ primeWeight p := by
  unfold primeWeight
  positivity

private theorem orbit_ne {n : ℕ} (hn : n ≠ 0) (t : ℕ) : orbit n t ≠ 0 := by
  induction t with
  | zero => simpa [orbit] using hn
  | succ t ih =>
    exact ne_of_gt (by simpa [orbit, Function.iterate_succ_apply'] using sigma_pos 1 (orbit n t) ih)

private theorem orbit_step (n t : ℕ) : sigma 1 (orbit n t) = orbit n (t+1) :=
  (Function.iterate_succ_apply' _ _ _).symm

private theorem lt_sigma {n : ℕ} (hn : 1 < n) : n < sigma 1 n := by
  have hn0 : n ≠ 0 := by omega
  have hsub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [Nat.mem_divisors, hn0]
  have hsum := Finset.sum_le_sum_of_subset (f := fun q : ℕ => q) hsub
  have hins : (1 : ℕ) ∉ ({n} : Finset ℕ) := by simp; omega
  rw [Finset.sum_insert hins, Finset.sum_singleton] at hsum
  rw [sigma_one_apply]
  omega

private theorem growth (n : ℕ) (hn : 1<n) (t : ℕ) : n+t ≤ orbit n t := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    have h := lt_sigma (n:=orbit n t) (by omega)
    rw [orbit_step] at h
    omega

private theorem mono_height (n : ℕ) (hn : 1<n) : Monotone (orbitLogHeight n) := by
  apply monotone_nat_of_le_succ
  intro t
  have h := lt_sigma (n:=orbit n t) (by have := growth n hn t; omega)
  rw [orbit_step] at h
  apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (orbit_ne (by omega : n≠0) t))
  exact_mod_cast h.le

theorem weighted_gain_of_counts (n : ℕ) (hn : 1<n) (T : ℕ) (A : ℝ)
    (hc : ∀ p ∈ seen n T, ((occurs n T p).card : ℝ) ≤ A) :
    orbitLogHeight n T - orbitLogHeight n 0 ≤
      3 * A * ∑ p ∈ seen n T, primeWeight p := by
  classical
  let U := seen n T
  have row (t : ℕ) (ht : t∈Finset.range T) :
      ∑ p ∈ (orbit n t).primeFactors, primeWeight p =
      ∑ p ∈ U, (if p ∣ orbit n t then primeWeight p else 0) := by
    have eq : U.filter (fun p => p ∣ orbit n t) = (orbit n t).primeFactors := by
      ext p
      constructor
      · intro hp
        obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hp
        obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hm
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hv, hd, orbit_ne (by omega) t⟩
      · intro hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t,ht,hp⟩,Nat.dvd_of_mem_primeFactors hp⟩
    rw [← Finset.sum_filter,eq]
  have col (p : ℕ) : ∑ t ∈ Finset.range T, (if p ∣ orbit n t then primeWeight p else 0) =
        ((occurs n T p).card : ℝ)*primeWeight p := by
    rw [← Finset.sum_filter]
    simp [occurs]
  have inc (t : ℕ) : orbitLogHeight n (t+1)-orbitLogHeight n t ≤
      3 * ∑ p ∈ (orbit n t).primeFactors, primeWeight p := by
    simpa only [orbit, orbitLogHeight, Function.iterate_succ_apply'] using
      sigma_log_gain_le_three_prime_weight (orbit_ne (by omega : n≠0) t)
  have suminc := Finset.sum_le_sum (s:=Finset.range T) (fun t _ => inc t)
  rw [Finset.sum_range_sub, ← Finset.mul_sum] at suminc
  have total : (∑ t ∈ Finset.range T, ∑ p ∈ (orbit n t).primeFactors, primeWeight p)
      ≤ A * ∑ p ∈ U, primeWeight p := by
    calc
      _ = ∑ t ∈ Finset.range T, ∑ p ∈ U, (if p ∣ orbit n t then primeWeight p else 0) :=
        Finset.sum_congr rfl row
      _ = ∑ p ∈ U, ∑ t ∈ Finset.range T, (if p ∣ orbit n t then primeWeight p else 0) :=
        Finset.sum_comm
      _ = ∑ p ∈ U, ((occurs n T p).card : ℝ)*primeWeight p :=
        Finset.sum_congr rfl (fun p _ => col p)
      _ ≤ ∑ p ∈ U, A*primeWeight p := Finset.sum_le_sum
        (fun p hp => mul_le_mul_of_nonneg_right (hc p hp) (weight_nonnegative p))
      _ = _ := (Finset.mul_sum ..).symm
  dsimp [U] at total
  linarith only [suminc,total]

theorem seen_weight_bound (n : ℕ) (T K : ℕ) :
    ∑ p ∈ seen n T, primeWeight p ≤ shiftedPrimeHarmonic K +
      ((seen n T).card : ℝ)/((K : ℝ)+1) := by
  classical
  let U := seen n T
  have sub : U.filter (fun p => p<K) ⊆ K.primesBelow := by
    intro p hp
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hm
    exact Nat.mem_primesBelow.mpr ⟨hl,Nat.prime_of_mem_primeFactors hv⟩
  have hs : ∑ p ∈ U.filter (fun p => p<K), primeWeight p ≤ shiftedPrimeHarmonic K :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => weight_nonnegative p)
  calc
    _ ≤ ∑ p ∈ U, ((if p<K then primeWeight p else 0)+primeWeight K) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p<K
      · simp [hp,weight_nonnegative]
      · rw [if_neg hp,zero_add]
        exact one_div_le_one_div_of_le (by positivity) (by
          exact_mod_cast (show K+1 ≤ p+1 by omega))
    _ = (∑ p ∈ U.filter (fun p => p<K), primeWeight p) + (U.card : ℝ)/((K:ℝ)+1) := by
      simp [Finset.sum_add_distrib, Finset.sum_filter, nsmul_eq_mul, primeWeight, div_eq_mul_inv]
    _ ≤ _ := add_le_add_left hs _


/-- Every occurrence of a root prime on its phase propagates the indicated
infinite walk. Phases take their usual modular values and typed labels never repeat. -/
def Visible (a : ℕ → ℕ) (h : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i : Fin h,
    (∃ t : ℕ, t % h = i.val ∧ p ∣ a t) →
    ∃ (phase : ℕ → Fin h) (w : ℕ → ℕ),
      Function.Injective (fun k => (phase k,w k)) ∧
      (∀ k, (phase k).val = (i.val+k)%h) ∧
      (∀ k, (w k).Prime) ∧
      (∀ t : ℕ, t%h=i.val → p ∣ a t → ∀ k, w k ∣ a (t+k))

private theorem seen_card_bound (n : ℕ) (hn : 1<n) (T : ℕ) :
    ((seen n T).card : ℝ) ≤ (T : ℝ) * (orbitLogHeight n T / Real.log 2) := by
  have bound (t : ℕ) (ht : t∈Finset.range T) : ((orbit n t).primeFactors.card : ℝ)
      ≤ orbitLogHeight n T / Real.log 2 :=
    (card_prime_factors_le_log_div_log_two (orbit_ne (by omega) t)).trans
      (div_le_div_of_nonneg_right (mono_height n hn (Finset.mem_range.mp ht).le)
        (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
  have hc : (seen n T).card ≤ ∑ t ∈ Finset.range T, (orbit n t).primeFactors.card :=
    Finset.card_biUnion_le
  calc
    _ ≤ ∑ t ∈ Finset.range T, ((orbit n t).primeFactors.card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _t ∈ Finset.range T, orbitLogHeight n T / Real.log 2 :=
      Finset.sum_le_sum bound
    _ = _ := by simp [nsmul_eq_mul]

private theorem ray_phase_count (n : ℕ) (hn : 1<n) {h T K : ℕ} (hvis : Visible (orbit n) h)
    (p : ℕ) (hp : p.Prime) (i : Fin h) (hT : 0<T) (hk : 2*(h*K)≤T) :
    (((occurs n T p).filter (fun t => t%h=i.val)).card : ℝ) *
      Real.log ((K+1 : ℕ) : ℝ) ≤ 2*orbitLogHeight n (2*T) := by
  classical
  let S := (occurs n T p).filter (fun t => t%h=i.val)
  let U := Finset.Ico T (2*T)
  by_cases hem : S.Nonempty
  · obtain ⟨s,hs⟩ := hem
    have start (s : ℕ) (hs : s∈S) : s < T ∧ p∣orbit n s ∧ s%h=i.val := by
      obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hs
      have hpair := Finset.mem_filter.mp hm
      exact ⟨Finset.mem_range.mp hpair.1,hpair.2,hi⟩
    obtain ⟨phase,w,hi,hphase,hprime,hdiv⟩ := hvis p hp i ⟨s,(start s hs).2.2,(start s hs).2.1⟩
    have hend (u : ℕ) (hu : u∈U) : T≤u ∧ u<2*T := Finset.mem_Ico.mp hu
    have time (s : ℕ) (hs : s∈S) (u : ℕ) (hu : u∈U) : s≤u :=
      (start s hs).1.le.trans (hend u hu).1
    have hpack := Solver6.EndpointDoubleCounting.endpoint_log_bound_of_typed_walk
      S U h K i.val phase w (orbit n) hi hphase (fun t ht => (start t ht).2.2)
      time (fun u _ => Nat.pos_of_ne_zero (orbit_ne (by omega) u)) hprime (by
        intro t ht u hu
        have hsu := time t ht u hu
        have hrew : t+(u-t)=u := by omega
        simpa only [hrew] using hdiv t (start t ht).2.2 (start t ht).2.1 (u-t))
    have hupper : (∑ u ∈ U, Real.log (orbit n u : ℝ)) ≤ (T : ℝ)*orbitLogHeight n (2*T) := by
      calc
        _ ≤ ∑ _u ∈ U, orbitLogHeight n (2*T) := Finset.sum_le_sum
          (fun u hu => mono_height n hn (hend u hu).2.le)
        _ = _ := by simp [U, Nat.card_Ico, nsmul_eq_mul, show 2*T-T=T by omega]
    have hcard : U.card=T := by simp [U,Nat.card_Ico]; omega
    rw [hcard] at hpack
    have hcoeff : (T : ℝ) ≤ 2*((T-h*K : ℕ) : ℝ) := by
      exact_mod_cast (show T ≤ 2*(T-h*K) by omega)
    have hnon : 0 ≤ (S.card : ℝ)*Real.log ((K+1 : ℕ):ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1≤K+1 by omega)))
    have product := mul_le_mul_of_nonneg_left hcoeff hnon
    have hTall : 0<(T:ℝ) := by exact_mod_cast hT
    apply (le_of_mul_le_mul_right (a:= (T:ℝ)) ?_ hTall)
    dsimp only [S] at *
    nlinarith only [product,hpack,hupper]
  · have hh := Finset.not_nonempty_iff_eq_empty.mp hem
    change (S.card : ℝ)*_ ≤ _
    rw [hh]
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    have hpos := Nat.pos_of_ne_zero (orbit_ne (by omega : n≠0) (2*T))
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hpos))


theorem visible_finite_gain_bound (n : ℕ) (hn : 1<n) {h T K : ℕ} (hh : 0<h)
    (hvis : Visible (orbit n) h) (hT : 0<T) (hK : 0<K) (hk : 2*(h*K)≤T) :
    (orbitLogHeight n T - orbitLogHeight n 0) * Real.log ((K+1 : ℕ) : ℝ) ≤
      6*(h:ℝ)*orbitLogHeight n (2*T) * ∑ p ∈ seen n T, primeWeight p := by
  classical
  let D := Real.log ((K+1 : ℕ) : ℝ)
  have hD : 0<D := Real.log_pos (by exact_mod_cast (show 1<K+1 by omega))
  have count (p : ℕ) (hpU : p∈seen n T) :
      ((occurs n T p).card : ℝ) ≤ (2*(h:ℝ)*orbitLogHeight n (2*T))/D := by
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hpU
    have prime := Nat.prime_of_mem_primeFactors hv
    have partition := Finset.card_eq_sum_card_fiberwise
      (f:=fun t : ℕ => t%h) (s:=occurs n T p) (t:=Finset.range h)
      (fun t _ => Finset.mem_range.mpr (Nat.mod_lt t hh))
    have part : ((occurs n T p).card : ℝ) =
        ∑ i ∈ Finset.range h, (((occurs n T p).filter (fun t => t%h=i)).card : ℝ) := by
      exact_mod_cast partition
    apply (le_div_iff₀ hD).mpr
    rw [part, Finset.sum_mul]
    calc
      _ ≤ ∑ _i ∈ Finset.range h, 2*orbitLogHeight n (2*T) :=
        Finset.sum_le_sum (fun i hi => ray_phase_count n hn hvis p prime
          ⟨i,Finset.mem_range.mp hi⟩ hT hk)
      _ = _ := by simp [nsmul_eq_mul]; ring
  have prod := mul_le_mul_of_nonneg_right (weighted_gain_of_counts n hn T _ count) hD.le
  have flip : 3 * (2*(h:ℝ)*orbitLogHeight n (2*T)/D) *
      (∑ p ∈ seen n T, primeWeight p)*D =
      6*(h:ℝ)*orbitLogHeight n (2*T)*(∑ p ∈ seen n T, primeWeight p) := by
    field_simp; ring
  exact prod.trans_eq flip

theorem seen_weight_eventually_le (n : ℕ) (hn : 1<n) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ T : ℕ in atTop, (∑ p ∈ seen n T, primeWeight p) ≤ ε*Real.log (T:ℝ) := by
  obtain ⟨C,hC,henv⟩ := orbit_quadratic_envelope (by omega : n≠0)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (Solver6.PrimeHarmonic.shifted_prime_harmonic_eventually_le (by linarith : 0<ε/8))
  have htend : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max M 1),
    htend.eventually (eventually_ge_atTop ((4*C/Real.log 2)/(ε/2)))] with T ht hcst
  have ht1 : 1≤T := (le_max_right _ _).trans ht
  have hR : (1:ℝ) ≤ (T:ℝ) := by exact_mod_cast ht1
  have hp : shiftedPrimeHarmonic (T^4) ≤ (ε/8)*(4*Real.log (T:ℝ)) := by
    simpa only [shiftedPrimeHarmonic, primeWeight, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      using hM (T^4) (((le_max_left _ _).trans ht).trans (Nat.le_self_pow (by decide) T))
  have hconst : 4*C/Real.log 2 ≤ (ε/2)*Real.log (T:ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ (by linarith : 0<ε/2)).mp hcst
  have hsquare : ((T:ℝ)+1)^2 ≤ (2*T:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hcube : (T:ℝ)^3 ≤ (T:ℝ)^4 := pow_le_pow_right₀ hR (by decide)
  have hpoly : (T:ℝ)*((T:ℝ)+1)^2 ≤ 4*((T:ℝ)^4+1) := by
    nlinarith only [mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg T),hcube]
  have hsize := seen_card_bound n hn T
  rw [← mul_div_assoc] at hsize
  have hsize' := (le_div_iff₀ hl).mp hsize
  have hsize'' := mul_le_mul_of_nonneg_left (henv T) (Nat.cast_nonneg T)
  have htail : ((seen n T).card : ℝ)/(((T^4 : ℕ):ℝ)+1) ≤ 4*C/Real.log 2 := by
    rw [Nat.cast_pow]
    apply (div_le_div_iff₀ (by positivity) hl).mpr
    nlinarith only [hsize', hsize'', mul_le_mul_of_nonneg_left hpoly hC.le]
  linarith only [seen_weight_bound n T (T^4),hp,htail,hconst]


private theorem numerical_doubling {A A0 B W D h : ℝ}
    (h0 : 2*A0≤A) (hB : 0≤B) (hD : 0<D)
    (hsmall : 1000*h*W≤2*D) (hmain : (A-A0)*D≤6*h*B*W) :
    32*A ≤ B := by
  apply le_of_mul_le_mul_right (a:=D) ?_ hD
  nlinarith only [mul_le_mul_of_nonneg_left hsmall hB,
    mul_le_mul_of_nonneg_right h0 hD.le, hmain, mul_nonneg hB hD.le]

private theorem impossible_doublings (F : ℕ → ℝ) (K : ℕ) (hpos : 0<F K)
    (C : ℝ) (cap : ∀ m≥K, F m ≤ C*(m:ℝ)^4)
    (inc : ∀ m≥K, 32*F m ≤ F (2*m)) : False := by
  have hdom (j : ℕ) : K ≤ 2^j*K := by
    simpa only [one_mul] using Nat.mul_le_mul_right K (show 1 ≤ (2:ℕ)^j from Nat.one_le_two_pow)
  have grow (j : ℕ) : (32:ℝ)^j * F K ≤ F (2^j*K) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      calc
        _ = 32*((32:ℝ)^j * F K) := by ring
        _ ≤ 32*F (2^j*K) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ F (2*(2^j*K)) := inc _ (hdom j)
        _ = _ := by congr 1; ring
  have bounded (j : ℕ) : (2:ℝ)^j * F K ≤ C*(K:ℝ)^4 := by
    have both := (grow j).trans (cap _ (hdom j))
    have h32 : (32:ℝ)^j = 16^j*2^j := by rw [← mul_pow]; norm_num
    have h16 : ((2:ℝ)^j)^4 = 16^j := by
      rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
    push_cast at both
    rw [h32,mul_pow,h16] at both
    apply le_of_mul_le_mul_left (a:=(16:ℝ)^j) ?_ (by positivity)
    nlinarith only [both]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (C*(K:ℝ)^4/F K) (by norm_num : (1:ℝ)<2)
  have hgt := (div_lt_iff₀ hpos).mp hj
  linarith only [hgt,bounded j]

/-- On a true orbit it is impossible to propagate an injectively typed walk
from every occurrence of every prime on each of finitely many phases. -/
theorem no_total_visibility (n h : ℕ) (hn : 1<n) (hh : 0<h) :
    ¬ Visible (orbit n) h := by
  intro hvis
  have hreal : (0:ℝ)<h := by exact_mod_cast hh
  have pos : (0:ℝ)<1000*h := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 (seen_weight_eventually_le n hn (ε:=1/(1000*h)) (by positivity))
  obtain ⟨C,hC,henv⟩ := orbit_quadratic_envelope (by omega : n≠0)
  let K0 := max M (max (2*h) n)
  have basic {k : ℕ} (hk : K0≤k) : M≤k ∧ 2*h≤k ∧ n≤k := by
    dsimp [K0] at hk; omega
  have inc (k : ℕ) (hk : K0≤k) : 32*orbitLogHeight n (k^2) ≤ orbitLogHeight n ((2*k)^2) := by
    obtain ⟨hm,hph,hnk⟩ := basic hk
    have hkpos : 0<k := by omega
    have hsq : k≤k^2 := Nat.le_self_pow (by decide) k
    have hpack := visible_finite_gain_bound n hn hh hvis (T:=k^2) (K:=k)
      (by positivity) hkpos (by
        have x := Nat.mul_le_mul_right k hph
        simpa only [pow_two, Nat.mul_assoc] using x)
    have hW := hM (k^2) (hm.trans hsq)
    have logk : Real.log (k:ℝ) ≤ Real.log ((k+1:ℕ):ℝ) :=
      Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast k.le_succ)
    rw [Nat.cast_pow, Real.log_pow] at hW
    have hW' : 1000*(h:ℝ)*(∑ p ∈ seen n (k^2), primeWeight p) ≤
        2*Real.log ((k+1:ℕ):ℝ) := by
      have m := mul_le_mul_of_nonneg_left hW pos.le
      have hp : 1000*(h:ℝ)*(1/(1000*h))=1 := by field_simp
      nlinarith only [m,hp,logk,show 1000*(h:ℝ)*(1/(1000*h))*(2*Real.log (k:ℝ)) =
        2*Real.log (k:ℝ) by rw [hp,one_mul]]
    have hhalf : 2*orbitLogHeight n 0 ≤ orbitLogHeight n (k^2) := by
      have hnum : n^2 ≤ orbit n (k^2) :=
        (Nat.pow_le_pow_left hnk 2).trans (by have := growth n hn (k^2); omega)
      have hl := Real.log_le_log (by positivity : (0:ℝ)<(n^2:ℕ)) (by exact_mod_cast hnum :
        ((n^2:ℕ):ℝ) ≤ (orbit n (k^2):ℝ))
      simpa [orbitLogHeight,orbit,Real.log_pow] using hl
    have hout := numerical_doubling hhalf (B:=orbitLogHeight n (2*k^2))
      (Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
        (orbit_ne (by omega : n≠0) (2*k^2))))) (Real.log_pos (by exact_mod_cast
        (show 1<k+1 by omega))) hW' hpack
    exact hout.trans (mono_height n hn (by nlinarith : 2*k^2 ≤ (2*k)^2))
  have start : 0 < orbitLogHeight n (K0^2) := Real.log_pos (by
    exact_mod_cast (show 1 < orbit n (K0^2) by have := growth n hn (K0^2); omega))
  apply impossible_doublings (fun k => orbitLogHeight n (k^2)) K0 start (4*C) ?_ inc
  intro k hk
  have hk1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by have := (basic hk).2.2; omega)
  have hsq : (1:ℝ)≤(k:ℝ)^2 := one_le_pow₀ hk1
  have hpow := pow_le_pow_left₀ (by positivity : 0≤(k:ℝ)^2+1)
    (by linarith : (k:ℝ)^2+1 ≤ 2*(k:ℝ)^2) 2
  have hbound := henv (k^2)
  rw [Nat.cast_pow] at hbound
  nlinarith only [hbound, mul_le_mul_of_nonneg_left hpow hC.le]

#print axioms no_total_visibility

end
end Solver6.OrbitVisibility
