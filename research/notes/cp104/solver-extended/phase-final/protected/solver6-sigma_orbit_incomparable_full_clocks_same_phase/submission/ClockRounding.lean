import Submission.ClockPacketTransport
import Mathlib.Tactic

namespace Solver6.ClockRounding

open ArithmeticFunction

def clock (n p : ℕ) : ℕ := n.factorization p + 1

def ClockCompatible (b n : ℕ) : Prop :=
  b ∣ n ∧ ∀ p ∈ b.primeFactors, clock b p ∣ clock n p

theorem ClockCompatible.clock_dvd {b n : ℕ} (h : ClockCompatible b n) (p : ℕ) :
    clock b p ∣ clock n p := by
  classical
  by_cases hp : p ∈ b.primeFactors
  · exact h.2 p hp
  · have hz : b.factorization p = 0 := by
      by_contra hn
      apply hp
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hn
    simp [clock, hz]

def SiteChain {ι : Type*} (ambient : ι → ℕ) : Prop :=
  ∀ p i j, p ∈ (ambient i).primeFactors → p ∈ (ambient j).primeFactors →
    clock (ambient i) p ∣ clock (ambient j) p ∨
    clock (ambient j) p ∣ clock (ambient i) p

theorem common_clock_at_prime {ι : Type*} [Nonempty ι] (ambient : ι → ℕ)
    (p v : ℕ) (hp : p.Prime) (hpos : ∀ i, ambient i ≠ 0)
    (hpow : ∀ i, p ^ v ∣ ambient i)
    (hchain : ∀ i j, clock (ambient i) p ∣ clock (ambient j) p ∨
      clock (ambient j) p ∣ clock (ambient i) p) :
    ∃ c : ℕ, (∃ i, c = clock (ambient i) p) ∧ v + 1 ≤ c ∧
      (∀ i, c ∣ clock (ambient i) p) := by
  classical
  have hfound : ∃ c : ℕ, ∃ i, c = clock (ambient i) p := by
    let i := Classical.choice (inferInstance : Nonempty ι)
    exact ⟨clock (ambient i) p, i, rfl⟩
  let c := Nat.find hfound
  obtain ⟨i₀, hi₀⟩ : ∃ i, c = clock (ambient i) p := Nat.find_spec hfound
  have hmin (i : ι) : c ≤ clock (ambient i) p := Nat.find_min' hfound ⟨i, rfl⟩
  have hcover : v + 1 ≤ c := by
    rw [hi₀]
    exact Nat.succ_le_succ ((hp.pow_dvd_iff_le_factorization (hpos i₀)).mp (hpow i₀))
  refine ⟨c, ⟨i₀, hi₀⟩, hcover, ?_⟩
  intro i
  rcases hchain i₀ i with h | h
  · rwa [hi₀]
  · have hbound : clock (ambient i) p ≤ c := by
      rw [hi₀]
      exact Nat.le_of_dvd (by simp [clock]) h
    rw [le_antisymm (hmin i) hbound]

theorem common_round {ι : Type*} [Nonempty ι] (ambient : ι → ℕ) (m : ℕ)
    (hm : m ≠ 0) (hpos : ∀ i, ambient i ≠ 0)
    (hdiv : ∀ i, m ∣ ambient i) (hchain : SiteChain ambient) :
    ∃ b : ℕ, b ≠ 0 ∧ m ∣ b ∧
      (∀ i, ClockCompatible b (ambient i)) ∧
      ∀ p ∈ b.primeFactors, ∃ i, clock b p = clock (ambient i) p := by
  classical
  have hcommon (p : ℕ) (hp : p ∈ m.primeFactors) :
      ∃ c : ℕ, (∃ i, c = clock (ambient i) p) ∧ clock m p ≤ c ∧
        (∀ i, c ∣ clock (ambient i) p) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hmem (i : ι) : p ∈ (ambient i).primeFactors :=
      Nat.primeFactors_mono (hdiv i) (hpos i) hp
    have hpom : p ^ m.factorization p ∣ m :=
      (hprime.pow_dvd_iff_le_factorization hm).2 le_rfl
    exact common_clock_at_prime ambient p (m.factorization p) hprime hpos
      (fun i => hpom.trans (hdiv i))
      (fun i j => hchain p i j (hmem i) (hmem j))
  let c (p : ℕ) : ℕ := if hp : p ∈ m.primeFactors then
    Classical.choose (hcommon p hp) else 1
  have hc (p : ℕ) (hp : p ∈ m.primeFactors) :
      (∃ i, c p = clock (ambient i) p) ∧ clock m p ≤ c p ∧
        (∀ i, c p ∣ clock (ambient i) p) := by
    simpa only [c, dif_pos hp] using Classical.choose_spec (hcommon p hp)
  let b : ℕ := ∏ p ∈ m.primeFactors, p ^ (c p - 1)
  have hterm (p : ℕ) (hp : p ∈ m.primeFactors) : p ^ (c p - 1) ≠ 0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr hterm
  have hfac (p : ℕ) :
      b.factorization p = if p ∈ m.primeFactors then c p - 1 else 0 := by
    change (∏ q ∈ m.primeFactors, q ^ (c q - 1)).factorization p = _
    rw [Nat.factorization_prod hterm]
    rw [Finsupp.finsetSum_apply]
    calc
      ∑ q ∈ m.primeFactors, (q ^ (c q - 1)).factorization p =
          ∑ q ∈ m.primeFactors, if q = p then c q - 1 else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hq).factorization]
        by_cases hpq : p = q <;> simp [eq_comm, hpq]
      _ = _ := by simp
  have hsupport : b.primeFactors ⊆ m.primeFactors := by
    intro p hp
    by_contra hnot
    have hzero : b.factorization p = 0 := by simp [hfac, hnot]
    have hnonzero : b.factorization p ≠ 0 := by
      have hs : p ∈ b.factorization.support := by rwa [Nat.support_factorization]
      exact Finsupp.mem_support_iff.mp hs
    exact hnonzero hzero
  have hclock (p : ℕ) (hp : p ∈ m.primeFactors) : clock b p = c p := by
    have hposc := (hc p hp).2.1
    simp only [clock] at hposc ⊢
    rw [hfac, if_pos hp]
    omega
  refine ⟨b, hb, (Nat.factorization_le_iff_dvd hm hb).1 ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ m.primeFactors
    · have h := (hc p hp).2.1
      rw [hfac, if_pos hp]
      simp only [clock] at h
      omega
    · have hzero : m.factorization p = 0 := by
        have hs : p ∉ m.factorization.support := by rwa [Nat.support_factorization]
        by_contra hn
        exact hs (Finsupp.mem_support_iff.mpr hn)
      rw [hzero]
      exact Nat.zero_le _
  · intro i
    refine ⟨(Nat.factorization_le_iff_dvd hb (hpos i)).1 ?_, ?_⟩
    · intro p
      by_cases hp : p ∈ m.primeFactors
      · have hcd := (hc p hp).2.2 i
        rw [← hclock p hp] at hcd
        have hle := Nat.le_of_dvd (by simp [clock]) hcd
        simp only [clock] at hle
        omega
      · simp [hfac, hp]
    · intro p hp
      rw [hclock p (hsupport hp)]
      exact (hc p (hsupport hp)).2.2 i
  · intro p hp
    rw [hclock p (hsupport hp)]
    exact (hc p (hsupport hp)).1

end Solver6.ClockRounding

#check @Solver6.ClockRounding.common_clock_at_prime
#print axioms Solver6.ClockRounding.common_clock_at_prime
#check @Solver6.ClockRounding.common_round
#print axioms Solver6.ClockRounding.common_round
