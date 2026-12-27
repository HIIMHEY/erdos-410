module

public import Erdos410.CP238Chunks

@[expose] public section

/-!
# CP238 §8. Taking successive pieces from either end

A chain stores the boundaries of the selected intervals. Weak inequalities
allow a full-rank block to consist of a single date. Connected padding
intervals will impose a strict inequality separately.
-/

namespace Research410.CP238.Family

structure Chain (R : ℕ → ℕ → Prop) (n a c : ℕ) where
  point : ℕ → ℕ
  first : point 0 = a
  last : point n = c
  step : ∀ i < n, point i ≤ point (i+1)
  edge : ∀ i < n, R (point i) (point (i+1))

namespace Chain
variable {R : ℕ → ℕ → Prop} {n a c d : ℕ}

def nil (a : ℕ) : Chain R 0 a a := ⟨fun _ => a, rfl, rfl, fun _ _ => le_rfl, fun _ h => by omega⟩

lemma mono (p : Chain R n a c) {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) : p.point i ≤ p.point j := by
  induction h with
  | refl => exact le_rfl
  | @step j h ih => exact (ih (by omega)).trans (p.step j hj)

lemma bounds (p : Chain R n a c) {i : ℕ} (hi : i ≤ n) : a ≤ p.point i ∧ p.point i ≤ c :=
  ⟨p.first.symm.le.trans (p.mono (Nat.zero_le _) hi), (p.mono hi le_rfl).trans p.last.le⟩

def before (p : Chain R (n+1) a c) : Chain R n a (p.point n) :=
  ⟨p.point,p.first,rfl,fun i hi => p.step i (by omega),fun i hi => p.edge i (by omega)⟩

def prepend (p : Chain R n c d) (h : a ≤ c) (he : R a c) : Chain R (n+1) a d := by
  let q : ℕ → ℕ
    | 0 => a
    | i+1 => p.point i
  refine ⟨q,rfl,p.last,?_,?_⟩
  · intro i hi
    cases i with
    | zero => change a ≤ p.point 0; rwa [p.first]
    | succ i => exact p.step i (by omega)
  · intro i hi
    cases i with
    | zero => change R a (p.point 0); rwa [p.first]
    | succ i => exact p.edge i (by omega)

def append (p : Chain R n a c) (h : c ≤ d) (he : R c d) : Chain R (n+1) a d := by
  let q := fun i => if i ≤ n then p.point i else d
  have hk {i : ℕ} (hi : i < n) : q i = p.point i ∧ q (i+1) = p.point (i+1) := by
    simp only [q, if_pos hi.le, if_pos (Nat.succ_le_of_lt hi), and_self]
  have hbd : q n = c ∧ q (n+1) = d := by simp [q,p.last]
  refine ⟨q,by simp [q,p.first],hbd.2,?_,?_⟩
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hs | rfl
    · rw [(hk hs).1,(hk hs).2]; exact p.step i hs
    · rwa [hbd.1,hbd.2]
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hs | rfl
    · rw [(hk hs).1,(hk hs).2]; exact p.edge i hs
    · rwa [hbd.1,hbd.2]

end Chain

variable {b X L m : ℕ} {W : OrderedWord b L} {Q : Family b} {R : ℕ → ℕ → Prop}

lemma Piece.bounds {a c : ℕ} (h : Piece Q X W a c) : a ≤ c ∧ c ≤ L := by
  obtain ⟨ha,hc,_⟩ := h
  exact ⟨ha,hc⟩

lemma Chain.to_chunks {n a c : ℕ} (p : Chain R n a c) (hc : c ≤ L)
    (cost : ∀ a c, R a c → Piece (chunks Q m) X W a c) : Piece (chunks Q (m*n)) X W a c := by
  induction n generalizing c with
  | zero =>
    obtain rfl : a = c := p.first.symm.trans p.last
    exact Piece.nil hc
  | succ n ih =>
    have hpc : p.point n ≤ c := (p.bounds (Nat.le_succ n)).2
    have hp := ih p.before (hpc.trans hc)
    have he := cost _ _ (p.edge n (Nat.lt_succ_self n))
    rw [p.last] at he
    simpa only [Nat.mul_succ] using hp.chunks_append he

lemma peel_left (cost : ∀ a c, R a c → Piece (chunks Q m) X W a c)
    (next : ∀ a c, a ≤ c → c ≤ L → Piece (chunks Q m) X W a c ∨ ∃ d ≤ c, R a d)
    (n : ℕ) {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    Piece (chunks Q (m*(n+1))) X W a c ∨ ∃ d ≤ c, Nonempty (Chain R n a d) := by
  induction n generalizing a c with
  | zero => exact Or.inr ⟨a,ha,⟨Chain.nil a⟩⟩
  | succ n ih =>
    rcases next a c ha hc with hh | ⟨d,hd,hr⟩
    · exact Or.inl (hh.chunks_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    · have hp := cost a d hr
      rcases ih hd hc with rest | ⟨e,he,⟨p⟩⟩
      · have heq : m + m*(n+1) = m*(n+1+1) :=
          (Nat.add_comm _ _).trans (Nat.mul_succ m (n+1)).symm
        exact Or.inl (heq ▸ hp.chunks_append rest)
      · exact Or.inr ⟨e,he,⟨p.prepend hp.bounds.1 hr⟩⟩

lemma peel_right (cost : ∀ a c, R a c → Piece (chunks Q m) X W a c)
    (next : ∀ a c, a ≤ c → c ≤ L → Piece (chunks Q m) X W a c ∨ ∃ d, a ≤ d ∧ R d c)
    (n : ℕ) {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    Piece (chunks Q (m*(n+1))) X W a c ∨ ∃ d, a ≤ d ∧ Nonempty (Chain R n d c) := by
  induction n generalizing a c with
  | zero => exact Or.inr ⟨c,ha,⟨Chain.nil c⟩⟩
  | succ n ih =>
    rcases next a c ha hc with hh | ⟨d,hd,hr⟩
    · exact Or.inl (hh.chunks_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    · have hp := cost d c hr
      rcases ih hd (hp.bounds.1.trans hc) with rest | ⟨e,he,⟨p⟩⟩
      · exact Or.inl (by simpa only [Nat.mul_succ] using rest.chunks_append hp)
      · exact Or.inr ⟨e,he,⟨p.append hp.bounds.1 hr⟩⟩

end Research410.CP238.Family
