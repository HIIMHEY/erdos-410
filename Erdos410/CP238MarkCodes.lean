module

public import Erdos410.CP238FixedCandidates

@[expose] public section

/-!
# CP238 §8. Coding the rank blocks by their marked dates
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord Family

abbrev MarkCode (J l : ℕ) := (Fin (J+1) → Fin (l+1)) × (Fin J → Fin (l+1))

lemma markCode_card (J l : ℕ) : Fintype.card (MarkCode J l) = (l+1)^(J+1+J) := by
  simp only [MarkCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add]

lemma Family.Chain.eq_of_point {R : ℕ → ℕ → Prop} {n a c : ℕ} {p q : Chain R n a c}
    (h : p.point = q.point) : p = q := by cases p; cases q; cases h; rfl

lemma EndRanges.eq_of_points {b l J : ℕ} {Y : OrderedWord b l} {F G : EndRanges Y J}
    (hp : F.groups.point = G.groups.point) (hm : F.middle = G.middle) : F = G := by
  have hg := Chain.eq_of_point hp
  cases F
  cases G
  cases hg
  cases hm
  rfl

variable {b L r X w R D k J a c : ℕ} {ξ : ℝ} {W : OrderedWord b L} {Y : OrderedWord b (c-a)}
  {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime] {V : VarWordRep P W}

abbrev GroupChain (V : VarWordRep P W) (X w R D k : ℕ) (ξ : ℝ) (J a c : ℕ) :=
  Chain (V.PaddedRank X w R D k ξ) J a c

namespace GroupChain
variable (q : GroupChain V X w R D k ξ J a c)

def pivot (i : Fin J) : ℕ := (q.edge i.val i.isLt).choose

lemma fullRank (i : Fin J) : V.FullRank (k+1) (q.point i.val) (q.pivot i) :=
  (q.edge i.val i.isLt).choose_spec.1

def padding (i : Fin J) : Chain W.ConnectedInterval b (q.pivot i) (q.point (i.val+1)) :=
  Classical.choice (q.edge i.val i.isLt).choose_spec.2.1

lemma before_pivot (i : Fin J) : q.point i.val ≤ q.pivot i := (q.fullRank i).choose

lemma after_pivot (i : Fin J) : q.pivot i ≤ q.point (i.val+1) :=
  ((q.padding i).first.symm.le.trans ((q.padding i).bounds (Nat.zero_le b)).2)

def code : MarkCode J (c-a) :=
  ⟨fun i => ⟨q.point i.val-a, Nat.lt_succ_of_le (Nat.sub_le_sub_right (q.bounds (Nat.le_of_lt_succ i.isLt)).2 _)⟩,
   fun i => ⟨q.pivot i-a, Nat.lt_succ_of_le (Nat.sub_le_sub_right ((q.after_pivot i).trans (q.bounds i.isLt).2) _)⟩⟩

def ranges (E : EndView W a c Y) : EndRanges Y J where
  groups :=
    { point := fun i => q.point (min i J)-a
      first := by rw [min_eq_left (Nat.zero_le _),q.first,Nat.sub_self]
      last := by rw [min_self,q.last]
      step i hi := by
        rw [min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)]
        exact Nat.sub_le_sub_right (q.step i hi) _
      edge i hi := by
        rw [min_eq_left (Nat.succ_le_of_lt hi)]
        exact Nat.sub_le_sub_right (q.bounds hi).2 _ }
  middle i := q.pivot i-a
  start_le i := by
    change q.point (min i.val J)-a ≤ q.pivot i-a
    rw [min_eq_left i.isLt.le]
    exact Nat.sub_le_sub_right (q.before_pivot i) _
  middle_le i := by
    change q.pivot i-a ≤ q.point (min (i.val+1) J)-a
    rw [min_eq_left (Nat.succ_le_of_lt i.isLt)]
    exact Nat.sub_le_sub_right (q.after_pivot i) _
  padding i := by
    change Nonempty (Chain Y.ConnectedInterval b (q.pivot i-a) (q.point (min (i.val+1) J)-a))
    rw [min_eq_left (Nat.succ_le_of_lt i.isLt)]
    exact ⟨((q.padding i).shift E.le E.bound ((q.bounds i.isLt.le).1.trans (q.before_pivot i))
      (q.bounds i.isLt).2).aligned E.iso⟩

lemma ranges_lo (E : EndView W a c Y) (i : Fin J) : a+(q.ranges E).lo i = q.point i.val := by
  change a+(q.point (min i.val J)-a) = _
  rw [min_eq_left i.isLt.le,Nat.add_sub_of_le (q.bounds i.isLt.le).1]

lemma ranges_middle (E : EndView W a c Y) (i : Fin J) : a+(q.ranges E).middle i = q.pivot i :=
  Nat.add_sub_of_le ((q.bounds i.isLt.le).1.trans (q.before_pivot i))

lemma ranges_hi (E : EndView W a c Y) (i : Fin J) : a+(q.ranges E).hi i = q.point (i.val+1) := by
  change a+(q.point (min (i.val+1) J)-a) = _
  rw [min_eq_left (Nat.succ_le_of_lt i.isLt),Nat.add_sub_of_le (q.bounds i.isLt).1]

private lemma slice_rank_congr {a c a' c' : ℕ} (ha : a = a') (hc : c = c')
    (h : a ≤ c) (hL : c ≤ L) (h' : a' ≤ c') (hL' : c' ≤ L) :
    (V.slice a c h hL).rank = (V.slice a' c' h' hL').rank := by subst a'; subst c'; rfl

lemma end_link (E : EndView W a c Y) (hr : V.rank = k+1) : E.Link V (q.ranges E) := by
  constructor
  · intro i
    obtain ⟨h₁,h₂,he⟩ := q.fullRank i
    exact (slice_rank_congr (q.ranges_lo E i) (q.ranges_middle E i) _ _ h₁ h₂).trans (he.trans hr.symm)
  · intro i
    rw [q.ranges_middle E i,q.ranges_hi E i]
    exact ⟨q.padding i⟩

lemma ranges_eq_of_code {r' : ℕ} {T : OrderedWord b L} {Q : Ideal (MvPolynomial (Fin r') ℂ)} [Q.IsPrime]
    {V' : VarWordRep Q T} (q' : GroupChain V' X w R D k ξ J a c)
    (E : EndView W a c Y) (E' : EndView T a c Y) (h : q.code = q'.code) : q.ranges E = q'.ranges E' := by
  apply EndRanges.eq_of_points
  · funext i
    exact congrArg (fun g : MarkCode J (c-a) => (g.1 ⟨min i J, Nat.lt_succ_of_le (min_le_right _ _)⟩).val) h
  · funext i
    exact congrArg (fun g : MarkCode J (c-a) => (g.2 i).val) h

end GroupChain
end Research410.CP238
