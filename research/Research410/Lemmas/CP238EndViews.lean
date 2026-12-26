import Research410.Lemmas.CP238CommonEnds

/-!
# CP238 §8. Restricting an aligned end to a marked block
-/

noncomputable section
namespace Research410.CP238
open OrderedWord Family

variable {b L X a c : ℕ} {W : OrderedWord b L} {Y : OrderedWord b (c-a)}

structure EndView (W : OrderedWord b L) (a c : ℕ) (Y : OrderedWord b (c-a)) where
  le : a ≤ c
  bound : c ≤ L
  iso : WordIso (W.slice a c le bound) Y

namespace EndView
variable (E : EndView W a c Y)

def realization (s : Realization X b L W) : Realization X b (c-a) Y :=
  (s.slice a c E.le E.bound).transport E.iso

lemma realization_subset (s : Realization X b L W) : (E.realization s).primeSet ⊆ s.primeSet := by
  unfold realization
  rw [Realization.transport_primeSet]
  exact s.slice_subset E.le E.bound

variable {lo hi : ℕ} (hl : lo ≤ hi) (hh : hi ≤ c-a)

include hl hh in
private lemma inner_size : lo+(hi-lo) ≤ c-a := (Nat.add_sub_of_le hl).le.trans hh

include E hh in
private lemma outer_bound : a+hi ≤ L :=
  (Nat.add_le_add_left hh a).trans ((Nat.add_sub_of_le E.le).le.trans E.bound)

private def inner (t : Fin (hi-lo+1)) : Fin (c-a+1) := blockDate lo (inner_size hl hh) t

private lemma date_identity (t : Fin (hi-lo+1)) :
    blockDate (a+lo) (show a+lo+(hi-lo) ≤ L by rw [Nat.add_assoc,Nat.add_sub_of_le hl]; exact E.outer_bound hh) t =
      shiftDate a c L E.le E.bound (inner hl hh t) := Fin.ext (Nat.add_assoc _ _ _)

private def label (t : Fin (hi-lo+1)) :
    Fin (W.w (blockDate (a+lo) (show a+lo+(hi-lo) ≤ L by rw [Nat.add_assoc,Nat.add_sub_of_le hl]; exact E.outer_bound hh) t)) ≃
      Fin ((Y.slice lo hi hl hh).w t) :=
  (finCongr (congrArg W.w (E.date_identity hl hh t))).trans (E.iso.perm (inner hl hh t))

def align : AlignedBlock W (a+lo) (a+hi) (Y.slice lo hi hl hh) where
  size := by rw [Nat.add_assoc,Nat.add_sub_of_le hl]
  bound := E.outer_bound hh
  label := E.label hl hh
  exp t i := by
    have h := congrArg (fun v : W.Vertex => W.e v.1 v.2) (vertex_eq_of_date (E.date_identity hl hh t) i)
    exact h.trans (E.iso.e_eq (inner hl hh t) _).symm

lemma align_point (s : Realization X b L W) : s.blockPoint (E.align hl hh).vertices =
    ((E.realization s).slice lo hi hl hh).blockPoint (Y.slice lo hi hl hh).blockVertices := by
  funext j
  let u := (Y.slice lo hi hl hh).blockVertices j
  let k := (E.iso.perm (inner hl hh u.1)).symm u.2
  have he := E.date_identity hl hh u.1
  have hv := vertex_eq_of_date (W := W) he.symm k
  exact (congrArg (fun v : W.Vertex => (s.P v.1 v.2 : ℤ)) hv).symm

end EndView
end Research410.CP238
