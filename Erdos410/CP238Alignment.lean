module

public import Erdos410.CP238ExactClass

@[expose] public section

/-!
# CP238 §8. Aligning realizations and representations on fixed ends
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord
variable {b L r X : ℕ} {W U' : OrderedWord b L}
  {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]

def OrderedWord.WordIso.slice (f : WordIso W U') (a c : ℕ) (ha : a ≤ c) (hc : c ≤ L) :
    WordIso (W.slice a c ha hc) (U'.slice a c ha hc) where
  perm t := f.perm ⟨a+t.val,by omega⟩
  e_eq t i := f.e_eq ⟨a+t.val,by omega⟩ i
  m_eq t i j := f.m_eq ⟨a+t.val,by omega⟩ i j

lemma OrderedWord.WordIso.connected_slice (f : WordIso W U') {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    (W.slice a c ha hc).IsConnected ↔ (U'.slice a c ha hc).IsConnected :=
  wordIso_isConnected (f.slice a c ha hc)

lemma Rich.transport {ξ : ℝ} (h : Rich X ξ W) (f : WordIso W U') : Rich X ξ U' := by
  obtain ⟨I,hI,s,hc,hd⟩ := h
  exact ⟨I,hI,fun i => (s i).transport f,hc,fun i j hij => by
    simpa only [Realization.transport_primeSet] using hd i j hij⟩

namespace VarWordRep
variable (V : VarWordRep P W) (f : WordIso W U')

def transport : VarWordRep P U' where
  poly t i := V.poly t ((f.perm t).symm i)
  deg t i := V.deg t _
  trans t i := V.trans t _
  row t i := by
    have he : W.e t.castSucc ((f.perm t.castSucc).symm i) = U'.e t.castSucc i := f.inv.e_eq _ _
    rw [← he,V.row]
    refine (Finset.prod_equiv (f.perm t.succ).symm (by simp) fun j _ => ?_).symm
    have hm : W.m t ((f.perm t.castSucc).symm i) ((f.perm t.succ).symm j) = U'.m t i j := f.inv.m_eq _ _ _
    rw [hm]

lemma transport_exactAt (t : Fin L) (h : V.ExactAt t) : (V.transport f).ExactAt t := by
  intro v i
  change U'.e t.castSucc i * v.poleOrder (V.f t.castSucc ((f.perm t.castSucc).symm i)) =
    ∑ j, U'.m t i j * v.poleOrder (V.f t.succ ((f.perm t.succ).symm j))
  have he : W.e t.castSucc ((f.perm t.castSucc).symm i) = U'.e t.castSucc i := f.inv.e_eq _ _
  rw [← he, h v ((f.perm t.castSucc).symm i)]
  refine (Finset.sum_equiv (f.perm t.succ).symm (by simp) fun j _ => ?_).symm
  have hm : W.m t ((f.perm t.castSucc).symm i) ((f.perm t.succ).symm j) = U'.m t i j := f.inv.m_eq _ _ _
  rw [hm]

lemma transport_exact (h : V.Exact) : (V.transport f).Exact :=
  fun t => V.transport_exactAt f t (h t)

lemma transport_matches {s : Realization X b L W} (h : V.Matches s) :
    (V.transport f).Matches (s.transport f) := by
  obtain ⟨z,hz,hm⟩ := h
  exact ⟨z,hz,fun t i => hm t ((f.perm t).symm i)⟩

lemma transport_span : (V.transport f).span = V.span := by
  have h : Set.range (fun v : U'.Vertex => Ideal.Quotient.mk P ((V.transport f).poly v.1 v.2)) =
      Set.range (fun v : W.Vertex => Ideal.Quotient.mk P (V.poly v.1 v.2)) := by
    ext y
    constructor
    · rintro ⟨⟨t,i⟩,rfl⟩
      exact ⟨⟨t,(f.perm t).symm i⟩,rfl⟩
    · rintro ⟨⟨t,i⟩,rfl⟩
      exact ⟨⟨t,f.perm t i⟩,by simp [transport]⟩
  unfold span
  rw [h]

lemma transport_rank : (V.transport f).rank = V.rank := by
  unfold rank
  rw [V.transport_span f]

end VarWordRep
end Research410.CP238
