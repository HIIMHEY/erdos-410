module

public import Erdos410.CP238Alignment
public import Erdos410.CP238MiddleBound

@[expose] public section

/-!
# CP238 §8. Carrying the common numbering to the middle word
-/

noncomputable section
namespace Research410.CP238
open OrderedWord
variable {b L X : ℕ} {W T : OrderedWord b L}

lemma OrderedWord.WordIso.width_at (f : WordIso W T) (t : Fin (L+1)) : W.w t = T.w t := by
  simpa using Fintype.card_congr (f.perm t)

def OrderedWord.rename (W : OrderedWord b L) (p : ∀ t, Equiv.Perm (Fin (W.w t))) : OrderedWord b L where
  w := W.w
  w_pos := W.w_pos
  w_le := W.w_le
  e t i := W.e t ((p t).symm i)
  e_pos t i := W.e_pos t _
  e_sum_le t := by simpa only [Equiv.sum_comp] using W.e_sum_le t
  e_even t i := W.e_even t _
  m t i j := W.m t ((p t.castSucc).symm i) ((p t.succ).symm j)
  row_nonempty t i := by
    obtain ⟨j,hj⟩ := W.row_nonempty t ((p t.castSucc).symm i)
    exact ⟨p t.succ j,by simpa only [Equiv.symm_apply_apply] using hj⟩
  col_sum t j := by
    exact (Equiv.sum_comp (p t.castSucc).symm (fun i => W.m t i ((p t.succ).symm j))).trans
      (W.col_sum t ((p t.succ).symm j))

def OrderedWord.renameIso (W : OrderedWord b L) (p : ∀ t, Equiv.Perm (Fin (W.w t))) :
    WordIso W (W.rename p) where
  perm := p
  e_eq t i := by
    change W.e t ((p t).symm (p t i)) = _
    rw [Equiv.symm_apply_apply]
  m_eq t i j := by
    change W.m t ((p t.castSucc).symm (p t.castSucc i)) ((p t.succ).symm (p t.succ j)) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

def OrderedWord.endPerm (W : OrderedWord b L) (l : Equiv.Perm (Fin (W.w 0)))
    (r : Equiv.Perm (Fin (W.w (Fin.last L)))) (t : Fin (L+1)) : Equiv.Perm (Fin (W.w t)) :=
  if h : t = 0 then cast (congrArg (fun j => Equiv.Perm (Fin (W.w j))) h.symm) l
  else if h : t = Fin.last L then cast (congrArg (fun j => Equiv.Perm (Fin (W.w j))) h.symm) r
  else Equiv.refl _

lemma OrderedWord.endPerm_first (l : Equiv.Perm (Fin (W.w 0))) (r : Equiv.Perm (Fin (W.w (Fin.last L)))) :
    W.endPerm l r 0 = l := by simp [endPerm]

lemma OrderedWord.endPerm_last (hL : 0 < L) (l : Equiv.Perm (Fin (W.w 0)))
    (r : Equiv.Perm (Fin (W.w (Fin.last L)))) : W.endPerm l r (Fin.last L) = r := by
  have hn : Fin.last L ≠ 0 := fun h => hL.ne' (congrArg Fin.val h)
  simp [endPerm,hn]

namespace CurveWordRep
variable {r D : ℕ} {C : AffineCurve r D} (R : CurveWordRep C W) (f : WordIso W T)

def relabel : CurveWordRep C T where
  poly t i := R.poly t ((f.perm t).symm i)
  deg_le t _ := R.deg_le t _
  nonconst t i := R.nonconst t ((f.perm t).symm i)
  transfer_eq t i := by
    have he : W.e t.castSucc ((f.perm t.castSucc).symm i) = T.e t.castSucc i := f.inv.e_eq _ _
    rw [← he,R.transfer_eq]
    refine (Finset.prod_equiv (f.perm t.succ).symm (by simp) fun j _ => ?_).symm
    have hm : W.m t ((f.perm t.castSucc).symm i) ((f.perm t.succ).symm j) = T.m t i j := f.inv.m_eq _ _ _
    rw [hm]

lemma relabel_matches {z : Fin r → ℤ} {s : Realization X b L W} (h : R.MatchesIntRealization z s) :
    (R.relabel f).MatchesIntRealization z (s.transport f) :=
  ⟨h.1,fun t i => h.2 t ((f.perm t).symm i)⟩

end CurveWordRep

namespace MiddleRep
variable {rl rr D : ℕ} {C_left : AffineCurve rl D} {C_right : AffineCurve rr D}
  {E_left : CurveEnd C_left b} {E_right : CurveEnd C_right b}
  {v : CurveVal C_right.FuncField} {φ : AffineIsoC rr rl}

theorem of_endpoint_equivs (hL : 0 < L) (R : CurveWordRep C_right W)
    (p : Fin (W.w 0) ≃ Fin E_left.width) (q : Fin (W.w (Fin.last L)) ≃ Fin E_right.width)
    (hP : C_left.P = C_right.P.comap φ.toFun.pullback.toRingHom)
    (hfirst : ∀ i, W.e 0 i = E_left.exp (p i) ∧
      Ideal.Quotient.mk C_right.P (R.poly 0 i) =
        Ideal.Quotient.mk C_right.P (φ.toFun.pullback (E_left.poly (p i))))
    (hlast : ∀ i, W.e (Fin.last L) i = E_right.exp (q i) ∧
      Ideal.Quotient.mk C_right.P (R.poly (Fin.last L) i) = Ideal.Quotient.mk C_right.P (E_right.poly (q i)))
    (hpoles : ∀ t i, 0 < v.poleOrder (R.func t i))
    (hS : ∃ S : Finset (Fin rr → ℤ), middleThreshold rr D b < S.card ∧
      ∀ z ∈ S, ∃ s : Realization X b L W, R.MatchesIntRealization z s) :
    ∃ W' : OrderedWord b L, W'.key = W.key ∧ Nonempty (MiddleRep E_left E_right v X φ W') := by
  have hw₀ : W.w 0 = E_left.width := by simpa using Fintype.card_congr p
  have hw₁ : W.w (Fin.last L) = E_right.width := by simpa using Fintype.card_congr q
  let p₀ := p.trans (finCongr hw₀).symm
  let p₁ := q.trans (finCongr hw₁).symm
  let f := W.endPerm p₀ p₁
  let r := W.renameIso f
  let R' := R.relabel r
  refine ⟨W.rename f,OrderedWord.key_eq.mpr ⟨r.inv⟩,⟨⟨hP,R',hw₀,hw₁,?_,?_,?_,?_⟩⟩⟩
  · intro i
    change Fin (W.w 0) at i
    have h : p ((f 0).symm i) = Fin.cast hw₀ i := by
      rw [show f 0 = p₀ from W.endPerm_first p₀ p₁]
      simp [p₀]
    have hi := hfirst ((f 0).symm i)
    rw [h] at hi
    exact hi
  · intro i
    change Fin (W.w (Fin.last L)) at i
    have h : q ((f (Fin.last L)).symm i) = Fin.cast hw₁ i := by
      rw [show f (Fin.last L) = p₁ from W.endPerm_last hL p₀ p₁]
      simp [p₁]
    have hi := hlast ((f (Fin.last L)).symm i)
    rw [h] at hi
    exact hi
  · exact fun t i => hpoles t ((f t).symm i)
  · obtain ⟨S,hc,hm⟩ := hS
    refine ⟨S,hc,fun z hz => ?_⟩
    obtain ⟨s,hs⟩ := hm z hz
    exact ⟨s.transport r,R.relabel_matches r hs⟩

end MiddleRep
end Research410.CP238
