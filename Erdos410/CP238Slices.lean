module

public import Erdos410.CP238Few

@[expose] public section

/-!
# CP238 §8. Compatibility of word intervals with changes of origin
-/

namespace Research410.CP238.OrderedWord
variable {b L L' : ℕ}

lemma heq_of_raw {W : OrderedWord b L} {V : OrderedWord b L'} (h : L = L')
    (hw : ∀ (i : Fin (L+1)) (j : Fin (L'+1)), i.val = j.val → W.raw.1 i = V.raw.1 j)
    (he : ∀ (i : Fin (L+1)) (j : Fin (L'+1)), i.val = j.val → W.raw.2.1 i = V.raw.2.1 j)
    (hm : ∀ (i : Fin L) (j : Fin L'), i.val = j.val → W.raw.2.2 i = V.raw.2.2 j) : HEq W V := by
  subst L'
  exact heq_of_eq (raw_injective (Prod.ext (funext (fun i => hw i i rfl))
    (Prod.ext (funext (fun i => he i i rfl)) (funext (fun i => hm i i rfl)))))

lemma slice_full (W : OrderedWord b L) : W.slice 0 L (Nat.zero_le _) le_rfl = W := by
  apply raw_injective
  refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (funext fun t => ?_))
  · exact congrArg W.raw.1 (show (⟨0+t.val,by omega⟩ : Fin (L+1)) = t from Fin.ext (Nat.zero_add _))
  · exact congrArg W.raw.2.1 (show (⟨0+t.val,by omega⟩ : Fin (L+1)) = t from Fin.ext (Nat.zero_add _))
  · exact congrArg W.raw.2.2 (show (⟨0+t.val,by omega⟩ : Fin L) = t from Fin.ext (Nat.zero_add _))

lemma slice_nested (W : OrderedWord b L) {a c u v i j : ℕ}
    (ha : a ≤ c) (hc : c ≤ L) (hi : i ≤ j) (hj : j ≤ c-a)
    (hu : u ≤ v) (hv : v ≤ L) (hu' : a+i = u) (hv' : a+j = v) :
    HEq ((W.slice a c ha hc).slice i j hi hj) (W.slice u v hu hv) := by
  apply heq_of_raw (by omega)
  · intro t s h
    exact congrArg W.raw.1 (show (⟨a+(i+t.val),by omega⟩ : Fin (L+1)) =
      ⟨u+s.val,by omega⟩ from Fin.ext (by dsimp; omega))
  · intro t s h
    exact congrArg W.raw.2.1 (show (⟨a+(i+t.val),by omega⟩ : Fin (L+1)) =
      ⟨u+s.val,by omega⟩ from Fin.ext (by dsimp; omega))
  · intro t s h
    exact congrArg W.raw.2.2 (show (⟨a+(i+t.val),by omega⟩ : Fin L) =
      ⟨u+s.val,by omega⟩ from Fin.ext (by dsimp; omega))

lemma heq_property (P : ∀ n, OrderedWord b n → Prop)
    {W : OrderedWord b L} {V : OrderedWord b L'} (h : L = L') (he : HEq W V) :
    P L W ↔ P L' V := by
  subst L'
  rw [eq_of_heq he]

end Research410.CP238.OrderedWord
