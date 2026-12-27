module

public import Erdos410.CP238EndViews

@[expose] public section

/-!
# CP238 §8. Reattaching the fixed outside pieces
-/

noncomputable section
namespace Research410.CP238
open OrderedWord Family

variable {b L a c : ℕ} {W T : OrderedWord b L}

lemma OrderedWord.key_eq_of_three_frames (h : a ≤ c) (hc : c ≤ L)
    (h₁ : (W.slice 0 a (Nat.zero_le _) (h.trans hc)).frame = (T.slice 0 a (Nat.zero_le _) (h.trans hc)).frame)
    (h₂ : (W.slice a c h hc).frame = (T.slice a c h hc).frame)
    (h₃ : (W.slice c L hc le_rfl).frame = (T.slice c L hc le_rfl).frame) : W.key = T.key := by
  obtain ⟨f⟩ := onInterval_of_frame_eq _ _ h₁
  obtain ⟨g⟩ := onInterval_of_frame_eq _ _ h₂
  obtain ⟨k⟩ := onInterval_of_frame_eq _ _ h₃
  exact ((f.glue g (Nat.zero_le _) h).glue k (Nat.zero_le _) hc).key_eq

private lemma key_eq_of_heq {k n : ℕ} {W T : OrderedWord b k} {W' T' : OrderedWord b n}
    (h : k = n) (hW : HEq W W') (hT : HEq T T') (he : W.key = T.key) : W'.key = T'.key := by
  subst n
  simpa only [← eq_of_heq hW, ← eq_of_heq hT] using he

lemma EndView.slice_key_eq {Y : OrderedWord b (c-a)} (A : EndView W a c Y) (B : EndView T a c Y)
    {lo hi : ℕ} (hl : lo ≤ hi) (hh : hi ≤ c-a) :
    (W.slice (a+lo) (a+hi) (Nat.add_le_add_left hl _) (by have := A.le; have := A.bound; omega)).key =
    (T.slice (a+lo) (a+hi) (Nat.add_le_add_left hl _) (by have := B.le; have := B.bound; omega)).key := by
  have g := (A.iso.thenIso B.iso.inv).slice lo hi hl hh
  exact key_eq_of_heq (by omega)
    (W.slice_nested A.le A.bound hl hh (Nat.add_le_add_left hl _) (by have := A.le; have := A.bound; omega) rfl rfl)
    (T.slice_nested B.le B.bound hl hh (Nat.add_le_add_left hl _) (by have := B.le; have := B.bound; omega) rfl rfl)
    (OrderedWord.key_eq.mpr ⟨g⟩)

lemma OrderedWord.slice_key_eq_of_dates {a' c' : ℕ} (ha : a = a') (hc : c = c')
    {h₁ : a ≤ c} {h₂ : c ≤ L} {h₁' : a' ≤ c'} {h₂' : c' ≤ L}
    (he : (W.slice a c h₁ h₂).key = (T.slice a c h₁ h₂).key) :
    (W.slice a' c' h₁' h₂').key = (T.slice a' c' h₁' h₂').key := by
  subst a'; subst c'; exact he

lemma three_frame_card_bound {I : Type} [Fintype I] (W : I → OrderedWord b L)
    (hW : Function.Injective fun i => (W i).key) (h : a ≤ c) (hc : c ≤ L)
    (hleft : ∀ u v, ((W u).slice 0 a (Nat.zero_le _) (h.trans hc)).key =
      ((W v).slice 0 a (Nat.zero_le _) (h.trans hc)).key)
    (hright : ∀ u v, ((W u).slice c L hc le_rfl).key = ((W v).slice c L hc le_rfl).key)
    (S : Finset (UnlabelledWord b (c-a))) (hm : ∀ u, ((W u).slice a c h hc).key ∈ S) :
    Fintype.card I ≤ S.card * frameCost b^3 := by
  let l := fun u => (W u).slice 0 a (Nat.zero_le _) (h.trans hc)
  let m := fun u => (W u).slice a c h hc
  let r := fun u => (W u).slice c L hc le_rfl
  let code : I → ↥S × ((Port b × Port b) × (Port b × Port b) × (Port b × Port b)) :=
    fun u => ⟨⟨(m u).key,hm u⟩,(l u).labels,(m u).labels,(r u).labels⟩
  have hi : Function.Injective code := by
    intro u v he
    apply hW
    exact key_eq_of_three_frames h hc
      (Prod.ext (hleft u v) (congrArg (fun e => e.2.1) he))
      (Prod.ext (congrArg (fun e => e.1.val) he) (congrArg (fun e => e.2.2.1) he))
      (Prod.ext (hright u v) (congrArg (fun e => e.2.2.2) he))
  have hh := Fintype.card_le_of_injective code hi
  simp only [Fintype.card_coe,Fintype.card_prod] at hh
  unfold frameCost
  simpa only [Fintype.card_prod,pow_succ,pow_zero,one_mul,mul_assoc] using hh

end Research410.CP238
