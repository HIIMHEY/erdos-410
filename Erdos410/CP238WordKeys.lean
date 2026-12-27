module

public import Erdos410.CP238Transfers

@[expose] public section

/-!
# CP238 §§8–9. Counting up to per-date permutations

A word class together with the two endpoint numberings determines a
word up to permutations fixing its endpoints. This keeps the price of
joining two words bounded independently of their lengths.
-/

noncomputable section
namespace Research410.CP238
namespace OrderedWord

variable {b L n : ℕ}

def key (W : OrderedWord b L) : UnlabelledWord b L := Quotient.mk (wordSetoid b L) W

lemma key_eq {W V : OrderedWord b L} : W.key = V.key ↔ WordEquiv W V :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (wordSetoid b L) W V h⟩

def WordIso.inv {W V : OrderedWord b L} (f : WordIso W V) : WordIso V W where
  perm t := (f.perm t).symm
  e_eq t i := by simpa using (f.e_eq t ((f.perm t).symm i)).symm
  m_eq t i j := by
    simpa using (f.m_eq t ((f.perm _).symm i) ((f.perm _).symm j)).symm

def WordIso.thenIso {W V U : OrderedWord b L} (f : WordIso W V) (g : WordIso V U) :
    WordIso W U where
  perm t := (f.perm t).trans (g.perm t)
  e_eq t i := (g.e_eq t _).trans (f.e_eq t i)
  m_eq t i j := (g.m_eq t _ _).trans (f.m_eq t i j)

def WordIso.ident (W : OrderedWord b L) : WordIso W W :=
  ⟨fun _ => Equiv.refl _, fun _ _ => rfl, fun _ _ _ => rfl⟩

def representative (u : UnlabelledWord b L) : OrderedWord b L := Quotient.out u

lemma key_representative (u : UnlabelledWord b L) : (representative u).key = u :=
  Quotient.out_eq _

def toRep (W : OrderedWord b L) : WordIso W (representative W.key) :=
  Classical.choice (key_eq.mp (key_representative W.key).symm)

lemma e_le (W : OrderedWord b L) (t : Fin (L+1)) (i : Fin (W.w t)) : W.e t i ≤ b :=
  (Finset.single_le_sum (f := W.e t) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (W.e_sum_le _)

/-- A finite coding for any *fixed* length. Only lengths zero and one
will be used for absolute bounds. -/
def raw (W : OrderedWord b L) :
    (Fin (L+1) → Fin (b+1)) × (Fin (L+1) → Fin b → Fin (b+1)) ×
      (Fin L → Fin b → Fin b → Fin (b+1)) :=
  ⟨fun t => ⟨W.w t, Nat.lt_succ_of_le (W.w_le t)⟩,
   fun t i => if h : i.val < W.w t then
     ⟨W.e t ⟨i.val,h⟩, Nat.lt_succ_of_le (W.e_le _ _)⟩ else 0,
   fun t i j => if h : i.val < W.w t.castSucc ∧ j.val < W.w t.succ then
     ⟨W.m t ⟨i.val,h.1⟩ ⟨j.val,h.2⟩, Nat.lt_succ_of_le (W.m_le _ _ _)⟩ else 0⟩

lemma raw_injective : Function.Injective (raw (b := b) (L := L)) := by
  rintro ⟨w,hw,wb,e,he,eb,ee,m,hm,mc⟩ ⟨v,hv,vb,f,hf,fb,fe,g,hg,gc⟩ h
  have hwv : w = v := funext fun t => congrArg Fin.val (congrFun (congrArg Prod.fst h) t)
  subst v
  have hef : e = f := by
    funext t i
    let j : Fin b := ⟨i.val, i.isLt.trans_le (wb t)⟩
    have ht := congrArg Fin.val (congrFun (congrFun (congrArg (fun p => p.2.1) h) t) j)
    simpa [raw, j, i.isLt] using ht
  subst f
  have hmg : m = g := by
    funext t i j
    let k : Fin b := ⟨i.val, i.isLt.trans_le (wb _)⟩
    let l : Fin b := ⟨j.val, j.isLt.trans_le (wb _)⟩
    have ht := congrArg Fin.val (congrFun (congrFun (congrFun
      (congrArg (fun p => p.2.2) h) t) k) l)
    simpa [raw, k, l, i.isLt, j.isLt] using ht
  subst g
  rfl

instance : Finite (OrderedWord b L) := Finite.of_injective raw raw_injective
instance : Fintype (OrderedWord b L) := Fintype.ofFinite _

abbrev Port (b : ℕ) := Fin b → Fin b

def WordIso.port {W V : OrderedWord b L} (f : WordIso W V) (t : Fin (L+1)) : Port b :=
  fun i => if h : i.val < W.w t then
    Fin.castLE (V.w_le t) (f.perm t ⟨i.val,h⟩) else i

lemma WordIso.port_apply {W V : OrderedWord b L} (f : WordIso W V)
    (t : Fin (L+1)) (i : Fin (W.w t)) :
    (f.port t (Fin.castLE (W.w_le t) i)).val = (f.perm t i).val := by
  simp [port]

def WordIso.labels {W V : OrderedWord b L} (f : WordIso W V) : Port b × Port b :=
  (f.port 0, f.port (Fin.last L))

def labels (W : OrderedWord b L) : Port b × Port b := W.toRep.labels

def Rigid {W V : OrderedWord b L} (f : WordIso W V) : Prop :=
  (∀ i, (f.perm 0 i).val = i.val) ∧ (∀ i, (f.perm (Fin.last L) i).val = i.val)

lemma exists_rigid {W V : OrderedWord b L} (hk : W.key = V.key)
    (he : W.labels = V.labels) : ∃ f : WordIso W V, Rigid f := by
  have hW : ∃ f : WordIso W (representative V.key), f.labels = V.labels := by
    rw [← hk]
    exact ⟨W.toRep, he⟩
  obtain ⟨f, hf⟩ := hW
  let g := V.toRep
  have hp : ∀ t, f.port t = g.port t → ∀ i, ((f.thenIso g.inv).perm t i).val = i.val := by
    intro t ht i
    have hc := Fintype.card_congr ((f.thenIso g.inv).perm t)
    simp only [Fintype.card_fin] at hc
    let j := Fin.cast hc i
    have hcast : Fin.castLE (W.w_le t) i = Fin.castLE (V.w_le t) j := rfl
    have hfg : f.perm t i = g.perm t j := by
      apply Fin.ext
      rw [← f.port_apply, ← g.port_apply, ht, hcast]
    change ((g.perm t).symm (f.perm t i)).val = _
    rw [hfg, Equiv.symm_apply_apply]
    rfl
  exact ⟨f.thenIso g.inv, hp 0 (congrArg Prod.fst hf), hp _ (congrArg Prod.snd hf)⟩

section Intervals

variable {W V : OrderedWord b L} {a c d : ℕ}

abbrev PermAt (W V : OrderedWord b L) (t : Fin (L+1)) :=
  Fin (W.w t) ≃ Fin (V.w t)

/-- An isomorphism on a closed interval with both end labels fixed. -/
structure OnInterval (W V : OrderedWord b L) (a c : ℕ) where
  perm : ∀ t : Fin (L+1), a ≤ t.val → t.val ≤ c → PermAt W V t
  fixed : ∀ t ha hc, t.val = a ∨ t.val = c → ∀ i, (perm t ha hc i).val = i.val
  exps : ∀ t ha hc i, V.e t (perm t ha hc i) = W.e t i
  rows : ∀ (t : Fin L) (ha : a ≤ t.val) (hc : t.val < c) i j,
    V.m t (perm t.castSucc ha (Nat.le_of_lt hc) i)
      (perm t.succ (Nat.le_succ_of_le ha) hc j) = W.m t i j

def shiftDate (a c L : ℕ) (h : a ≤ c) (e : c ≤ L)
    (u : Fin (c-a+1)) : Fin (L+1) :=
  ⟨a + u.val, by omega⟩

lemma shift_surj (h : a ≤ c) (e : c ≤ L) (t : Fin (L+1))
    (ha : a ≤ t.val) (hc : t.val ≤ c) :
    ∃ u, shiftDate a c L h e u = t :=
  ⟨⟨t.val-a, by omega⟩, Fin.ext (Nat.add_sub_of_le ha)⟩

lemma onInterval_of_slice (h : a ≤ c) (e : c ≤ L)
    (f : WordIso (W.slice a c h e) (V.slice a c h e)) (hf : Rigid f) :
    Nonempty (OnInterval W V a c) := by
  let j := shiftDate a c L h e
  have aux : ∀ t : Fin (L+1), a ≤ t.val → t.val ≤ c →
      ∃ p : PermAt W V t, ∀ u, ∀ hu : j u = t,
        cast (congrArg (PermAt W V) hu) (f.perm u) = p := by
    intro t ha hc
    obtain ⟨u, rfl⟩ := shift_surj h e t ha hc
    refine ⟨f.perm u, ?_⟩
    intro v hv
    have huv : v = u := Fin.ext (Nat.add_left_cancel (congrArg Fin.val hv))
    subst v
    rfl
  choose p hp using aux
  have hp' (u : Fin (c-a+1)) (ha hc) : p (j u) ha hc = f.perm u :=
    (hp (j u) ha hc u rfl).symm
  refine ⟨⟨p, ?_, ?_, ?_⟩⟩
  · intro t ha hc ht
    obtain ⟨u, rfl⟩ := shift_surj h e t ha hc
    change ∀ i, (p (j u) ha hc i).val = i.val
    rw [hp']
    rcases ht with ht | ht
    · change a + u.val = a at ht
      have hu : u = 0 := Fin.ext (show u.val = 0 by omega)
      subst u
      exact hf.1
    · change a + u.val = c at ht
      have hu : u = Fin.last _ := Fin.ext (show u.val = c - a by omega)
      subst u
      exact hf.2
  · intro t ha hc
    obtain ⟨u, rfl⟩ := shift_surj h e t ha hc
    change ∀ i, V.e (j u) (p (j u) ha hc i) = _
    rw [hp']
    exact f.e_eq u
  · intro t ha hc
    have hs : ∃ u : Fin (c-a), (⟨a+u.val, by clear ha hc t; omega⟩ : Fin L) = t :=
      ⟨⟨t.val-a, by omega⟩, Fin.ext (Nat.add_sub_of_le ha)⟩
    obtain ⟨u, rfl⟩ := hs
    intro i k
    have h₁ := hp' u.castSucc ha hc.le
    have h₂ := hp' u.succ (Nat.le_succ_of_le ha) hc
    exact (congrArg₂ (V.m ⟨a+u.val, by omega⟩)
      (DFunLike.congr_fun h₁ i) (DFunLike.congr_fun h₂ k)).trans (f.m_eq u i k)

def OnInterval.glue (f : OnInterval W V a c) (g : OnInterval W V c d)
    (hac : a ≤ c) (hcd : c ≤ d) : OnInterval W V a d := by
  let p := fun (t : Fin (L+1)) (ha : a ≤ t.val) (hd : t.val ≤ d) =>
    if hc : t.val ≤ c then f.perm t ha hc else g.perm t (by omega) hd
  have hl (t ha hd) (ht : t.val ≤ c) : p t ha hd = f.perm t ha ht := dif_pos ht
  have hr (t ha hd) (ht : c ≤ t.val) : p t ha hd = g.perm t ht hd := by
    by_cases h : t.val ≤ c
    · rw [hl _ _ _ h]
      apply Equiv.ext
      intro i
      exact Fin.ext ((f.fixed t ha h (.inr (le_antisymm h ht)) i).trans
        (g.fixed t ht hd (.inl (le_antisymm h ht)) i).symm)
    · exact dif_neg h
  refine ⟨p, ?_, ?_, ?_⟩
  · rintro t ha hd (ht | ht)
    · rw [hl t ha hd (by omega)]
      exact f.fixed t _ _ (.inl ht)
    · rw [hr t ha hd (by omega)]
      exact g.fixed t _ _ (.inr ht)
  · intro t ha hd
    rcases le_total t.val c with h | h
    · rw [hl _ _ _ h]
      exact f.exps _ _ _
    · rw [hr _ _ _ h]
      exact g.exps _ _ _
  · intro t ha hd
    rcases lt_or_ge t.val c with h | h
    · rw [hl t.castSucc _ _ h.le, hl t.succ _ _ h]
      exact f.rows _ _ _
    · rw [hr t.castSucc _ _ h, hr t.succ _ _ (Nat.le_succ_of_le h)]
      exact g.rows _ _ _

def OnInterval.toIso (f : OnInterval W V 0 L) : WordIso W V where
  perm t := f.perm t (Nat.zero_le _) (Nat.le_of_lt_succ t.isLt)
  e_eq t := f.exps t _ _
  m_eq t := f.rows t (Nat.zero_le _) t.isLt

lemma OnInterval.key_eq (f : OnInterval W V 0 L) : W.key = V.key :=
  OrderedWord.key_eq.mpr ⟨f.toIso⟩

def frame (W : OrderedWord b L) := (W.key, W.labels)

lemma onInterval_of_frame_eq (h : a ≤ c) (e : c ≤ L)
    (he : (W.slice a c h e).frame = (V.slice a c h e).frame) :
    Nonempty (OnInterval W V a c) := by
  obtain ⟨f, hf⟩ := exists_rigid (congrArg Prod.fst he) (congrArg Prod.snd he)
  exact onInterval_of_slice h e f hf

def OnInterval.toSliceIso (f : OnInterval W V a c) (h : a ≤ c) (e : c ≤ L) :
    WordIso (W.slice a c h e) (V.slice a c h e) where
  perm t := f.perm ⟨a + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  e_eq t := f.exps _ _ _
  m_eq t := f.rows ⟨a + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)

lemma key_slice_eq_of_onInterval (h : a ≤ c) (e : c ≤ L) (f : OnInterval W V a c) :
    (W.slice a c h e).key = (V.slice a c h e).key :=
  OrderedWord.key_eq.mpr ⟨f.toSliceIso h e⟩

lemma key_eq_of_split (hc : c ≤ L)
    (hl : (W.slice 0 c (Nat.zero_le _) hc).frame = (V.slice 0 c (Nat.zero_le _) hc).frame)
    (hr : (W.slice c L hc le_rfl).frame = (V.slice c L hc le_rfl).frame) :
    W.key = V.key := by
  obtain ⟨f⟩ := onInterval_of_frame_eq _ _ hl
  obtain ⟨g⟩ := onInterval_of_frame_eq _ _ hr
  exact (f.glue g (Nat.zero_le _) hc).key_eq

end Intervals

abbrev Branch (b : ℕ) := (Port b × Port b) × OrderedWord b 1

def firstPart (W : OrderedWord b L) (n : ℕ) (hn : n ≤ L) : OrderedWord b n :=
  W.slice 0 n (Nat.zero_le _) hn

def branch (W : OrderedWord b L) (n : ℕ) (hn : n < L) : Branch b :=
  ((W.firstPart n hn.le).labels,
    cast (congrArg (OrderedWord b) (Nat.add_sub_cancel_left n 1))
      (W.slice n (n+1) (Nat.le_succ _) hn))

lemma key_next {W V : OrderedWord b L} (hn : n < L)
    (h : (W.firstPart n hn.le).key = (V.firstPart n hn.le).key)
    (he : W.branch n hn = V.branch n hn) :
    (W.firstPart (n+1) hn).key = (V.firstPart (n+1) hn).key := by
  have hl : (W.firstPart n hn.le).frame = (V.firstPart n hn.le).frame :=
    Prod.ext h (congrArg Prod.fst he)
  have hr : W.slice n (n+1) (Nat.le_succ _) hn = V.slice n (n+1) (Nat.le_succ _) hn := by
    exact (Equiv.cast (congrArg (OrderedWord b) (Nat.add_sub_cancel_left n 1))).injective
      (congrArg Prod.snd he)
  obtain ⟨f⟩ := onInterval_of_frame_eq (W := W) (V := V) (Nat.zero_le n) hn.le hl
  obtain ⟨g⟩ := onInterval_of_frame_eq _ _ (congrArg frame hr)
  exact key_slice_eq_of_onInterval _ _ (f.glue g (Nat.zero_le _) (Nat.le_succ _))

end OrderedWord
end Research410.CP238
