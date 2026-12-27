module

public import Erdos410.CP238FixedColours
public import Erdos410.CP238MarkCodes

@[expose] public section

/-!
# CP238 §8. Counting the marked end data
-/

noncomputable section
namespace Research410.CP238
open MvPolynomial OrderedWord Family PrefixMass SamplePack

variable {b L w R D k X J : ℕ} {ξ : ℝ}

structure MarkedCandidate (W : OrderedWord b L) (X w R D k J : ℕ) (ξ : ℝ) where
  ambient : ℕ
  P : Ideal (MvPolynomial (Fin ambient) ℂ)
  [prime : P.IsPrime]
  V : VarWordRep P W
  degree : varDeg P ≤ D
  rank : V.rank = k+1
  exact : V.Exact
  samples : SamplePack V X ξ
  marks : V.MarkedEnds X w R D k ξ J

instance {W : OrderedWord b L} (C : MarkedCandidate W X w R D k J ξ) : C.P.IsPrime := C.prime

def endClass (b w R D k J : ℕ) (ξ : ℝ) : Family b := chunks (endPiece b w R D k ξ) ((b+2)*J)

def markedCost (L A X b w R D k J Rc Dc : ℕ) (ξ η ε : ℝ) : ℕ :=
  (L+1)^2 *
    ((size A (endClass b w R D k J ξ) X)^2 * ((L+1)^(J+1+J))^2 *
      (Fintype.card (Colours X η × Colours X η) * middleCountCost X Rc Dc b ε))

set_option maxHeartbeats 600000 in
private theorem count_same_lengths {I : Type} [Fintype I] {l u A Rc Dc : ℕ} {η μ ε : ℝ}
    (W : I → OrderedWord b L) (hW : Function.Injective fun i => (W i).key)
    (K : ∀ i, MarkedCandidate (W i) X w R D k J ξ)
    (ql : ∀ i, GroupChain (K i).V X w R D k ξ J 0 l)
    (qr : ∀ i, GroupChain (K i).V X w R D k ξ J u L)
    (hsep : l ≤ u) (hu : u ≤ L) (hLen : L ≤ logLength A X)
    (hChart : ∀ l ≤ L, ∀ Y : OrderedWord b l, HasComponentColouring Y X Rc η)
    (hChartD : chartDegree b Rc ≤ Dc) (hD : D ≤ Dc) (hDc : 1 ≤ Dc)
    (hJ : Nat.choose (Rc+b) b < J) (hb : 2 ≤ b) (hX : 1 < X) (hGap : η+η+μ < ξ)
    (hMass : ((max (2*Dc*Dc+Dc+Dc) (middleThreshold Rc Dc b) : ℕ) : ℝ) < (X : ℝ)^μ)
    (hMap : MiddleMapBound b Dc A X ε) :
    Fintype.card I ≤ (size A (endClass b w R D k J ξ) X)^2 * ((L+1)^(J+1+J))^2 *
      (Fintype.card (Colours X η × Colours X η) * middleCountCost X Rc Dc b ε) := by
  classical
  let C := endClass b w R D k J ξ
  have hl : l ≤ L := hsep.trans hu
  let left (i : I) := (W i).slice 0 l (Nat.zero_le _) hl
  let right (i : I) := (W i).slice u L hu le_rfl
  let code (i : I) := (((left i).key,(right i).key),((ql i).code,(qr i).code))
  let tags := (keys (C X l) ×ˢ keys (C X (L-u))) ×ˢ
    (Finset.univ : Finset (MarkCode J (l-0) × MarkCode J (L-u)))
  have htag (i : I) : code i ∈ tags := by
    have h₁ : C X l (left i) := ((ql i).to_chunks hl (fun _ _ h => h.cost)).holds (Nat.zero_le _) hl
    have h₂ : C X (L-u) (right i) := ((qr i).to_chunks le_rfl (fun _ _ h => h.cost)).holds hu le_rfl
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨key_mem h₁,key_mem h₂⟩,Finset.mem_univ _⟩
  have bound_fibre (i : I) : (fibre code i).card ≤
      Fintype.card (Colours X η × Colours X η) * middleCountCost X Rc Dc b ε := by
    let G := ↥(fibre code i)
    have he (j : G) : code j.val = code i := (mem_fibre (f := code)).mp j.property
    let E₁ : EndView (W i) 0 l (left i) := ⟨Nat.zero_le _,hl,WordIso.ident _⟩
    let E₂ : EndView (W i) u L (right i) := ⟨hu,le_rfl,WordIso.ident _⟩
    let el (j : G) : EndView (W j.val) 0 l (left i) := ⟨Nat.zero_le _,hl,
      Classical.choice (OrderedWord.key_eq.mp (congrArg (fun z => z.1.1) (he j)))⟩
    let er (j : G) : EndView (W j.val) u L (right i) := ⟨hu,le_rfl,
      Classical.choice (OrderedWord.key_eq.mp (congrArg (fun z => z.1.2) (he j)))⟩
    let F₁ := (ql i).ranges E₁
    let F₂ := (qr i).ranges E₂
    let B (j : G) : FixedCandidate (W j.val) X Dc ξ F₁ F₂ :=
      { ambient := (K j.val).ambient
        P := (K j.val).P
        prime := (K j.val).prime
        V := (K j.val).V
        degree := (K j.val).degree.trans hD
        exact := (K j.val).exact
        samples := (K j.val).samples
        leftView := el j
        rightView := er j
        leftLink := by
          have h := (ql j.val).end_link (el j) (K j.val).rank
          rw [(ql j.val).ranges_eq_of_code (ql i) (el j) E₁ (congrArg (fun z => z.2.1) (he j))] at h
          exact h
        rightLink := by
          have h := (qr j.val).end_link (er j) (K j.val).rank
          rw [(qr j.val).ranges_eq_of_code (qr i) (er j) E₂ (congrArg (fun z => z.2.2) (he j))] at h
          exact h }
    have hh := count_fixed_ends (fun j : G => W j.val) (fun j k he' => Subtype.ext (hW he')) B
      (hChart _ hl (left i)) (hChart _ (Nat.sub_le _ _) (right i)) hChartD hJ hb hDc hX hsep hGap hMass hLen hMap
    simpa only [G,Fintype.card_coe] using hh
  have htag_card : tags.card ≤ (size A C X)^2 * ((L+1)^(J+1+J))^2 := by
    have hmark (s : ℕ) : Fintype.card (Fin (J+1) → Fin (s+1)) * Fintype.card (Fin J → Fin (s+1)) =
        (s+1)^(J+1+J) := by simp only [Fintype.card_fun,Fintype.card_fin,pow_add]
    simp only [tags,Finset.card_product,Finset.card_univ,Fintype.card_prod,pow_two]
    rw [hmark,hmark]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (keys_le C (hl.trans hLen)) (keys_le C ((Nat.sub_le _ _).trans hLen)))
      (Nat.mul_le_mul (Nat.pow_le_pow_left (show l-0+1 ≤ L+1 from Nat.succ_le_succ hl) _)
        (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sub_le L u)) _))
  have hcard := @card_le_fibres I _ (Classical.decEq _) Finset.univ tags code _
    (fun i _ => htag i) (fun i _ => bound_fibre i)
  exact (by simpa only [Finset.card_univ] using hcard : Fintype.card I ≤ tags.card * _).trans
    (Nat.mul_le_mul_right _ htag_card)

theorem count_marked {I : Type} [Fintype I] {A Rc Dc : ℕ} {η μ ε : ℝ}
    (W : I → OrderedWord b L) (hW : Function.Injective fun i => (W i).key)
    (K : ∀ i, MarkedCandidate (W i) X w R D k J ξ) (hLen : L ≤ logLength A X)
    (hChart : ∀ l ≤ L, ∀ Y : OrderedWord b l, HasComponentColouring Y X Rc η)
    (hChartD : chartDegree b Rc ≤ Dc) (hD : D ≤ Dc) (hDc : 1 ≤ Dc)
    (hJ : Nat.choose (Rc+b) b < J) (hb : 2 ≤ b) (hX : 1 < X) (hGap : η+η+μ < ξ)
    (hMass : ((max (2*Dc*Dc+Dc+Dc) (middleThreshold Rc Dc b) : ℕ) : ℝ) < (X : ℝ)^μ)
    (hMap : MiddleMapBound b Dc A X ε) : Fintype.card I ≤ markedCost L A X b w R D k J Rc Dc ξ η ε := by
  classical
  let dates (i : I) : Fin (L+1) × Fin (L+1) :=
    ⟨⟨(K i).marks.leftEnd, Nat.lt_succ_of_le ((K i).marks.separated.trans (K i).marks.bound)⟩,
      ⟨(K i).marks.rightStart, Nat.lt_succ_of_le (K i).marks.bound⟩⟩
  let N := (size A (endClass b w R D k J ξ) X)^2 * ((L+1)^(J+1+J))^2 *
    (Fintype.card (Colours X η × Colours X η) * middleCountCost X Rc Dc b ε)
  have hf (i : I) : (fibre dates i).card ≤ N := by
    let G := ↥(fibre dates i)
    have he (j : G) : dates j.val = dates i := (mem_fibre (f := dates)).mp j.property
    have hel (j : G) : (K j.val).marks.leftEnd = (K i).marks.leftEnd := congrArg (fun t => t.1.val) (he j)
    have her (j : G) : (K j.val).marks.rightStart = (K i).marks.rightStart := congrArg (fun t => t.2.val) (he j)
    let ql (j : G) : GroupChain (K j.val).V X w R D k ξ J 0 (K i).marks.leftEnd :=
      cast (congrArg (fun s => GroupChain (K j.val).V X w R D k ξ J 0 s) (hel j)) (K j.val).marks.left
    let qr (j : G) : GroupChain (K j.val).V X w R D k ξ J (K i).marks.rightStart L :=
      cast (congrArg (fun s => GroupChain (K j.val).V X w R D k ξ J s L) (her j)) (K j.val).marks.right
    have h := count_same_lengths (fun j : G => W j.val) (fun j k he' => Subtype.ext (hW he')) (fun j => K j.val)
      ql qr (K i).marks.separated (K i).marks.bound hLen hChart hChartD hD hDc hJ hb hX hGap hMass hMap
    simpa only [G,Fintype.card_coe,N] using h
  have h := @card_le_fibres I _ (Classical.decEq _) Finset.univ Finset.univ dates N
    (fun _ _ => Finset.mem_univ _) (fun i _ => hf i)
  simpa only [markedCost,N,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,pow_two] using h

end Research410.CP238
