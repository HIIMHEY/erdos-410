module

public import Erdos410.CP238Chunks
public import Erdos410.CP238Projection

@[expose] public section

/-!
# CP238 §8. Reduction to exact representations of bounded rank

Use the ambient prime variety throughout rank induction. Exactness
and matching restrict immediately to subwords. Only the selected
full-rank end blocks will require the projection to a curve.
-/

noncomputable section
namespace Research410.CP238
open Filter MvPolynomial OrderedWord
open scoped Classical

variable {b L X r w D k : ℕ} {W : OrderedWord b L}
  {P : Ideal (MvPolynomial (Fin r) ℂ)} [P.IsPrime]

namespace VarWordRep

variable (V : VarWordRep P W)

def span : Submodule ℂ (Coord P) :=
  Submodule.span ℂ (insert (1 : Coord P) (Set.range fun v : W.Vertex =>
    Ideal.Quotient.mk P (V.poly v.1 v.2)))

def rank := Module.finrank ℂ V.span

lemma span_finite : FiniteDimensional ℂ V.span :=
  FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).insert 1)

lemma one_mem_span : (1 : Coord P) ∈ V.span := Submodule.subset_span (Set.mem_insert 1 _)

lemma coord_mem_span (t i) : Ideal.Quotient.mk P (V.poly t i) ∈ V.span :=
  Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨⟨t,i⟩,rfl⟩)

lemma rank_pos : 0 < V.rank := by
  have := V.span_finite
  have h : Nontrivial V.span :=
    ⟨⟨⟨1,V.one_mem_span⟩,0,fun he => one_ne_zero (congrArg Subtype.val he)⟩⟩
  exact Module.finrank_pos

lemma rank_le : V.rank ≤ r+1 := by
  have : FiniteDimensional ℂ (ambientAffineSpan P) := affineSpanOfFamily_finiteDimensional P _
  refine le_trans (Submodule.finrank_mono ?_) (ambientAffineSpan_finrank_le P)
  apply Submodule.span_le.mpr
  rintro x (hx | ⟨v,rfl⟩)
  · rw [hx]; exact Submodule.subset_span (Set.mem_insert 1 _)
  · have hC (c : ℂ) : Ideal.Quotient.mk P (C c) = c • (1 : Coord P) :=
      (mul_one (algebraMap ℂ (Coord P) c)).symm.trans (Algebra.smul_def c (1 : Coord P)).symm
    dsimp only
    rw [eq_affine_of_totalDegree_le_one _ (V.deg v.1 v.2), map_add, map_sum, hC]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert 1 _)))
      (Submodule.sum_mem _ fun j _ => ?_)
    rw [map_mul, hC, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem 1 ⟨j,rfl⟩))

lemma span_slice_le {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    (V.slice a c ha hc).span ≤ V.span := by
  apply Submodule.span_le.mpr
  rintro x (hx | ⟨v,rfl⟩)
  · rw [hx]; exact V.one_mem_span
  · exact V.coord_mem_span ⟨a+v.1.val,by omega⟩ v.2

lemma rank_slice_le {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    (V.slice a c ha hc).rank ≤ V.rank := by
  have := V.span_finite
  exact Submodule.finrank_mono (V.span_slice_le ha hc)

def Many (X : ℕ) (ξ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : I → Realization X b L W),
    (X : ℝ) ^ ξ ≤ (Fintype.card I : ℝ) ∧
    (∀ i j, i ≠ j → Disjoint (s i).primeSet (s j).primeSet) ∧
    ∀ i, V.Matches (s i)

lemma matches_slice {s : Realization X b L W} (h : V.Matches s)
    {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    (V.slice a c ha hc).Matches (s.slice a c ha hc) := by
  obtain ⟨z,hz,hm⟩ := h
  exact ⟨z,hz,fun t i => hm ⟨a+t.val,by omega⟩ i⟩

lemma Many.rich {ξ : ℝ} (h : V.Many X ξ) : Rich X ξ W := by
  obtain ⟨I,hI,S,hcard,hd,_⟩ := h
  exact ⟨I,hI,S,hcard,hd⟩

lemma Many.slice {ξ : ℝ} (h : V.Many X ξ) {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) :
    (V.slice a c ha hc).Many X ξ := by
  obtain ⟨I,hI,S,hcard,hd,hm⟩ := h
  exact ⟨I,hI,fun i => (S i).slice a c ha hc,hcard,fun i j h =>
    (hd i j h).mono ((S i).slice_subset ha hc) ((S j).slice_subset ha hc),
    fun i => V.matches_slice (hm i) ha hc⟩

lemma span_slice_eq_of_rank {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L)
    (hr : (V.slice a c ha hc).rank = V.rank) : (V.slice a c ha hc).span = V.span := by
  have := V.span_finite
  exact Submodule.eq_of_le_of_finrank_eq (V.span_slice_le ha hc) hr

end VarWordRep

open PrefixMass in
lemma exists_large_fibre {I J : Type} [Fintype I] [Fintype J]
    (c : I → J) {q : ℝ} (hq : 0 ≤ q)
    (h : (Fintype.card J : ℝ) * q < (Fintype.card I : ℝ)) :
    ∃ i, q < ((fibre c i).card : ℝ) := by
  by_contra! hh
  have hc := @card_le_fibres I J (Classical.decEq J) Finset.univ Finset.univ c ⌊q⌋₊
    (fun _ _ => Finset.mem_univ _)
    (fun i _ => Nat.le_floor (hh i))
  simp only [Finset.card_univ] at hc
  exact h.not_ge ((Nat.cast_le.mpr hc).trans (by rw [Nat.cast_mul]; gcongr; exact Nat.floor_le hq))

open PrefixMass in
lemma HasComponentColouring.many {ξ : ℝ} {R : ℕ} (hX : 1 < X) (hξ : 0 < ξ)
    (hC : HasComponentColouring W X R (ξ/4)) (hW : Rich X ξ W) :
    ∃ r < R, ∃ (P : Ideal (MvPolynomial (Fin r) ℂ)) (_ : P.IsPrime) (V : VarWordRep P W),
      varDeg P ≤ chartDegree b R ∧ V.Many X (ξ/2) := by
  obtain ⟨c,hc⟩ := hC
  obtain ⟨I,hI,S,hcard,hd⟩ := hW
  let d := c ∘ S
  have hX' : 1 < (X : ℝ) := by exact_mod_cast hX
  have hx : 0 < (X : ℝ) := by linarith
  have hh : (Fintype.card (Fin ⌊(X : ℝ) ^ (ξ/4)⌋₊) : ℝ) * (X : ℝ) ^ (ξ/2) <
      (Fintype.card I : ℝ) := by
    rw [Fintype.card_fin]
    refine lt_of_lt_of_le ?_ hcard
    calc
      _ ≤ (X : ℝ) ^ (ξ/4) * (X : ℝ) ^ (ξ/2) := by gcongr; exact Nat.floor_le (by positivity)
      _ = (X : ℝ) ^ (ξ/4 + ξ/2) := (Real.rpow_add hx _ _).symm
      _ < (X : ℝ) ^ ξ := Real.rpow_lt_rpow_of_exponent_lt hX' (by linarith)
  obtain ⟨i,hi⟩ := exists_large_fibre d (Real.rpow_nonneg hx.le _) hh
  have hbig : 1 < (fibre d i).card := by
    exact_mod_cast (show (1 : ℝ) < ((fibre d i).card : ℝ) from
      (Real.one_lt_rpow hX' (half_pos hξ)).trans hi)
  obtain ⟨j,hjf,hji⟩ : ∃ j ∈ fibre d i, j ≠ i := by
    by_contra! hh'
    have hsub : fibre d i ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (hh' j hj)
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  obtain ⟨r,hr,P,hP,V,hD,hm⟩ := hc (S i) (S j) (mem_fibre (f := d) |>.mp hjf)
    (Realization.ne_of_disjoint (hd i j hji.symm))
  refine ⟨r,hr,P,hP,V,hD,?_⟩
  refine ⟨↥(fibre d i),inferInstance,fun j => S j.val,?_,?_,fun j =>
    hm (S j.val) ((mem_fibre (f := d)).mp j.property)⟩
  · rw [Fintype.card_coe]
    exact hi.le
  · exact fun j k hjk => hd _ _ (fun he => hjk (Subtype.ext he))

namespace Family

def exactClass (b w R D k : ℕ) (ξ : ℝ) : Family b := fun X _ W =>
  W.width ≤ w ∧ ∃ r < R, ∃ (P : Ideal (MvPolynomial (Fin r) ℂ)) (_ : P.IsPrime)
    (V : VarWordRep P W), varDeg P ≤ D ∧ V.rank ≤ k ∧ V.Exact ∧ V.Many X ξ

lemma exactClass_slice {R : ℕ} {ξ : ℝ} (h : exactClass b w R D k ξ X L W)
    {a c : ℕ} (ha : a ≤ c) (hc : c ≤ L) : exactClass b w R D k ξ X (c-a) (W.slice a c ha hc) := by
  obtain ⟨hw,r,hr,P,hP,V,hD,hk,hE,hm⟩ := h
  exact ⟨(W.slice_width_le a c ha hc).trans hw,r,hr,P,hP,V.slice a c ha hc,hD,
    (V.rank_slice_le ha hc).trans hk,V.slice_exact ha hc (fun t _ _ => hE t),hm.slice V ha hc⟩

lemma few_exact_zero (A b w R D : ℕ) (ξ : ℝ) : Few A (exactClass b w R D 0 ξ) := by
  apply Few.of_bound (Subpower.const 0)
  refine Eventually.of_forall fun X L _ => ?_
  suffices keys (exactClass b w R D 0 ξ X L) = ∅ by simp [this]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨_,⟨_,_,_,_,_,V,_,h,_⟩,_⟩ := mem_keys.mp hu
  exact V.rank_pos.not_ge h

/-- Rich words have a bounded decomposition into short pieces and exact
pieces of bounded ambient dimension, degree, and rank. -/
theorem few_widthClass_of_exact {A : ℕ} {ξ : ℝ} (hb : 2 ≤ b) (hξ : 0 < ξ)
    (he : ∀ R D k, Few A (exactClass b w R D k (ξ/2))) : Few A (widthClass b w ξ) := by
  obtain ⟨R,_,hchart⟩ := component_colouring hb (show 0 < ξ/4 by positivity)
  let Q := either (brief b) (exactClass b w R (chartDegree b R) R (ξ/2))
  have hQ : Few A Q := (few_brief A b).either (he _ _ _)
  apply (hQ.chunks (2*(Nat.choose (R+b) b+1))).mono
  filter_upwards [hchart, eventually_logLength_le A (by norm_num : (0 : ℝ) < 1/8),
    eventually_gt_atTop 1] with X hC hXlen hX
  intro L hL W hW
  obtain ⟨r,hr,P,hP,V,hD,hm⟩ := (hC L (hL.trans (Nat.le_floor hXlen)) W).many hX hξ hW.2
  obtain ⟨cuts,hcuts,hgood⟩ := V.simultaneous_exact_cuts
  have hcuts' := hcuts.trans (Nat.choose_le_choose b (by omega : r+b ≤ R+b))
  refine Partition.covered_of_cuts (fun _ hz _ => Or.inl hz) cuts hcuts' ?_
  intro a c ha hc hfree
  refine Or.inr ⟨(W.slice_width_le a c ha hc).trans hW.1,r,hr,P,hP,V.slice a c ha hc,
    hD,(V.rank_slice_le ha hc).trans (V.rank_le.trans (by omega)),V.slice_exact ha hc ?_,hm.slice V ha hc⟩
  exact fun t ht ht' => hgood t (fun hin => (hfree t hin).elim (Nat.not_lt_of_ge ht) (Nat.not_le_of_lt ht'))

end Family
end Research410.CP238
