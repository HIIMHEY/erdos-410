module

public import Erdos410.CP238Components

@[expose] public section

/-!
# CP238 §§5 and 8. Uniform component choices in terminal log boxes

Fix a word and colour the whole space of its realizations, before choosing
any sample subfamilies. A colour records one terminal box and one component
of its common chart. The resulting witnesses can therefore be shared by
many sample families, even when those families overlap.
-/

noncomputable section
namespace Research410.CP238

open Filter

variable {b L X R : ℕ} {W : OrderedWord b L}

def logLength (A X : ℕ) := ⌈(Real.log (X : ℝ)) ^ A⌉₊

lemma log_nat_atTop : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma rpow_nat_atTop {η : ℝ} (hη : 0 < η) :
    Tendsto (fun X : ℕ => (X : ℝ) ^ η) atTop atTop :=
  (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop

lemma eventually_log_pow_le (C : ℝ) (A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, C * (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) ^ η := by
  have h := ((isLittleO_log_rpow_rpow_atTop (A : ℝ) hη).const_mul_left C).bound
    (show (0 : ℝ) < 1 from zero_lt_one)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hx
  simp only [Real.norm_eq_abs, Real.rpow_natCast, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) η)] at hx
  exact (le_abs_self _).trans hx

lemma eventually_logLength_le (A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, (logLength A X : ℝ) ≤ (X : ℝ) ^ η := by
  filter_upwards [eventually_log_pow_le 2 A hη,
    log_nat_atTop.eventually (eventually_ge_atTop 1)] with X h hlog
  have h1 : 1 ≤ (Real.log (X : ℝ)) ^ A := one_le_pow₀ hlog
  unfold logLength
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1)]

lemma Realization.prime_le_cap (s : Realization X b L W) (t : Fin (L+1)) (i : Fin (W.w t)) :
    s.P t i ≤ X ^ b :=
  (Nat.le_self_pow (W.e_pos t i).ne' _).trans <|
    (Finset.single_le_prod' (f := fun j => s.P t j ^ W.e t j)
      (fun j _ => Nat.one_le_pow _ _ (s.prime t j).pos) (Finset.mem_univ i)).trans (s.cap t)

def boxSide (b X : ℕ) (κ : ℝ) :=
  ⌊(b : ℝ) * Real.log (X : ℝ) * (X : ℝ) ^ κ⌋₊ + 1

def terminalBox (κ : ℝ) (s : Realization X b L W) :
    Fin (W.w (Fin.last L)) → Fin (boxSide b X κ) :=
  fun j => ⟨⌊Real.log (s.P (Fin.last L) j : ℝ) * (X : ℝ) ^ κ⌋₊, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast (s.prime _ j).pos)
      (by exact_mod_cast s.prime_le_cap _ j)⟩

lemma terminalBox_close (hX : 0 < X) {κ : ℝ} {s u : Realization X b L W}
    (h : terminalBox κ s = terminalBox κ u) (j : Fin (W.w (Fin.last L))) :
    |Real.log (s.P (Fin.last L) j : ℝ) - Real.log (u.P (Fin.last L) j : ℝ)| ≤
      (X : ℝ) ^ (-κ) := by
  have hp : 0 < (X : ℝ) ^ κ := by positivity
  let f := fun a : Realization X b L W =>
    Real.log (a.P (Fin.last L) j : ℝ) * (X : ℝ) ^ κ
  have he : ⌊f s⌋₊ = ⌊f u⌋₊ := congrArg Fin.val (congrFun h j)
  have h0 : ∀ a, 0 ≤ f a := fun a => mul_nonneg
    (Real.log_nonneg (by exact_mod_cast (a.prime _ j).one_le)) hp.le
  rw [Real.rpow_neg (by positivity), ← one_div, le_div_iff₀ hp,
    ← abs_of_pos hp, ← abs_mul, sub_mul]
  change |f s - f u| ≤ 1
  have hs := Nat.floor_le (h0 s)
  have hu := Nat.lt_floor_add_one (f s)
  rw [he] at hs hu
  exact abs_le.mpr (by constructor <;> linarith [Nat.floor_le (h0 u), Nat.lt_floor_add_one (f u)])

lemma eventually_box_count (b D : ℕ) {κ η : ℝ} (hκ : 0 < κ)
    (hη : (2 * κ) * (b : ℝ) < η) :
    ∀ᶠ X : ℕ in atTop, ((boxSide b X κ ^ b * D : ℕ) : ℝ) ≤ (X : ℝ) ^ η := by
  filter_upwards [eventually_ge_atTop 1, log_nat_atTop.eventually (eventually_ge_atTop 1),
    eventually_log_pow_le ((b : ℝ) + 1) 1 hκ,
    (rpow_nat_atTop (sub_pos.mpr hη)).eventually (eventually_ge_atTop (D : ℝ))]
    with X hX hl hs hd
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hxp : (0 : ℝ) < X := by linarith
  have hk : 1 ≤ (X : ℝ) ^ κ := Real.one_le_rpow hx hκ.le
  have hside : (boxSide b X κ : ℝ) ≤ (X : ℝ) ^ (2 * κ) := by
    rw [pow_one] at hs
    have hlog : 0 ≤ Real.log (X : ℝ) := by linarith
    have hbase : (b : ℝ) * Real.log (X : ℝ) + 1 ≤ (X : ℝ) ^ κ := by linarith
    unfold boxSide
    push_cast
    rw [two_mul κ, Real.rpow_add hxp]
    have hf := Nat.floor_le (show 0 ≤ (b : ℝ) * Real.log (X : ℝ) * (X : ℝ) ^ κ by positivity)
    linarith [mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ (X : ℝ) ^ κ)]
  push_cast
  calc
    _ ≤ ((X : ℝ) ^ (2 * κ)) ^ b * (X : ℝ) ^ (η - (2 * κ) * b) := by gcongr
    _ = (X : ℝ) ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp, add_sub_cancel]

def chartDegree (b R : ℕ) := b ^ Nat.choose (R+b) b

def HasComponentColouring (W : OrderedWord b L) (X R : ℕ) (η : ℝ) : Prop :=
  ∃ c : Realization X b L W → Fin ⌊(X : ℝ) ^ η⌋₊, ∀ s s', c s' = c s →
    (∀ t i, s.P t i ≠ s'.P t i) →
    ∃ r < R, ∃ (P : Ideal (MvPolynomial (Fin r) ℂ)) (_ : P.IsPrime) (V : VarWordRep P W),
      varDeg P ≤ chartDegree b R ∧ ∀ u, c u = c s → V.Matches u

lemma ComponentBound.colour {κ η : ℝ} (h : ComponentBound b R X κ)
    (hX : 0 < X) (hL : L ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 8)⌋₊)
    (hnum : ((boxSide b X κ ^ b * chartDegree b R : ℕ) : ℝ) ≤ (X : ℝ) ^ η)
    (W : OrderedWord b L) : HasComponentColouring W X R η := by
  classical
  let B := Fin (W.w (Fin.last L)) → Fin (boxSide b X κ)
  let box := fun s : Realization X b L W => terminalBox κ s
  let F := fun z : B => {s : Realization X b L W // box s = z}
  have hc : ∀ z : B, ∃ c : F z → Fin (chartDegree b R), ∀ s s', c s' = c s →
      (∀ t i, s.val.P t i ≠ s'.val.P t i) →
      ∃ r < R, ∃ (P : Ideal (MvPolynomial (Fin r) ℂ)) (_ : P.IsPrime) (V : VarWordRep P W),
        varDeg P ≤ chartDegree b R ∧ ∀ u, c u = c s → V.Matches u.val := by
    intro z
    obtain ⟨r, hr, c, hc⟩ := h L hL W (fun a : F z => a.val)
      (fun a a' => terminalBox_close hX (a.property.trans a'.property.symm))
    exact ⟨c, fun a a' he hd => ⟨r, hr, hc a a' he hd⟩⟩
  choose c hc using hc
  let J := B × Fin (chartDegree b R)
  have hsize : Fintype.card J ≤ ⌊(X : ℝ) ^ η⌋₊ := by
    simp only [J, B, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ?_ (W.w_le _)))
      (Nat.le_floor hnum)
    exact Nat.succ_pos _
  let emb : J ↪ Fin ⌊(X : ℝ) ^ η⌋₊ :=
    (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb hsize)
  let code := fun s => emb (box s, c (box s) ⟨s, rfl⟩)
  have decode (z : B) (a u : F z) (he : code u.val = code a.val) : c z u = c z a := by
    have hs : ∀ v : F z, code v.val = emb (z, c z v) := by
      rintro ⟨v, rfl⟩
      rfl
    rw [hs, hs] at he
    exact congrArg Prod.snd (emb.injective he)
  refine ⟨code, ?_⟩
  intro s s' he hd
  have hbox : ∀ u, code u = code s → box u = box s :=
    fun _ hu => congrArg Prod.fst (emb.injective hu)
  let a : F (box s) := ⟨s, rfl⟩
  let a' : F (box s) := ⟨s', hbox s' he⟩
  obtain ⟨r, hr, P, hp, V, hv, hm⟩ := hc (box s) a a' (decode _ a a' he) hd
  exact ⟨r, hr, P, hp, V, hv, fun u hu =>
    hm ⟨u, hbox u hu⟩ (decode _ a ⟨u, hbox u hu⟩ hu)⟩

theorem component_colouring (hb : 2 ≤ b) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ᶠ X : ℕ in atTop, ∀ L ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 8)⌋₊,
      ∀ W : OrderedWord b L, HasComponentColouring W X R η := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  let κ := η / (4 * b)
  have hk : 0 < κ := by unfold κ; positivity
  have hlt : 2 * κ * (b : ℝ) < η := by
    have he : κ * (4 * b) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨R, hR, h⟩ := component_bound hb hk
  refine ⟨R, hR, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1,
    eventually_box_count b (chartDegree b R) hk hlt] with X hC hX hnum
  exact fun _ hL W => hC.colour hX hL hnum W

end Research410.CP238
