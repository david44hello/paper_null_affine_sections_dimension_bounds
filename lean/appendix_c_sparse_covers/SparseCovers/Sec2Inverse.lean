-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Sec2Minor

/-!
# Section 2: Inverse with additive error and rank bound (`Sec2Inverse`)

Proves equations `(2.4)` (`eq:cutoffinverse`) and `(2.5)` (`eq:cutoffrank`, `h + 1 ≤ m + θ - B`)
from the maximal minor data of `Sec2Minor` and the induction hypothesis `CutoffGain ctx' (i - 1)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

/-- Clean total version of coordinate distance after deleting `u_{coord}` and the `h` entries
`(coord, cols r)` of row `coord` of `A` (`|π p' - π p|` in §2 of the paper). -/
def retainedDistNN {m k h : ℕ} (coord : Fin m) (cols : Fin h ↪ Fin k)
    (p p' : Mat k m × E m) : ℝ :=
  open Classical in
  let dU : ℝ≥0 := Finset.univ.sup fun r : Fin m ↦
    if r = coord then (0 : ℝ≥0) else ‖p'.2 r - p.2 r‖₊
  let dA : ℝ≥0 := Finset.univ.sup fun idx : Fin m × Fin k ↦
    if idx.1 = coord ∧ ∃ r : Fin h, cols r = idx.2 then (0 : ℝ≥0)
    else ‖p'.1 idx.1 idx.2 - p.1 idx.1 idx.2‖₊
  max (dU : ℝ) (dA : ℝ)

theorem retainedDistNN_nonneg {m k h : ℕ} (coord : Fin m) (cols : Fin h ↪ Fin k)
    (p p' : Mat k m × E m) : 0 ≤ retainedDistNN coord cols p p' := by
  unfold retainedDistNN
  exact le_max_of_le_left (NNReal.coe_nonneg _)

private abbrev Chart (m k : ℕ) := Mat k m × E m

private abbrev ChartIndex (m k : ℕ) := Fin m ⊕ (Fin m × Fin k)

private def chartValue {m k : ℕ} (p : Chart m k) : ChartIndex m k → ℝ
  | .inl r => p.2 r
  | .inr a => p.1 a.1 a.2

private def chartVector {m k : ℕ} : ChartIndex m k → Chart m k
  | .inl r => (0, EuclideanSpace.single r 1)
  | .inr a => (Matrix.single a.1 a.2 1, 0)

private def deletedIndex {m k h : ℕ} (coord : Fin m) (cols : Fin h ↪ Fin k) :
    Fin (h + 1) ↪ ChartIndex m k where
  toFun := Fin.cases (.inl coord) (fun r ↦ .inr (coord, cols r))
  inj' := by
    intro a b hab
    revert hab
    refine Fin.cases ?_ (fun r ↦ ?_) a <;>
      refine Fin.cases ?_ (fun s ↦ ?_) b <;>
      simp [cols.injective.eq_iff]

private lemma deletedIndex_zero {m k h : ℕ} (coord : Fin m) (cols : Fin h ↪ Fin k) :
    deletedIndex coord cols 0 = Sum.inl coord := by
  change Fin.cases (motive := fun _ : Fin (h + 1) ↦ ChartIndex m k)
    (.inl coord) (fun r ↦ .inr (coord, cols r)) 0 = _
  rw [Fin.cases_zero]

private lemma deletedIndex_succ {m k h : ℕ} (coord : Fin m) (cols : Fin h ↪ Fin k)
    (r : Fin h) :
    deletedIndex coord cols r.succ = Sum.inr (coord, cols r) := by
  change Fin.cases (motive := fun _ : Fin (h + 1) ↦ ChartIndex m k)
    (.inl coord) (fun a ↦ .inr (coord, cols a)) r.succ = _
  rw [Fin.cases_succ]

private abbrev Kept {m k h : ℕ} (coord : Fin m) (cols : Fin h ↪ Fin k) :=
  {r : ChartIndex m k // r ∉ Set.range (deletedIndex coord cols)}

private lemma kept_card {m k h : ℕ} (coord : Fin m) (cols : Fin h ↪ Fin k) :
    (Fintype.card (Kept coord cols) : ℝ) =
      (m : ℝ) * k + m - ((h : ℝ) + 1) := by
  classical
  let D := Set.range (deletedIndex coord cols)
  have hd : Fintype.card D = h + 1 := by
    rw [Fintype.card_congr
      (Equiv.ofInjective (deletedIndex coord cols) (deletedIndex coord cols).injective).symm]
    simp
  have ht : Fintype.card D + Fintype.card (Kept coord cols) =
      Fintype.card (ChartIndex m k) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun r ↦ r ∈ D))
  rw [hd, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at ht
  have ht' : ((h : ℝ) + 1) + (Fintype.card (Kept coord cols) : ℝ) =
      (m : ℝ) + m * k := by exact_mod_cast ht
  linarith

private lemma chartValue_sub {m k : ℕ} (p p' : Chart m k)
    (r : ChartIndex m k) :
    chartValue (p' - p) r = chartValue p' r - chartValue p r := by
  cases r <;> rfl

private lemma chartValue_vector {m k : ℕ} (r s : ChartIndex m k) :
    chartValue (chartVector r) s = if r = s then 1 else 0 := by
  classical
  rcases r with r | ⟨r, j⟩ <;> rcases s with s | ⟨s, l⟩ <;>
    simp [chartValue, chartVector, EuclideanSpace.single, PiLp.single_apply,
      Matrix.single_apply, Prod.ext_iff, eq_comm, and_comm]

private lemma chartValue_ext {m k : ℕ} {p p' : Chart m k}
    (heq : ∀ r, chartValue p r = chartValue p' r) : p = p' := by
  apply Prod.ext
  · ext r j
    exact heq (.inr (r, j))
  · ext r
    exact heq (.inl r)

private def chartLinear {m k : ℕ} (r : ChartIndex m k) :
    Chart m k →ₗ[ℝ] ℝ where
  toFun p := chartValue p r
  map_add' := by
    intro x y
    cases r <;> rfl
  map_smul' := by
    intro c x
    cases r <;> rfl

private lemma chartValue_continuous {m k : ℕ} (r : ChartIndex m k) :
    Continuous (fun p : Chart m k ↦ chartValue p r) :=
  (chartLinear r).continuous_of_finiteDimensional

private lemma chart_expansion {m k : ℕ} (x : Chart m k) :
    x = ∑ r : ChartIndex m k, chartValue x r • chartVector r := by
  classical
  apply chartValue_ext
  intro s
  change chartLinear s x =
    chartLinear s (∑ r : ChartIndex m k, chartValue x r • chartVector r)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change chartValue x s =
    ∑ r : ChartIndex m k, chartValue x r * chartValue (chartVector r) s
  simp [chartValue_vector]

private lemma chart_norm_constants (m k : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
      (∀ r : ChartIndex m k, ‖chartVector r‖ ≤ K) ∧
      (∀ (x : Chart m k) (t : ℝ), 0 ≤ t →
        (∀ r, |chartValue x r| ≤ t) → ‖x‖ ≤ K * t) := by
  classical
  let K := 1 + ∑ r : ChartIndex m k, ‖chartVector r‖
  have hsum : 0 ≤ ∑ r : ChartIndex m k, ‖chartVector r‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨K, hK, ?_, ?_⟩
  · intro r
    have hr := Finset.single_le_sum
      (f := fun s : ChartIndex m k ↦ ‖chartVector s‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r)
    dsimp [K]
    linarith
  · intro x t ht hx
    calc
      ‖x‖ = ‖∑ r : ChartIndex m k, chartValue x r • chartVector r‖ :=
        congrArg norm (chart_expansion x)
      _ ≤ ∑ r : ChartIndex m k, ‖chartValue x r • chartVector r‖ :=
        norm_sum_le _ _
      _ ≤ ∑ r : ChartIndex m k, ‖chartVector r‖ * t := by
        apply Finset.sum_le_sum
        intro r _
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left (hx r) (norm_nonneg _)
      _ = (∑ r : ChartIndex m k, ‖chartVector r‖) * t :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ K * t := by
        apply mul_le_mul_of_nonneg_right _ ht
        dsimp [K]
        linarith

private lemma retained_le_of_coordinates {m k h : ℕ} (coord : Fin m)
    (cols : Fin h ↪ Fin k) (p p' : Chart m k) {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ r : Kept coord cols,
      |chartValue p' r.val - chartValue p r.val| ≤ t) :
    retainedDistNN coord cols p p' ≤ t := by
  classical
  let t' : ℝ≥0 := ⟨t, ht⟩
  unfold retainedDistNN
  apply max_le
  · change ((↑(Finset.univ.sup fun r : Fin m ↦
        if r = coord then (0 : ℝ≥0) else ‖p'.2 r - p.2 r‖₊) : ℝ) ≤ (t' : ℝ))
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro r _
    by_cases he : r = coord
    · simp [he]
    · rw [if_neg he]
      have hr : Sum.inl r ∉ Set.range (deletedIndex coord cols) := by
        rintro ⟨a, ha⟩
        revert ha
        refine Fin.cases ?_ (fun j ↦ ?_) a <;>
          simp [deletedIndex_zero, deletedIndex_succ, Ne.symm he]
      apply NNReal.coe_le_coe.mp
      change ‖p'.2 r - p.2 r‖ ≤ t
      rw [Real.norm_eq_abs]
      exact hc ⟨.inl r, hr⟩
  · change ((↑(Finset.univ.sup fun a : Fin m × Fin k ↦
        if a.1 = coord ∧ ∃ r : Fin h, cols r = a.2 then (0 : ℝ≥0)
        else ‖p'.1 a.1 a.2 - p.1 a.1 a.2‖₊) : ℝ) ≤ (t' : ℝ))
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    rintro ⟨r, j⟩ _
    by_cases he : r = coord ∧ ∃ a : Fin h, cols a = j
    · simp [he]
    · simp only [if_neg he]
      have hr : Sum.inr (r, j) ∉ Set.range (deletedIndex coord cols) := by
        rintro ⟨a, ha⟩
        revert ha
        refine Fin.cases ?_ (fun s ↦ ?_) a
        · simp [deletedIndex_zero]
        · rw [deletedIndex_succ]
          intro hh
          have hh' := Sum.inr.inj hh
          exact he ⟨(congrArg Prod.fst hh').symm, s, congrArg Prod.snd hh'⟩
      apply NNReal.coe_le_coe.mp
      change ‖p'.1 r j - p.1 r j‖ ≤ t
      rw [Real.norm_eq_abs]
      exact hc ⟨.inr (r, j), hr⟩

private lemma coordinate_le_retained {m k h : ℕ} (coord : Fin m)
    (cols : Fin h ↪ Fin k) (p p' : Chart m k) (r : Kept coord cols) :
    |chartValue p' r.val - chartValue p r.val| ≤ retainedDistNN coord cols p p' := by
  classical
  rcases r with ⟨r, hr⟩
  rcases r with r | ⟨r, j⟩
  · have hne : r ≠ coord := by
      intro he
      subst r
      exact hr ⟨0, deletedIndex_zero coord cols⟩
    let f : Fin m → ℝ≥0 := fun a ↦
      if a = coord then 0 else ‖p'.2 a - p.2 a‖₊
    have hle := Finset.le_sup (f := f) (Finset.mem_univ r)
    have hle' := NNReal.coe_le_coe.mpr hle
    unfold retainedDistNN
    apply le_max_of_le_left
    simpa [f, hne, chartValue, Real.norm_eq_abs] using hle'
  · have hne : ¬ (r = coord ∧ ∃ a : Fin h, cols a = j) := by
      rintro ⟨he, a, ha⟩
      subst r
      subst j
      exact hr ⟨a.succ, deletedIndex_succ coord cols a⟩
    let f : Fin m × Fin k → ℝ≥0 := fun a ↦
      if a.1 = coord ∧ ∃ s : Fin h, cols s = a.2 then 0
      else ‖p'.1 a.1 a.2 - p.1 a.1 a.2‖₊
    have hle := Finset.le_sup (f := f) (Finset.mem_univ (r, j))
    have hle' := NNReal.coe_le_coe.mpr hle
    unfold retainedDistNN
    apply le_max_of_le_right
    simpa [f, hne, chartValue, Real.norm_eq_abs] using hle'

private def Controlled (ℓ f : ℕ → ℝ) : Prop :=
  (∀ q, 1 ≤ f q) ∧ IsSubpower ℓ f

private lemma Controlled.pos {ℓ f : ℕ → ℝ} (hf : Controlled ℓ f) (q : ℕ) :
    0 < f q := lt_of_lt_of_le zero_lt_one (hf.1 q)

private lemma Controlled.nn {ℓ f : ℕ → ℝ} (hf : Controlled ℓ f) (q : ℕ) :
    0 ≤ f q := (hf.pos q).le

private lemma Controlled.const {m k : ℕ} (ctx : Sec2Data m k)
    {C : ℝ} (hC : 1 ≤ C) : Controlled ctx.ℓ (fun _ ↦ C) :=
  ⟨fun _ ↦ hC, IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero C⟩

private lemma Controlled.majorant {m k : ℕ} (ctx : Sec2Data m k)
    {f : ℕ → ℝ} (hf : IsSubpower ctx.ℓ f) :
    Controlled ctx.ℓ (fun q ↦ max 1 (f q)) :=
  ⟨fun _ ↦ le_max_left _ _,
    (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero 1).max hf⟩

private lemma Controlled.mul {m k : ℕ} {ctx : Sec2Data m k}
    {f g : ℕ → ℝ} (hf : Controlled ctx.ℓ f) (hg : Controlled ctx.ℓ g) :
    Controlled ctx.ℓ (fun q ↦ f q * g q) := by
  refine ⟨fun q ↦ one_le_mul_of_one_le_of_one_le (hf.1 q) (hg.1 q), ?_⟩
  exact IsSubpower.mul ctx.hℓ_pos
    (Eventually.of_forall hf.nn) (Eventually.of_forall hg.nn) hf.2 hg.2

private lemma Controlled.add {m k : ℕ} {ctx : Sec2Data m k}
    {f g : ℕ → ℝ} (hf : Controlled ctx.ℓ f) (hg : Controlled ctx.ℓ g) :
    Controlled ctx.ℓ (fun q ↦ f q + g q) := by
  refine ⟨fun q ↦ (hf.1 q).trans (le_add_of_nonneg_right (hg.nn q)), ?_⟩
  exact IsSubpower.add ctx.hℓ_pos ctx.hℓ_zero hf.2 hg.2

private lemma Controlled.pow {m k : ℕ} {ctx : Sec2Data m k}
    {f : ℕ → ℝ} (hf : Controlled ctx.ℓ f) (n : ℕ) :
    Controlled ctx.ℓ (fun q ↦ f q ^ n) := by
  induction n with
  | zero =>
    simpa using (Controlled.const ctx (C := 1) le_rfl)
  | succ n ih =>
    simpa only [pow_succ] using (Controlled.mul (ctx := ctx) ih hf)

private lemma Controlled.rpow {m k : ℕ} {ctx : Sec2Data m k}
    {f : ℕ → ℝ} (hf : Controlled ctx.ℓ f) {s : ℝ} (hs : 0 < s) :
    Controlled ctx.ℓ (fun q ↦ f q ^ s) :=
  ⟨fun q ↦ Real.one_le_rpow (hf.1 q) hs.le,
    IsSubpower.rpow ctx.hℓ_pos hs (Eventually.of_forall hf.nn) hf.2⟩

private lemma Controlled.inv {m k : ℕ} (ctx : Sec2Data m k)
    {f : ℕ → ℝ} (hf : IsInvSubpower ctx.ℓ f) :
    Controlled ctx.ℓ (fun q ↦ max 1 (f q)⁻¹) :=
  Controlled.majorant ctx (IsSubpower.inv_of_invSubpower ctx.hℓ_pos hf)

private lemma invSubpower_eventually_pos {m k : ℕ} (ctx : Sec2Data m k)
    {f : ℕ → ℝ} (hf : IsInvSubpower ctx.ℓ f) :
    ∀ᶠ q in atTop, 0 < f q := by
  filter_upwards [hf 1 zero_lt_one] with q hq
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (ctx.hℓ_pos q).1 _) hq

private lemma controlled_times_power {m k : ℕ} (ctx : Sec2Data m k)
    {f : ℕ → ℝ} (hf : IsSubpower ctx.ℓ f) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ q in atTop, f q * (ctx.ℓ q) ^ s ≤ 1 := by
  filter_upwards [hf s hs] with q hq
  have hpos := (ctx.hℓ_pos q).1
  calc
    f q * (ctx.ℓ q) ^ s ≤ (ctx.ℓ q) ^ (-s) * (ctx.ℓ q) ^ s :=
      mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hpos.le _)
    _ = 1 := by rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]

private lemma depth_controlled {m k : ℕ} (ctx : Sec2Data m k) :
    Controlled ctx.ℓ (fun q ↦ ((ctx.jMax q + 1 : ℕ) : ℝ)) := by
  have ha := ctx.ha
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := ctx.a / Real.log 2
  have hC : 0 ≤ C := by positivity
  have hmajor : IsSubpower ctx.ℓ
      (fun q ↦ (C + 1) * (1 + |Real.log (ctx.ℓ q)|)) :=
    IsSubpower.mul ctx.hℓ_pos
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ ↦ by positivity)
      (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero (C + 1))
      (IsSubpower.log_abs ctx.hℓ_pos ctx.hℓ_zero)
  refine ⟨?_, hmajor.mono ?_⟩
  · intro q
    change (1 : ℝ) ≤ ((ctx.jMax q + 1 : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ ctx.jMax q + 1 by omega)
  refine Eventually.of_forall fun q ↦ ?_
  obtain ⟨hp, hu⟩ := ctx.hℓ_pos q
  have hn := Real.log_nonpos hp.le hu
  have heq : Real.logb 2 ((ctx.ℓ q) ^ (-ctx.a)) =
      C * |Real.log (ctx.ℓ q)| := by
    rw [Real.logb, Real.log_rpow hp, abs_of_nonpos hn]
    dsimp [C]
    ring
  have hd : (ctx.jMax q : ℝ) ≤ C * |Real.log (ctx.ℓ q)| := by
    unfold Sec2Data.jMax
    rw [heq]
    exact Nat.floor_le (by positivity)
  push_cast
  nlinarith [abs_nonneg (Real.log (ctx.ℓ q))]

private lemma finite_grid {X ι : Type} [MeasurableSpace X] [Fintype ι]
    (v : X → ι → ℝ) (hv : ∀ r, Measurable (fun x ↦ v x r))
    (R t : ℝ) (hR : 0 ≤ R) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ (N : ℕ) (P : Fin N → Set X),
      (∀ a, MeasurableSet (P a)) ∧
      {x | ∀ r, |v x r| ≤ R} ⊆ ⋃ a, P a ∧
      (∀ a x y, x ∈ P a → y ∈ P a → ∀ r, |v y r - v x r| ≤ t) ∧
      (N : ℝ) ≤ ((2 * R + 1) / t) ^ Fintype.card ι := by
  classical
  let n := ⌊2 * R / t⌋₊ + 1
  let e := Fintype.equivFin (ι → Fin n)
  let P : Fin (Fintype.card (ι → Fin n)) → Set X := fun a ↦
    ⋂ r : ι, {x | (e.symm a r).val * t ≤ v x r + R ∧
      v x r + R ≤ ((e.symm a r).val + 1 : ℝ) * t}
  refine ⟨_, P, ?_, ?_, ?_, ?_⟩
  · intro a
    apply MeasurableSet.iInter
    intro r
    exact (measurableSet_le measurable_const ((hv r).add_const R)).inter
      (measurableSet_le ((hv r).add_const R) measurable_const)
  · intro x hx
    change ∀ r, |v x r| ≤ R at hx
    have h0 (r : ι) : 0 ≤ v x r + R := by
      linarith [(abs_le.mp (hx r)).1]
    have htop (r : ι) : ⌊(v x r + R) / t⌋₊ < n := by
      apply Nat.lt_succ_of_le
      apply Nat.floor_mono
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hx r)).2]) ht.le
    let a : ι → Fin n := fun r ↦ ⟨_, htop r⟩
    refine mem_iUnion.mpr ⟨e a, ?_⟩
    apply mem_iInter.mpr
    intro r
    simp only [Set.mem_setOf_eq, Equiv.symm_apply_apply, a]
    constructor
    · exact (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (h0 r) ht.le))
    · exact ((div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((v x r + R) / t))).le
  · intro a x y hx hy r
    have hxr := mem_iInter.mp hx r
    have hyr := mem_iInter.mp hy r
    simp only [Set.mem_setOf_eq] at hxr hyr
    rw [abs_le]
    constructor <;> nlinarith [hxr.1, hxr.2, hyr.1, hyr.2]
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hfl := Nat.floor_le (show 0 ≤ 2 * R / t by positivity)
    dsimp [n]
    push_cast
    calc
      (⌊2 * R / t⌋₊ : ℝ) + 1 ≤ 2 * R / t + 1 := by linarith
      _ ≤ (2 * R + 1) / t := by
        rw [add_div]
        exact add_le_add_right ((one_le_div ht).mpr ht1) _

private def chartBox {m k : ℕ} (R : ℝ) : Set (Chart m k) :=
  {p | ∀ r, |chartValue p r| ≤ R}

private lemma chartBox_measurable {m k : ℕ} (R : ℝ) :
    MeasurableSet (chartBox (m := m) (k := k) R) := by
  have heq : chartBox (m := m) (k := k) R =
      ⋂ r : ChartIndex m k, {p | |chartValue p r| ≤ R} := by
    ext p
    simp [chartBox]
  rw [heq]
  exact MeasurableSet.iInter fun r ↦
    measurableSet_le (chartValue_continuous r).measurable.abs measurable_const

private lemma chartBox_compact {m k : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (chartBox (m := m) (k := k) R) := by
  obtain ⟨K, hK, _, hnorm⟩ := chart_norm_constants m k
  have hclosed : IsClosed (chartBox (m := m) (k := k) R) := by
    have heq : chartBox (m := m) (k := k) R =
        ⋂ r : ChartIndex m k, {p | |chartValue p r| ≤ R} := by
      ext p
      simp [chartBox]
    rw [heq]
    exact isClosed_iInter fun r ↦
      isClosed_le (chartValue_continuous r).abs continuous_const
  refine (isCompact_closedBall (0 : Chart m k) (K * R)).of_isClosed_subset hclosed ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hnorm p R hR hp

private lemma union_measure_bound {X ι : Type} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (s : ι → Set X) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ a, μ (s a) ≤ ENNReal.ofReal B) :
    μ (⋃ a, s a) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * B) := by
  classical
  calc
    μ (⋃ a, s a) ≤ ∑' a, μ (s a) := measure_iUnion_le s
    _ ≤ ∑' _a : ι, ENNReal.ofReal B := ENNReal.tsum_le_tsum hs
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * B) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

private lemma joint_upper {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ)
    {s : Set (Chart m k)} (hs : MeasurableSet s) :
    ctx.Λ q s ≤ ∫⁻ A, ctx.ν q A (Prod.mk A ⁻¹' s) ∂(ctx.ξ q) := by
  classical
  let D : Set (Mat k m) :=
    {A | ctx.ν q A univ ≤ ENNReal.ofReal (ctx.M_ν q)}
  have hm : Measurable (fun A ↦ ctx.ν q A) := by
    rcases ctx.ν q with ⟨g, hg⟩
    exact hg
  have hD : MeasurableSet D :=
    measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hm)
      measurable_const
  let κ : ProbabilityTheory.Kernel (Mat k m) (E m) :=
    ⟨D.indicator (fun A ↦ ctx.ν q A), hm.indicator hD⟩
  have hk (A : Mat k m) (hA : A ∈ D) : κ A = ctx.ν q A := by
    change D.indicator (fun A ↦ ctx.ν q A) A = _
    rw [Set.indicator_of_mem hA]
  letI : ProbabilityTheory.IsFiniteKernel κ := by
    refine ⟨⟨ENNReal.ofReal (ctx.M_ν q), ENNReal.ofReal_lt_top, fun A ↦ ?_⟩⟩
    by_cases hA : A ∈ D
    · rw [hk A hA]
      exact hA
    · change D.indicator (fun A ↦ ctx.ν q A) A univ ≤ _
      rw [Set.indicator_of_notMem hA]
      simp
  have hae : ∀ᵐ A ∂(ctx.ξ q), κ A = ctx.ν q A := by
    filter_upwards [(ctx.h_supp q).2.2.2.2.2] with A hA
    exact hk A hA.2
  have hmap : (fun A ↦ (ctx.ν q A).map (Prod.mk A)) =ᵐ[ctx.ξ q]
      (fun A ↦ (κ A).map (Prod.mk A)) := by
    filter_upwards [hae] with A hA
    simp only [hA]
  have heq : ctx.Λ q = jointOutputMeasure (ctx.ξ q) κ := by
    unfold Sec2Data.Λ jointOutputMeasure Measure.bind
    rw [Measure.map_congr hmap]
  rw [heq, jointOutputMeasure_apply _ _ hs]
  apply lintegral_mono_ae
  filter_upwards [hae] with A hA
  rw [hA]

private lemma joint_finite {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ) :
    IsFiniteMeasure (ctx.Λ q) := by
  obtain ⟨_, _, _, hξ, _, hν⟩ := ctx.h_supp q
  constructor
  calc
    ctx.Λ q univ ≤ ∫⁻ A, ctx.ν q A (Prod.mk A ⁻¹' univ) ∂(ctx.ξ q) :=
      joint_upper ctx q MeasurableSet.univ
    _ ≤ ∫⁻ _A, ENNReal.ofReal (ctx.M_ν q) ∂(ctx.ξ q) := by
      apply lintegral_mono_ae
      filter_upwards [hν] with A hA
      simpa only [preimage_univ] using hA.2
    _ = ENNReal.ofReal (ctx.M_ν q) * ctx.ξ q univ := lintegral_const _
    _ ≤ ENNReal.ofReal (ctx.M_ν q) * ENNReal.ofReal (ctx.M_ξ q) :=
      mul_le_mul_right hξ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma joint_chart_support {m k : ℕ} (ctx : Sec2Data m k) (q : ℕ) :
    ctx.Λ q (chartBox (max ctx.B_chart ctx.R_o))ᶜ = 0 := by
  let R := max ctx.B_chart ctx.R_o
  obtain ⟨_, _, hξ, _, _, hν⟩ := ctx.h_supp q
  have hA : ∀ᵐ A ∂(ctx.ξ q), A ∈ matBox k m ctx.B_chart :=
    ae_iff.mpr hξ
  apply le_antisymm _ bot_le
  refine (joint_upper ctx q (chartBox_measurable R).compl).trans ?_
  apply le_of_eq
  refine (lintegral_congr_ae (g := fun _ ↦ (0 : ℝ≥0∞)) ?_).trans (by simp)
  filter_upwards [hA, hν] with A hA' hν'
  apply measure_mono_null _ hν'.1
  intro u hu
  change (A, u) ∉ chartBox R at hu
  change u ∉ Metric.closedBall 0 ctx.R_o
  intro hub
  apply hu
  intro r
  rcases r with r | ⟨r, j⟩
  · have hu' : ‖u‖ ≤ ctx.R_o := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hub
    have hcoord : ‖u r‖ ≤ ‖u‖ := PiLp.norm_apply_le u r
    change |u r| ≤ R
    rw [← Real.norm_eq_abs]
    exact hcoord.trans (hu'.trans (le_max_right _ _))
  · exact (hA' r j).trans (le_max_left _ _)

private lemma mat_opens (m k : ℕ) : OpensMeasurableSpace (Mat k m) := by
  exact (inferInstance : OpensMeasurableSpace (Fin m → Fin k → ℝ))

attribute [local instance] mat_opens

private lemma chart_opens (m k : ℕ) : OpensMeasurableSpace (Chart m k) := by
  exact (inferInstance : OpensMeasurableSpace ((Fin m → Fin k → ℝ) × E m))

private lemma closedBall_measurable_aux {X : Type} [PseudoMetricSpace X]
    [MeasurableSpace X] (ho : OpensMeasurableSpace X) (x : X) (r : ℝ) :
    MeasurableSet (Metric.closedBall x r) := by
  letI : OpensMeasurableSpace X := ho
  exact measurableSet_closedBall

private lemma joint_ball_bound {m k : ℕ} (ctx : Sec2Data m k) (q j : ℕ)
    (hj : j ≤ ctx.jMax q) :
    BallBoundAt (ctx.Λ q) ((m : ℝ) * k - ctx.θ + ctx.B_out)
      (ctx.C_ξ q * ctx.C_ν q) ((2 : ℝ) ^ (-(j : ℤ))) := by
  let t := (2 : ℝ) ^ (-(j : ℤ))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨_, _, _, _, hξ, _⟩ := ctx.h_supp q
  obtain ⟨_, hν⟩ := ctx.h_fin q j ((ctx.jMax_spec q j).mp hj)
  obtain ⟨_, _, _, _, hCξ, _, _, hCν⟩ := ctx.h_nn q
  intro p
  let T := Metric.closedBall p.1 t
  let B := ctx.C_ν q * t ^ ctx.B_out
  have hB : 0 ≤ B := mul_nonneg hCν (Real.rpow_nonneg ht.le _)
  have hT : MeasurableSet T :=
    closedBall_measurable_aux (mat_opens m k) p.1 t
  calc
    ctx.Λ q (Metric.closedBall p t) ≤
        ∫⁻ A, ctx.ν q A (Prod.mk A ⁻¹' Metric.closedBall p t) ∂(ctx.ξ q) :=
      joint_upper ctx q (closedBall_measurable_aux (chart_opens m k) p t)
    _ ≤ ∫⁻ A, T.indicator (fun _ ↦ ENNReal.ofReal B) A ∂(ctx.ξ q) := by
      apply lintegral_mono_ae
      filter_upwards [hν] with A hA
      by_cases hAT : A ∈ T
      · rw [Set.indicator_of_mem hAT]
        refine (measure_mono ?_).trans (hA p.2)
        intro u hu
        change dist (A, u) p ≤ t at hu
        rw [Prod.dist_eq] at hu
        exact (le_max_right _ _).trans hu
      · rw [Set.indicator_of_notMem hAT]
        apply le_of_eq
        have hempty : Prod.mk A ⁻¹' Metric.closedBall p t = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro u hu
          change dist (A, u) p ≤ t at hu
          rw [Prod.dist_eq] at hu
          exact hAT ((le_max_left _ _).trans hu)
        rw [hempty, measure_empty]
    _ = ENNReal.ofReal B * ctx.ξ q T := by
      rw [lintegral_indicator hT, setLIntegral_const]
    _ ≤ ENNReal.ofReal B *
        ENNReal.ofReal (ctx.C_ξ q * t ^ ((m : ℝ) * k - ctx.θ)) :=
      mul_le_mul_right (hξ t ht ht1 p.1) _
    _ = ENNReal.ofReal
        (ctx.C_ξ q * ctx.C_ν q * t ^ ((m : ℝ) * k - ctx.θ + ctx.B_out)) := by
      rw [← ENNReal.ofReal_mul hB, Real.rpow_add ht]
      congr 1
      dsimp [B]
      ring

private lemma dyadic_near {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ j : ℕ, r ≤ (2 : ℝ) ^ (-(j : ℤ)) ∧
      (2 : ℝ) ^ (-(j : ℤ)) ≤ 2 * r := by
  obtain ⟨n, hn⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually
      (eventually_gt_atTop (1 / r))).exists
  have hsmall : ((2 : ℝ) ^ n)⁻¹ < r := by
    rw [inv_lt_comm₀ (by positivity) hr]
    simpa only [one_div] using hn
  have aux : ∀ a : ℕ, ((2 : ℝ) ^ a)⁻¹ < r →
      ∃ j : ℕ, r ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ((2 : ℝ) ^ j)⁻¹ ≤ 2 * r := by
    intro a
    induction a with
    | zero =>
      intro ha
      simp at ha
      exact (not_lt_of_ge hr1 ha).elim
    | succ a ih =>
      intro ha
      by_cases hb : ((2 : ℝ) ^ a)⁻¹ < r
      · exact ih hb
      · refine ⟨a, le_of_not_gt hb, ?_⟩
        rw [pow_succ, mul_inv_rev] at ha
        norm_num at ha
        linarith
  obtain ⟨j, hj, hj'⟩ := aux n hsmall
  exact ⟨j, by simpa only [zpow_neg, zpow_natCast] using hj,
    by simpa only [zpow_neg, zpow_natCast] using hj'⟩

private lemma absorb_remainder {d M e s : ℝ} (hd : 0 ≤ d) (hM : 1 ≤ M)
    (hs : 0 < s) (hsmall : d ≤ ((2 * M) ^ s⁻¹)⁻¹)
    (h : d ≤ M * (e + d * d ^ s)) :
    d ≤ 2 * M * e := by
  have hp : 0 < 2 * M := by linarith
  have hpow : d ^ s ≤ (2 * M)⁻¹ := by
    calc
      d ^ s ≤ (((2 * M) ^ s⁻¹)⁻¹) ^ s :=
        Real.rpow_le_rpow hd hsmall hs.le
      _ = (2 * M)⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hp.le,
          inv_mul_cancel₀ hs.ne', Real.rpow_one]
  have hmul : (2 * M) * d ^ s ≤ 1 := by
    calc
      (2 * M) * d ^ s ≤ (2 * M) * (2 * M)⁻¹ :=
        mul_le_mul_of_nonneg_left hpow hp.le
      _ = 1 := mul_inv_cancel₀ hp.ne'
  have hrem := mul_le_mul_of_nonneg_right hmul hd
  nlinarith

private lemma inverse_grid {m k h : ℕ} (ctx : Sec2Data m k)
    (coord : Fin m) (cols : Fin h ↪ Fin k)
    (R : ℝ) (hR : 0 ≤ R)
    (T : ℕ → Set (Chart m k)) (hT : ∀ q, T q ⊆ chartBox R)
    (M : ℕ → ℝ) (hM : Controlled ctx.ℓ M)
    {s c : ℝ} (hs : 0 < s)
    (hinv : ∀ᶠ q in atTop, ∀ p ∈ T q, ∀ p' ∈ T q, dist p' p ≤ 1 →
      dist p' p ≤ M q * (retainedDistNN coord cols p p' +
        (ctx.ℓ q) ^ c + dist p' p * (dist p' p) ^ s)) :
    ∃ (N : ℕ → ℕ) (P : (q : ℕ) → Fin (N q) → Set (Chart m k)),
      (∀ q a, MeasurableSet (P q a)) ∧
      IsSubpower ctx.ℓ (fun q ↦ (N q : ℝ)) ∧
      (∀ᶠ q in atTop, T q ⊆ ⋃ a, P q a) ∧
      (∀ᶠ q in atTop, ∀ a (p p' : Chart m k),
        p ∈ T q ∩ P q a → p' ∈ T q ∩ P q a →
        dist p' p ≤ 2 * M q * (retainedDistNN coord cols p p' + (ctx.ℓ q) ^ c)) := by
  classical
  obtain ⟨K, hK, _, hnorm⟩ := chart_norm_constants m k
  have hKp : 0 < K := by linarith
  let F := fun q ↦ (2 * M q) ^ s⁻¹
  have hF : Controlled ctx.ℓ F :=
    Controlled.rpow (ctx := ctx)
      (Controlled.mul (ctx := ctx) (Controlled.const ctx (C := 2) (by norm_num)) hM)
      (inv_pos.mpr hs)
  let G := fun q ↦ K * F q
  have hG : Controlled ctx.ℓ G :=
    Controlled.mul (ctx := ctx) (Controlled.const ctx hK) hF
  have hgrid (q : ℕ) := finite_grid
    (fun p : Chart m k ↦ chartValue p)
    (fun r ↦ (chartValue_continuous r).measurable)
    R (G q)⁻¹ hR (inv_pos.mpr (hG.pos q))
    (inv_le_one_of_one_le₀ (hG.1 q))
  choose N P hmeas hcover hdiam hcount using hgrid
  refine ⟨N, P, hmeas, ?_, ?_, ?_⟩
  · have hconst : 1 ≤ 2 * R + 1 := by linarith
    have hbound := Controlled.pow (ctx := ctx)
      (Controlled.mul (ctx := ctx) (Controlled.const ctx hconst) hG)
      (Fintype.card (ChartIndex m k))
    apply hbound.2.mono
    refine Eventually.of_forall fun q ↦ ?_
    simpa only [div_inv_eq_mul] using hcount q
  · exact Eventually.of_forall fun q ↦ (hT q).trans (hcover q)
  · filter_upwards [hinv] with q hq
    intro a p p' hp hp'
    have hd : dist p' p ≤ (F q)⁻¹ := by
      rw [dist_eq_norm]
      calc
        ‖p' - p‖ ≤ K * (G q)⁻¹ := by
          apply hnorm _ _ (inv_nonneg.mpr (hG.nn q))
          intro r
          rw [chartValue_sub]
          exact hdiam q a p p' hp.2 hp'.2 r
        _ = (F q)⁻¹ := by
          dsimp [G]
          rw [mul_inv_rev]
          field_simp
    have hd1 := hd.trans (inv_le_one_of_one_le₀ (hF.1 q))
    exact absorb_remainder dist_nonneg (hM.1 q) hs hd
      (hq p hp.1 p' hp'.1 hd1)

private lemma cover_mass_at_scale {m k h : ℕ} (ctx : Sec2Data m k)
    (coord : Fin m) (cols : Fin h ↪ Fin k)
    (R : ℝ) (hR : 0 ≤ R) (q j N : ℕ) (hj : j ≤ ctx.jMax q)
    (P : Fin N → Set (Chart m k)) (T : Set (Chart m k))
    (hT : T ⊆ chartBox R) (hcover : T ⊆ ⋃ a, P a)
    (M e : ℝ) (hM : 1 ≤ M)
    (he : 4 * M * e ≤ (2 : ℝ) ^ (-(j : ℤ)))
    (hinv : ∀ a (p p' : Chart m k),
      p ∈ T ∩ P a → p' ∈ T ∩ P a →
      dist p' p ≤ 2 * M * (retainedDistNN coord cols p p' + e)) :
    let t := (2 : ℝ) ^ (-(j : ℤ))
    let n := Fintype.card (Kept coord cols)
    (ctx.Λ q T).toReal ≤
      (N : ℝ) * ((2 * R + 1) * (4 * M)) ^ n * (ctx.C_ξ q * ctx.C_ν q) *
        t ^ ((m : ℝ) * k - ctx.θ + ctx.B_out - (n : ℝ)) := by
  classical
  let t := (2 : ℝ) ^ (-(j : ℤ))
  let n := Fintype.card (Kept coord cols)
  let D := (m : ℝ) * k - ctx.θ + ctx.B_out
  let B := ctx.C_ξ q * ctx.C_ν q * t ^ D
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hMp : 0 < M := by linarith
  have h4 : 0 < 4 * M := by positivity
  have hmesh : t / (4 * M) ≤ 1 := by
    rw [div_le_iff₀ h4]
    linarith
  obtain ⟨_, _, _, _, hCξ, _, _, hCν⟩ := ctx.h_nn q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨L, Q, _, hQcover, hQdiam, hL⟩ :=
    finite_grid (fun p : Chart m k ↦ fun r : Kept coord cols ↦ chartValue p r.val)
      (fun r ↦ (chartValue_continuous r.val).measurable)
      R (t / (4 * M)) hR (by positivity) hmesh
  let cell := fun a : Fin N × Fin L ↦ T ∩ P a.1 ∩ Q a.2
  have hcell (a : Fin N × Fin L) : ctx.Λ q (cell a) ≤ ENNReal.ofReal B := by
    by_cases hn : (cell a).Nonempty
    · obtain ⟨p, hp⟩ := hn
      refine (measure_mono ?_).trans (joint_ball_bound ctx q j hj p)
      intro p' hp'
      have hret := retained_le_of_coordinates coord cols p p'
        (show 0 ≤ t / (4 * M) by positivity)
        (hQdiam a.2 p p' hp.2 hp'.2)
      have he' : e ≤ t / (4 * M) := by
        rw [le_div_iff₀ h4]
        simpa only [mul_comm e] using he
      have hdist := hinv a.1 p p' hp.1 hp'.1
      rw [Metric.mem_closedBall]
      calc
        dist p' p ≤ 2 * M * (retainedDistNN coord cols p p' + e) := hdist
        _ ≤ 2 * M * (t / (4 * M) + t / (4 * M)) :=
          mul_le_mul_of_nonneg_left (add_le_add hret he') (by positivity)
        _ = t := by field_simp; ring
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty]
      exact bot_le
  have hsub : T ⊆ ⋃ a, cell a := by
    intro p hp
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover hp)
    have hbp : ∀ r : Kept coord cols, |chartValue p r.val| ≤ R :=
      fun r ↦ hT hp r.val
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hQcover hbp)
    exact mem_iUnion.mpr ⟨(a, b), ⟨hp, ha⟩, hb⟩
  have hmass := (measure_mono hsub).trans
    (union_measure_bound (ctx.Λ q) cell hB hcell)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hmass
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  change (ctx.Λ q T).toReal ≤
    (N : ℝ) * ((2 * R + 1) * (4 * M)) ^ n * (ctx.C_ξ q * ctx.C_ν q) *
      t ^ (D - (n : ℝ))
  calc
    (ctx.Λ q T).toReal ≤ (N : ℝ) * L * B := hreal
    _ ≤ (N : ℝ) * ((2 * R + 1) / (t / (4 * M))) ^ n * B := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL (by positivity)) hB
    _ = (N : ℝ) * ((2 * R + 1) * (4 * M)) ^ n * (ctx.C_ξ q * ctx.C_ν q) *
        t ^ (D - (n : ℝ)) := by
      rw [Real.rpow_sub ht, Real.rpow_natCast, div_div_eq_mul_div, div_pow]
      dsimp [B]
      ring

private lemma rank_from_inverse {m k h : ℕ} (ctx : Sec2Data m k)
    (coord : Fin m) (cols : Fin h ↪ Fin k)
    (R : ℝ) (hR : 0 ≤ R)
    (T : ℕ → Set (Chart m k)) (hT : ∀ q, T q ⊆ chartBox R)
    (hmass : IsInvSubpower ctx.ℓ (fun q ↦ (ctx.Λ q (T q)).toReal))
    (N : ℕ → ℕ) (P : (q : ℕ) → Fin (N q) → Set (Chart m k))
    (hN : IsSubpower ctx.ℓ (fun q ↦ (N q : ℝ)))
    (hcover : ∀ᶠ q in atTop, T q ⊆ ⋃ a, P q a)
    (M : ℕ → ℝ) (hM : Controlled ctx.ℓ M)
    {c : ℝ} (hc : 0 < c) (hca : c < ctx.a)
    (hinv : ∀ᶠ q in atTop, ∀ a (p p' : Chart m k),
      p ∈ T q ∩ P q a → p' ∈ T q ∩ P q a →
      dist p' p ≤ 2 * M q * (retainedDistNN coord cols p p' + (ctx.ℓ q) ^ c)) :
    (h : ℝ) + 1 ≤ (m : ℝ) + ctx.θ - ctx.B_out := by
  classical
  by_contra hfail
  let n := Fintype.card (Kept coord cols)
  let δ := (m : ℝ) * k - ctx.θ + ctx.B_out - (n : ℝ)
  have hδ : 0 < δ := by
    have hn : (n : ℝ) = (m : ℝ) * k + m - ((h : ℝ) + 1) :=
      kept_card coord cols
    dsimp [δ]
    linarith
  have hc2 : 0 < c / 2 := by positivity
  let F := fun q ↦ (2 * R + 1) * (4 * M q)
  have h4M : Controlled ctx.ℓ (fun q ↦ 4 * M q) :=
    Controlled.mul (ctx := ctx) (Controlled.const ctx (C := 4) (by norm_num)) hM
  have hF : Controlled ctx.ℓ F :=
    Controlled.mul (ctx := ctx)
      (Controlled.const ctx (C := 2 * R + 1) (by linarith)) h4M
  have hFN := Controlled.pow (ctx := ctx) hF n
  have hNF : IsSubpower ctx.ℓ (fun q ↦ (N q : ℝ) * F q ^ n) :=
    IsSubpower.mul ctx.hℓ_pos (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall hFN.nn) hN hFN.2
  have hCξ : ∀ q, 0 ≤ ctx.C_ξ q := fun q ↦ (ctx.h_nn q).2.2.2.2.1
  have hCν : ∀ q, 0 ≤ ctx.C_ν q := fun q ↦ (ctx.h_nn q).2.2.2.2.2.2.2
  have hC : IsSubpower ctx.ℓ (fun q ↦ ctx.C_ξ q * ctx.C_ν q) :=
    IsSubpower.mul ctx.hℓ_pos (Eventually.of_forall hCξ) (Eventually.of_forall hCν)
      ctx.h_sub.2.2.2.2.1 ctx.h_sub.2.2.2.2.2.2.2
  let G := fun q ↦ (N q : ℝ) * F q ^ n * (ctx.C_ξ q * ctx.C_ν q)
  have hGnn : ∀ q, 0 ≤ G q := by
    intro q
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hFN.nn q))
      (mul_nonneg (hCξ q) (hCν q))
  have hG : IsSubpower ctx.ℓ G :=
    IsSubpower.mul ctx.hℓ_pos
      (Eventually.of_forall fun q ↦ mul_nonneg (Nat.cast_nonneg _) (hFN.nn q))
      (Eventually.of_forall fun q ↦ mul_nonneg (hCξ q) (hCν q)) hNF hC
  have hG' : IsSubpower ctx.ℓ (fun q ↦ G q * (2 : ℝ) ^ δ) :=
    IsSubpower.mul ctx.hℓ_pos (Eventually.of_forall hGnn)
      (Eventually.of_forall fun _ ↦ by positivity)
      hG (IsSubpower.const ctx.hℓ_pos ctx.hℓ_zero _)
  apply not_isInvSubpower_of_subpower_mul_rpow ctx.hℓ_pos ctx.hℓ_zero
    (mul_pos hc2 hδ) hmass hG'
  filter_upwards [hcover, hinv, controlled_times_power ctx h4M.2 hc2] with q hcov hqi hsmall
  obtain ⟨hp, hu⟩ := ctx.hℓ_pos q
  let r := (ctx.ℓ q) ^ (c / 2)
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hr1 : r ≤ 1 := Real.rpow_le_one hp.le hu hc2.le
  obtain ⟨j, hj, hj'⟩ := dyadic_near hr hr1
  have hjmax : j ≤ ctx.jMax q := by
    apply (ctx.jMax_spec q j).mpr
    exact (Real.rpow_le_rpow_of_exponent_ge hp hu
      (show c / 2 ≤ ctx.a by linarith)).trans hj
  have he : 4 * M q * (ctx.ℓ q) ^ c ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
    calc
      4 * M q * (ctx.ℓ q) ^ c = (4 * M q * r) * r := by
        dsimp [r]
        rw [mul_assoc (4 * M q), ← Real.rpow_add hp,
          show c / 2 + c / 2 = c by ring]
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hsmall hr.le
      _ ≤ (2 : ℝ) ^ (-(j : ℤ)) := by simpa only [one_mul] using hj
  have hbound := cover_mass_at_scale ctx coord cols R hR q j (N q) hjmax
    (P q) (T q) (hT q) hcov (M q) ((ctx.ℓ q) ^ c) (hM.1 q) he hqi
  change (ctx.Λ q (T q)).toReal ≤ G q * ((2 : ℝ) ^ (-(j : ℤ))) ^ δ at hbound
  calc
    (ctx.Λ q (T q)).toReal ≤ G q * ((2 : ℝ) ^ (-(j : ℤ))) ^ δ := hbound
    _ ≤ G q * (2 * r) ^ δ :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hj' hδ.le) (hGnn q)
    _ = G q * (2 : ℝ) ^ δ * (ctx.ℓ q) ^ (c / 2 * δ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le, Real.rpow_mul hp.le]
      dsimp [r]
      ring

private lemma cramer_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) {B E₀ : ℝ} (hB : 1 ≤ B) (hE : 0 ≤ E₀)
    (ha : ∀ i j, |A i j| ≤ B)
    (hy : ∀ i, |(A.mulVec x) i| ≤ E₀) (j : Fin n) :
    |A.det| * |x j| ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * B ^ n * E₀ := by
  classical
  let C := A.updateCol j (A.mulVec x)
  have hc : C.det = A.det * x j := by
    change (A.updateCol j (A.mulVec x)).det = _
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    rfl
  have hBp : 0 ≤ B := by linarith
  have hprod (σ : Equiv.Perm (Fin n)) :
      |∏ i, C (σ i) i| ≤ B ^ n * E₀ := by
    rw [Finset.abs_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have hother : ∏ i ∈ Finset.univ.erase j, |C (σ i) i| ≤ B ^ n := by
      calc
        ∏ i ∈ Finset.univ.erase j, |C (σ i) i| ≤
            ∏ _i ∈ Finset.univ.erase j, B := by
          apply Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          intro i hi
          have hij := (Finset.mem_erase.mp hi).1
          simpa [C, Matrix.updateCol, hij, Ne.symm hij] using ha (σ i) i
        _ = B ^ (Finset.univ.erase j : Finset (Fin n)).card := by simp
        _ ≤ B ^ n := by
          apply pow_le_pow_right₀ hB
          exact (Finset.card_le_univ _).trans (by simp)
    have hj : |C (σ j) j| ≤ E₀ := by
      simpa [C, Matrix.updateCol] using hy (σ j)
    exact mul_le_mul hother hj (abs_nonneg _) (pow_nonneg hBp _)
  rw [← abs_mul, ← hc, Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ∏ i, C (σ i) i| ≤
        ∑ σ : Equiv.Perm (Fin n),
          |Equiv.Perm.sign σ • ∏ i, C (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n * E₀ := by
      apply Finset.sum_le_sum
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simpa [hs] using hprod σ
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * B ^ n * E₀ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

private abbrev realOpSize {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] ℝ) : ℝ := ‖L‖

private abbrev realSecondSize {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (x : X) : ℝ := ‖fderiv ℝ (fderiv ℝ f) x‖

private lemma realOp_apply_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] ℝ) (x : X) : ‖L x‖ ≤ realOpSize L * ‖x‖ :=
  L.le_opNorm x

private lemma realOp_sum_le {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset ι) (L : ι → X →L[ℝ] ℝ) :
    realOpSize (∑ j ∈ s, L j) ≤ ∑ j ∈ s, realOpSize (L j) :=
  norm_sum_le _ _

private lemma realOp_sum_apply {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Finset ι) (L : ι → X →L[ℝ] ℝ) (x : X) :
    (∑ j ∈ s, L j) x = ∑ j ∈ s, L j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (fun y : ℝ ↦ L a x + y) ih

private lemma solve_minor {m k h : ℕ} (coord : Fin m) (cols : Fin h ↪ Fin k)
    (K : ℝ) (hK : 1 ≤ K)
    (hvec : ∀ r : ChartIndex m k, ‖chartVector r‖ ≤ K)
    (hnorm : ∀ (x : Chart m k) (t : ℝ), 0 ≤ t →
      (∀ r, |chartValue x r| ≤ t) → ‖x‖ ≤ K * t)
    (p p' : Chart m k)
    (A : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ)
    (L : Fin (h + 1) → Chart m k →L[ℝ] ℝ)
    (hentry : ∀ d j, L d (chartVector (deletedIndex coord cols j)) = A d j)
    (U W e : ℝ) (hU : 1 ≤ U) (hW : 1 ≤ W) (he : 0 ≤ e)
    (hdet : 1 ≤ W * |A.det|)
    (hL : ∀ d, realOpSize (L d) ≤ U)
    (hsmall : ∀ d, |L d (p' - p)| ≤ U * e) :
    let H := (Fintype.card (Equiv.Perm (Fin (h + 1))) : ℝ) *
      (U * K) ^ (h + 1) * (U + U * K) * W
    dist p' p ≤ K * (H + 1) * (retainedDistNN coord cols p p' + e) := by
  classical
  let I := deletedIndex coord cols
  let x := p' - p
  let w := fun j ↦ chartValue x (I j)
  let z := x - ∑ j, w j • chartVector (I j)
  let r := retainedDistNN coord cols p p'
  let H := (Fintype.card (Equiv.Perm (Fin (h + 1))) : ℝ) *
    (U * K) ^ (h + 1) * (U + U * K) * W
  have hr : 0 ≤ r := retainedDistNN_nonneg coord cols p p'
  have hUp : 0 < U := by linarith
  have hKp : 0 < K := by linarith
  have hWp : 0 < W := by linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hzcoord (a : ChartIndex m k) :
      chartValue z a = chartValue x a -
        ∑ j, w j * (if I j = a then 1 else 0) := by
    change chartLinear a z = _
    rw [show z = x - ∑ j, w j • chartVector (I j) by rfl, map_sub, map_sum]
    simp only [map_smul, smul_eq_mul]
    change chartValue x a - ∑ j, w j * chartValue (chartVector (I j)) a = _
    simp only [chartValue_vector]
  have hz : ‖z‖ ≤ K * r := by
    apply hnorm z r hr
    intro a
    rw [hzcoord]
    by_cases ha : a ∈ Set.range I
    · obtain ⟨j, rfl⟩ := ha
      simpa [I.injective.eq_iff, w] using hr
    · have hne : ∀ j, I j ≠ a := fun j hj ↦ ha ⟨j, hj⟩
      simp only [hne, if_false, mul_zero, Finset.sum_const_zero, sub_zero]
      dsimp [x]
      rw [chartValue_sub]
      exact coordinate_le_retained coord cols p p' ⟨a, ha⟩
  have hA (d j) : |A d j| ≤ U * K := by
    rw [← hentry, ← Real.norm_eq_abs]
    exact (realOp_apply_le (L d) _).trans
      (mul_le_mul (hL d) (hvec _) (norm_nonneg _) hUp.le)
  have hAx (d) : (A.mulVec w) d = L d x - L d z := by
    have hmap : L d z = L d x - ∑ j, A d j * w j := by
      dsimp only [z]
      rw [map_sub, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul]
      change w j * L d (chartVector (deletedIndex coord cols j)) = _
      rw [hentry, mul_comm]
    rw [hmap, Matrix.mulVec, dotProduct]
    ring
  have hsmall' (d) : |(A.mulVec w) d| ≤ (U + U * K) * (r + e) := by
    rw [hAx]
    have hz' : |L d z| ≤ U * (K * r) := by
      rw [← Real.norm_eq_abs]
      exact (realOp_apply_le (L d) _).trans
        (mul_le_mul (hL d) hz (norm_nonneg _) hUp.le)
    calc
      |L d x - L d z| ≤ |L d x| + |L d z| := abs_sub _ _
      _ ≤ U * e + U * (K * r) := add_le_add (hsmall d) hz'
      _ ≤ (U + U * K) * (r + e) := by
        nlinarith [mul_nonneg hUp.le hr,
          mul_nonneg (mul_nonneg hUp.le hKp.le) he]
  have hw (j) : |w j| ≤ H * (r + e) := by
    have hb := cramer_bound A w (one_le_mul_of_one_le_of_one_le hU hK)
      (show 0 ≤ (U + U * K) * (r + e) by positivity) hA hsmall' j
    calc
      |w j| ≤ W * |A.det| * |w j| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hdet (abs_nonneg (w j))
      _ = W * (|A.det| * |w j|) := by ring
      _ ≤ W * ((Fintype.card (Equiv.Perm (Fin (h + 1))) : ℝ) *
          (U * K) ^ (h + 1) * ((U + U * K) * (r + e))) :=
        mul_le_mul_of_nonneg_left hb hWp.le
      _ = H * (r + e) := by dsimp [H]; ring
  change dist p' p ≤ K * (H + 1) * (r + e)
  rw [dist_eq_norm, mul_assoc]
  apply hnorm x _ (by positivity)
  intro a
  by_cases ha : a ∈ Set.range I
  · obtain ⟨j, rfl⟩ := ha
    exact (hw j).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have ha' : |chartValue x a| ≤ r := by
      dsimp [x]
      rw [chartValue_sub]
      exact coordinate_le_retained coord cols p p' ⟨a, ha⟩
    exact ha'.trans (by nlinarith [mul_nonneg hH (add_nonneg hr he)])

private lemma one_band_remainder {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (p p' : X) {U t s : ℝ} (hU : 0 ≤ U) (ht : 0 < t)
    (hs : 0 < s) (hs1 : s < 1)
    (h0 : |f p| ≤ U * t ^ (1 + s))
    (h0' : |f p'| ≤ U * t ^ (1 + s))
    (h1 : ‖fderiv ℝ f p‖ ≤ U * t ^ s)
    (h2 : ∀ x, dist x p ≤ t →
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ U * t ^ (s - 1)) :
    |f p' - f p - fderiv ℝ f p (p' - p)| ≤
      3 * U * (dist p' p * (dist p' p) ^ s) := by
  let d := dist p' p
  have hd : 0 ≤ d := dist_nonneg
  by_cases hd0 : d = 0
  · have heq : p' = p := dist_eq_zero.mp hd0
    subst p'
    simp
  have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  by_cases htd : t < d
  · have hts := Real.rpow_le_rpow ht.le htd.le hs.le
    have hval : U * t ^ (1 + s) ≤ U * (d * d ^ s) := by
      rw [Real.rpow_add ht, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul htd.le hts (by positivity) hd) hU
    have hlin : |fderiv ℝ f p (p' - p)| ≤ U * (d * d ^ s) := by
      rw [← Real.norm_eq_abs]
      calc
        ‖fderiv ℝ f p (p' - p)‖ ≤ ‖fderiv ℝ f p‖ * ‖p' - p‖ :=
          (fderiv ℝ f p).le_opNorm _
        _ ≤ (U * t ^ s) * d := by
          rw [← dist_eq_norm]
          exact mul_le_mul_of_nonneg_right h1 hd
        _ ≤ (U * d ^ s) * d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts hU) hd
        _ = U * (d * d ^ s) := by ring
    have htri := abs_sub (f p' - f p) (fderiv ℝ f p (p' - p))
    have htri' := abs_sub (f p') (f p)
    change |f p' - f p - fderiv ℝ f p (p' - p)| ≤ 3 * U * (d * d ^ s)
    nlinarith [h0.trans hval, h0'.trans hval]
  · have hdt : d ≤ t := le_of_not_gt htd
    have hsecond : ∀ x ∈ Metric.closedBall p d,
        ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ U * t ^ (s - 1) :=
      fun x hx ↦ h2 x ((show dist x p ≤ d from hx).trans hdt)
    have hfd : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
    have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
    have hp : p ∈ Metric.closedBall p d := Metric.mem_closedBall_self hd
    have hp' : p' ∈ Metric.closedBall p d := by
      rw [Metric.mem_closedBall]
    have hfirst (x : X) (hx : x ∈ Metric.closedBall p d) :
        ‖fderiv ℝ f x - fderiv ℝ f p‖ ≤ U * t ^ (s - 1) * d := by
      have hmv := (convex_closedBall p d).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ hfd y) hsecond hp hx
      have hx' : ‖x - p‖ ≤ d := by
        rw [← dist_eq_norm]
        exact hx
      exact hmv.trans (mul_le_mul_of_nonneg_left hx' (by positivity))
    let g := fun x ↦ f x - fderiv ℝ f p x
    have hg (x : X) : HasFDerivAt g (fderiv ℝ f x - fderiv ℝ f p) x :=
      (hdiff x).hasFDerivAt.sub (fderiv ℝ f p).hasFDerivAt
    have hg' : ∀ x ∈ Metric.closedBall p d,
        ‖fderiv ℝ g x‖ ≤ U * t ^ (s - 1) * d := by
      intro x hx
      rw [(hg x).fderiv]
      exact hfirst x hx
    have hmv := (convex_closedBall p d).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hg x).differentiableAt) hg' hp hp'
    have hpow : t ^ (s - 1) ≤ d ^ (s - 1) :=
      Real.rpow_le_rpow_of_nonpos hdp hdt (by linarith)
    have heq : d ^ (s - 1) * d = d ^ s := by
      rw [Real.rpow_sub hdp, Real.rpow_one, div_mul_cancel₀ _ hdp.ne']
    have hrem : g p' - g p = f p' - f p - fderiv ℝ f p (p' - p) := by
      dsimp [g]
      rw [map_sub]
      ring
    rw [← hrem, ← Real.norm_eq_abs]
    calc
      ‖g p' - g p‖ ≤ U * t ^ (s - 1) * d * ‖p' - p‖ := hmv
      _ ≤ U * d ^ (s - 1) * d * d := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hU) hd) hd
      _ = U * (d * d ^ s) := by rw [← heq]; ring
      _ ≤ 3 * U * (dist p' p * (dist p' p) ^ s) := by
        change U * (d * d ^ s) ≤ 3 * U * (d * d ^ s)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private def BandGood {m k : ℕ} (ctx : Sec2Data m k) (q i : ℕ)
    (φ : E k → ℝ) (s U : ℝ) (p : Chart m k) : Prop :=
  ∀ j ≤ ctx.jMax q, ∀ v ≤ i + 1, ∀ x : Chart m k,
    dist x p ≤ (2 : ℝ) ^ (-(j : ℤ)) →
      ‖iteratedFDeriv ℝ v (dyadicBand ctx.part j (ctx.μ q) φ) x‖ ≤
        U * ((2 : ℝ) ^ (-(j : ℤ))) ^ ((i : ℝ) + s - (v : ℝ))

private lemma iterated_contraction {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (n : ℕ) {Y Z : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (g : Y →L[ℝ] Z) (hg : ∀ y, ‖g y‖ ≤ ‖y‖)
    (f : X → Y) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ‖iteratedFDeriv ℝ n (fun y ↦ g (f y)) x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  induction n generalizing Y Z with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero] using hg (f x)
  | succ n ih =>
    let G : (X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Z) :=
      ContinuousLinearMap.compL ℝ X Y Z g
    have hG (L : X →L[ℝ] Y) : ‖G L‖ ≤ ‖L‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro u
      exact (hg (L u)).trans (L.le_opNorm u)
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
      hf.fderiv_right (by simp)
    have heq : fderiv ℝ (fun y ↦ g (f y)) = fun y ↦ G (fderiv ℝ f y) := by
      funext y
      exact (g.hasFDerivAt.comp y
        ((hf.differentiable (by simp)) y).hasFDerivAt).fderiv
    have h := ih G hG (fderiv ℝ f) hfd
    rw [← heq] at h
    simpa only [norm_iteratedFDeriv_fderiv] using h

private lemma directional_bounds {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (v : X) (hv : ‖v‖ ≤ 1) (x : X) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ fderiv ℝ f y v) ∧
    ∀ n : ℕ, ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ f y v) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  let ev : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hev (L : X →L[ℝ] ℝ) : ‖ev L‖ ≤ ‖L‖ :=
    (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
    hf.fderiv_right (by simp)
  refine ⟨ev.contDiff.comp hfd, fun n ↦ ?_⟩
  have h := iterated_contraction x n ev hev (fderiv ℝ f) hfd
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h

private lemma partial_all_orders {m k : ℕ} (b : OutputMultiIndex m)
    (f : Chart m k → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Chart m k) :
    ContDiff ℝ (⊤ : ℕ∞) (iterPartialU b f) ∧
    ∀ n : ℕ, ‖iteratedFDeriv ℝ n (iterPartialU b f) x‖ ≤
      ‖iteratedFDeriv ℝ (n + b.length) f x‖ := by
  induction b with
  | nil =>
    simp only [iterPartialU, List.length_nil, Nat.add_zero, le_refl, implies_true,
      and_true]
    exact hf
  | cons r b ih =>
    let g := iterPartialU b f
    let v : Chart m k := (0, EuclideanSpace.single r 1)
    have hv : ‖v‖ ≤ 1 := by
      simp [v, Prod.norm_def, EuclideanSpace.single]
    have heq : iterPartialU (r :: b) f = fun y ↦ fderiv ℝ g y v := by
      funext y
      have hd : DifferentiableAt ℝ g y := (ih.1.differentiable (by simp)) y
      have hcomp := hd.hasFDerivAt.comp y.2
        ((hasFDerivAt_const (𝕜 := ℝ) y.1 y.2).prodMk
          (hasFDerivAt_id (𝕜 := ℝ) y.2))
      change fderiv ℝ (fun u ↦ g (y.1, u)) y.2 (EuclideanSpace.single r 1) =
        fderiv ℝ g y v
      exact DFunLike.congr_fun hcomp.fderiv (EuclideanSpace.single r 1)
    rw [heq]
    obtain ⟨hcont, hn⟩ := directional_bounds g ih.1 v hv x
    refine ⟨hcont, fun n ↦ ?_⟩
    have h := (hn n).trans (ih.2 (n + 1))
    rw [List.length_cons, show n + (b.length + 1) = n + 1 + b.length by omega]
    exact h

private lemma realSecondSize_eq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (x : X) :
    realSecondSize f x = ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h : ‖iteratedFDeriv ℝ 1 (fderiv ℝ f) x‖ =
      ‖iteratedFDeriv ℝ (1 + 1) f x‖ := by
    rw [norm_iteratedFDeriv_fderiv]
  rw [norm_iteratedFDeriv_one] at h
  exact h

private lemma realOpSize_fderiv_eq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (x : X) :
    realOpSize (fderiv ℝ f x) = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one]

private lemma partial_derivative_bounds {m k i : ℕ}
    (b : OutputMultiIndex m) (hi : 1 ≤ i) (hb : b.length = i - 1)
    (f : Chart m k → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : Chart m k) :
    ContDiff ℝ (⊤ : ℕ∞) (iterPartialU b f) ∧
    |iterPartialU b f x| ≤ ‖iteratedFDeriv ℝ (i - 1) f x‖ ∧
    realOpSize (fderiv ℝ (iterPartialU b f) x) ≤ ‖iteratedFDeriv ℝ i f x‖ ∧
    realSecondSize (iterPartialU b f) x ≤
      ‖iteratedFDeriv ℝ (i + 1) f x‖ := by
  obtain ⟨hcont, hn⟩ := partial_all_orders b f hf x
  refine ⟨hcont, ?_, ?_, ?_⟩
  · have h := hn 0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.zero_add, hb] at h
    exact h
  · rw [realOpSize_fderiv_eq]
    have h := hn 1
    rw [show 1 + b.length = i by omega] at h
    exact h
  · rw [realSecondSize_eq]
    have h := hn 2
    rw [show 2 + b.length = i + 1 by omega] at h
    exact h

private lemma row_linearization {m k i h : ℕ} (ctx : Sec2Data m k)
    (hi : 1 ≤ i) (b : OutputMultiIndex m) (hb : b.length = i - 1)
    (coord : Fin m) (cols : Fin h ↪ Fin k) (q : ℕ)
    (φ : Fin (h + 1) → E k → ℝ)
    (hφ : ∀ d, Measurable (φ d) ∧ ∀ y, |φ d y| ≤ 1)
    (p : Chart m k) (d : Fin (h + 1)) :
    let f := fun j ↦ iterPartialU b (dyadicBand ctx.part j (ctx.μ q) (φ d))
    let L := ∑ j ∈ Finset.range (ctx.jMax q + 1), fderiv ℝ (f j) p
    ∀ a, L (chartVector (deletedIndex coord cols a)) =
      minorMatrix ctx q b coord cols φ p d a := by
  letI : IsFiniteMeasure (ctx.μ q) :=
    ⟨lt_of_le_of_lt (ctx.h_supp q).2.1 ENNReal.ofReal_lt_top⟩
  let f := fun j ↦ iterPartialU b (dyadicBand ctx.part j (ctx.μ q) (φ d))
  have hsmooth (j : ℕ) :
      ContDiff ℝ (⊤ : ℕ∞) (dyadicBand ctx.part j (ctx.μ q) (φ d)) :=
    contDiff_dyadicBand ctx.part j ctx.hR_s (ctx.μ q) (ctx.h_supp q).1
      (hφ d).1 ⟨1, (hφ d).2⟩
  have hdiff (j : ℕ) : DifferentiableAt ℝ (f j) p :=
    ((partial_derivative_bounds b hi hb _ (hsmooth j) p).1.differentiable (by simp)) p
  intro f' L a
  refine (realOp_sum_apply (Finset.range (ctx.jMax q + 1))
    (fun j ↦ fderiv ℝ (f j) p) (chartVector (deletedIndex coord cols a))).trans ?_
  refine Fin.cases ?_ (fun r ↦ ?_) a
  · simp only [deletedIndex_zero, chartVector, minorMatrix, Fin.cases_zero,
      Sec2Data.bandJ, truncSum]
    apply Finset.sum_congr rfl
    intro j _
    have hcomp := (hdiff j).hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) p.2))
    change fderiv ℝ (f j) p (0, EuclideanSpace.single coord 1) =
      fderiv ℝ (fun u ↦ f j (p.1, u)) p.2 (EuclideanSpace.single coord 1)
    exact (DFunLike.congr_fun hcomp.fderiv (EuclideanSpace.single coord 1)).symm
  · simp only [deletedIndex_succ, chartVector, minorMatrix, Fin.cases_succ,
      Sec2Data.bandJ, truncSum]
    apply Finset.sum_congr rfl
    intro j _
    have hcomp := (hdiff j).hasFDerivAt.comp p.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1))
    have hid := fderiv_mat_iterPartialU_dyadicBand ctx.part j ctx.hR_s
      (ctx.μ q) (ctx.h_supp q).1 b (hφ d).1 ⟨1, (hφ d).2⟩ coord (cols r) p
    refine Eq.trans ?_ hid
    change fderiv ℝ (f j) p (Matrix.single coord (cols r) 1, 0) =
      fderiv ℝ (fun A ↦ f j (A, p.2)) p.1 (Matrix.single coord (cols r) 1)
    exact (DFunLike.congr_fun hcomp.fderiv
      (Matrix.single coord (cols r) (1 : ℝ))).symm

private lemma band_linear_estimate {m k i : ℕ} (ctx : Sec2Data m k)
    (hi : 1 ≤ i) (b : OutputMultiIndex m) (hb : b.length = i - 1)
    (q : ℕ) (φ : E k → ℝ) (hφ : Measurable φ ∧ ∀ y, |φ y| ≤ 1)
    (p p' : Chart m k) {s U e : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hU : 1 ≤ U) (he : 0 ≤ e)
    (hp : BandGood ctx q i φ s U p) (hp' : BandGood ctx q i φ s U p')
    (hsmall : |ctx.bandJ q b φ p| ≤ e)
    (hsmall' : |ctx.bandJ q b φ p'| ≤ e) :
    let f := fun j ↦ iterPartialU b (dyadicBand ctx.part j (ctx.μ q) φ)
    let L := ∑ j ∈ Finset.range (ctx.jMax q + 1), fderiv ℝ (f j) p
    let V := 3 * ((ctx.jMax q + 1 : ℕ) : ℝ) * U
    realOpSize L ≤ V ∧
      |L (p' - p)| ≤ V * (e + dist p' p * (dist p' p) ^ s) := by
  letI : IsFiniteMeasure (ctx.μ q) :=
    ⟨lt_of_le_of_lt (ctx.h_supp q).2.1 ENNReal.ofReal_lt_top⟩
  let g := fun j ↦ dyadicBand ctx.part j (ctx.μ q) φ
  let f := fun j ↦ iterPartialU b (g j)
  let J := Finset.range (ctx.jMax q + 1)
  let L := ∑ j ∈ J, fderiv ℝ (f j) p
  let n := ((ctx.jMax q + 1 : ℕ) : ℝ)
  let d := dist p' p
  have hn : 1 ≤ n := by
    dsimp [n]
    exact_mod_cast (show 1 ≤ ctx.jMax q + 1 by omega)
  have hU0 : 0 ≤ U := by linarith
  have hnU := one_le_mul_of_one_le_of_one_le hn hU
  have hd : 0 ≤ d := dist_nonneg
  have hsmooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (g j) :=
    contDiff_dyadicBand ctx.part j ctx.hR_s (ctx.μ q) (ctx.h_supp q).1
      hφ.1 ⟨1, hφ.2⟩
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub hi, Nat.cast_one]
  have hband (j : ℕ) (hj : j ∈ J) :
      realOpSize (fderiv ℝ (f j) p) ≤ U ∧
      |f j p' - f j p - fderiv ℝ (f j) p (p' - p)| ≤
        3 * U * (d * d ^ s) := by
    let t := (2 : ℝ) ^ (-(j : ℤ))
    have ht : 0 < t := by dsimp [t]; positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hj' : j ≤ ctx.jMax q := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h0 (x : Chart m k) (hx : BandGood ctx q i φ s U x) :
        |f j x| ≤ U * t ^ (1 + s) := by
      have hder := (partial_derivative_bounds b hi hb _ (hsmooth j) x).2.1
      have h := hx j hj' (i - 1) (by omega) x (by simpa using ht.le)
      rw [hcast, show (i : ℝ) + s - ((i : ℝ) - 1) = 1 + s by ring] at h
      exact hder.trans h
    have h1 : realOpSize (fderiv ℝ (f j) p) ≤ U * t ^ s := by
      have hder := (partial_derivative_bounds b hi hb _ (hsmooth j) p).2.2.1
      have h := hp j hj' i (by omega) p (by simpa using ht.le)
      rw [show (i : ℝ) + s - (i : ℝ) = s by ring] at h
      exact hder.trans h
    have h2 (x : Chart m k) (hx : dist x p ≤ t) :
        realSecondSize (f j) x ≤ U * t ^ (s - 1) := by
      have hder := (partial_derivative_bounds b hi hb _ (hsmooth j) x).2.2.2
      have h := hp j hj' (i + 1) le_rfl x hx
      rw [Nat.cast_add, Nat.cast_one,
        show (i : ℝ) + s - ((i : ℝ) + 1) = s - 1 by ring] at h
      exact hder.trans h
    constructor
    · exact h1.trans (mul_le_of_le_one_right hU0 (Real.rpow_le_one ht.le ht1 hs.le))
    · exact one_band_remainder (f j)
        (partial_derivative_bounds b hi hb _ (hsmooth j) p).1
        p p' hU0 ht hs hs1 (h0 p hp) (h0 p' hp') h1 h2
  have hnorm : realOpSize L ≤ n * U := by
    calc
      realOpSize L ≤ ∑ j ∈ J, realOpSize (fderiv ℝ (f j) p) :=
        realOp_sum_le J (fun j ↦ fderiv ℝ (f j) p)
      _ ≤ ∑ _j ∈ J, U := Finset.sum_le_sum fun j hj ↦ (hband j hj).1
      _ = n * U := by simp [J, n]
  let R := fun j ↦ f j p' - f j p - fderiv ℝ (f j) p (p' - p)
  have hrem : |∑ j ∈ J, R j| ≤ n * (3 * U * (d * d ^ s)) := by
    calc
      |∑ j ∈ J, R j| ≤ ∑ j ∈ J, |R j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ J, 3 * U * (d * d ^ s) :=
        Finset.sum_le_sum fun j hj ↦ (hband j hj).2
      _ = n * (3 * U * (d * d ^ s)) := by simp [J, n]
  have heq : ∑ j ∈ J, R j = ctx.bandJ q b φ p' - ctx.bandJ q b φ p - L (p' - p) := by
    dsimp only [R]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    exact congrArg (fun z : ℝ ↦ ctx.bandJ q b φ p' - ctx.bandJ q b φ p - z)
      (realOp_sum_apply J (fun j ↦ fderiv ℝ (f j) p) (p' - p)).symm
  rw [heq] at hrem
  have hlin : |L (p' - p)| ≤ 2 * e + n * (3 * U * (d * d ^ s)) := by
    let a := ctx.bandJ q b φ p' - ctx.bandJ q b φ p
    have ha : |a| ≤ 2 * e := by
      have ht := abs_sub (ctx.bandJ q b φ p') (ctx.bandJ q b φ p)
      dsimp [a]
      linarith
    calc
      |L (p' - p)| = |a - (a - L (p' - p))| := by ring_nf
      _ ≤ |a| + |a - L (p' - p)| := abs_sub _ _
      _ ≤ 2 * e + n * (3 * U * (d * d ^ s)) := add_le_add ha hrem
  change realOpSize L ≤ 3 * n * U ∧ |L (p' - p)| ≤ 3 * n * U * (e + d * d ^ s)
  constructor
  · nlinarith
  · have h2 : 2 * e ≤ 3 * n * U * e :=
      mul_le_mul_of_nonneg_right (by nlinarith) he
    linarith

private lemma band_sup_uniform {m k : ℕ} (ctx : Sec2Data m k) (i : ℕ) :
    ∃ P : ℕ → ℝ, Controlled ctx.ℓ P ∧
      ∀ q j, j ≤ ctx.jMax q → ∀ v ≤ i + 1,
      ∀ φ : E k → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
      let t := (2 : ℝ) ^ (-(j : ℤ))
      ∫⁻ p, (⨆ (x : Chart m k) (_ : dist x p ≤ 2 * t),
        ENNReal.ofReal (‖iteratedFDeriv ℝ v (dyadicBand ctx.part j (ctx.μ q) φ) x‖ ^ 2))
        ∂(ctx.Λ q) ≤ ENNReal.ofReal (P q * t ^ (2 * (ctx.α - (v : ℝ)))) := by
  classical
  have hinput (v : Fin (i + 2)) :=
    ctx.hBand.band_sup_sq ctx.B_chart ctx.R_s ctx.R_o 2
      ctx.hB_chart ctx.hR_s ctx.hR_o (by norm_num)
      v.val ctx.θ ctx.D ctx.B_out ctx.hθ0 ctx.hθk
  choose C hC hband using hinput
  let A := 1 + ∑ v, C v
  have hA : 1 ≤ A := by
    have hnn := Finset.sum_nonneg (s := Finset.univ) (f := C) (fun v _ ↦ (hC v).le)
    dsimp [A]
    linarith
  have hCA (v) : C v ≤ A := by
    have hle := Finset.single_le_sum (f := C)
      (fun v _ ↦ (hC v).le) (Finset.mem_univ v)
    dsimp [A]
    linarith
  let X := fun q ↦ ctx.C_μ q + ctx.M_μ q
  let Y := fun q ↦ ctx.C_ν q + ctx.M_ν q
  let Z := fun q ↦ ctx.C_ξ q + ctx.M_ξ q
  have hX : IsSubpower ctx.ℓ X :=
    IsSubpower.add ctx.hℓ_pos ctx.hℓ_zero ctx.h_sub.2.2.1 ctx.h_sub.1
  have hY : IsSubpower ctx.ℓ Y :=
    IsSubpower.add ctx.hℓ_pos ctx.hℓ_zero ctx.h_sub.2.2.2.2.2.2.2
      ctx.h_sub.2.2.2.2.2.1
  have hZ : IsSubpower ctx.ℓ Z :=
    IsSubpower.add ctx.hℓ_pos ctx.hℓ_zero ctx.h_sub.2.2.2.2.1 ctx.h_sub.2.2.2.1
  let P := fun q ↦ A * (max 1 (X q)) ^ 2 * max 1 (Y q) * max 1 (Z q)
  have hP : Controlled ctx.ℓ P :=
    Controlled.mul (ctx := ctx)
      (Controlled.mul (ctx := ctx)
        (Controlled.mul (ctx := ctx) (Controlled.const ctx hA)
          (Controlled.pow (ctx := ctx) (Controlled.majorant ctx hX) 2))
        (Controlled.majorant ctx hY))
      (Controlled.majorant ctx hZ)
  refine ⟨P, hP, ?_⟩
  intro q j hj v hv φ hφm hφb
  let a : Fin (i + 2) := ⟨v, by omega⟩
  let t := (2 : ℝ) ^ (-(j : ℤ))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨hMμ, _, hCμ, hMξ, hCξ, hMν, _, hCν⟩ := ctx.h_nn q
  obtain ⟨hsμ, hmμ, hsξ, hmξ, hbξ, hν⟩ := ctx.h_supp q
  obtain ⟨hbμ, hbν⟩ := ctx.h_fin q j ((ctx.jMax_spec q j).mp hj)
  have hν' : ∀ᵐ A ∂(ctx.ξ q), ctx.ν q A (Metric.closedBall 0 ctx.R_o)ᶜ = 0 ∧
      ctx.ν q A univ ≤ ENNReal.ofReal (ctx.M_ν q) ∧
      BallBoundAt (ctx.ν q A) ctx.B_out (ctx.C_ν q) t := by
    filter_upwards [hν, hbν] with A hA hA'
    exact ⟨hA.1, hA.2, hA'⟩
  have hb := hband a j (ctx.μ q) (ctx.ξ q) (ctx.ν q)
    (ctx.M_μ q) (ctx.C_μ q) (ctx.M_ξ q) (ctx.C_ξ q) (ctx.M_ν q) (ctx.C_ν q) φ
    hMμ hCμ hMξ hCξ hMν hCν hsμ hmμ hbμ hsξ hmξ (hbξ t ht ht1) hν' hφm hφb
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hX0 : 0 ≤ X q := add_nonneg hCμ hMμ
  have hY0 : 0 ≤ Y q := add_nonneg hCν hMν
  have hZ0 : 0 ≤ Z q := add_nonneg hCξ hMξ
  have hA0 : 0 ≤ A := by linarith
  have hcoef : C a * X q ^ 2 * Y q * Z q ≤ P q := by
    dsimp only [P]
    exact mul_le_mul
      (mul_le_mul
        (mul_le_mul (hCA a) (pow_le_pow_left₀ hX0 (le_max_right _ _) 2)
          (sq_nonneg _) hA0)
        (le_max_right _ _) hY0 (by positivity))
      (le_max_right _ _) hZ0 (by positivity)
  exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg ht.le _)

private lemma cut_measure_le {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (hA : MeasurableSet A)
    (f : X → ℝ≥0∞) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hlo : ∀ x ∈ A, ENNReal.ofReal a ≤ f x)
    (hint : ∫⁻ x, f x ∂μ ≤ ENNReal.ofReal (a * b)) :
    μ A ≤ ENNReal.ofReal b := by
  have hm : ENNReal.ofReal a * μ A ≤ ENNReal.ofReal (a * b) := by
    calc
      ENNReal.ofReal a * μ A =
          ∫⁻ x, A.indicator (fun _ ↦ ENNReal.ofReal a) x ∂μ := by
        rw [lintegral_indicator hA, setLIntegral_const]
      _ ≤ ∫⁻ x, f x ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx]
          exact hlo x hx
        · rw [Set.indicator_of_notMem hx]
          exact bot_le
      _ ≤ _ := hint
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal (mul_nonneg ha.le hb)] at hr
  have hr' : (μ A).toReal ≤ b := by
    by_contra! h
    nlinarith
  calc
    μ A = ENNReal.ofReal (μ A).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top μ A)).symm
    _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal hr'

private def largeBand {X : Type} [MetricSpace X] (F : X → ℝ) (t a : ℝ) : Set X :=
  ⋃ x : X, ⋃ (_ : a < F x), Metric.ball x (2 * t)

private lemma largeBand_measurable {X : Type} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (F : X → ℝ) (t a : ℝ) :
    MeasurableSet (largeBand F t a) :=
  (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball).measurableSet

private lemma outside_largeBand {X : Type} [MetricSpace X]
    (F : X → ℝ) {t a : ℝ} (ht : 0 < t) {p : X}
    (hp : p ∉ largeBand F t a) (x : X) (hx : dist x p ≤ t) :
    F x ≤ a := by
  by_contra! h
  apply hp
  refine mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨h, ?_⟩⟩
  rw [Metric.mem_ball, dist_comm]
  linarith

private lemma largeBand_bound {X : Type} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (F : X → ℝ) {t P D a z : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hP : 1 ≤ P) (hD : 1 ≤ D)
    (haz : a ≤ z)
    (hint : ∫⁻ p, (⨆ (x : X) (_ : dist x p ≤ 2 * t), ENNReal.ofReal (F x ^ 2))
      ∂μ ≤ ENNReal.ofReal (P * t ^ (2 * z))) :
    μ (largeBand F t (D * P * t ^ a)) ≤ ENNReal.ofReal D⁻¹ := by
  have hPp : 0 < P := by linarith
  have hDp : 0 < D := by linarith
  have hU : 1 ≤ D * P := one_le_mul_of_one_le_of_one_le hD hP
  have hT : 0 < D * P * t ^ a := by positivity
  refine cut_measure_le μ _ (largeBand_measurable F t _)
    (fun p ↦ ⨆ (x : X) (_ : dist x p ≤ 2 * t), ENNReal.ofReal (F x ^ 2))
    (show 0 < (D * P * t ^ a) ^ 2 by positivity) (by positivity) ?_ ?_
  · intro p hp
    obtain ⟨x, hx⟩ := mem_iUnion.mp hp
    obtain ⟨hFx, hpx⟩ := mem_iUnion.mp hx
    have hdist : dist x p ≤ 2 * t := by
      rw [dist_comm]
      exact (Metric.mem_ball.mp hpx).le
    apply le_iSup_of_le x
    apply le_iSup_of_le hdist
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ hT.le hFx.le 2
  · refine hint.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcoef : P ≤ (D * P) ^ 2 * D⁻¹ := by
      calc
        P = D * P * D⁻¹ := by field_simp
        _ ≤ (D * P) ^ 2 * D⁻¹ :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    calc
      P * t ^ (2 * z) ≤ P * t ^ (2 * a) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)) hPp.le
      _ ≤ (D * P) ^ 2 * D⁻¹ * t ^ (2 * a) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (D * P * t ^ a) ^ 2 * D⁻¹ := by
        rw [show 2 * a = a + a by ring, Real.rpow_add ht]
        ring

private lemma bandJ_continuous {m k i : ℕ} (ctx : Sec2Data m k)
    (hi : 1 ≤ i) (b : OutputMultiIndex m) (hb : b.length = i - 1)
    (q : ℕ) (φ : E k → ℝ) (hφ : Measurable φ ∧ ∀ y, |φ y| ≤ 1) :
    Continuous (ctx.bandJ q b φ) := by
  letI : IsFiniteMeasure (ctx.μ q) :=
    ⟨lt_of_le_of_lt (ctx.h_supp q).2.1 ENNReal.ofReal_lt_top⟩
  have hcont (j : ℕ) :
      Continuous (iterPartialU b (dyadicBand ctx.part j (ctx.μ q) φ)) := by
    have h := contDiff_dyadicBand ctx.part j ctx.hR_s (ctx.μ q) (ctx.h_supp q).1
      hφ.1 ⟨1, hφ.2⟩
    exact (partial_derivative_bounds b hi hb _ h 0).1.continuous
  unfold Sec2Data.bandJ truncSum
  exact continuous_finsetSum _ fun j _ ↦ hcont j

private lemma chart_integrable {m k : ℕ} (ctx : Sec2Data m k)
    (q : ℕ) (f : Chart m k → ℝ) (hf : Continuous f) :
    Integrable f (ctx.Λ q) := by
  letI := joint_finite ctx q
  let R := max ctx.B_chart ctx.R_o
  let A : Set (Chart m k) := chartBox R
  have hR : 0 ≤ R := ctx.hB_chart.le.trans (le_max_left _ _)
  have hA : IsCompact A := chartBox_compact hR
  have ha : ∀ᵐ x ∂(ctx.Λ q), x ∈ A := ae_iff.mpr (joint_chart_support ctx q)
  have hres : (ctx.Λ q).restrict A = ctx.Λ q := by
    ext B hB
    rw [Measure.restrict_apply hB]
    apply measure_congr
    filter_upwards [ha] with x hx
    simp [hx]
  have hi : IntegrableOn f A (ctx.Λ q) :=
    hf.continuousOn.integrableOn_compact hA
  unfold IntegrableOn at hi
  rwa [hres] at hi

private lemma small_value_cut {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (hf : Measurable f) (hfi : Integrable f μ)
    {r c c₀ D : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hsmall : D * r ^ (c₀ - c) ≤ 1)
    (hgain : ∫ x, |f x| ∂μ ≤ r ^ c₀) :
    μ {x | r ^ c < |f x|} ≤ ENNReal.ofReal D⁻¹ := by
  refine cut_measure_le μ _ (measurableSet_lt measurable_const hf.abs)
    (fun x ↦ ENNReal.ofReal |f x|) (Real.rpow_pos_of_pos hr c)
    (inv_nonneg.mpr hD.le) ?_ ?_
  · intro x hx
    exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
  · have hnn : 0 ≤ᵐ[μ] (fun x ↦ |f x|) :=
      Eventually.of_forall fun x ↦ abs_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hfi.abs hnn]
    apply ENNReal.ofReal_le_ofReal
    refine hgain.trans ?_
    have hpow : r ^ (c₀ - c) ≤ D⁻¹ := by
      calc
        r ^ (c₀ - c) = D⁻¹ * (D * r ^ (c₀ - c)) := by field_simp
        _ ≤ D⁻¹ * 1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = D⁻¹ := mul_one _
    calc
      r ^ c₀ = r ^ c * r ^ (c₀ - c) := by
        rw [← Real.rpow_add hr, show c + (c₀ - c) = c₀ by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma mass_after_cut {X ι : Type} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (S A : Set X) (hA : μ Aᶜ = 0)
    (E : ι → Set X) {D W : ℝ} (hD : 0 < D)
    (hDeq : D = 4 * (Fintype.card ι : ℝ) * W)
    (hW : 1 ≤ (μ S).toReal * W)
    (hE : ∀ a, μ (E a) ≤ ENNReal.ofReal (D⁻¹ + D⁻¹)) :
    (1 / 2 : ℝ) * (μ S).toReal ≤ (μ ((S ∩ A) \ ⋃ a, E a)).toReal := by
  let T := (S ∩ A) \ ⋃ a, E a
  let B := ⋃ a, E a
  have hsub : S ⊆ (T ∪ B) ∪ Aᶜ := by
    intro x hx
    by_cases ha : x ∈ A
    · by_cases he : x ∈ B
      · exact Or.inl (Or.inr he)
      · exact Or.inl (Or.inl ⟨⟨hx, ha⟩, he⟩)
    · exact Or.inr ha
  have hle : μ S ≤ μ T + μ B := by
    have hmono : μ S ≤ μ ((T ∪ B) ∪ Aᶜ) := measure_mono hsub
    have h := hmono.trans (measure_union_le (T ∪ B) Aᶜ)
    rw [hA, add_zero] at h
    exact h.trans (measure_union_le T B)
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ T, measure_ne_top μ B⟩) hle
  rw [ENNReal.toReal_add (measure_ne_top μ T) (measure_ne_top μ B)] at hreal
  have hB : μ B ≤ ENNReal.ofReal
      ((Fintype.card ι : ℝ) * (D⁻¹ + D⁻¹)) :=
    union_measure_bound μ E (by positivity) hE
  have hBr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
  rw [ENNReal.toReal_ofReal (by positivity)] at hBr
  have hb : (Fintype.card ι : ℝ) * (D⁻¹ + D⁻¹) ≤ (μ S).toReal / 2 := by
    calc
      (Fintype.card ι : ℝ) * (D⁻¹ + D⁻¹) =
          (4 * (Fintype.card ι : ℝ) / D) / 2 := by ring
      _ ≤ (μ S).toReal / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [div_le_iff₀ hD, hDeq]
        have h := mul_le_mul_of_nonneg_left hW
          (show 0 ≤ 4 * (Fintype.card ι : ℝ) by positivity)
        linarith
  change (1 / 2 : ℝ) * (μ S).toReal ≤ (μ T).toReal
  linarith

private lemma markov_band_cut {m k i h : ℕ} (ctx : Sec2Data m k)
    (hi : 1 ≤ i) (b : OutputMultiIndex m) (hb : b.length = i - 1)
    (φ : ℕ → Fin (h + 1) → E k → ℝ)
    (hφ : ∀ q d, Measurable (φ q d) ∧ ∀ y, |φ q d y| ≤ 1)
    (S : ℕ → Set (Chart m k)) (hS : ∀ q, MeasurableSet (S q))
    (hmass : IsInvSubpower ctx.ℓ (fun q ↦ (ctx.Λ q (S q)).toReal))
    {c₀ c s : ℝ} (hc : 0 < c) (hc₀ : c < c₀)
    (hs : 0 < s) (hα : (i : ℝ) + s < ctx.α)
    (hgain : ∀ᶠ q in atTop, ∀ d, ∫ p, |ctx.bandJ q b (φ q d) p| ∂(ctx.Λ q) ≤
      (ctx.ℓ q) ^ c₀)
    (P : ℕ → ℝ) (hP : Controlled ctx.ℓ P)
    (hband : ∀ q j, j ≤ ctx.jMax q → ∀ v ≤ i + 1,
      ∀ ψ : E k → ℝ, Measurable ψ → (∀ y, |ψ y| ≤ 1) →
      let t := (2 : ℝ) ^ (-(j : ℤ))
      ∫⁻ p, (⨆ (x : Chart m k) (_ : dist x p ≤ 2 * t),
        ENNReal.ofReal (‖iteratedFDeriv ℝ v (dyadicBand ctx.part j (ctx.μ q) ψ) x‖ ^ 2))
        ∂(ctx.Λ q) ≤ ENNReal.ofReal (P q * t ^ (2 * (ctx.α - (v : ℝ))))) :
    ∃ (T : ℕ → Set (Chart m k)) (U : ℕ → ℝ),
      (∀ q, MeasurableSet (T q)) ∧
      (∀ q, T q ⊆ S q) ∧
      (∀ q, T q ⊆ chartBox (max ctx.B_chart ctx.R_o)) ∧
      Controlled ctx.ℓ U ∧
      (∀ᶠ q in atTop, (1 / 2 : ℝ) * (ctx.Λ q (S q)).toReal ≤ (ctx.Λ q (T q)).toReal) ∧
      (∀ᶠ q in atTop, ∀ p ∈ T q, ∀ d,
        |ctx.bandJ q b (φ q d) p| ≤ (ctx.ℓ q) ^ c ∧
        BandGood ctx q i (φ q d) s (U q) p) := by
  classical
  let I := fun q ↦ Fin (h + 1) × Fin (ctx.jMax q + 1) × Fin (i + 2)
  let n := fun q ↦ (Fintype.card (I q) : ℝ)
  let mass := fun q ↦ (ctx.Λ q (S q)).toReal
  let W := fun q ↦ max 1 (mass q)⁻¹
  let D := fun q ↦ 4 * n q * W q
  let U := fun q ↦ D q * P q
  let R := max ctx.B_chart ctx.R_o
  let t := fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ))
  let F := fun q (a : I q) (x : Chart m k) ↦
    ‖iteratedFDeriv ℝ a.2.2.val
      (dyadicBand ctx.part a.2.1.val (ctx.μ q) (φ q a.1)) x‖
  let E₁ := fun q (a : I q) ↦
    {p : Chart m k | (ctx.ℓ q) ^ c < |ctx.bandJ q b (φ q a.1) p|}
  let E₂ := fun q (a : I q) ↦ largeBand (F q a) (t a.2.1.val)
    (U q * (t a.2.1.val) ^ ((i : ℝ) + s - (a.2.2.val : ℝ)))
  let E := fun q (a : I q) ↦ E₁ q a ∪ E₂ q a
  let T := fun q ↦ (S q ∩ chartBox R) \ ⋃ a : I q, E q a
  have hn : Controlled ctx.ℓ n := by
    dsimp only [n, I]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact Controlled.mul (ctx := ctx)
      (Controlled.const ctx (C := ((h + 1 : ℕ) : ℝ))
        (by exact_mod_cast (show 1 ≤ h + 1 by omega)))
      (Controlled.mul (ctx := ctx) (depth_controlled ctx)
        (Controlled.const ctx (C := ((i + 2 : ℕ) : ℝ))
          (by exact_mod_cast (show 1 ≤ i + 2 by omega))))
  have hW : Controlled ctx.ℓ W := Controlled.inv ctx hmass
  have hD : Controlled ctx.ℓ D :=
    Controlled.mul (ctx := ctx)
      (Controlled.mul (ctx := ctx) (Controlled.const ctx (C := 4) (by norm_num)) hn) hW
  have hU : Controlled ctx.ℓ U := Controlled.mul (ctx := ctx) hD hP
  have ht (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have ht1 (j : ℕ) : t j ≤ 1 := by
    dsimp [t]
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hcont (q : ℕ) (d : Fin (h + 1)) :
      Continuous (ctx.bandJ q b (φ q d)) :=
    bandJ_continuous ctx hi b hb q (φ q d) (hφ q d)
  have hmeas (q : ℕ) (a : I q) : MeasurableSet (E q a) := by
    apply MeasurableSet.union
    · exact measurableSet_lt measurable_const (hcont q a.1).measurable.abs
    · exact @largeBand_measurable (Chart m k) _ _ (chart_opens m k)
        (F q a) (t a.2.1.val)
        (U q * (t a.2.1.val) ^ ((i : ℝ) + s - (a.2.2.val : ℝ)))
  refine ⟨T, U, ?_, ?_, ?_, hU, ?_, ?_⟩
  · intro q
    exact ((hS q).inter (chartBox_measurable R)).diff
      (MeasurableSet.iUnion (hmeas q))
  · intro q p hp
    exact hp.1.1
  · intro q p hp
    exact hp.1.2
  · have hsmall := controlled_times_power ctx hD.2
      (show 0 < c₀ - c by linarith)
    filter_upwards [hgain, hsmall, invSubpower_eventually_pos ctx hmass]
      with q hg hq hm
    letI := joint_finite ctx q
    have hmw : 1 ≤ mass q * W q := by
      change 0 < mass q at hm
      calc
        1 = mass q * (mass q)⁻¹ := (mul_inv_cancel₀ hm.ne').symm
        _ ≤ mass q * W q := mul_le_mul_of_nonneg_left (le_max_right _ _) hm.le
    apply mass_after_cut (ctx.Λ q) (S q) (chartBox R)
      (joint_chart_support ctx q) (E q) (hD.pos q) (W := W q) rfl hmw
    intro a
    have hE₁ : ctx.Λ q (E₁ q a) ≤ ENNReal.ofReal (D q)⁻¹ :=
      small_value_cut (ctx.Λ q) (ctx.bandJ q b (φ q a.1))
        (hcont q a.1).measurable (chart_integrable ctx q _ (hcont q a.1))
        (ctx.hℓ_pos q).1 (hD.pos q) hq (hg a.1)
    have hj : a.2.1.val ≤ ctx.jMax q := Nat.le_of_lt_succ a.2.1.isLt
    have hv : a.2.2.val ≤ i + 1 := Nat.le_of_lt_succ a.2.2.isLt
    have hE₂ : ctx.Λ q (E₂ q a) ≤ ENNReal.ofReal (D q)⁻¹ := by
      exact @largeBand_bound (Chart m k) _ _ (chart_opens m k)
        (ctx.Λ q) (joint_finite ctx q) (F q a)
        (t a.2.1.val) (P q) (D q)
        ((i : ℝ) + s - (a.2.2.val : ℝ)) (ctx.α - (a.2.2.val : ℝ))
        (ht a.2.1.val) (ht1 a.2.1.val) (hP.1 q) (hD.1 q)
        (by linarith)
        (hband q a.2.1.val hj a.2.2.val hv (φ q a.1)
          (hφ q a.1).1 (hφ q a.1).2)
    calc
      ctx.Λ q (E q a) ≤ ctx.Λ q (E₁ q a) + ctx.Λ q (E₂ q a) :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal (D q)⁻¹ + ENNReal.ofReal (D q)⁻¹ :=
        add_le_add hE₁ hE₂
      _ = ENNReal.ofReal ((D q)⁻¹ + (D q)⁻¹) := by
        have hnn := inv_nonneg.mpr (hD.nn q)
        rw [ENNReal.ofReal_add hnn hnn]
  · refine Eventually.of_forall fun q p hp d ↦ ?_
    have hout (a : I q) : p ∉ E q a := fun ha ↦
      hp.2 (mem_iUnion.mpr ⟨a, ha⟩)
    constructor
    · let a : I q := (d, ⟨0, by omega⟩, ⟨0, by omega⟩)
      exact le_of_not_gt fun hbad ↦ hout a (Or.inl hbad)
    · intro j hj v hv x hx
      let a : I q := (d, ⟨j, by omega⟩, ⟨v, by omega⟩)
      have hnot : p ∉ E₂ q a := fun ha ↦ hout a (Or.inr ha)
      exact outside_largeBand (F q a) (ht j) hnot x hx

private lemma preliminary_inverse {m k i h : ℕ} (ctx : Sec2Data m k)
    (hi : 1 ≤ i) (b : OutputMultiIndex m) (hb : b.length = i - 1)
    (coord : Fin m) (cols : Fin h ↪ Fin k)
    (φ : ℕ → Fin (h + 1) → E k → ℝ)
    (hφ : ∀ q d, Measurable (φ q d) ∧ ∀ y, |φ q d y| ≤ 1)
    (T : ℕ → Set (Chart m k)) (lb U : ℕ → ℝ)
    (hlb : IsInvSubpower ctx.ℓ lb) (hU : Controlled ctx.ℓ U)
    {s c : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hgood : ∀ᶠ q in atTop, ∀ p ∈ T q, ∀ d,
      |ctx.bandJ q b (φ q d) p| ≤ (ctx.ℓ q) ^ c ∧
      BandGood ctx q i (φ q d) s (U q) p)
    (hdet : ∀ᶠ q in atTop, ∀ p ∈ T q,
      lb q ≤ |(minorMatrix ctx q b coord cols (φ q) p).det|) :
    ∃ M : ℕ → ℝ, Controlled ctx.ℓ M ∧
      ∀ᶠ q in atTop, ∀ p ∈ T q, ∀ p' ∈ T q, dist p' p ≤ 1 →
        dist p' p ≤ M q * (retainedDistNN coord cols p p' +
          (ctx.ℓ q) ^ c + dist p' p * (dist p' p) ^ s) := by
  classical
  obtain ⟨K, hK, hvec, hnorm⟩ := chart_norm_constants m k
  let W := fun q ↦ max 1 (lb q)⁻¹
  have hW : Controlled ctx.ℓ W := Controlled.inv ctx hlb
  let V := fun q ↦ 3 * ((ctx.jMax q + 1 : ℕ) : ℝ) * U q
  have hV : Controlled ctx.ℓ V :=
    Controlled.mul (ctx := ctx)
      (Controlled.mul (ctx := ctx)
        (Controlled.const ctx (C := 3) (by norm_num)) (depth_controlled ctx)) hU
  let B := fun q ↦ V q * K
  have hB : Controlled ctx.ℓ B :=
    Controlled.mul (ctx := ctx) hV (Controlled.const ctx hK)
  let C := (Fintype.card (Equiv.Perm (Fin (h + 1))) : ℝ)
  have hC : 1 ≤ C := by
    dsimp [C]
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin (h + 1)))
  let H := fun q ↦ C * B q ^ (h + 1) * (V q + B q) * W q
  have hH : Controlled ctx.ℓ H :=
    Controlled.mul (ctx := ctx)
      (Controlled.mul (ctx := ctx)
        (Controlled.mul (ctx := ctx) (Controlled.const ctx hC)
          (Controlled.pow (ctx := ctx) hB (h + 1)))
        (Controlled.add (ctx := ctx) hV hB)) hW
  let M := fun q ↦ K * (H q + 1)
  have hM : Controlled ctx.ℓ M :=
    Controlled.mul (ctx := ctx) (Controlled.const ctx hK)
      (Controlled.add (ctx := ctx) hH (Controlled.const ctx (C := 1) le_rfl))
  refine ⟨M, hM, ?_⟩
  filter_upwards [hgood, hdet, invSubpower_eventually_pos ctx hlb] with q hg hdetq hlbq
  intro p hp p' hp' _
  let A := minorMatrix ctx q b coord cols (φ q) p
  let L := fun d ↦ ∑ j ∈ Finset.range (ctx.jMax q + 1),
    fderiv ℝ (iterPartialU b (dyadicBand ctx.part j (ctx.μ q) (φ q d))) p
  let e := (ctx.ℓ q) ^ c + dist p' p * (dist p' p) ^ s
  have he : 0 ≤ e := by
    have hpos := (ctx.hℓ_pos q).1
    dsimp [e]
    positivity
  have hentry : ∀ d j, L d (chartVector (deletedIndex coord cols j)) = A d j :=
    fun d ↦ row_linearization ctx hi b hb coord cols q (φ q) (hφ q) p d
  have hlin (d) : realOpSize (L d) ≤ V q ∧ |L d (p' - p)| ≤ V q * e :=
    band_linear_estimate ctx hi b hb q (φ q d) (hφ q d) p p' hs hs1 (hU.1 q)
      (Real.rpow_nonneg (ctx.hℓ_pos q).1.le _)
      (hg p hp d).2 (hg p' hp' d).2 (hg p hp d).1 (hg p' hp' d).1
  have hdet' : 1 ≤ W q * |A.det| := by
    calc
      1 = (lb q)⁻¹ * lb q := (inv_mul_cancel₀ hlbq.ne').symm
      _ ≤ W q * |A.det| :=
        mul_le_mul (le_max_right _ _) (hdetq p hp) hlbq.le (hW.nn q)
  have hsolve := solve_minor coord cols K hK hvec hnorm p p' A L hentry
    (V q) (W q) e (hV.1 q) (hW.1 q) he hdet'
    (fun d ↦ (hlin d).1) (fun d ↦ (hlin d).2)
  change dist p' p ≤ M q * (retainedDistNN coord cols p p' + e) at hsolve
  simpa only [e, add_assoc] using hsolve

/-- Equations `(2.4)` (`eq:cutoffinverse`) and `(2.5)` (`eq:cutoffrank`):
Given the maximal minor on `S q` and `CutoffGain ctx' (i - 1)`, refines `S q` to a measurable
subset `S' q ⊆ S q` of subpower-inverse mass, subdivides `S' q` into subpower-many measurable
pieces on which `dist p' p ≤ 2 * M_inv q * (retainedDistNN coord cols p p' + (ℓ q)^c)`,
and deduces the rank bound `h + 1 ≤ m + θ - B_out`. -/
theorem sec2_inverse_and_rank {m k i h : ℕ} (ctx' : Sec2Data m k)
    (hi1 : 1 ≤ i) (hiα : (i : ℝ) < ctx'.α)
    (hprev : ctx'.CutoffGain (i - 1))
    (b : OutputMultiIndex m) (hb : b.length = i - 1) (coord : Fin m)
    (hh : h ≤ k) (cols : Fin h ↪ Fin k)
    (φ_rows : ℕ → Fin (h + 1) → E k → ℝ)
    (hφ_rows : ∀ q d, Measurable (φ_rows q d) ∧ ∀ y, |φ_rows q d y| ≤ 1)
    (S : ℕ → Set (Mat k m × E m)) (hS_meas : ∀ q, MeasurableSet (S q))
    (lb : ℕ → ℝ)
    (hS_mass : IsInvSubpower ctx'.ℓ (fun q ↦ (ctx'.Λ q (S q)).toReal))
    (hlb : IsInvSubpower ctx'.ℓ lb)
    (hdet : ∀ᶠ q in atTop, ∀ p ∈ S q,
      lb q ≤ |(minorMatrix ctx' q b coord cols (φ_rows q) p).det|) :
    ∃ (c : ℝ) (_ : 0 < c) (_ : c < ctx'.a)
      (S' : ℕ → Set (Mat k m × E m)) (_ : ∀ q, MeasurableSet (S' q)) (_ : ∀ q, S' q ⊆ S q)
      (N_p : ℕ → ℕ) (piece : (q : ℕ) → Fin (N_p q) → Set (Mat k m × E m))
      (_ : ∀ q idx, MeasurableSet (piece q idx))
      (M_inv : ℕ → ℝ),
      IsInvSubpower ctx'.ℓ (fun q ↦ (ctx'.Λ q (S' q)).toReal) ∧
      IsSubpower ctx'.ℓ (fun q ↦ (N_p q : ℝ)) ∧
      IsSubpower ctx'.ℓ M_inv ∧
      (∀ q, 1 ≤ M_inv q) ∧
      (∀ᶠ q in atTop, S' q ⊆ ⋃ idx, piece q idx) ∧
      (∀ᶠ q in atTop, ∀ idx (p p' : Mat k m × E m),
        p ∈ S' q ∩ piece q idx → p' ∈ S' q ∩ piece q idx →
        dist p' p ≤ 2 * M_inv q * (retainedDistNN coord cols p p' + (ctx'.ℓ q) ^ c)) ∧
      (h : ℝ) + 1 ≤ (m : ℝ) + ctx'.θ - ctx'.B_out := by
  classical
  obtain ⟨c₀, hc₀, hprev'⟩ := hprev
  let s := min (1 / 2 : ℝ) ((ctx'.α - (i : ℝ)) / 2)
  let c := min (c₀ / 2) (ctx'.a / 2)
  have ha := ctx'.ha
  have hs : 0 < s := lt_min (by norm_num) (by linarith)
  have hs1 : s < 1 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsα : (i : ℝ) + s < ctx'.α := by
    have hle : s ≤ (ctx'.α - (i : ℝ)) / 2 := min_le_right _ _
    linarith
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hca : c < ctx'.a :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcc₀ : c < c₀ :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hgain : ∀ᶠ q in atTop, ∀ d,
      ∫ p, |ctx'.bandJ q b (φ_rows q d) p| ∂(ctx'.Λ q) ≤ (ctx'.ℓ q) ^ c₀ := by
    filter_upwards [hprev'] with q hq
    intro d
    exact hq b (φ_rows q d) hb (hφ_rows q d).1 (hφ_rows q d).2
  obtain ⟨P, hP, hband⟩ := band_sup_uniform ctx' i
  obtain ⟨T, U, hTmeas, hTsub, hTbox, hU, hTmass, hgood⟩ :=
    markov_band_cut ctx' hi1 b hb φ_rows hφ_rows S hS_meas hS_mass
      hc hcc₀ hs hsα hgain P hP hband
  have hmass : IsInvSubpower ctx'.ℓ (fun q ↦ (ctx'.Λ q (T q)).toReal) :=
    IsInvSubpower.of_le
      (IsInvSubpower.const_mul ctx'.hℓ_pos ctx'.hℓ_zero
        (by norm_num : (0 : ℝ) < 1 / 2) hS_mass) hTmass
  have hdetT : ∀ᶠ q in atTop, ∀ p ∈ T q,
      lb q ≤ |(minorMatrix ctx' q b coord cols (φ_rows q) p).det| := by
    filter_upwards [hdet] with q hq
    exact fun p hp ↦ hq p (hTsub q hp)
  obtain ⟨M, hM, hpre⟩ :=
    preliminary_inverse ctx' hi1 b hb coord cols φ_rows hφ_rows T lb U hlb hU
      hs hs1 hgood hdetT
  let R := max ctx'.B_chart ctx'.R_o
  have hR : 0 ≤ R := ctx'.hB_chart.le.trans (le_max_left _ _)
  obtain ⟨N, piece, hpiece, hN, hcover, hinv⟩ :=
    inverse_grid ctx' coord cols R hR T hTbox M hM hs hpre
  have hrank := rank_from_inverse ctx' coord cols R hR T hTbox hmass
    N piece hN hcover M hM hc hca hinv
  exact ⟨c, hc, hca, T, hTmeas, hTsub, N, piece, hpiece, M,
    hmass, hN, hM.2, hM.1, hcover, hinv, hrank⟩

end SparseCovers
