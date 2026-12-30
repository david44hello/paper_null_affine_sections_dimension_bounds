-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Sec3Recurrence
public import SparseCovers.Sec2Mollify

/-!
# Section 3: Finite-scale iteration and proof of Theorem 3.1 (`Sec3Iterate`)

Combines `Sec3Recurrence`, `lemma_2_1_of_data` (`Sec2Mollify`), `positive_cell_comparison`
(`Common`), and `FractionalSelectionInputs` to prove both parts of Theorem 3.1:
- `theorem_3_1_ae_proved`
- `theorem_3_1_exceptional_proved`
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

private abbrev side3 (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ))

private theorem side3_pos (j : ℕ) : 0 < side3 j := by
  unfold side3
  positivity

private theorem side3_le (j : ℕ) : side3 j ≤ 1 := by
  unfold side3
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

private theorem side3_succ (j : ℕ) : side3 (j + 1) = side3 j / 2 := by
  unfold side3
  rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_neg_one, div_eq_mul_inv]

private theorem side3_rpow (j : ℕ) (D : ℝ) :
    (side3 j) ^ (-D) = (2 : ℝ) ^ ((j : ℝ) * D) := by
  unfold side3
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring_nf

private def depth3 (a t : ℝ) : ℕ :=
  ⌊(-a * Real.log t) / Real.log 2⌋₊

private theorem depth3_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ (-a * Real.log t) / Real.log 2 := by
  have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha.le) hlog) htwo.le

private theorem depth3_spec {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t ≤ 1)
    (j : ℕ) :
    j ≤ depth3 a t ↔ t ^ a ≤ side3 j := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [depth3, Nat.le_floor_iff (depth3_nonneg ha ht ht1), le_div_iff₀ htwo,
    ← Real.log_le_log_iff (Real.rpow_pos_of_pos ht _) (side3_pos j),
    Real.log_rpow ht, side3, Real.log_zpow]
  push_cast
  constructor <;> intro h <;> linarith

private theorem depth3_side {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t ≤ 1) :
    side3 (depth3 a t) ≤ 2 * t ^ a := by
  have h : ¬ t ^ a ≤ side3 (depth3 a t + 1) := by
    rw [← depth3_spec ha ht ht1]
    omega
  rw [side3_succ] at h
  linarith

private theorem depth3_subpower {ℓ : ℕ → ℝ}
    (hℓ : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1) (hz : Tendsto ℓ atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    IsSubpower ℓ (fun q ↦ ((depth3 a (ℓ q) + 1 : ℕ) : ℝ)) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ a / Real.log 2 := by positivity
  have hmul := IsSubpower.mul hℓ
    (Eventually.of_forall fun _ ↦ hc)
    (Eventually.of_forall fun q ↦ show 0 ≤ 1 + |Real.log (ℓ q)| by positivity)
    (IsSubpower.const hℓ hz (a / Real.log 2)) (IsSubpower.log_abs hℓ hz)
  apply (IsSubpower.add hℓ hz hmul (IsSubpower.const hℓ hz 1)).mono
  refine Eventually.of_forall fun q ↦ ?_
  have hf : (depth3 a (ℓ q) : ℝ) ≤ (-a * Real.log (ℓ q)) / Real.log 2 :=
    Nat.floor_le (depth3_nonneg ha (hℓ q).1 (hℓ q).2)
  have hl : Real.log (ℓ q) ≤ 0 := Real.log_nonpos (hℓ q).1.le (hℓ q).2
  rw [Nat.cast_add, Nat.cast_one, abs_of_nonpos hl]
  calc
    _ ≤ (-a * Real.log (ℓ q)) / Real.log 2 + 1 := add_le_add hf le_rfl
    _ = a / Real.log 2 * (-Real.log (ℓ q)) + 1 := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc) le_rfl

private theorem bound3_mono {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {D C C' : ℝ} (h : AllScaleBallBound μ D C) (hle : C ≤ C') :
    AllScaleBallBound μ D C' := by
  intro t ht ht1 x
  exact (h t ht ht1 x).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht.le _)))

private theorem bound3_at_mono {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {D C C' t : ℝ} (ht : 0 < t)
    (h : BallBoundAt μ D C t) (hle : C ≤ C') :
    BallBoundAt μ D C' t := by
  intro x
  exact (h x).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht.le _)))

private theorem finite_union3 {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (I : Finset ι) (U : ι → Set X)
    {M : ℝ} (hM : 0 ≤ M) (hU : ∀ i ∈ I, μ (U i) ≤ ENNReal.ofReal M) :
    μ (⋃ i ∈ I, U i) ≤ ENNReal.ofReal ((I.card : ℝ) * M) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hrest : ∀ j ∈ I, μ (U j) ≤ ENNReal.ofReal M :=
      fun j hj ↦ hU j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm, ENNReal.ofReal_add hM (by positivity)]
    exact (measure_union_le _ _).trans
      (add_le_add (hU i (Finset.mem_insert_self _ _)) (ih hrest))

private theorem compact_mass3 {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {K : Set X} (hK : IsCompact K) (D C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ μ : Measure X,
      μ Kᶜ = 0 → AllScaleBallBound μ D C → μ univ ≤ ENNReal.ofReal M := by
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover
    (fun x : X ↦ Metric.ball x 1) (fun _ ↦ Metric.isOpen_ball)
    (by
      intro x _
      exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨(I.card : ℝ) * max 0 C, by positivity, ?_⟩
  intro μ hs hb
  have hc : univ ⊆ Kᶜ ∪ ⋃ i ∈ I, Metric.closedBall i 1 := by
    intro x _
    by_cases hx : x ∈ K
    · right
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hI hx)
      obtain ⟨hmem, hxi⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr
        ⟨hmem, Metric.ball_subset_closedBall hxi⟩⟩
    · exact Or.inl hx
  refine (measure_mono hc).trans ((measure_union_le _ _).trans ?_)
  rw [hs, zero_add]
  apply finite_union3 μ I (fun i ↦ Metric.closedBall i 1) (le_max_left _ _)
  intro i _
  simpa using (bound3_mono hb (le_max_right 0 C)) 1 (by norm_num) le_rfl i

private theorem cell_sum3 {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ι) (I : Set ι) (hI : I.Finite)
    (hs : μ (f ⁻¹' I)ᶜ = 0) (S : Set X) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i, μ (S ∩ {x | f x = i}) ≤ ENNReal.ofReal M) :
    μ S ≤ ENNReal.ofReal ((I.ncard : ℝ) * M) := by
  classical
  have hc : S ⊆ (f ⁻¹' I)ᶜ ∪ ⋃ i ∈ hI.toFinset, S ∩ {x | f x = i} := by
    intro x hx
    by_cases h : f x ∈ I
    · right
      exact mem_iUnion.mpr ⟨f x, mem_iUnion.mpr
        ⟨hI.mem_toFinset.mpr h, hx, rfl⟩⟩
    · exact Or.inl h
  refine (measure_mono hc).trans ((measure_union_le _ _).trans ?_)
  rw [hs, zero_add, Set.ncard_eq_toFinset_card I hI]
  exact finite_union3 μ hI.toFinset (fun i ↦ S ∩ {x | f x = i}) hM
    (fun i _ ↦ hb i)

private theorem light_cells3 {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ι) (I : Set ι) (hI : I.Finite)
    (hs : μ (f ⁻¹' I)ᶜ = 0) {C D r R : ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (hcount : (I.ncard : ℝ) ≤ C * r ^ (-D)) :
    μ {x | μ {y | f y = f x} < ENNReal.ofReal (r ^ D / R)} ≤
      ENNReal.ofReal (C / R) := by
  let S := {x | μ {y | f y = f x} < ENNReal.ofReal (r ^ D / R)}
  have hb : ∀ i, μ (S ∩ {x | f x = i}) ≤ ENNReal.ofReal (r ^ D / R) := by
    intro i
    by_cases h : (S ∩ {x | f x = i}).Nonempty
    · obtain ⟨x, hx, hxi⟩ := h
      change f x = i at hxi
      have hsmall : μ {y | f y = f x} < ENNReal.ofReal (r ^ D / R) := hx
      rw [hxi] at hsmall
      exact (measure_mono inter_subset_right).trans hsmall.le
    · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
      exact bot_le
  refine (cell_sum3 μ f I hI hs S (by positivity) hb).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ C * r ^ (-D) * (r ^ D / R) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = C / R := by
      rw [Real.rpow_neg hr.le]
      have hp : r ^ D ≠ 0 := (Real.rpow_pos_of_pos hr D).ne'
      field_simp

private theorem cancel_ofReal3 {u : ℝ≥0∞} {a b : ℝ} (ha : 0 < a)
    (h : ENNReal.ofReal a * u ≤ ENNReal.ofReal (a * b)) :
    u ≤ ENNReal.ofReal b := by
  rw [ENNReal.ofReal_mul ha.le] at h
  have he : ENNReal.ofReal a⁻¹ * ENNReal.ofReal a = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ a⁻¹), inv_mul_cancel₀ ha.ne',
      ENNReal.ofReal_one]
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ ENNReal.ofReal a⁻¹ from bot_le)
  rwa [← mul_assoc, he, one_mul, ← mul_assoc, he, one_mul] at h'

private theorem product_cut3 {u v : ℝ≥0∞} {r R D B T : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hR : 0 < R) (hexp : D + B ≤ T)
    (hprod : u * v ≤ ENNReal.ofReal (R * r ^ T))
    (hlow : ENNReal.ofReal (r ^ B / R) ≤ v) :
    u ≤ ENNReal.ofReal (R ^ 2 * r ^ D) := by
  apply cancel_ofReal3 (a := r ^ B / R) (by positivity)
  calc
    _ ≤ v * u := mul_le_mul_of_nonneg_right hlow bot_le
    _ = u * v := mul_comm _ _
    _ ≤ ENNReal.ofReal (R * r ^ T) := hprod
    _ ≤ ENNReal.ofReal (R * r ^ (D + B)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hr1 hexp) hR.le)
    _ = _ := by
      rw [Real.rpow_add hr]
      congr 1
      field_simp
      <;> ring

private theorem markov3 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f)
    {r R C T : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hint : ∫⁻ x, f x ∂μ ≤ ENNReal.ofReal (C * r ^ T)) :
    μ {x | ENNReal.ofReal (R * r ^ T) ≤ f x} ≤ ENNReal.ofReal (C / R) := by
  let S := {x | ENNReal.ofReal (R * r ^ T) ≤ f x}
  have hS : MeasurableSet S := measurableSet_le measurable_const hf
  apply cancel_ofReal3 (a := R * r ^ T) (by positivity)
  calc
    _ = ∫⁻ x, S.indicator (fun _ ↦ ENNReal.ofReal (R * r ^ T)) x ∂μ := by
      rw [lintegral_indicator hS, setLIntegral_const]
    _ ≤ ∫⁻ x, f x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        exact hx
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
    _ ≤ ENNReal.ofReal (C * r ^ T) := hint
    _ = _ := by
      congr 1
      field_simp

private theorem bind_apply3 {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] {S : Set (Z k m)} (hS : MeasurableSet S) :
    (ξ.bind σ) S = jointSpatialMeasure ξ σ (Prod.snd ⁻¹' S) := by
  rw [jointSpatialMeasure_apply ξ σ (measurable_snd hS),
    Measure.bind_apply hS σ.aemeasurable]
  rfl

private theorem mass_eq3 {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] :
    (ξ.bind σ) univ = jointSpatialMeasure ξ σ univ := by
  rw [bind_apply3 ξ σ MeasurableSet.univ, preimage_univ]

private theorem bind_mono3 {k m : ℕ} (ξ : Measure (Mat k m))
    {τ σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)}
    (h : ∀ A, τ A ≤ σ A) :
    ξ.bind τ ≤ ξ.bind σ := by
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [Measure.bind_apply hS τ.aemeasurable, Measure.bind_apply hS σ.aemeasurable]
  exact lintegral_mono fun A ↦ h A S

private theorem PA_meas3 {k m : ℕ} (A : Mat k m) : Measurable (PA A) :=
  (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable

private theorem push_mono3 {k m : ℕ}
    {τ σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)}
    [ProbabilityTheory.IsSFiniteKernel τ] [ProbabilityTheory.IsSFiniteKernel σ]
    (h : ∀ A, τ A ≤ σ A) (A : Mat k m) :
    pushPAKernel τ A ≤ pushPAKernel σ A := by
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  change (τ A).map (PA A) S ≤ (σ A).map (PA A) S
  rw [Measure.map_apply (PA_meas3 A) hS, Measure.map_apply (PA_meas3 A) hS]
  exact h A _

private theorem push_mass3 {k m : ℕ}
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] (A : Mat k m) :
    pushPAKernel σ A univ = σ A univ := by
  change (σ A).map (PA A) univ = _
  rw [Measure.map_apply (PA_meas3 A) MeasurableSet.univ, preimage_univ]

private theorem joint_out_mono3 {k m : ℕ} (ξ : Measure (Mat k m))
    {ν' ν : ProbabilityTheory.Kernel (Mat k m) (E m)}
    [ProbabilityTheory.IsSFiniteKernel ν'] [ProbabilityTheory.IsSFiniteKernel ν]
    (h : ∀ A, ν' A ≤ ν A) :
    jointOutputMeasure ξ ν' ≤ jointOutputMeasure ξ ν := by
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [jointOutputMeasure_apply ξ ν' hS, jointOutputMeasure_apply ξ ν hS]
  exact lintegral_mono fun A ↦ h A _

private theorem joint_out_fin3 {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] (h : (ξ.bind σ) univ < ⊤) :
    IsFiniteMeasure (jointOutputMeasure ξ (pushPAKernel σ)) := by
  refine ⟨?_⟩
  rw [jointOutputMeasure_eq_map_jointSpatialMeasure,
    Measure.map_apply (measurable_fst.prodMk continuous_PA.measurable)
      MeasurableSet.univ, preimage_univ, ← mass_eq3]
  exact h

private theorem trace_integral_le3 {k m : ℕ} {part : RadialDyadicPartition m}
    (hTr : FractionalTraceInputs k m part)
    (ξ : Measure (Mat k m))
    {μ' μ : Measure (Z k m)}
    {ν' ν : ProbabilityTheory.Kernel (Mat k m) (E m)}
    [ProbabilityTheory.IsSFiniteKernel ν'] [ProbabilityTheory.IsSFiniteKernel ν]
    [IsFiniteMeasure (jointOutputMeasure ξ ν)]
    (hd' : InTraceDomain μ' ξ ν') (hd : InTraceDomain μ ξ ν)
    (hμ : μ' ≤ μ) (hν : ∀ A, ν' A ≤ ν A) :
    ∫ p, hTr.trace μ' ξ ν' p ∂(jointOutputMeasure ξ ν') ≤
      ∫ p, hTr.trace μ ξ ν p ∂(jointOutputMeasure ξ ν) := by
  have hmono := hTr.trace_mono μ' μ ξ ν' ν hd' hd hμ hν
  have hdom := joint_out_mono3 ξ hν
  obtain ⟨B, Rs, Ro, θ, D, B₀, Mμ, Cμ, Mξ, Cξ, Mν, Cν,
    hB, hRs, hRo, hθ, hθk, hα, hMμ, hCμ, hMξ, hCξ, hMν, hCν,
    hsμ, hmμ, hbμ, hsξ, hmξ, hbξ, hsν⟩ := hd
  obtain ⟨C, _, hC⟩ :=
    hTr.trace_l2_and_weighted B Rs Ro hB hRs hRo θ D B₀ hθ hθk hα
  have hsq := (hC μ ξ ν Mμ Cμ Mξ Cξ Mν Cν hMμ hCμ hMξ hCξ hMν hCν
    hsμ hmμ hbμ hsξ hmξ hbξ hsν).1
  have hfin :
      (∫⁻ p, ENNReal.ofReal (hTr.trace μ ξ ν p) ∂(jointOutputMeasure ξ ν)) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (b :=
      ∫⁻ p, (1 : ℝ≥0∞) + ENNReal.ofReal ((hTr.trace μ ξ ν p) ^ 2)
        ∂(jointOutputMeasure ξ ν)) ?_ ?_)
    · apply lintegral_mono
      intro p
      have h : hTr.trace μ ξ ν p ≤ 1 + (hTr.trace μ ξ ν p) ^ 2 := by
        nlinarith [sq_nonneg (hTr.trace μ ξ ν p - 1)]
      have hh := ENNReal.ofReal_le_ofReal h
      rwa [ENNReal.ofReal_add (by norm_num) (sq_nonneg _), ENNReal.ofReal_one] at hh
    · rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
      exact ENNReal.add_lt_top.mpr
        ⟨measure_lt_top _ _, lt_of_le_of_lt hsq ENNReal.ofReal_lt_top⟩
  rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (hTr.trace_nonneg μ' ξ ν'))
        (hTr.trace_measurable μ' ξ ν').aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (hTr.trace_nonneg μ ξ ν))
        (hTr.trace_measurable μ ξ ν).aestronglyMeasurable]
  apply ENNReal.toReal_mono hfin
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (hTr.trace μ ξ ν p) ∂(jointOutputMeasure ξ ν') := by
      apply lintegral_mono_ae
      filter_upwards [hmono] with p hp
      exact ENNReal.ofReal_le_ofReal hp.1
    _ ≤ _ := lintegral_mono' hdom (le_refl _)

private theorem mollify_lintegral3 {k m : ℕ} {ψ : E m → ℝ}
    (hψ : SmoothProbDensity m ψ) {r : ℝ} (hr : 0 < r)
    (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (Λ : Measure (Mat k m × E m)) [IsFiniteMeasure Λ] :
    (∫⁻ p, ENNReal.ofReal (mollifyProj ψ r μ p.1 p.2) ∂Λ) =
      ENNReal.ofReal (∫ p, mollifyProj ψ r μ p.1 p.2 ∂Λ) := by
  let f : (Mat k m × E m) × Z k m → ℝ :=
    fun p ↦ dilate m ψ r (p.1.2 - PA p.1.1 p.2)
  have hfc : Continuous f := by
    have hp : Continuous (fun p : (Mat k m × E m) × Z k m ↦ PA p.1.1 p.2) :=
      continuous_PA.comp ((continuous_fst.fst).prodMk continuous_snd)
    have hc := hψ.1.continuous
    unfold f dilate
    fun_prop
  have hmeas : StronglyMeasurable
      (fun p : Mat k m × E m ↦ mollifyProj ψ r μ p.1 p.2) := by
    change StronglyMeasurable (fun p ↦ ∫ x, f (p, x) ∂μ)
    first
    | exact hfc.stronglyMeasurable.integral_prod_right'
    | exact hfc.stronglyMeasurable.integral_prod_right
  have hnn : ∀ p : Mat k m × E m, 0 ≤ mollifyProj ψ r μ p.1 p.2 := by
    intro p
    apply integral_nonneg
    intro x
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (hψ.2.2.1 _)
  obtain ⟨C, hC⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
  let M := ∫ _ : Z k m, r ^ (-(m : ℝ)) * C ∂μ
  have hb : ∀ p : Mat k m × E m, mollifyProj ψ r μ p.1 p.2 ≤ M := by
    intro p
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall fun x ↦
        mul_nonneg (Real.rpow_nonneg hr.le _) (hψ.2.2.1 _)
    · exact integrable_const _
    · refine Eventually.of_forall fun x ↦ ?_
      unfold dilate
      have hbound := hC (r⁻¹ • (p.2 - PA p.1 x))
      rw [Real.norm_eq_abs] at hbound
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans hbound) (Real.rpow_nonneg hr.le _)
  have hfin :
      (∫⁻ p, ENNReal.ofReal (mollifyProj ψ r μ p.1 p.2) ∂Λ) ≠ ⊤ := by
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _ : Mat k m × E m, ENNReal.ofReal M ∂Λ :=
        lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (hb p)
      _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
    hmeas.aestronglyMeasurable, ENNReal.ofReal_toReal hfin]

private theorem eval_countable3 {X ι : Type*} [MeasurableSpace X]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {f : X → ι} (hf : Measurable f) (g : ι → X → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x ↦ g (f x) x) := by
  intro S hS
  have he : (fun x ↦ g (f x) x) ⁻¹' S =
      ⋃ i, (f ⁻¹' {i}) ∩ (g i ⁻¹' S) := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun i ↦
    (hf (measurableSet_singleton i)).inter (hg i hS)

private def spatialWeight3 {k m : ℕ} (μ : Measure (Z k m))
    (j : ℕ) (x : Z k m) : ℝ≥0∞ :=
  μ (spatialCube j (spatialCell j x))

private def outputWeight3 {k m : ℕ}
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
    (j : ℕ) (p : Mat k m × E m) : ℝ≥0∞ :=
  ν p.1 (outputCube j (outputCell j p.2))

private def proj3 {k m : ℕ} (p : Mat k m × Z k m) : Mat k m × E m :=
  (p.1, PA p.1 p.2)

private theorem measurable_proj3 {k m : ℕ} : Measurable (@proj3 k m) :=
  measurable_fst.prodMk continuous_PA.measurable

private theorem measurable_spatialWeight3 {k m : ℕ} (μ : Measure (Z k m)) (j : ℕ) :
    Measurable (spatialWeight3 μ j) := by
  exact eval_countable3 (measurable_spatialCell j)
    (fun i _ ↦ μ (spatialCube j i)) (fun _ ↦ measurable_const)

private theorem measurable_outputWeight3 {k m : ℕ}
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m)) (j : ℕ) :
    Measurable (outputWeight3 ν j) := by
  apply eval_countable3 ((measurable_outputCell j).comp measurable_snd)
    (fun i p ↦ ν p.1 (outputCube j i))
  intro i
  exact (ν.measurable_coe (measurableSet_outputCube j i)).comp measurable_fst

private def bad3 {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] (d T R : ℝ) (j : ℕ) :
    Set (Mat k m × Z k m) :=
  let r := side3 j
  let u := spatialWeight3 (ξ.bind σ) j
  let v := outputWeight3 (pushPAKernel σ) j
  {p | ENNReal.ofReal (R * r ^ T) ≤ u p.2 * v (proj3 p)} ∪
    ((Prod.snd ⁻¹' {x | u x < ENNReal.ofReal (r ^ d / R)}) ∪
      (proj3 ⁻¹' {p | v p < ENNReal.ofReal (r ^ (m : ℝ) / R)}))

private theorem measurable_bad3 {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] (d T R : ℝ) (j : ℕ) :
    MeasurableSet (bad3 ξ σ d T R j) := by
  have hu := measurable_spatialWeight3 (ξ.bind σ) j
  have hv := measurable_outputWeight3 (pushPAKernel σ) j
  exact (measurableSet_le measurable_const
    ((hu.comp measurable_snd).mul (hv.comp measurable_proj3))).union
      ((measurable_snd (measurableSet_lt hu measurable_const)).union
        (measurable_proj3 (measurableSet_lt hv measurable_const)))

private theorem bad_bound3 {k m : ℕ} (ξ : Measure (Mat k m))
    [IsFiniteMeasure ξ]
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    {K : Set (Z k m)} {Ro d T R C Cs Co : ℝ} (hR : 0 < R)
    (hC : 0 ≤ C) (hCs : 0 ≤ Cs) (hCo : 0 ≤ Co)
    (hs : (ξ.bind σ) Kᶜ = 0)
    (ho : ∀ᵐ A ∂ξ, pushPAKernel σ A (Metric.closedBall 0 Ro)ᶜ = 0)
    (j : ℕ)
    (hcs : (spatialCell j '' K).Finite ∧
      ((spatialCell j '' K).ncard : ℝ) ≤ Cs * (side3 j) ^ (-d))
    (hco : (outputCell j '' Metric.closedBall (0 : E m) Ro).Finite ∧
      ((outputCell j '' Metric.closedBall (0 : E m) Ro).ncard : ℝ) ≤
        Co * (side3 j) ^ (-(m : ℝ)))
    (hint : ∫⁻ p, spatialWeight3 (ξ.bind σ) j p.2 *
        outputWeight3 (pushPAKernel σ) j (proj3 p) ∂(jointSpatialMeasure ξ σ) ≤
      ENNReal.ofReal (C * (side3 j) ^ T)) :
    jointSpatialMeasure ξ σ (bad3 ξ σ d T R j) ≤
      ENNReal.ofReal ((C + Cs + Co * (ξ univ).toReal) / R) := by
  let r := side3 j
  let Γ := jointSpatialMeasure ξ σ
  let μ := ξ.bind σ
  let ν := pushPAKernel σ
  let u := spatialWeight3 μ j
  let v := outputWeight3 ν j
  let U := {x | u x < ENNReal.ofReal (r ^ d / R)}
  let V := {p | v p < ENNReal.ofReal (r ^ (m : ℝ) / R)}
  have hr : 0 < r := side3_pos j
  have hu : Measurable u := measurable_spatialWeight3 μ j
  have hv : Measurable v := measurable_outputWeight3 ν j
  have hU : MeasurableSet U := measurableSet_lt hu measurable_const
  have hV : MeasurableSet V := measurableSet_lt hv measurable_const
  have h1 : Γ {p | ENNReal.ofReal (R * r ^ T) ≤ u p.2 * v (proj3 p)} ≤
      ENNReal.ofReal (C / R) :=
    markov3 Γ _ ((hu.comp measurable_snd).mul (hv.comp measurable_proj3)) hr hR hint
  have h2 : Γ (Prod.snd ⁻¹' U) ≤ ENNReal.ofReal (Cs / R) := by
    rw [show Γ = jointSpatialMeasure ξ σ from rfl, ← bind_apply3 ξ σ hU]
    have hnull : μ (spatialCell j ⁻¹' (spatialCell j '' K))ᶜ = 0 := by
      apply measure_mono_null _ hs
      exact compl_subset_compl.mpr (subset_preimage_image _ _)
    exact light_cells3 μ (spatialCell j) _ hcs.1 hnull hr hR hcs.2
  have h3 : Γ (proj3 ⁻¹' V) ≤ ENNReal.ofReal (Co * (ξ univ).toReal / R) := by
    have he : Γ (proj3 ⁻¹' V) = jointOutputMeasure ξ ν V := by
      rw [show ν = pushPAKernel σ from rfl,
        jointOutputMeasure_eq_map_jointSpatialMeasure,
        Measure.map_apply (measurable_fst.prodMk continuous_PA.measurable) hV]
      rfl
    rw [he, jointOutputMeasure_apply ξ ν hV]
    calc
      _ ≤ ∫⁻ _ : Mat k m, ENNReal.ofReal (Co / R) ∂ξ := by
        apply lintegral_mono_ae
        filter_upwards [ho] with A hA
        have hnull :
            ν A (outputCell j ⁻¹' (outputCell j '' Metric.closedBall (0 : E m) Ro))ᶜ = 0 := by
          apply measure_mono_null _ hA
          exact compl_subset_compl.mpr (subset_preimage_image _ _)
        exact light_cells3 (ν A) (outputCell j) _ hco.1 hnull hr hR hco.2
      _ = _ := by
        rw [lintegral_const, show Co * (ξ univ).toReal / R =
          Co / R * (ξ univ).toReal by ring, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal (measure_ne_top ξ univ)]
  change Γ (_ ∪ (_ ∪ _)) ≤ _
  refine (measure_union_le _ _).trans
    ((add_le_add h1 ((measure_union_le _ _).trans (add_le_add h2 h3))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ Cs / R) (by positivity),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ C / R) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

private theorem restrict_cubes3 {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (G : Set (Mat k m × Z k m)) (hG : MeasurableSet G)
    {d T D B R : ℝ} (hR : 0 < R) (hD : D + m ≤ T) (hB : B + d ≤ T)
    (j : ℕ) (hgood : ∀ p ∈ G, p ∉ bad3 ξ σ d T R j) :
    let τ := restrictSpatialKernel σ G hG
    (∀ i, (ξ.bind τ) (spatialCube j i) ≤
      ENNReal.ofReal (R ^ 2 * (side3 j) ^ D)) ∧
    (∀ A i, pushPAKernel τ A (outputCube j i) ≤
      ENNReal.ofReal (R ^ 2 * (side3 j) ^ B)) := by
  let τ := restrictSpatialKernel σ G hG
  let r := side3 j
  let u := spatialWeight3 (ξ.bind σ) j
  let v := outputWeight3 (pushPAKernel σ) j
  have hr : 0 < r := side3_pos j
  have hr1 : r ≤ 1 := side3_le j
  have hpoint : ∀ p ∈ G,
      u p.2 ≤ ENNReal.ofReal (R ^ 2 * r ^ D) ∧
      v (proj3 p) ≤ ENNReal.ofReal (R ^ 2 * r ^ B) := by
    intro p hp
    have hn := hgood p hp
    have hp₁ : u p.2 * v (proj3 p) ≤ ENNReal.ofReal (R * r ^ T) :=
      (not_le.mp (fun h ↦ hn (Or.inl h))).le
    have hp₂ : ENNReal.ofReal (r ^ d / R) ≤ u p.2 :=
      le_of_not_gt (fun h ↦ hn (Or.inr (Or.inl h)))
    have hp₃ : ENNReal.ofReal (r ^ (m : ℝ) / R) ≤ v (proj3 p) :=
      le_of_not_gt (fun h ↦ hn (Or.inr (Or.inr h)))
    exact ⟨product_cut3 hr hr1 hR hD hp₁ hp₃,
      product_cut3 hr hr1 hR hB (by rw [mul_comm]; exact hp₁) hp₂⟩
  constructor
  · intro i
    by_cases he : ∃ p ∈ G, spatialCell j p.2 = i
    · obtain ⟨p, hp, hi⟩ := he
      refine (bind_restrictSpatialKernel_le ξ σ G hG (spatialCube j i)).trans ?_
      rw [← hi]
      exact (hpoint p hp).1
    · rw [bind_apply3 ξ τ (measurableSet_spatialCube j i)]
      change jointSpatialMeasure ξ (restrictSpatialKernel σ G hG) _ ≤ _
      rw [jointSpatialMeasure_restrictSpatialKernel,
        Measure.restrict_apply (measurable_snd (measurableSet_spatialCube j i))]
      have hempty : (Prod.snd ⁻¹' spatialCube j i) ∩ G = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact he ⟨p, hp.2, hp.1⟩
      rw [hempty, measure_empty]
      exact bot_le
  · intro A i
    by_cases he : ∃ x, (A, x) ∈ G ∧ outputCell j (PA A x) = i
    · obtain ⟨x, hx, hi⟩ := he
      refine (pushPAKernel_restrictSpatialKernel_le σ G hG A (outputCube j i)).trans ?_
      rw [← hi]
      exact (hpoint (A, x) hx).2
    · change ((σ A).restrict (Prod.mk A ⁻¹' G)).map (PA A) (outputCube j i) ≤ _
      rw [Measure.map_apply (PA_meas3 A) (measurableSet_outputCube j i),
        Measure.restrict_apply ((PA_meas3 A) (measurableSet_outputCube j i))]
      have hempty : (PA A ⁻¹' outputCube j i) ∩ (Prod.mk A ⁻¹' G) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact he ⟨x, hx.2, hx.1⟩
      rw [hempty, measure_empty]
      exact bot_le

private theorem choose_threshold3 {ℓ w H n : ℕ → ℝ}
    (hℓ : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1) (hz : Tendsto ℓ atTop (𝓝 0))
    (hw : IsInvSubpower ℓ w) (hw0 : ∀ q, 0 ≤ w q)
    (hH : IsSubpower ℓ H) (hH0 : ∀ q, 0 ≤ H q)
    (hn : IsSubpower ℓ n) (hn0 : ∀ q, 0 ≤ n q) :
    ∃ R : ℕ → ℝ, (∀ q, 0 < R q) ∧ IsSubpower ℓ R ∧
      ∀ᶠ q in atTop, n q * (H q / R q) ≤ (1 / 2 : ℝ) * w q := by
  let R : ℕ → ℝ := fun q ↦ 1 + 2 * (n q * H q) * (w q)⁻¹
  have hR : ∀ q, 0 < R q := by
    intro q
    have := hw0 q
    have := hn0 q
    have := hH0 q
    unfold R
    positivity
  have hprod := IsSubpower.mul hℓ (Eventually.of_forall hn0)
    (Eventually.of_forall hH0) hn hH
  have htwoprod := IsSubpower.mul hℓ
    (Eventually.of_forall fun _ ↦ show (0 : ℝ) ≤ 2 by norm_num)
    (Eventually.of_forall fun q ↦ mul_nonneg (hn0 q) (hH0 q))
    (IsSubpower.const hℓ hz 2) hprod
  have hbig := IsSubpower.mul hℓ
    (Eventually.of_forall fun q ↦
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (hn0 q) (hH0 q)))
    (Eventually.of_forall fun q ↦ inv_nonneg.mpr (hw0 q))
    htwoprod (IsSubpower.inv_of_invSubpower hℓ hw)
  refine ⟨R, hR, IsSubpower.add hℓ hz (IsSubpower.const hℓ hz 1) hbig, ?_⟩
  filter_upwards [hw 1 (by norm_num)] with q hq
  have hwq : 0 < w q := lt_of_lt_of_le (Real.rpow_pos_of_pos (hℓ q).1 _) hq
  rw [← mul_div_assoc, div_le_iff₀ (hR q)]
  have he : w q * R q = w q + 2 * (n q * H q) := by
    unfold R
    field_simp
    <;> ring
  nlinarith

private theorem retained_mass3 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hfin : μ univ < ⊤)
    (G : Set X) {b : ℝ} (hb : 0 ≤ b)
    (hbad : μ Gᶜ ≤ ENNReal.ofReal b)
    (hhalf : b ≤ (1 / 2 : ℝ) * (μ univ).toReal) :
    (1 / 2 : ℝ) * (μ univ).toReal ≤ (μ.restrict G univ).toReal := by
  have hG : μ G ≠ ⊤ := (lt_of_le_of_lt (measure_mono (subset_univ _)) hfin).ne
  have hc : μ Gᶜ ≠ ⊤ := (lt_of_le_of_lt hbad ENNReal.ofReal_lt_top).ne
  have hu : μ univ ≤ μ G + μ Gᶜ := by
    simpa using (measure_union_le (μ := μ) G Gᶜ)
  have hu' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hG, hc⟩) hu
  rw [ENNReal.toReal_add hG hc] at hu'
  have hbad' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  rw [ENNReal.toReal_ofReal hb] at hbad'
  rw [Measure.restrict_apply_univ]
  linarith

private abbrev Family3 (k m : ℕ) :=
  ℕ → ProbabilityTheory.Kernel (Mat k m) (Z k m)

private def Stage3 {k m : ℕ} (ξ : Measure (Mat k m)) (ρ : Family3 k m)
    (ℓ : ℕ → ℝ) (s b x : ℝ) : Prop :=
  ∃ (τ : Family3 k m) (_ : ∀ q, ProbabilityTheory.IsSFiniteKernel (τ q))
    (a : ℝ) (C : ℕ → ℝ),
    0 < a ∧ (∀ q, 0 ≤ C q) ∧ IsSubpower ℓ C ∧
    (∀ q A, τ q A ≤ ρ q A) ∧
    IsInvSubpower ℓ (fun q ↦ (jointSpatialMeasure ξ (τ q) univ).toReal) ∧
    ∀ q (j : ℕ), (ℓ q) ^ a ≤ side3 j →
      BallBoundAt (ξ.bind (τ q)) (s + x) (C q) (side3 j) ∧
      (∀ᵐ A ∂ξ, BallBoundAt (pushPAKernel (τ q) A) (b + x) (C q) (side3 j)) ∧
      (0 < x → ∀ i, (ξ.bind (τ q)) (spatialCube j i) ≤
        ENNReal.ofReal (C q * (side3 j) ^ (s + x)))

private theorem stage_cut3 {k m : ℕ} (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ]
    (ρ τ : Family3 k m) [∀ q, ProbabilityTheory.IsSFiniteKernel (τ q)]
    {ℓ : ℕ → ℝ} (hℓ : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    (hz : Tendsto ℓ atTop (𝓝 0))
    {K : Set (Z k m)} {s b d β a Ro : ℝ}
    (hbox : BoxCount K d) (hRo : 0 < Ro) (ha : 0 < a)
    (hexp : b + d ≤ s + m)
    (hdom : ∀ q A, τ q A ≤ ρ q A)
    (hfin : ∀ q, jointSpatialMeasure ξ (τ q) univ < ⊤)
    (hs : ∀ q, (ξ.bind (τ q)) Kᶜ = 0)
    (ho : ∀ q, ∀ᵐ A ∂ξ, pushPAKernel (τ q) A (Metric.closedBall 0 Ro)ᶜ = 0)
    (hmass : IsInvSubpower ℓ (fun q ↦ (jointSpatialMeasure ξ (τ q) univ).toReal))
    (C : ℕ → ℝ) (hC : IsSubpower ℓ C) (hC0 : ∀ q, 0 ≤ C q)
    (hint : ∀ᶠ q in atTop, ∀ j : ℕ, (ℓ q) ^ a ≤ side3 j →
      ∫⁻ p, spatialWeight3 (ξ.bind (τ q)) j p.2 *
        outputWeight3 (pushPAKernel (τ q)) j (proj3 p) ∂(jointSpatialMeasure ξ (τ q)) ≤
          ENNReal.ofReal (C q * (side3 j) ^ (s + (m : ℝ) + β))) :
    Stage3 ξ ρ ℓ s b β := by
  classical
  obtain ⟨Cs₀, hCs₀⟩ := hbox
  let Cs := max 0 Cs₀
  have hCs : 0 ≤ Cs := le_max_left _ _
  have hcs : ∀ j, (spatialCell j '' K).Finite ∧
      ((spatialCell j '' K).ncard : ℝ) ≤ Cs * (side3 j) ^ (-d) := by
    intro j
    refine ⟨(hCs₀ j).1, ?_⟩
    rw [side3_rpow]
    exact (hCs₀ j).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Co, hCo, hco⟩ := outputCell_closedBall_card_le (m := m) hRo
  obtain ⟨Ws, hWs, hws⟩ := ballBound_of_spatialCube_bound (k := k) (m := m)
  obtain ⟨Wo, hWo, hwo⟩ := ballBound_of_outputCube_bound (m := m)
  let W := max 1 (max Ws Wo)
  have hW : 1 ≤ W := le_max_left _ _
  have hW0 : 0 ≤ W := by linarith
  have hWsW : Ws ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hWoW : Wo ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  let J := fun q ↦ depth3 a (ℓ q)
  let n := fun q ↦ ((J q + 1 : ℕ) : ℝ)
  let w := fun q ↦ (jointSpatialMeasure ξ (τ q) univ).toReal
  let H := fun q ↦ C q + Cs + Co * (ξ univ).toReal
  have hn : IsSubpower ℓ n := depth3_subpower hℓ hz ha
  have hn0 : ∀ q, 0 ≤ n q := fun _ ↦ by unfold n; positivity
  have hw0 : ∀ q, 0 ≤ w q := fun _ ↦ ENNReal.toReal_nonneg
  have hH : IsSubpower ℓ H :=
    IsSubpower.add hℓ hz
      (IsSubpower.add hℓ hz hC (IsSubpower.const hℓ hz Cs))
      (IsSubpower.const hℓ hz (Co * (ξ univ).toReal))
  have hH0 : ∀ q, 0 ≤ H q := by
    intro q
    exact add_nonneg (add_nonneg (hC0 q) hCs)
      (mul_nonneg hCo.le ENNReal.toReal_nonneg)
  obtain ⟨R, hR, hRsub, hhalf⟩ :=
    choose_threshold3 hℓ hz hmass hw0 hH hH0 hn hn0
  let T := s + (m : ℝ) + β
  let G := fun q ↦ (⋃ j ∈ Finset.range (J q + 1), bad3 ξ (τ q) d T (R q) j)ᶜ
  have hG : ∀ q, MeasurableSet (G q) := by
    intro q
    exact (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      measurable_bad3 ξ (τ q) d T (R q) j).compl
  let τ' : Family3 k m := fun q ↦ restrictSpatialKernel (τ q) (G q) (hG q)
  haveI hτ' : ∀ q, ProbabilityTheory.IsSFiniteKernel (τ' q) := by
    intro q
    dsimp [τ']
    infer_instance
  let C' := fun q ↦ W * (R q) ^ 2
  have hC' : IsSubpower ℓ C' := by
    have hsq : IsSubpower ℓ (fun q ↦ R q ^ 2) := by
      simpa only [sq] using IsSubpower.mul hℓ
        (Eventually.of_forall fun q ↦ (hR q).le)
        (Eventually.of_forall fun q ↦ (hR q).le) hRsub hRsub
    exact IsSubpower.mul hℓ (Eventually.of_forall fun _ ↦ hW0)
      (Eventually.of_forall fun q ↦ sq_nonneg (R q))
      (IsSubpower.const hℓ hz W) hsq
  have hmass' : IsInvSubpower ℓ
      (fun q ↦ (jointSpatialMeasure ξ (τ' q) univ).toReal) := by
    apply (IsInvSubpower.const_mul hℓ hz (by norm_num : (0 : ℝ) < 1 / 2) hmass).of_le
    filter_upwards [hint, hhalf] with q hq hqhalf
    have hbad : jointSpatialMeasure ξ (τ q) (G q)ᶜ ≤
        ENNReal.ofReal (n q * (H q / R q)) := by
      dsimp only [G]
      rw [compl_compl]
      have hbound : ∀ j ∈ Finset.range (J q + 1),
          jointSpatialMeasure ξ (τ q) (bad3 ξ (τ q) d T (R q) j) ≤
            ENNReal.ofReal (H q / R q) := by
        intro j hj
        have hj' : j ≤ J q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj'' := (depth3_spec ha (hℓ q).1 (hℓ q).2 j).mp hj'
        exact bad_bound3 ξ (τ q) (hR q) (hC0 q) hCs hCo.le
          (hs q) (ho q) j (hcs j) (hco j) (hq j hj'')
      have hsum := finite_union3 (jointSpatialMeasure ξ (τ q))
        (Finset.range (J q + 1)) (bad3 ξ (τ q) d T (R q))
        (div_nonneg (hH0 q) (hR q).le) hbound
      rw [Finset.card_range] at hsum
      exact hsum
    dsimp only [τ']
    rw [jointSpatialMeasure_restrictSpatialKernel]
    exact retained_mass3 _ (hfin q) (G q)
      (mul_nonneg (hn0 q) (div_nonneg (hH0 q) (hR q).le)) hbad hqhalf
  refine ⟨τ', hτ', a, C', ha, fun q ↦ mul_nonneg hW0 (sq_nonneg _), hC',
    ?_, hmass', ?_⟩
  · intro q A
    exact (show τ' q A ≤ τ q A from Measure.restrict_le_self).trans (hdom q A)
  · intro q j hj
    have hj' : j ≤ J q := (depth3_spec ha (hℓ q).1 (hℓ q).2 j).mpr hj
    have hgood : ∀ p ∈ G q, p ∉ bad3 ξ (τ q) d T (R q) j := by
      intro p hp hbad
      exact hp (mem_iUnion.mpr ⟨j, mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj'), hbad⟩⟩)
    have hc := restrict_cubes3 ξ (τ q) (G q) (hG q)
      (D := s + β) (B := b + β) (hR q)
      (by unfold T; linarith) (by unfold T; linarith) j hgood
    have hr := side3_pos j
    have hsq : 0 ≤ R q ^ 2 := sq_nonneg _
    have hsq' : R q ^ 2 ≤ C' q := by
      unfold C'
      exact le_mul_of_one_le_left hsq hW
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine (hws j (ξ.bind (τ' q)) (R q ^ 2 * (side3 j) ^ (s + β))
        (by positivity) hc.1 x).trans (ENNReal.ofReal_le_ofReal ?_)
      unfold C'
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hWsW hsq) (by positivity)
    · refine Eventually.of_forall fun A u ↦ ?_
      refine (hwo j (pushPAKernel (τ' q) A) (R q ^ 2 * (side3 j) ^ (b + β))
        (by positivity) (hc.2 A) u).trans (ENNReal.ofReal_le_ofReal ?_)
      unfold C'
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hWoW hsq) (by positivity)
    · intro _ i
      exact (hc.1 i).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hsq' (by positivity)))

private theorem stage_end3 {k m : ℕ} (ξ : Measure (Mat k m))
    (ρ : Family3 k m) {ℓ : ℕ → ℝ}
    (hℓ : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1) (hz : Tendsto ℓ atTop (𝓝 0))
    {K : Set (Z k m)} {s b d x : ℝ} (hbox : BoxCount K d)
    (hs : ∀ q, (ξ.bind (ρ q)) Kᶜ = 0)
    (hx : 0 < x) (hd : d < s + x) (hstage : Stage3 ξ ρ ℓ s b x) :
    False := by
  obtain ⟨τ, hτ, a, C, ha, hC0, hC, hdom, hmass, hbounds⟩ := hstage
  obtain ⟨M₀, hM₀⟩ := hbox
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  let e := s + x - d
  have he : 0 < e := sub_pos.mpr hd
  have hMe : 0 ≤ M * (2 : ℝ) ^ e := by positivity
  have hg : IsSubpower ℓ (fun q ↦ (M * (2 : ℝ) ^ e) * C q) :=
    IsSubpower.mul hℓ (Eventually.of_forall fun _ ↦ hMe)
      (Eventually.of_forall hC0)
      (IsSubpower.const hℓ hz (M * (2 : ℝ) ^ e)) hC
  apply not_isInvSubpower_of_subpower_mul_rpow hℓ hz (mul_pos ha he) hmass hg
  refine Eventually.of_forall fun q ↦ ?_
  let j := depth3 a (ℓ q)
  let r := side3 j
  have hr : 0 < r := side3_pos j
  have ht : (ℓ q) ^ a ≤ side3 j :=
    (depth3_spec ha (hℓ q).1 (hℓ q).2 j).mp le_rfl
  have hr' : r ≤ 2 * (ℓ q) ^ a := depth3_side ha (hℓ q).1 (hℓ q).2
  have hc := (hbounds q j ht).2.2 hx
  have hcount : ((spatialCell j '' K).ncard : ℝ) ≤ M * r ^ (-d) := by
    unfold r
    rw [side3_rpow]
    exact (hM₀ j).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hnull : (ξ.bind (τ q)) (spatialCell j ⁻¹' (spatialCell j '' K))ᶜ = 0 := by
    have hK : (ξ.bind (τ q)) Kᶜ = 0 :=
      le_zero_iff.mp ((bind_mono3 ξ (hdom q) Kᶜ).trans (hs q).le)
    exact measure_mono_null (compl_subset_compl.mpr (subset_preimage_image _ _)) hK
  have hM' : 0 ≤ C q * r ^ (s + x) :=
    mul_nonneg (hC0 q) (Real.rpow_nonneg hr.le _)
  have hsum := cell_sum3 (ξ.bind (τ q)) (spatialCell j) _ (hM₀ j).1 hnull
    univ hM' (fun i ↦ by rw [univ_inter]; exact hc i)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hM'), mass_eq3] at hreal
  calc
    _ ≤ ((spatialCell j '' K).ncard : ℝ) * (C q * r ^ (s + x)) := hreal
    _ ≤ M * r ^ (-d) * (C q * r ^ (s + x)) :=
      mul_le_mul_of_nonneg_right hcount hM'
    _ = M * C q * r ^ e := by
      unfold e
      rw [sub_eq_add_neg, Real.rpow_add hr (s + x) (-d)]
      ring
    _ ≤ M * C q * (2 * (ℓ q) ^ a) ^ e :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hr' he.le)
        (mul_nonneg hM (hC0 q))
    _ = (M * (2 : ℝ) ^ e) * C q * (ℓ q) ^ (a * e) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
        (Real.rpow_nonneg (hℓ q).1.le _), Real.rpow_mul (hℓ q).1.le]
      ring

private theorem chart_bounds3 {k m : ℕ} {K : Set (Z k m)} (hK : IsCompact K)
    {B : ℝ} (hB : 0 < B) :
    ∃ Rs Ro : ℝ, 0 < Rs ∧ 0 < Ro ∧
      K ⊆ Metric.closedBall 0 Rs ∧
      matBox k m B ⊆ Metric.closedBall 0 B ∧
      ∀ A ∈ matBox k m B, ∀ x ∈ K, PA A x ∈ Metric.closedBall 0 Ro := by
  have hmat : matBox k m B ⊆ Metric.closedBall 0 B := by
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(fun i j ↦ A i j)‖ ≤ B
    rw [pi_norm_le_iff_of_nonneg hB.le]
    intro i
    rw [pi_norm_le_iff_of_nonneg hB.le]
    intro j
    rw [Real.norm_eq_abs]
    exact hA i j
  obtain ⟨Rs, hRs⟩ := hK.isBounded.subset_closedBall (0 : Z k m)
  have hc := ((isCompact_closedBall (0 : Mat k m) B).prod hK).image continuous_PA
  obtain ⟨Ro, hRo⟩ := hc.isBounded.subset_closedBall (0 : E m)
  refine ⟨max 1 Rs, max 1 Ro, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hRs.trans (Metric.closedBall_subset_closedBall (le_max_right _ _)), hmat, ?_⟩
  intro A hA x hx
  exact Metric.closedBall_subset_closedBall (le_max_right _ _)
    (hRo ⟨(A, x), ⟨hmat hA, hx⟩, rfl⟩)

private theorem comparison_sequence3 {k m : ℕ}
    (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ]
    (τ : Family3 k m) [∀ q, ProbabilityTheory.IsSFiniteKernel (τ q)]
    {ℓ : ℕ → ℝ} (hℓ : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    (hz : Tendsto ℓ atTop (𝓝 0))
    {s β a Cσ B : ℝ} (hB : 0 < B) (hCσ : 0 ≤ Cσ)
    (hsξ : ξ (matBox k m B)ᶜ = 0)
    (hfin : ∀ q, (ξ.bind (τ q)) univ < ⊤)
    (hσ : ∀ q, ∀ᵐ A ∂ξ, IsFiniteMeasure (τ q A) ∧
      AllScaleBallBound (τ q A) s Cσ)
    {ψ : E m → ℝ} {Ccmp : ℝ} (hψ : SmoothProbDensity m ψ)
    (hcmp : 0 < Ccmp)
    (hcomp : ∀ (j : ℕ) (μ_src : Measure (Z k m)) (ξ : Measure (Mat k m))
        (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
        [ProbabilityTheory.IsSFiniteKernel σ]
        (s C_σ : ℝ), 0 ≤ C_σ →
        IsFiniteMeasure μ_src → IsFiniteMeasure ξ →
        ξ (matBox k m B)ᶜ = 0 →
        (∀ᵐ A ∂ξ, IsFiniteMeasure (σ A) ∧ BallBoundAt (σ A) s C_σ (side3 j)) →
        let r := side3 j
        ∫⁻ p, μ_src (spatialCube j (spatialCell j p.2)) *
            pushPAKernel σ p.1 (outputCube j (outputCell j (PA p.1 p.2)))
            ∂(jointSpatialMeasure ξ σ)
          ≤ ENNReal.ofReal (Ccmp * C_σ * r ^ (s + (m : ℝ))) *
            ∫⁻ q, ENNReal.ofReal (mollifyProj ψ r μ_src q.1 q.2)
              ∂(jointOutputMeasure ξ (pushPAKernel σ)))
    (Cout : ℕ → ℝ) (hCout : IsSubpower ℓ Cout)
    (hmoll : ∀ᶠ q in atTop, ∀ j : ℕ, (ℓ q) ^ a ≤ side3 j →
      ∫ p, mollifyProj ψ (side3 j) (ξ.bind (τ q)) p.1 p.2
        ∂(jointOutputMeasure ξ (pushPAKernel (τ q))) ≤ Cout q * (side3 j) ^ β) :
    ∃ C : ℕ → ℝ, IsSubpower ℓ C ∧ (∀ q, 0 ≤ C q) ∧
      ∀ᶠ q in atTop, ∀ j : ℕ, (ℓ q) ^ a ≤ side3 j →
        ∫⁻ p, spatialWeight3 (ξ.bind (τ q)) j p.2 *
          outputWeight3 (pushPAKernel (τ q)) j (proj3 p) ∂(jointSpatialMeasure ξ (τ q)) ≤
            ENNReal.ofReal (C q * (side3 j) ^ (s + (m : ℝ) + β)) := by
  let C := fun q ↦ Ccmp * Cσ * max 0 (Cout q)
  have hc : 0 ≤ Ccmp * Cσ := mul_nonneg hcmp.le hCσ
  have hsub : IsSubpower ℓ C :=
    IsSubpower.mul hℓ (Eventually.of_forall fun _ ↦ hc)
      (Eventually.of_forall fun q ↦ le_max_left 0 (Cout q))
      (IsSubpower.const hℓ hz _) ((IsSubpower.const hℓ hz 0).max hCout)
  refine ⟨C, hsub, fun q ↦ mul_nonneg hc (le_max_left _ _), ?_⟩
  filter_upwards [hmoll] with q hq
  intro j hj
  have hr := side3_pos j
  haveI hμfin : IsFiniteMeasure (ξ.bind (τ q)) := ⟨hfin q⟩
  haveI hΛfin := joint_out_fin3 ξ (τ q) (hfin q)
  have hf : ∀ᵐ A ∂ξ, IsFiniteMeasure (τ q A) ∧
      BallBoundAt (τ q A) s Cσ (side3 j) := by
    filter_upwards [hσ q] with A hA
    exact ⟨hA.1, hA.2 _ hr (side3_le j)⟩
  have hh := hcomp j (ξ.bind (τ q)) ξ (τ q) s Cσ hCσ
    hμfin inferInstance hsξ hf
  dsimp only at hh
  rw [mollify_lintegral3 hψ hr] at hh
  refine hh.trans ?_
  have hupper := (hq j hj).trans
    (mul_le_mul_of_nonneg_right (le_max_right 0 (Cout q))
      (Real.rpow_nonneg hr.le β))
  refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hupper)
    (show 0 ≤ ENNReal.ofReal (Ccmp * Cσ * (side3 j) ^ (s + (m : ℝ))) from bot_le)).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg hr.le _))]
  apply ENNReal.ofReal_le_ofReal
  unfold C
  rw [Real.rpow_add hr (s + (m : ℝ)) β]
  exact le_of_eq (by ring)

private theorem stage_advance3 {k m : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ]
    (ρ : Family3 k m) [∀ q, ProbabilityTheory.IsSFiniteKernel (ρ q)]
    {ℓ : ℕ → ℝ} (hℓ : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1)
    (hz : Tendsto ℓ atTop (𝓝 0))
    {K : Set (Z k m)} {θ s b d B Rs Ro δ Ctr : ℝ}
    (hθ : 0 ≤ θ) (hθk : θ < k) (hB : 0 < B)
    (hRs : 0 < Rs) (hRo : 0 < Ro) (hδ : 0 < δ) (hCtr : 0 < Ctr)
    (hα₀ : 0 < (s + b - θ) / 2 - (m : ℝ))
    (hbd : b + d ≤ s + m) (hbox : BoxCount K d)
    {Mμ Cμ Mξ Cξ Mν Cν Cσ : ℝ}
    (hMμ : 0 ≤ Mμ) (hCμ : 0 ≤ Cμ) (hMξ : 0 ≤ Mξ) (hCξ : 0 ≤ Cξ)
    (hMν : 0 ≤ Mν) (hCν : 0 ≤ Cν) (hCσ : 0 ≤ Cσ)
    (hsξ : ξ (matBox k m B)ᶜ = 0) (hmξ : ξ univ ≤ ENNReal.ofReal Mξ)
    (hbξ : AllScaleBallBound ξ ((m * k : ℝ) - θ) Cξ)
    (hreg : ∀ q (κ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
      [ProbabilityTheory.IsSFiniteKernel κ], (∀ A, κ A ≤ ρ q A) →
      (ξ.bind κ) Kᶜ = 0 ∧
      (ξ.bind κ) (Metric.closedBall 0 Rs)ᶜ = 0 ∧
      (ξ.bind κ) univ ≤ ENNReal.ofReal Mμ ∧
      AllScaleBallBound (ξ.bind κ) s Cμ ∧
      (∀ᵐ A ∂ξ, IsFiniteMeasure (κ A) ∧ AllScaleBallBound (κ A) s Cσ) ∧
      (∀ᵐ A ∂ξ, pushPAKernel κ A (Metric.closedBall 0 Ro)ᶜ = 0 ∧
        pushPAKernel κ A univ ≤ ENNReal.ofReal Mν ∧
        AllScaleBallBound (pushPAKernel κ A) b Cν))
    (htrace : ∀ᶠ q in atTop,
      ∫ p, hTr.trace (ξ.bind (ρ q)) ξ (pushPAKernel (ρ q)) p
        ∂(jointOutputMeasure ξ (pushPAKernel (ρ q))) ≤ Ctr * (ℓ q) ^ δ)
    {x β : ℝ} (hx : 0 ≤ x) (hβ : 0 < β)
    (hβα : β < (s + x + (b + x) - θ) / 2 - (m : ℝ))
    (hstage : Stage3 ξ ρ ℓ s b x) :
    Stage3 ξ ρ ℓ s b β := by
  obtain ⟨τ, hτ, a, C, ha, hC0, hC, hdom, hmass, hbounds⟩ := hstage
  have hr := fun q ↦ hreg q (τ q) (hdom q)
  have hr₀ := fun q ↦ hreg q (ρ q) (fun _ ↦ le_rfl)
  have hfin : ∀ q, (ξ.bind (τ q)) univ < ⊤ :=
    fun q ↦ lt_of_le_of_lt (hr q).2.2.1 ENNReal.ofReal_lt_top
  have hdomain : ∀ q (κ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
      [ProbabilityTheory.IsSFiniteKernel κ], (∀ A, κ A ≤ ρ q A) →
      InTraceDomain (ξ.bind κ) ξ (pushPAKernel κ) := by
    intro q κ inst hκ
    have hh := hreg q κ hκ
    exact ⟨B, Rs, Ro, θ, s, b, Mμ, Cμ, Mξ, Cξ, Mν, Cν,
      hB, hRs, hRo, hθ, hθk, hα₀, hMμ, hCμ, hMξ, hCξ, hMν, hCν,
      hh.2.1, hh.2.2.1, hh.2.2.2.1, hsξ, hmξ, hbξ, hh.2.2.2.2.2⟩
  have htrace' : ∀ᶠ q in atTop,
      ∫ p, hTr.trace (ξ.bind (τ q)) ξ (pushPAKernel (τ q)) p
        ∂(jointOutputMeasure ξ (pushPAKernel (τ q))) ≤ Ctr * (ℓ q) ^ δ := by
    filter_upwards [htrace] with q hq
    haveI := joint_out_fin3 ξ (ρ q)
      (lt_of_le_of_lt (hr₀ q).2.2.1 ENNReal.ofReal_lt_top)
    exact (trace_integral_le3 hTr ξ (hdomain q _ (hdom q))
      (hdomain q (ρ q) (fun _ ↦ le_rfl)) (bind_mono3 ξ (hdom q))
      (push_mono3 (hdom q))).trans hq
  let ctx : Sec2Data m k := {
    hm := hm
    hk := hk
    part := part
    hBand := hBand
    hTr := hTr
    B_chart := B
    R_s := Rs
    R_o := Ro
    hB_chart := hB
    hR_s := hRs
    hR_o := hRo
    ℓ := ℓ
    hℓ_pos := hℓ
    hℓ_zero := hz
    μ := fun q ↦ ξ.bind (τ q)
    ξ := fun _ ↦ ξ
    ν := fun q ↦ pushPAKernel (τ q)
    M_μ := fun _ ↦ Mμ
    C_μ0 := fun _ ↦ Cμ
    C_μ := C
    M_ξ := fun _ ↦ Mξ
    C_ξ := fun _ ↦ Cξ
    M_ν := fun _ ↦ Mν
    C_ν0 := fun _ ↦ Cν
    C_ν := C
    h_nn := fun q ↦ ⟨hMμ, hCμ, hC0 q, hMξ, hCξ, hMν, hCν, hC0 q⟩
    h_sub := ⟨IsSubpower.const hℓ hz _, IsSubpower.const hℓ hz _, hC,
      IsSubpower.const hℓ hz _, IsSubpower.const hℓ hz _,
      IsSubpower.const hℓ hz _, IsSubpower.const hℓ hz _, hC⟩
    θ := θ
    D_0 := s
    B_0 := b
    D := s + x
    B_out := b + x
    a := a
    δ := δ
    hθ0 := hθ
    hθk := hθk
    ha := ha
    hδ := hδ
    hα0 := hα₀
    hα := hβ.trans hβα
    h_supp := by
      intro q
      refine ⟨(hr q).2.1, (hr q).2.2.1, hsξ, hmξ, hbξ, ?_⟩
      filter_upwards [(hr q).2.2.2.2.2] with A hA
      exact ⟨hA.1, hA.2.1⟩
    h_all := by
      intro q
      refine ⟨(hr q).2.2.2.1, ?_⟩
      filter_upwards [(hr q).2.2.2.2.2] with A hA
      exact hA.2.2
    h_fin := by
      intro q j hj
      exact ⟨(hbounds q j hj).1, (hbounds q j hj).2.1⟩
    h_trace := ⟨Ctr, hCtr, htrace'⟩
  }
  obtain ⟨ψ, Ccmp, hψ, _, hcmp, hcomp⟩ :=
    positive_cell_comparison (k := k) (m := m) hB
  obtain ⟨a', ha', _, Cout, hCout, hmoll⟩ :=
    lemma_2_1_of_data ctx hψ hβ hβα
  obtain ⟨Cnew, hnew, hnew0, hint⟩ :=
    comparison_sequence3 ξ τ hℓ hz (a := a') (β := β) hB hCσ hsξ hfin
      (fun q ↦ (hr q).2.2.2.2.1) hψ hcmp hcomp Cout hCout hmoll
  refine stage_cut3 ξ ρ τ hℓ hz hbox hRo ha' hbd hdom ?_
    (fun q ↦ (hr q).1) ?_ hmass Cnew hnew hnew0 hint
  · intro q
    rw [← mass_eq3]
    exact hfin q
  · intro q
    filter_upwards [(hr q).2.2.2.2.2] with A hA
    exact hA.1

/-- Finite-scale iteration (`0 = x_0 < x_1 < ... < x_F` with `x_F > d_0 - s`):
applies `lemma_2_1_of_data` and positive cell comparison finitely many times to shorten the
dyadic interval `[ℓ^{A_j}, 1]` while raising exponents `D_j = s + x_j`, `B_j = s + m - d_+ + x_j`,
contradicting `BoxCount K' d_0` once `D_F > d_0`. -/
theorem sec3_iteration_contradiction {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    {θ s d_0 d_plus : ℝ} (hθ0 : 0 ≤ θ) (hθk : θ < k)
    (hs0 : 0 < s) (hsd0 : s < d_0) (hd0 : d_0 < d_plus) (hdplus : d_plus < 2 * s - (m : ℝ) - θ)
    {K' : Set (Z k m)} (hK' : IsCompact K') (hBox : BoxCount K' d_0)
    {B_chart : ℝ} (hB_chart : 0 < B_chart)
    (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    {C_ξ C_σ C_μ C_ν : ℝ}
    (hfin : jointSpatialMeasure ξ σ univ < ⊤)
    (hξ_supp : ξ (matBox k m B_chart)ᶜ = 0)
    (hξ_ball : AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ)
    (hσ_supp : ∀ᵐ A ∂ξ, σ A K'ᶜ = 0 ∧ AllScaleBallBound (σ A) s C_σ)
    (hμ_ball : AllScaleBallBound (ξ.bind σ) s C_μ)
    (hν_ball : ∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) (s + (m : ℝ) - d_plus) C_ν)
    {ℓ : ℕ → ℝ} (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1) (hℓ_zero : Tendsto ℓ atTop (𝓝 0))
    {E_seq : ℕ → Set (Mat k m × Z k m)} (hE_meas : ∀ q, MeasurableSet (E_seq q))
    {δ C_tr : ℝ} (hδ : 0 < δ) (hC_tr : 0 < C_tr)
    (hmass : IsInvSubpower ℓ (fun q ↦
      (jointSpatialMeasure ξ (restrictSpatialKernel σ (E_seq q) (hE_meas q)) univ).toReal))
    (htrace : ∀ᶠ q in atTop,
      let σq := restrictSpatialKernel σ (E_seq q) (hE_meas q)
      ∫ p, hTr.trace (ξ.bind σq) ξ (pushPAKernel σq) p
        ∂(jointOutputMeasure ξ (pushPAKernel σq)) ≤ C_tr * (ℓ q) ^ δ) :
    False := by
  classical
  let b := s + (m : ℝ) - d_plus
  let γ := s - ((m : ℝ) + d_plus + θ) / 2
  have hγ : 0 < γ := by unfold γ; linarith
  have hα₀ : 0 < (s + b - θ) / 2 - (m : ℝ) := by unfold b; linarith
  have hbd : b + d_0 ≤ s + m := by unfold b; linarith
  let x : ℕ → ℝ := fun j ↦ (j : ℝ) * (γ / 2)
  have hx0 : x 0 = 0 := by simp [x]
  have hxnn : ∀ j, 0 ≤ x j := by
    intro j
    unfold x
    positivity
  have hxstep : ∀ j, x (j + 1) = x j + γ / 2 := by
    intro j
    unfold x
    push_cast
    ring
  have hxpos : ∀ j, 0 < x (j + 1) := by
    intro j
    rw [hxstep]
    exact add_pos_of_nonneg_of_pos (hxnn j) (by positivity)
  have hxα : ∀ j, x (j + 1) < (s + x j + (b + x j) - θ) / 2 - (m : ℝ) := by
    intro j
    rw [hxstep]
    unfold b
    unfold γ at *
    linarith
  obtain ⟨F, hF⟩ := exists_nat_gt ((d_0 - s) / (γ / 2))
  have hF' : d_0 - s < x F := (div_lt_iff₀ (by positivity : 0 < γ / 2)).mp hF
  obtain ⟨Rs, Ro, hRs, hRo, hKs, hmat, hproj⟩ := chart_bounds3 hK' hB_chart
  obtain ⟨Mξ, hMξ, hmassξ⟩ :=
    compact_mass3 (isCompact_closedBall (0 : Mat k m) B_chart)
      ((m * k : ℝ) - θ) C_ξ
  have hmξ : ξ univ ≤ ENNReal.ofReal Mξ :=
    hmassξ ξ (measure_mono_null (compl_subset_compl.mpr hmat) hξ_supp) hξ_ball
  haveI hξfin : IsFiniteMeasure ξ :=
    ⟨lt_of_le_of_lt hmξ ENNReal.ofReal_lt_top⟩
  obtain ⟨Mν, hMν, hmassν⟩ := compact_mass3 hK' s C_σ
  let Mμ := (jointSpatialMeasure ξ σ univ).toReal
  have hMμ : 0 ≤ Mμ := ENNReal.toReal_nonneg
  have hmμ : (ξ.bind σ) univ ≤ ENNReal.ofReal Mμ := by
    unfold Mμ
    rw [mass_eq3, ENNReal.ofReal_toReal hfin.ne]
  let Cμ := max 0 C_μ
  let Cν := max 0 C_ν
  let Cσ := max 0 C_σ
  let Cξ := max 0 C_ξ
  have hCμ : 0 ≤ Cμ := le_max_left _ _
  have hCν : 0 ≤ Cν := le_max_left _ _
  have hCσ : 0 ≤ Cσ := le_max_left _ _
  have hCξ : 0 ≤ Cξ := le_max_left _ _
  have hbξ : AllScaleBallBound ξ ((m * k : ℝ) - θ) Cξ :=
    bound3_mono hξ_ball (le_max_right _ _)
  have hKμ : (ξ.bind σ) K'ᶜ = 0 := by
    rw [Measure.bind_apply hK'.measurableSet.compl σ.aemeasurable]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hσ_supp] with A hA
    exact hA.1
  have hξae : ∀ᵐ A ∂ξ, A ∈ matBox k m B_chart := by
    exact ae_iff.mpr hξ_supp
  let ρ : Family3 k m := fun q ↦ restrictSpatialKernel σ (E_seq q) (hE_meas q)
  haveI hρ : ∀ q, ProbabilityTheory.IsSFiniteKernel (ρ q) := by
    intro q
    dsimp [ρ]
    infer_instance
  have hρle : ∀ q A, ρ q A ≤ σ A := fun _ _ ↦ Measure.restrict_le_self
  have hreg : ∀ q (κ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
      [ProbabilityTheory.IsSFiniteKernel κ], (∀ A, κ A ≤ ρ q A) →
      (ξ.bind κ) K'ᶜ = 0 ∧
      (ξ.bind κ) (Metric.closedBall 0 Rs)ᶜ = 0 ∧
      (ξ.bind κ) univ ≤ ENNReal.ofReal Mμ ∧
      AllScaleBallBound (ξ.bind κ) s Cμ ∧
      (∀ᵐ A ∂ξ, IsFiniteMeasure (κ A) ∧ AllScaleBallBound (κ A) s Cσ) ∧
      (∀ᵐ A ∂ξ, pushPAKernel κ A (Metric.closedBall 0 Ro)ᶜ = 0 ∧
        pushPAKernel κ A univ ≤ ENNReal.ofReal Mν ∧
        AllScaleBallBound (pushPAKernel κ A) b Cν) := by
    intro q κ inst hκ
    have hle : ∀ A, κ A ≤ σ A := fun A ↦ (hκ A).trans (hρle q A)
    have hbind := bind_mono3 ξ hle
    have hnull : (ξ.bind κ) K'ᶜ = 0 :=
      le_zero_iff.mp ((hbind K'ᶜ).trans hKμ.le)
    refine ⟨hnull, measure_mono_null (compl_subset_compl.mpr hKs) hnull,
      (hbind univ).trans hmμ,
      AllScaleBallBound.of_le hbind (bound3_mono hμ_ball (le_max_right _ _)), ?_, ?_⟩
    · filter_upwards [hσ_supp] with A hA
      have hmA := (hle A univ).trans (hmassν (σ A) hA.1 hA.2)
      exact ⟨⟨lt_of_le_of_lt hmA ENNReal.ofReal_lt_top⟩,
        AllScaleBallBound.of_le (hle A) (bound3_mono hA.2 (le_max_right _ _))⟩
    · filter_upwards [hσ_supp, hν_ball, hξae] with A hA hνA hmatA
      have hn : κ A K'ᶜ = 0 := le_zero_iff.mp ((hle A K'ᶜ).trans hA.1.le)
      refine ⟨?_, ?_, AllScaleBallBound.of_le (push_mono3 hle A)
        (bound3_mono hνA (le_max_right _ _))⟩
      · change (κ A).map (PA A) (Metric.closedBall 0 Ro)ᶜ = 0
        rw [Measure.map_apply (PA_meas3 A) measurableSet_closedBall.compl]
        apply measure_mono_null _ hn
        intro y hy hyK
        exact hy (hproj A hmatA y hyK)
      · rw [push_mass3]
        exact (hle A univ).trans (hmassν (σ A) hA.1 hA.2)
  have hbase : Stage3 ξ ρ ℓ s b 0 := by
    let C := max Cμ Cν
    have hC : 0 ≤ C := hCμ.trans (le_max_left _ _)
    refine ⟨ρ, hρ, 1, fun _ ↦ C, zero_lt_one, fun _ ↦ hC,
      IsSubpower.const hℓ_pos hℓ_zero _, fun _ _ ↦ le_rfl, hmass, ?_⟩
    intro q j _
    have hr := hreg q (ρ q) (fun _ ↦ le_rfl)
    have ht := side3_pos j
    have ht1 := side3_le j
    rw [add_zero, add_zero]
    refine ⟨bound3_at_mono ht (hr.2.2.2.1 _ ht ht1) (le_max_left _ _), ?_, ?_⟩
    · filter_upwards [hr.2.2.2.2.2] with A hA
      exact bound3_at_mono ht (hA.2.2 _ ht ht1) (le_max_right _ _)
    · intro h
      exact (lt_irrefl _ h).elim
  have hall : ∀ j, Stage3 ξ ρ ℓ s b (x j) := by
    intro j
    induction j with
    | zero => rw [hx0]; exact hbase
    | succ j ih =>
      exact stage_advance3 hm hk part hBand hTr ξ ρ hℓ_pos hℓ_zero
        hθ0 hθk hB_chart hRs hRo hδ hC_tr hα₀ hbd hBox
        hMμ hCμ hMξ hCξ hMν hCν hCσ hξ_supp hmξ hbξ hreg htrace
        (hxnn j) (hxpos j) (hxα j) ih
  exact stage_end3 ξ ρ hℓ_pos hℓ_zero hBox
    (fun q ↦ (hreg q (ρ q) (fun _ ↦ le_rfl)).1)
    (by linarith : 0 < x F) (by linarith : d_0 < s + x F) (hall F)

/-- Proof of **Theorem 3.1 (a.e. direction bound)**. -/
theorem theorem_3_1_ae_proved {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (coll : RecurrenceCollection τ) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (recurrenceSectionSet K τ coll V.1) ≤
        max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2) := by
  by_contra hfail
  obtain ⟨s, d_0, d_plus, hτs, hs0, hsP, hPd0, hd0, hdplus, hviol⟩ :=
    violation_upgrade_ae hm hk hK hτ0 hτk (R := fun V ↦ recurrenceSectionSet K τ coll V.1)
      (fun _ _ hx ↦ hx.1) hfail
  obtain ⟨K', Q, B_chart, hK', hBox, hB_chart, hselect⟩ :=
    hSel.select_on_borel_superset K hK (fun V ↦ recurrenceSectionSet K τ coll V.1)
      (fun V _ hx ↦ hx.1) 0 s d_0 d_plus le_rfl (by exact_mod_cast (by omega : 0 < k))
      hs0 hsP hPd0 hd0 (by simpa using hdplus) (Or.inl ⟨rfl, hviol⟩)
  have hU_meas := measurableSet_recurrence_chart K hK K' hK' Q B_chart coll
  obtain ⟨ξ, σ, hσ_sf, C_ξ, C_σ, C_μ, C_ν, hpos, hfin, hsupp_R, hξ_supp, hξ_ball, _,
      hσ_supp, hμ_ball, hν_ball, h_unsign⟩ :=
    hselect _ hU_meas Subset.rfl
  obtain ⟨ℓ, hℓ_pos, hℓ_zero, E_seq, hE_meas, δ, hδ, C_tr, hC_tr, hmass, htrace⟩ :=
    sec3_extract_trace_sequence hm hk part hTr hK hτ0 hτk coll le_rfl
      (by exact_mod_cast (by omega : 0 < k)) hτs hd0 (by simpa using hdplus)
      hK' hBox Q hB_chart ξ σ hpos hfin hsupp_R hξ_supp hξ_ball hσ_supp hμ_ball hν_ball h_unsign
  have hsd0 : s < d_0 := by
    have h1 : ENNReal.ofReal s < ENNReal.ofReal d_0 := hsP.trans hPd0
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hs0 (by
      by_contra hle; push_neg at hle
      have : ENNReal.ofReal d_0 ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hle
      exact not_lt_of_ge this h1))).mp h1
  exact sec3_iteration_contradiction hm hk part hBand hTr le_rfl
    (by exact_mod_cast (by omega : 0 < k)) hs0 hsd0 hd0 (by simpa using hdplus)
    hK' hBox hB_chart ξ σ hfin hξ_supp hξ_ball hσ_supp hμ_ball hν_ball
    hℓ_pos hℓ_zero hE_meas hδ hC_tr hmass htrace

/-- Proof of **Theorem 3.1 (exceptional direction bound)**. -/
theorem theorem_3_1_exceptional_proved {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (hmb : (m : ℝ) + τ ≤ b) (hbP : ENNReal.ofReal b < packingDim K)
    (coll : RecurrenceCollection τ) :
    dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (recurrenceSectionSet K τ coll V.1)} ≤
      ENNReal.ofReal ((m * k : ℝ) - max 0 (2 * b - (m : ℝ) - (packingDim K).toReal)) := by
  by_contra hfail
  obtain ⟨θ, s, d_0, d_plus, hθ0, hθk, _, hbs, hs0, hsP, hPd0, hd0, hdplus, hviol⟩ :=
    violation_upgrade_exceptional hm hk hK hτ0 hτk hmb hbP
      (R := fun V ↦ recurrenceSectionSet K τ coll V.1) (fun _ _ hx ↦ hx.1) hfail
  obtain ⟨K', Q, B_chart, hK', hBox, hB_chart, hselect⟩ :=
    hSel.select_on_borel_superset K hK (fun V ↦ recurrenceSectionSet K τ coll V.1)
      (fun V _ hx ↦ hx.1) θ s d_0 d_plus hθ0.le hθk hs0 hsP hPd0 hd0 hdplus
      (Or.inr ⟨hθ0, hviol⟩)
  have hU_meas := measurableSet_recurrence_chart K hK K' hK' Q B_chart coll
  obtain ⟨ξ, σ, hσ_sf, C_ξ, C_σ, C_μ, C_ν, hpos, hfin, hsupp_R, hξ_supp, hξ_ball, _,
      hσ_supp, hμ_ball, hν_ball, h_unsign⟩ :=
    hselect _ hU_meas Subset.rfl
  obtain ⟨ℓ, hℓ_pos, hℓ_zero, E_seq, hE_meas, δ, hδ, C_tr, hC_tr, hmass, htrace⟩ :=
    sec3_extract_trace_sequence hm hk part hTr hK hτ0 hτk coll hθ0.le hθk
      (by linarith) hd0 hdplus hK' hBox Q hB_chart ξ σ hpos hfin hsupp_R
      hξ_supp hξ_ball hσ_supp hμ_ball hν_ball h_unsign
  have hsd0 : s < d_0 := by
    have h1 : ENNReal.ofReal s < ENNReal.ofReal d_0 := hsP.trans hPd0
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hs0 (by
      by_contra hle; push_neg at hle
      have : ENNReal.ofReal d_0 ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hle
      exact not_lt_of_ge this h1))).mp h1
  exact sec3_iteration_contradiction hm hk part hBand hTr hθ0.le hθk
    hs0 hsd0 hd0 hdplus hK' hBox hB_chart ξ σ hfin hξ_supp hξ_ball hσ_supp hμ_ball hν_ball
    hℓ_pos hℓ_zero hE_meas hδ hC_tr hmass htrace

end SparseCovers
