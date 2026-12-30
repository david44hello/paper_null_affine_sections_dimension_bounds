-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Atlas
public import NullSections.NullGraph

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Probability witnesses in graph coordinates

The probability space carries the evaluation σ-algebra. We use countably many
open balls to obtain both weak closedness and measurability of the growth condition.
-/

variable {n m k j : ℕ} {s C : ℝ}

/-- A probability of controlled growth carried by the points with null section. -/
def WitnessAt (K : Set (E (m+k))) (j : ℕ) (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ)
    (s C : ℝ) (A : Mat k m) (μ : ProbabilityMeasure (E (m+k))) : Prop :=
  AllScaleBallBound (μ : Measure (E (m+k))) s C ∧
    ∀ᵐ x ∂(μ : Measure (E (m+k))), x ∈ nullSet K j (rotate Q (graphSubspace A))

open TopologicalSpace in
private theorem allScaleBallBound_iff_dense_balls (μ : ProbabilityMeasure (E n))
    (hs : 0 < s) (hC : 1 ≤ C) :
    AllScaleBallBound (μ : Measure (E n)) s C ↔
      ∀ (i : ℕ) (q : ℚ), 0 < (q : ℝ) → (q : ℝ) < 1 →
        (μ : Measure (E n)) (Metric.ball (denseSeq (E n) i) q) ≤
          ENNReal.ofReal (C * (q : ℝ) ^ s) := by
  constructor
  · intro h i q hq hq'
    exact (measure_mono Metric.ball_subset_closedBall).trans (h q hq hq'.le _)
  intro h t ht ht' x
  rcases ht'.eq_or_lt with rfl | ht1
  · rw [Real.one_rpow, mul_one]
    exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hC)
  have hc : Continuous (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ s)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hs.le))
  -- For each r just above t, fit the closed t-ball inside a test ball of radius less than r.
  apply ge_of_tendsto ((hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t)))
  filter_upwards [Ioo_mem_nhdsGT ht1] with r hr
  obtain ⟨q, htq, hqr⟩ := exists_rat_btwn hr.1
  obtain ⟨i, hi⟩ := (denseRange_denseSeq (E n)).exists_dist_lt x (sub_pos.mpr htq)
  have hsub := Metric.closedBall_subset_ball' (lt_sub_iff_add_lt'.mp hi)
  refine (measure_mono hsub).trans ((h i q (ht.trans htq) (hqr.trans hr.2)).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (ht.trans htq).le hqr.le hs.le) (zero_le_one.trans hC))

private theorem lowerSemicontinuous_probability_open {U : Set (E n)} (hU : IsOpen U) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure (E n) ↦ (μ : Measure (E n)) U) :=
  lowerSemicontinuous_iff_le_liminf.mpr fun _ ↦
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hU

/-- The growth constraint is closed for weak convergence of probabilities. -/
theorem isClosed_allScaleBallBound (n : ℕ) (hs : 0 < s) (hC : 1 ≤ C) :
    IsClosed {μ : ProbabilityMeasure (E n) | AllScaleBallBound (μ : Measure (E n)) s C} := by
  simp only [allScaleBallBound_iff_dense_balls _ hs hC, ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦
      (lowerSemicontinuous_probability_open Metric.isOpen_ball).isClosed_preimage _

/-- The same constraint is measurable for the evaluation σ-algebra on probabilities. -/
theorem measurableSet_allScaleBallBound (n : ℕ) (hs : 0 < s) (hC : 1 ≤ C) :
    MeasurableSet {μ : ProbabilityMeasure (E n) | AllScaleBallBound (μ : Measure (E n)) s C} := by
  simp only [allScaleBallBound_iff_dense_balls _ hs hC, ofPred_forall]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le
      ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp measurable_subtypeVal)
      measurable_const

variable {K : Set (E (m+k))}

/-- Joint measurability in the graph matrix and the probability witness. -/
theorem measurableSet_witnessAt (hK : IsCompact K) (hj : 1 ≤ j)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) (hs : 0 < s) (hC : 1 ≤ C) :
    MeasurableSet {p : Mat k m × ProbabilityMeasure (E (m+k)) | WitnessAt K j Q s C p.1 p.2} := by
  let κ : ProbabilityTheory.Kernel (Mat k m × ProbabilityMeasure (E (m+k))) (E (m+k)) :=
    ⟨fun p ↦ (p.2 : Measure (E (m+k))), measurable_subtypeVal.comp measurable_snd⟩
  have hg : Continuous (graphSubspace : Mat k m → Gr (m+k) k) :=
    (lipschitzWith_graphSubspace m k).continuous
  have hchart : Measurable (fun A : Mat k m ↦ rotate Q (graphSubspace A)) :=
    (measurable_rotate_right Q).comp hg.measurable
  have hgraph : MeasurableSet {z : (Mat k m × ProbabilityMeasure (E (m+k))) × E (m+k) |
      z.2 ∈ nullSet K j (rotate Q (graphSubspace z.1.1))} :=
    ((hchart.comp measurable_fst.fst).prodMk measurable_snd) (measurableSet_nullSet_graph hK hj)
  have hev := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
    (κ := κ) hgraph.compl (fun p ↦ by
      change IsFiniteMeasure (p.2 : Measure (E (m+k)))
      infer_instance)
  simp only [WitnessAt, ae_iff]
  exact (measurable_snd (measurableSet_allScaleBallBound _ hs hC)).inter
    (hev (measurableSet_singleton 0))

/-! ### Projecting away the witness

All witnesses give full mass to the fixed compact set. By Prokhorov's theorem
this confines them to a compact metrizable space. On this space we use the
weak Borel structure and check that the inclusion is measurable for evaluation.
-/

theorem measurable_probability_of_continuous {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ProbabilityMeasure (E n)}
    (hf : Continuous f) : Measurable f := by
  have hm : Measurable (fun x ↦ (f x : Measure (E n))) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      BorelSpace.measurable_eq isPiSystem_isOpen
    intro U hU
    exact ((lowerSemicontinuous_probability_open hU).comp hf).measurable
  exact hm.subtype_mk (h := fun x ↦ (f x).prop)

theorem isCompact_probabilities_on {S : Set (E n)} (hS : IsCompact S) :
    IsCompact {μ : ProbabilityMeasure (E n) | (μ : Measure (E n)) Sᶜ = 0} := by
  simpa only [nonpos_iff_eq_zero, ProbabilityMeasure.null_iff_toMeasure_null, forall_const] using
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (K := fun _ ↦ S) (u := fun _ ↦ 0) tendsto_const_nhds (fun _ ↦ hS) (Or.inr monotone_const)

/-- The projection of the witness relation restricted to any Borel set of matrices is analytic. -/
theorem analyticSet_exists_witnessAt_inter (hK : IsCompact K) (hj : 1 ≤ j)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) (hs : 0 < s) (hC : 1 ≤ C)
    {T : Set (Mat k m)} (hT : MeasurableSet T) :
    AnalyticSet {A ∈ T | ∃ μ, WitnessAt K j Q s C A μ} := by
  let P := {μ : ProbabilityMeasure (E (m+k)) | (μ : Measure (E (m+k))) Kᶜ = 0}
  have : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_probabilities_on hK)
  let : MetricSpace P := TopologicalSpace.metrizableSpaceMetric P
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  have : PolishSpace (Mat k m) := by
    change PolishSpace (Fin m → Fin k → ℝ)
    infer_instance
  have hval : Measurable (fun μ : P ↦ μ.val) :=
    measurable_probability_of_continuous continuous_subtypeVal
  let R := {p : Mat k m × P | p.1 ∈ T ∧ WitnessAt K j Q s C p.1 p.2.val}
  have hR : MeasurableSet R :=
    (measurable_fst hT).inter ((measurable_fst.prodMk (hval.comp measurable_snd))
      (measurableSet_witnessAt hK hj Q hs hC))
  have heq : {A ∈ T | ∃ μ, WitnessAt K j Q s C A μ} = Prod.fst '' R := by
    ext A
    constructor
    · rintro ⟨hA, μ, hμ⟩
      have hmem : μ ∈ P := ae_iff.mp (hμ.2.mono fun _ hx ↦ hx.1)
      exact ⟨(A, ⟨μ, hmem⟩), ⟨hA, hμ⟩, rfl⟩
    · rintro ⟨⟨A, μ⟩, ⟨hA, hμ⟩, rfl⟩
      exact ⟨hA, μ.val, hμ⟩
  rw [heq]
  exact hR.analyticSet.image_of_continuous continuous_fst

/-- The matrices admitting a probability witness form an analytic set. -/
theorem analyticSet_exists_witnessAt (hK : IsCompact K) (hj : 1 ≤ j)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) (hs : 0 < s) (hC : 1 ≤ C) :
    AnalyticSet {A : Mat k m | ∃ μ, WitnessAt K j Q s C A μ} := by
  simpa only [mem_univ, true_and] using
    analyticSet_exists_witnessAt_inter hK hj Q hs hC MeasurableSet.univ

/-- The same projection in a bounded graph chart. -/
theorem analyticSet_exists_witnessAt_matBox (hK : IsCompact K) (hj : 1 ≤ j)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) (hs : 0 < s) (hC : 1 ≤ C) (B : ℝ) :
    AnalyticSet {A ∈ matBox k m B | ∃ μ, WitnessAt K j Q s C A μ} := by
  apply analyticSet_exists_witnessAt_inter hK hj Q hs hC
  simp only [matBox, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
    (isClosed_le (continuous_id.matrix_elem i l).abs continuous_const).measurableSet

end NullSections
