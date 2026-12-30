-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Iteration

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory
variable {k m j : ℕ} {s B M θ : ℝ} {P : Chart k m}

/-- A restriction of a valid chart is valid with the same constants. -/
theorem Chart.Valid.cut (h : P.Valid j s B M) {S : Set (Sample k m)} (hS : MeasurableSet S) :
    (P.cut S hS).Valid j s B M := by
  refine ⟨h.compact, h.chart, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.onK] with A hA
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans hA.le)
  · filter_upwards [h.bounded] with A hA
    exact (Measure.restrict_le_self _).trans hA
  · filter_upwards [h.growth] with A hA
    exact hA.of_le Measure.restrict_le_self
  · change ∀ᵐ p ∂jointSpatialMeasure P.ξ (restrictSpatialKernel P.σ S hS), _
    rw [jointSpatialMeasure_restrictSpatialKernel]
    exact ae_restrict_of_ae h.zero

/-- The mass of a chart is the total mass of its average. -/
theorem Chart.mass_eq (P : Chart k m) : P.mass = P.avg univ := by
  unfold mass joint avg
  rw [jointSpatialMeasure_apply P.ξ P.σ MeasurableSet.univ,
    Measure.bind_apply MeasurableSet.univ P.σ.measurable.aemeasurable]
  rfl

/-- The average of a chart is a finite measure. -/
instance (P : Chart k m) : IsFiniteMeasure P.avg := by
  obtain ⟨C,hC,hσ⟩ := P.finiteKernel.exists_univ_le
  constructor
  unfold Chart.avg
  rw [Measure.bind_apply MeasurableSet.univ P.σ.measurable.aemeasurable]
  exact lt_of_le_of_lt (lintegral_mono (fun A ↦ hσ A))
    (by rw [lintegral_const]; exact ENNReal.mul_lt_top hC (measure_lt_top _ _))

/-- The joint law of a chart is a finite measure. -/
instance (P : Chart k m) : IsFiniteMeasure P.joint :=
  ⟨P.mass_eq.trans_lt (measure_lt_top _ _)⟩

/-- The average gives a set the integral of its individual masses over the direction law. -/
theorem Chart.avg_apply (P : Chart k m) {S : Set (Z k m)} (hS : MeasurableSet S) :
    P.avg S = ∫⁻ A, P.σ A S ∂P.ξ :=
  Measure.bind_apply hS P.σ.measurable.aemeasurable

/-- The average is the second marginal of the joint law. -/
theorem Chart.snd_map (P : Chart k m) : P.joint.map Prod.snd = P.avg := by
  ext S hS
  rw [Measure.map_apply measurable_snd hS, Chart.joint, jointSpatialMeasure_apply _ _
    (measurable_snd hS), P.avg_apply hS]
  rfl

/-- The average of a valid chart is carried by its compact set. -/
theorem Chart.Valid.avg_on_K (h : P.Valid j s B M) : P.avg P.Kᶜ = 0 := by
  rw [P.avg_apply h.compact.measurableSet.compl]
  exact (lintegral_congr_ae h.onK).trans (by simp)

/-- The average has the ball exponent s of the individual measures. The constant is M times the
mass of the direction law. -/
theorem Chart.Valid.avg_growth (h : P.Valid j s B M) (hM : 0 ≤ M) :
    AllScaleBallBound P.avg s (M * (P.ξ univ).toReal) := by
  intro t ht ht1 x
  rw [P.avg_apply measurableSet_closedBall]
  calc
    _ ≤ ∫⁻ _A, ENNReal.ofReal (M * t ^ s) ∂P.ξ := by
      apply lintegral_mono_ae
      filter_upwards [h.growth] with A hA using hA t ht ht1 x
    _ = _ := by
      rw [lintegral_const, mul_right_comm M, ENNReal.ofReal_mul (show 0 ≤ M * t ^ s by positivity),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- A ball bound of exponent s bounds the mass of every dyadic cube by a constant times side l ^
s. The constant is the same at every level, also for cubes of diameter greater than one. -/
theorem cube_growth {μ : Measure (Z k m)} {A : ℝ} (hs : 0 ≤ s)
    (hA : 0 ≤ A) (hmass : μ univ ≤ ENNReal.ofReal A) (hg : AllScaleBallBound μ s A)
    (l : ℕ) (x : Z k m) :
    (μ (spatialCube l (spatialCell l x))).toReal ≤
      (A * (Real.sqrt (max k m) + 1) ^ s) * side l ^ s := by
  let C := Real.sqrt (max k m) + 1
  have hC : 0 < C := by unfold C; positivity
  have ht := side_pos l
  have hle : μ (spatialCube l (spatialCell l x)) ≤ ENNReal.ofReal (A * (C * side l) ^ s) := by
    rcases le_total (C * side l) 1 with hr | hr
    · refine (measure_mono ?_).trans (hg _ (by positivity) hr x)
      intro y hy
      exact (spatialCube_dist_le hy (show x ∈ spatialCube l (spatialCell l x) from rfl)).trans
        (mul_le_mul_of_nonneg_right (by unfold C; linarith) ht.le)
    · exact (measure_mono (Set.subset_univ _)).trans (hmass.trans
        (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hA (Real.one_le_rpow hr hs))))
  rw [Real.mul_rpow hC.le ht.le, ← mul_assoc] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The individual cell masses of a valid chart are at most a constant times side l ^ s at almost
every sample. -/
theorem Chart.Valid.f_bound (h : P.Valid j s B M) (hs : 0 ≤ s) (hM : 0 ≤ M) :
    ∀ᵐ p ∂P.joint, ∀ l, P.f l p ≤ M * (Real.sqrt (max k m) + 1) ^ s * side l ^ s := by
  have hfst : P.joint.map Prod.fst ≪ P.ξ := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hzero ↦ ?_
    rw [Measure.map_apply measurable_fst hS, Chart.joint,
      jointSpatialMeasure_apply _ _ (measurable_fst hS)]
    rw [← lintegral_zero (μ := P.ξ)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show P.ξ {A | ¬ A ∉ S} = 0 by simpa using hzero)] with A hA
    have h : Prod.mk A ⁻¹' (Prod.fst ⁻¹' S : Set (Sample k m)) = ∅ := by
      ext x; simp [hA]
    rw [h, measure_empty]
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
    (hfst.ae_le (h.bounded.and h.growth))] with p hp
  exact fun l ↦ cube_growth hs hM hp.1 hp.2 l p.2

/-- A gain in the exponent absorbs a constant factor at all large levels. -/
theorem absorb_constant {a b C : ℝ} (h : b < a) :
    ∀ᶠ n in atTop, C * side n ^ a ≤ side n ^ b := by
  have hlim := (side_power_small (sub_pos.mpr h)).const_mul C
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
  calc
    _ = (C * side n ^ (a-b)) * side n ^ b := by
      rw [mul_assoc, ← Real.rpow_add (side_pos n), sub_add_cancel]
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg (side_pos n).le _) hn.le

end NullSections
