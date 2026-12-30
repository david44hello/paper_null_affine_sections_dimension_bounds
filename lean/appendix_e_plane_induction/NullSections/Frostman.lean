-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.AnalyticEvent
public import PaperLib.MeasureTheory.Geometric.FrostmanLemma

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Frostman measures for spatial sets and graph coordinates -/

private theorem allScaleBallBound_of_frostman {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {s : ℝ} {C : ℝ≥0∞} (hμ : IsFrostmanMeasure μ s C ⊤) :
    AllScaleBallBound μ s (max 1 C.toReal) := by
  intro t ht _ x
  refine (hμ.measure_closedBall_le_of_top x ht.le).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos ht]
  exact mul_le_mul_left (by
    simpa only [ENNReal.ofReal_toReal hμ.const_ne_top] using
      ENNReal.ofReal_le_ofReal (le_max_right (1 : ℝ) C.toReal)) _

private theorem normalize_frostman {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {s : ℝ} {C : ℝ≥0∞} {S : Set X}
    (hcompl : ν Sᶜ = 0) (hmass : 0 < ν S) (hF : IsFrostmanMeasure ν s C ⊤) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ μ : ProbabilityMeasure X,
      AllScaleBallBound (μ : Measure X) s C ∧ ∀ᵐ x ∂(μ : Measure X), x ∈ S := by
  have hν : ν univ ≠ 0 := (hmass.trans_le (measure_mono (subset_univ S))).ne'
  have hprob : IsProbabilityMeasure ((ν univ)⁻¹ • ν) := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hν (measure_ne_top ν univ)]
  refine ⟨max 1 ((ν univ)⁻¹ * C).toReal, le_max_left _ _, ⟨_, hprob⟩,
    allScaleBallBound_of_frostman (hF.smul (ENNReal.inv_ne_top.mpr hν)), ?_⟩
  apply ae_iff.mpr
  change ((ν univ)⁻¹ • ν) Sᶜ = 0
  rw [smul_apply, hcompl, smul_zero]

private theorem hausdorff_pos_of_lt_dimH {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {S : Set X} {s : ℝ} (hs : 0 ≤ s) (h : ENNReal.ofReal s < dimH S) :
    0 < Measure.hausdorffMeasure s S := by
  rw [ENNReal.ofReal_eq_coe_nnreal hs] at h
  exact ENNReal.zero_lt_top.trans_eq (hausdorffMeasure_of_lt_dimH h).symm

/-- A probability witness of the prescribed exponent on a Borel spatial set. -/
theorem spatial_frostman {n : ℕ} {s : ℝ} (hs : 0 < s) (S : Set (E n))
    (hS : MeasurableSet S) (h : ENNReal.ofReal s < dimH S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ μ : ProbabilityMeasure (E n),
      AllScaleBallBound (μ : Measure (E n)) s C ∧ ∀ᵐ x ∂(μ : Measure (E n)), x ∈ S := by
  obtain ⟨ν, C, hfin, hcompl, hmass, hF⟩ := exists_frostmanMeasure_of_analyticSet
    hs.le hS.analyticSet (hausdorff_pos_of_lt_dimH hs.le h)
  exact normalize_frostman hcompl hmass hF

end NullSections
