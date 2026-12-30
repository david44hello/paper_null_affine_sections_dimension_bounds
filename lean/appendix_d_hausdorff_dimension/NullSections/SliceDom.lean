-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.FlatMap
public import NullSections.SliceBump
public import NullSections.SliceCore

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.FlatSlice

open FlagShear

variable {k m q : ℕ}

attribute [local instance] matrixVolume_isAddHaarMeasure matrixLaw_isFinite

private local instance matBorel (a b : ℕ) :
    @BorelSpace (Mat a b) (inferInstance : EMetricSpace (Mat a b)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin b → Fin a → ℝ))

private local instance matCountable (a b : ℕ) :
    SecondCountableTopology (Mat a b) :=
  inferInstanceAs (SecondCountableTopology (Fin b → Fin a → ℝ))

/-- On the preimage of the matrix ball, the Gaussian exponent is at least −2mq. -/
private theorem one_le_scaled_gaussian {w : Mat q m} {r : ℝ} (hr : 0 < r)
    {x : E (m*q)} (hx : w + unflat x ∈ Metric.closedBall w (2*r)) :
    1 ≤ Real.exp (2 * (m*q : ℕ)) * r^(m*q) * gaussianWeight r x := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hx
  have hn := norm_flat_le (unflat x)
  rw [flat_unflat] at hn
  have hs := pow_le_pow_left₀ (norm_nonneg x)
    (hn.trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))) 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  have he : -(2 * (m*q : ℕ) : ℝ) ≤ -‖x‖ ^ 2 / (2 * r ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hs]
  rw [gaussianWeight, Real.rpow_neg hr.le, Real.rpow_natCast, ← mul_assoc,
    mul_assoc (Real.exp _), mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one,
    ← Real.exp_add, Real.one_le_exp_iff]
  linarith only [he]

/-- A translated Gaussian dominates the half-box law on the radius-2r matrix ball. -/
theorem bump_ball (m q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Mat q m, ∀ r : ℝ, 0 < r →
      (matrixLaw q m (1/2)).restrict (Metric.closedBall w (2*r)) ≤
        ENNReal.ofReal (C * r^(m*q)) • bump w r := by
  refine ⟨Real.exp (2 * (m*q : ℕ)), Real.exp_pos _, ?_⟩
  intro w r hr
  have hp : MeasurePreserving (fun x : E (m*q) ↦ w + unflat x) volume (matrixVolume q m) :=
    MeasurePreserving.add_left _ w unflat_measurePreserving
  have hB : MeasurableSet (Metric.closedBall w (2*r)) := measurableSet_closedBall
  have hl : matrixLaw q m (1/2) ≤ matrixVolume q m := Measure.restrict_le_self
  refine (Measure.restrict_mono_measure hl _).trans ?_
  rw [← hp.map_eq, Measure.restrict_map hp.measurable hB, bump,
    ← Measure.map_smul _ hp.measurable.aemeasurable]
  refine Measure.map_mono ?_ hp.measurable
  rw [← withDensity_indicator_one (hp.measurable hB),
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ (fun y : E (m*q) ↦ w + unflat y) ⁻¹' Metric.closedBall w (2*r)
  · rw [indicator_of_mem hx, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_scaled_gaussian (w := w) (x := x) hr hx)
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- Domination on the auxiliary coordinate passes to the restricted center marginal. -/
theorem joint_restrict_fst_le {ξ : Measure (Mat k m)} [IsFiniteMeasure ξ]
    {ρ ν : Measure (Mat q m)} [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {S : Set (Mat q m)} (hS : MeasurableSet S) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ρ.restrict S ≤ c • ν) :
    ((joint ξ ρ).restrict (Prod.snd ⁻¹' S)).fst ≤ c • (joint ξ ν).fst := by
  let F := fun p : (Mat k m × Mat q m) × Mat k q ↦ ((p.1.1 - p.1.2 * p.2, p.2), p.1.2)
  have hF : Measurable F := by
    have hA : Continuous (fun p : (Mat k m × Mat q m) × Mat k q ↦ p.1.1 - p.1.2 * p.2) :=
      (continuous_fst.comp continuous_fst).sub
        ((continuous_snd.comp continuous_fst).matrix_mul continuous_snd)
    exact (hA.measurable.prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  have hpre : F ⁻¹' (Prod.snd ⁻¹' S) = (univ ×ˢ S) ×ˢ univ := by
    rw [prod_univ, univ_prod]
    rfl
  have : IsFiniteMeasure (c • ν) := ν.smul_finite hc
  have hprod : (ξ.prod (ρ.restrict S)).prod (matrixLaw k q (1/2)) ≤
      c • (ξ.prod ν).prod (matrixLaw k q (1/2)) := by
    rw [← Measure.prod_smul_left, ← Measure.prod_smul_right]
    exact Measure.prod_mono (Measure.prod_mono le_rfl h) le_rfl
  unfold joint
  rw [Measure.restrict_map hF (measurable_snd hS), hpre,
    ← Measure.restrict_prod_eq_prod_univ, ← Measure.prod_restrict, Measure.restrict_univ]
  refine (Measure.fst_mono (Measure.map_mono hprod hF)).trans_eq ?_
  rw [Measure.map_smul _ hF.aemeasurable, Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable]
  rfl

end NullSections.FlatSlice
