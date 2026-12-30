-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.AverageDiff

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m : ℕ}

abbrev Tests (k m : ℕ) := Mat k m × E m

def Chart.tests (Q : Chart k m) := jointOutputMeasure Q.ξ Q.out

instance (Q : Chart k m) : IsFiniteMeasure Q.tests := by
  have h : Q.tests = Q.joint.map (fun p ↦ (p.1, PA p.1 p.2)) :=
    jointOutputMeasure_eq_map_jointSpatialMeasure Q.ξ Q.σ
  rw [h]
  infer_instance

/-- Distribution of half the squared distance between a test output and an
independent projected source point, at the same matrix. -/
def Chart.energyLaw (Q : Chart k m) : Measure ℝ :=
  (Q.tests.prod Q.avg).map (fun p ↦ ‖p.1.2 - PA p.1.1 p.2‖^2 / 2)

instance (Q : Chart k m) : IsFiniteMeasure Q.energyLaw := by
  unfold Chart.energyLaw
  infer_instance

theorem energy_continuous : Continuous
    (fun p : Tests k m × Z k m ↦ ‖p.1.2 - PA p.1.1 p.2‖^2 / 2) :=
  (((continuous_snd.comp continuous_fst).sub
    (continuous_PA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).norm.pow 2).div_const _

theorem Chart.energyLaw_nonneg (Q : Chart k m) : ∀ᵐ r ∂Q.energyLaw, 0 ≤ r := by
  unfold Chart.energyLaw
  refine (ae_map_iff energy_continuous.measurable.aemeasurable measurableSet_Ici).mpr ?_
  exact ae_of_all _ fun _ ↦ by positivity

/-- Gaussian pairing parametrized by the square of the spatial side. -/
def Chart.heat (Q : Chart k m) (t : ℝ) : ℝ :=
  ∫ r, t ^ (-(m:ℝ)/2) * Real.exp (-r/t) ∂Q.energyLaw

theorem Chart.heat_eq (Q : Chart k m) (i : ℕ) : Q.heat (side i ^ 2) = Q.gaussian i := by
  let t := side i
  have ht : 0 < t := side_pos i
  let f : ℝ → ℝ := fun r ↦ (t^2) ^ (-(m:ℝ)/2) * Real.exp (-r/t^2)
  have hf : Continuous f := by unfold f; fun_prop
  have hpos : ∀ r, 0 ≤ f r := by intro; unfold f; positivity
  have hint : Integrable f Q.energyLaw := by
    refine Integrable.of_bound hf.aestronglyMeasurable ((t^2) ^ (-(m:ℝ)/2)) ?_
    filter_upwards [Q.energyLaw_nonneg] with r hr
    rw [Real.norm_of_nonneg (hpos r)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  have h0 : 0 ≤ Q.heat (side i ^ 2) := integral_nonneg hpos
  apply (ENNReal.ofReal_eq_ofReal_iff h0 (Q.gaussian_nonneg i)).mp
  change ENNReal.ofReal (∫ r, f r ∂Q.energyLaw) = _
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpos), Q.gaussian_eq, energyLaw,
    lintegral_map hf.measurable.ennreal_ofReal energy_continuous.measurable]
  have hg : Measurable (fun p : Tests k m × Z k m ↦
      ENNReal.ofReal (f (‖p.1.2 - PA p.1.1 p.2‖^2/2))) :=
    (hf.comp energy_continuous).measurable.ennreal_ofReal
  have : ProbabilityTheory.IsSFiniteKernel Q.out := by unfold Chart.out; infer_instance
  rw [lintegral_prod _ hg.aemeasurable, tests, lintegral_jointOutputMeasure Q.ξ Q.out hg.lintegral_prod_right']
  refine lintegral_congr fun A ↦ ?_
  rw [gaussSeq, gaussian_eq_lintegral Q A ht]
  refine lintegral_congr fun u ↦ lintegral_congr fun y ↦ ?_
  unfold gaussianWeight f
  have he : (t ^ 2) ^ (-(m:ℝ)/2) = t ^ (-(m:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  rw [he]
  ring_nf

end NullSections
