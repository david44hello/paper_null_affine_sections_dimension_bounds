-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Gaussian
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory

/-- Projecting the constant kernel with value `Q.avg` lets both measures in the
Gaussian pairing vary measurably with the matrix. -/
theorem measurable_J_chart {k m : ℕ} (Q : Chart k m) (l : ℕ) :
    Measurable (fun A ↦ KPlane.J (side l) (Q.avg.map (PA A)) (Q.out A)) := by
  have hg : Continuous (fun p : (Mat k m × E m) × E m ↦
      Real.exp (-‖p.1.2 - p.2‖ ^ 2 / (2 * side l ^ 2))) := by fun_prop
  have hinner := hg.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Kernel.prodMkRight (E m) (pushPAKernel Q.σ))
  unfold KPlane.J
  exact measurable_const.mul (hinner.integral_kernel_prod_right'
    (κ := pushPAKernel (Kernel.const (Mat k m) Q.avg))).measurable

/-- The characteristic function of the projected average is jointly measurable
in the matrix and frequency, so we may integrate the weighted energy in frequency. -/
theorem measurable_SE_chart {k m : ℕ} (Q : Chart k m) (M l : ℕ) :
    Measurable (fun A ↦ KPlane.SE M (side l) (Q.avg.map (PA A))) := by
  have hphase : Continuous (fun p : (Mat k m × E m) × E m ↦
      Complex.exp ((inner ℝ p.2 p.1.2 : ℝ) * Complex.I)) := by fun_prop
  have hchar : Measurable (fun p : Mat k m × E m ↦ charFun (Q.avg.map (PA p.1)) p.2) :=
    (hphase.stronglyMeasurable.integral_kernel_prod_right'
      (κ := Kernel.prodMkRight (E m) (pushPAKernel (Kernel.const (Mat k m) Q.avg)))).measurable
  have hr : Measurable (fun p : Mat k m × E m ↦ side l ^ 2 * ‖p.2‖ ^ 2) :=
    measurable_const.mul (measurable_snd.norm.pow_const 2)
  have hw : Measurable (fun p : Mat k m × E m ↦
      Real.exp (-(4 : ℝ)⁻¹ ^ M * (side l ^ 2 * ‖p.2‖ ^ 2) / 2)) :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul hr).div_const 2)
  exact (((hchar.norm.pow_const 2).mul (hr.pow_const (2 * M))).mul hw).stronglyMeasurable
    |>.integral_prod_right' |>.measurable

end NullSections
