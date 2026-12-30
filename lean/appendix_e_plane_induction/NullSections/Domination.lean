-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Derivative

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m : ℕ}

private theorem output_eq (P : Chart k m) :
    jointOutputMeasure P.ξ P.out =
      P.joint.map (fun p : Sample k m ↦ (p.1, PA p.1 p.2)) :=
  jointOutputMeasure_eq_map_jointSpatialMeasure P.ξ P.σ

private theorem output_cut_le (P : Chart k m) (S : Set (Sample k m)) (hS : MeasurableSet S) :
    jointOutputMeasure (P.cut S hS).ξ (P.cut S hS).out ≤ jointOutputMeasure P.ξ P.out := by
  have hj : (P.cut S hS).joint = P.joint.restrict S :=
    jointSpatialMeasure_restrictSpatialKernel P.ξ P.σ S hS
  have hm : Measurable (fun p : Sample k m ↦ (p.1, PA p.1 p.2)) :=
    measurable_fst.prodMk continuous_PA.measurable
  rw [output_eq, output_eq, hj]
  refine Measure.le_iff.mpr fun T hT ↦ ?_
  rw [Measure.map_apply hm hT, Measure.map_apply hm hT]
  exact Measure.restrict_le_self _

/-- A chart of zero mass has zero pairing for every test function. -/
theorem pairing_zero (P : Chart k m) (hP : P.mass = 0) (ψ : E m → ℝ) (n : ℕ) :
    pairing P ψ n = 0 := by
  have hj : P.joint = 0 := Measure.measure_univ_eq_zero.mp hP
  rw [pairing, output_eq, hj]
  simp

/-- The pairing is finite at each level and cannot increase under restriction. -/
theorem pairing_domination (P : Chart k m) : PairingDomination P := by
  intro ψ hψ n
  have hr := side_pos n
  obtain ⟨M, hM⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
  let C := side n ^ (-(m : ℝ)) * M
  have hC (v : E m) : ‖dilate m ψ (side n) v‖ ≤ C := by
    rw [dilate, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have hmoll (μ : Measure (Z k m)) [IsFiniteMeasure μ] (A : Mat k m) (u : E m) :
      ENNReal.ofReal (mollifyProj ψ (side n) μ A u) =
        ∫⁻ x, ENNReal.ofReal (dilate m ψ (side n) (u - PA A x)) ∂μ := by
    have hc : Continuous (fun x : Z k m ↦ dilate m ψ (side n) (u - PA A x)) :=
      continuous_const.mul (hψ.1.continuous.comp ((continuous_const.sub
        (continuous_PA.comp (continuous_const.prodMk continuous_id))).const_smul (side n)⁻¹))
    exact ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hc.aestronglyMeasurable C (Eventually.of_forall fun _ ↦ hC _))
      (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (hψ.2.2.1 _))
  constructor
  · rw [pairing, output_eq]
    have hbound (A : Mat k m) (u : E m) :
        ENNReal.ofReal (mollifyProj ψ (side n) P.avg A u) ≤ ENNReal.ofReal C * P.avg univ := by
      rw [hmoll, ← lintegral_const]
      refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
      rw [← Real.norm_eq_abs]
      exact hC _
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun a ↦ hbound a.1 a.2) ?_)
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
      (measure_lt_top _ _)
  · intro S hS
    have havg : (P.cut S hS).avg ≤ P.avg := bind_restrictSpatialKernel_le P.ξ P.σ S hS
    unfold pairing
    refine lintegral_mono' (output_cut_le P S hS) fun a ↦ ?_
    rw [hmoll, hmoll]
    exact lintegral_mono' havg le_rfl

end NullSections
