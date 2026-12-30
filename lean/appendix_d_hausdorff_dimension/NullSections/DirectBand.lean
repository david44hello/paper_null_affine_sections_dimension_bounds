-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GraphEnergy

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear.Plan
variable {k m q j : ℕ} {s B D M H : ℝ} {Q : Chart k m} {U : ℝ≥0∞}
  {a : Plan Q.ξ q} {f : Envelope k m q} {α Z Y : ℝ}

theorem amplitude_bounds (ν : Measure (E m)) [IsFiniteMeasure ν] (n : ℕ) :
    bandSize ν n ≤ fourierBandConst m 2 * √(amplitudeSquare ν n) *
      √(side n ^ (-(m:ℝ))) ∧
    ∀ J x, |bandDifference J x (dyadicBands ν n)| ≤ fourierBandDiffConst m 2 *
      middleWeight J n * √(amplitudeSquare ν n) * √(side n ^ (-(m:ℝ))) := by
  have hb (x y : E m) : (Measure.dirac x).real (Metric.closedBall y (side n)) ≤ 1 := by
    simpa using (measureReal_mono (μ := Measure.dirac x) (subset_univ (Metric.closedBall y (side n))))
  have hs : ∀ᵐ ξ ∂volume, bandAmplitude ν n ξ ≠ 0 → ‖ξ‖ ≤ 2 / side n :=
    ae_of_all _ fun ξ hξ ↦ (le_div_iff₀' (side_pos n)).mpr (support_bandAmplitude ν n hξ).2
  have hi := integrable_bandAmplitude ν n
  have hi' := integrable_bandAmplitude_sq ν n
  constructor
  · apply bandSize_le
    intro x
    have hh := integral_abs_fourierBand_le hi hi' hs (Measure.dirac x) (side_pos n) (hb x)
    simpa [amplitudeSquare,Measure.real] using! hh
  intro J x
  have hh := integral_abs_bandDifference_fourierBand_le hi hi' hs (Measure.dirac x)
    (side_pos n) (hb x) J
  simpa [amplitudeSquare,Measure.real,middleWeight] using! hh

/-- Summing over the true samples avoids choosing a maximizing output. -/
theorem integrate_amplitude {X : Type} [MeasurableSpace X] {μ : Measure X}
    (m : ℕ) {n : ℕ} {A b : X → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hY : 0 ≤ Y) (hm : μ univ ≤ ENNReal.ofReal Y)
    (ha : Measurable A) (ha0 : ∀ x, 0 ≤ A x)
    (ha' : (∫⁻ x, ENNReal.ofReal (A x) ∂μ) ≤ ENNReal.ofReal (Z * side n ^ ((m:ℝ)+2*α)))
    (hb : Integrable b μ) (hb0 : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hbound : ∀ᵐ x ∂μ, b x ≤ C * √(A x) * √(side n ^ (-(m:ℝ)))) :
    (∫ x, b x ∂μ) ≤ C * √(Z*Y) * side n ^ α := by
  have ht := side_pos n
  have hg : (∫⁻ _ : X, ENNReal.ofReal (side n ^ (-(m:ℝ))) ∂μ) ≤
      ENNReal.ofReal (side n ^ (-(m:ℝ)) * Y) * 1 := by
    rw [lintegral_const,mul_one,ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hm _
  have h := dop_cauchy ha measurable_const ha0 (fun _ ↦ Real.rpow_nonneg ht.le (-(m:ℝ))) hC
    (show 0 ≤ Z * side n ^ ((m:ℝ)+2*α) by positivity) (by positivity)
    (ha'.trans_eq (mul_one _).symm) hg
  have he : Z * side n ^ ((m:ℝ)+2*α) * (side n ^ (-(m:ℝ)) * Y) =
      Z * Y * (side n ^ α)^2 := by
    rw [show (m:ℝ)+2*α = (α+α)+m by ring,Real.rpow_add ht,Real.rpow_add ht,
      Real.rpow_neg ht.le]
    have hh := Real.rpow_pos_of_pos ht (m:ℝ)
    field_simp
  rw [he,mul_one,Real.sqrt_mul (mul_nonneg hZ hY),Real.sqrt_sq (by positivity),← mul_assoc] at h
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hb hb0]
  exact (lintegral_mono_ae (hbound.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)).trans h

def SampleSquares (Q : Chart k m) (a : Plan Q.ξ q) (H : ℝ) (f : Envelope k m q) (Z α : ℝ) :=
  ∀ n, (∫⁻ w, ENNReal.ofReal (amplitudeSquare (output Q H f w.1) n) ∂samples Q a) ≤
    ENNReal.ofReal (Z * side n ^ ((m:ℝ)+2*α))

theorem sample_mass (a : Plan Q.ξ q) : samples Q a univ = Q.mass := by
  have h := congrArg (fun μ : Measure (Sample k m) ↦ μ univ) a.sample_marginal
  simpa only [Measure.map_apply measurable_point MeasurableSet.univ,preimage_univ, Chart.mass] using h

theorem SampleSquares.control (h : SampleSquares Q a H f Z α)
    (hZ : 0 ≤ Z) (hY : 0 ≤ Y) (hm : Q.mass ≤ ENNReal.ofReal Y)
    (hf : Measurable (Function.uncurry f)) (hfin : ∀ᵐ t ∂a.law, IsFiniteMeasure (output Q H f t))
    (hw : (raw Q a H f).Weak) (n : ℕ) :
    (∫ w, (raw Q a H f).size w n ∂(raw Q a H f).law) ≤
      fourierBandConst m 2 * √(Z*Y) * side n ^ α ∧
    ∀ J, (∫ w, ‖(raw Q a H f).diff J w n‖ ∂(raw Q a H f).law) ≤
      fourierBandDiffConst m 2 * middleWeight J n * √(Z*Y) * side n ^ α := by
  let A (w : Trial k m q) := amplitudeSquare (output Q H f w.1) n
  have hA : Measurable A := (measurable_amplitudeSquare Q H hf n).comp measurable_fst
  have h0 (w) : 0 ≤ A w := amplitudeSquare_nonneg _ _
  have hμ := (sample_mass a).trans_le hm
  have hbounds := (a.ae_samples hfin).mono (fun w hw ↦ @amplitude_bounds m (output Q H f w.1) hw n)
  constructor
  · exact integrate_amplitude m (fourierBandConst_nonneg m 2) hZ hY hμ hA h0 (h n)
      (hw.integrable_size n) (ae_of_all _ fun w ↦ bandSize_nonneg _ _)
      (hbounds.mono fun _ hp ↦ hp.1)
  intro J
  exact integrate_amplitude m (mul_nonneg (fourierBandDiffConst_nonneg m 2)
    (middleWeight_nonneg J n)) hZ hY hμ hA h0 (h n) (hw.integrable_diff J n).norm
    (ae_of_all _ fun w ↦ norm_nonneg _) (hbounds.mono fun w hp ↦
      (Real.norm_eq_abs _).trans_le (hp.2 J ((raw Q a H f).loc w)))

end FlagShear.Plan

end NullSections
