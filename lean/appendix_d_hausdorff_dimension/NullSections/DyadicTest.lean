-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.FourierBands
public import NullSections.CutoffBand
public import NullSections.GaussianDop
public import NullSections.BudgetAssembly

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open scoped Real
variable {m : ℕ}

/-- The first annulus excludes a neighborhood of zero. -/
def outputBand (m : ℕ) (n : ℕ) : Set (E m) :=
  {ξ | (n = 0 ∨ 1 / 2 ≤ side n * ‖ξ‖) ∧ side n * ‖ξ‖ ≤ 2}

theorem measurableSet_outputBand (m n : ℕ) : MeasurableSet (outputBand m n) := by
  have hm : Measurable (fun x : E m ↦ side n * ‖x‖) := measurable_const.mul measurable_id.norm
  by_cases hn : n = 0
  · simpa only [outputBand,hn,true_or,true_and] using
      (measurableSet_le hm (measurable_const (a := (2:ℝ))))
  simpa only [outputBand,hn,false_or] using!
    (measurableSet_le (measurable_const (a := (1/2:ℝ))) hm).inter
      (measurableSet_le hm (measurable_const (a := (2:ℝ))))

theorem support_bandAmplitude (μ : Measure (E m)) (n : ℕ) :
    Function.support (bandAmplitude μ n) ⊆ outputBand m n := by
  intro ξ hξ
  have hc : ξ ∈ Function.support (dyadicCutoff n) := by
    intro h
    exact hξ (by simp [bandAmplitude, h])
  constructor
  · rcases n with _|n
    · exact Or.inl rfl
    right
    have h := (support_dyadicCutoff_succ n hc).1
    simp only [side,zpow_neg,zpow_natCast,inv_mul_eq_div,pow_succ]
    rw [le_div_iff₀ (by positivity)]
    linarith
  · have h := support_dyadicCutoff n hc
    rw [Metric.mem_ball,dist_zero_right,pow_succ] at h
    simp only [side,zpow_neg,zpow_natCast,inv_mul_eq_div]
    rw [div_le_iff₀ (by positivity)]
    linarith

def amplitudeSquare (μ : Measure (E m)) (n : ℕ) : ℝ :=
  ∫ ξ, ‖bandAmplitude μ n ξ‖ ^ 2

theorem amplitudeSquare_nonneg (μ : Measure (E m)) (n : ℕ) :
    0 ≤ amplitudeSquare μ n := integral_nonneg fun _ ↦ sq_nonneg _

theorem integrable_bandAmplitude_sq (μ : Measure (E m)) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun ξ ↦ ‖bandAmplitude μ n ξ‖ ^ 2) :=
  (show Continuous (fun ξ ↦ ‖bandAmplitude μ n ξ‖ ^ 2) by
    have h := continuous_bandAmplitude μ n
    fun_prop).integrable_of_hasCompactSupport
    ((hasCompactSupport_bandAmplitude μ n).comp_left
      (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp))

theorem amplitudeSquare_le (μ : Measure (E m)) [IsFiniteMeasure μ] (n : ℕ) :
    ENNReal.ofReal (amplitudeSquare μ n) ≤
      ∫⁻ ξ in outputBand m n, ENNReal.ofReal (‖charFun μ ξ‖ ^ 2) := by
  have hc := measurableSet_outputBand m n
  rw [amplitudeSquare, ofReal_integral_eq_lintegral_ofReal (integrable_bandAmplitude_sq μ n)
    (ae_of_all _ fun _ ↦ sq_nonneg _), ← lintegral_indicator hc]
  refine lintegral_mono fun ξ ↦ ?_
  by_cases hx : ξ ∈ outputBand m n
  · rw [indicator_of_mem hx]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    obtain ⟨h0,h1⟩ := dyadicCutoff_mem_Icc n ξ
    rw [bandAmplitude, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      charFun_neg, RCLike.norm_conj]
    have hpi : 1 ≤ (2*π)^m := one_le_pow₀ (by linarith [Real.pi_gt_three])
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right (by positivity) h1).trans
      (inv_le_one_of_one_le₀ hpi))
  have h0 : bandAmplitude μ n ξ = 0 :=
    not_ne_iff.mp fun hh ↦ hx (support_bandAmplitude μ n hh)
  simp [h0]

theorem test_dyadicBand (μ ν : Measure (E m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n J : ℕ) {N : ℝ} (hball : ∀ x, ν.real (Metric.closedBall x (side n)) ≤ N) :
    (∫⁻ x, ENNReal.ofReal |bandDifference J x (dyadicBands μ n)| ∂ν) ≤
      ENNReal.ofReal (fourierBandDiffConst m 2 * middleWeight J n *
        √(amplitudeSquare μ n) * √(side n ^ (-(m:ℝ)) * N * ν.real univ)) := by
  have hs : ∀ᵐ ξ ∂volume, bandAmplitude μ n ξ ≠ 0 → ‖ξ‖ ≤ 2 / side n :=
    ae_of_all _ fun ξ hξ ↦ (le_div_iff₀' (side_pos n)).mpr (support_bandAmplitude μ n hξ).2
  have hi := integrable_bandAmplitude μ n
  have hint := integrable_bandDifference_fourierBand hi J ν
  rw [show dyadicBands μ n = fourierBand (bandAmplitude μ n) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hint.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_abs_bandDifference_fourierBand_le hi
    (integrable_bandAmplitude_sq μ n) hs ν (side_pos n) hball J)


end NullSections
