-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GaussianForward

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Averaging the Gaussian pairing and its dyadic differences -/

variable {k m : ℕ}

/-- The Gaussian pairing at scale `i`, averaged over the chart's matrix law. -/
def Chart.gaussian (Q : Chart k m) (i : ℕ) : ℝ :=
  ∫ A, gaussSeq Q A i ∂Q.ξ

private theorem integrable_of_lintegral_norm_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f)
    (hfin : (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ) < ⊤) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr hfin⟩

private theorem integrable_gaussSeq (Q : Chart k m) (i : ℕ) :
    Integrable (fun A ↦ gaussSeq Q A i) Q.ξ := by
  have hmass : Q.mass < ⊤ := measure_lt_top Q.joint univ
  refine integrable_of_lintegral_norm_lt_top (measurable_J_chart Q i) ?_
  simp_rw [Real.norm_of_nonneg (gaussSeq_nonneg Q _ i)]
  exact (gaussian_le_mass_mul_mass Q i).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass) hmass)

theorem Chart.gaussian_eq (Q : Chart k m) (i : ℕ) :
    ENNReal.ofReal (Q.gaussian i) = ∫⁻ A, ENNReal.ofReal (gaussSeq Q A i) ∂Q.ξ :=
  ofReal_integral_eq_lintegral_ofReal (integrable_gaussSeq Q i)
    (ae_of_all _ fun A ↦ gaussSeq_nonneg Q A i)

theorem Chart.gaussian_nonneg (Q : Chart k m) (i : ℕ) : 0 ≤ Q.gaussian i :=
  integral_nonneg fun A ↦ gaussSeq_nonneg Q A i

/-- Each difference is integrable, so the next subtraction commutes with averaging. -/
private theorem dop_gaussian_integral (Q : Chart k m) (M i : ℕ) :
    Integrable (fun A ↦ KPlane.dop M (gaussSeq Q A) i) Q.ξ ∧
    KPlane.dop M Q.gaussian i = ∫ A, KPlane.dop M (gaussSeq Q A) i ∂Q.ξ := by
  induction M generalizing i with
  | zero => exact ⟨integrable_gaussSeq Q i, rfl⟩
  | succ M ih =>
    obtain ⟨hnext, enext⟩ := ih (i + 1)
    obtain ⟨hcur, ecur⟩ := ih i
    have hscaled := hcur.const_mul ((4 : ℝ)⁻¹ ^ M)
    refine ⟨hnext.sub hscaled, ?_⟩
    simp only [KPlane.dop]
    rw [integral_sub hnext hscaled, integral_const_mul, enext, ecur]

theorem Chart.abs_dop_gaussian (Q : Chart k m) (M i : ℕ) :
    ENNReal.ofReal |KPlane.dop M Q.gaussian i| ≤
      ∫⁻ A, ENNReal.ofReal |KPlane.dop M (gaussSeq Q A) i| ∂Q.ξ := by
  obtain ⟨hint, heq⟩ := dop_gaussian_integral Q M i
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs

end NullSections
