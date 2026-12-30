-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Size

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- A measurable sample event is conull exactly when almost every fiber is conull. -/
theorem joint_ae_iff {m k : ℕ} (P : Chart k m) {f : Sample k m → Prop}
    (hf : MeasurableSet {x | f x}) :
    (∀ᵐ x ∂P.joint, f x) ↔ ∀ᵐ A ∂P.ξ, ∀ᵐ x ∂P.σ A, f (A, x) := by
  have hbad : MeasurableSet {x | ¬ f x} := hf.compl
  rw [ae_iff, Chart.joint, jointSpatialMeasure_apply _ _ hbad]
  exact lintegral_eq_zero_iff
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := P.σ) hbad)

/-- Extending the kernel by zero allows the outer quantifier to use full matrix volume. -/
theorem joint_full_iff {m k : ℕ} (P : Chart k m) {B : ℝ}
    (hξ : P.ξ = matrixLaw k m B) (hz : ∀ A ∉ matBox k m B, P.σ A = 0)
    {f : Sample k m → Prop} (hf : MeasurableSet {x | f x}) :
    (∀ᵐ x ∂P.joint, f x) ↔ ∀ᵐ A ∂matrixVolume k m, ∀ᵐ x ∂P.σ A, f (A, x) := by
  rw [joint_ae_iff P hf, hξ, matrixLaw]
  refine ⟨fun h ↦ ?_, fun h ↦ ae_restrict_of_ae h⟩
  filter_upwards [(ae_restrict_iff' (measurableSet_matBox k m B)).mp h] with A hA
  by_cases ha : A ∈ matBox k m B
  · exact hA ha
  · simp [hz A ha]

/-- The matrices with conull fiber form the zero set of the exceptional fiber mass. -/
theorem measurable_fiber_ae {k m : ℕ} (P : Chart k m) {f : Sample k m → Prop}
    (hf : MeasurableSet {x | f x}) :
    MeasurableSet {A | ∀ᵐ x ∂P.σ A, f (A, x)} := by
  change MeasurableSet {A | P.σ A (Prod.mk A ⁻¹' {x | f x}ᶜ) = 0}
  exact measurableSet_eq_fun
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := P.σ) hf.compl) measurable_const

end NullSections
