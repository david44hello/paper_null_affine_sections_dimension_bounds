-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.SliceCore

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.FlatSlice

open FlagShear ProbabilityTheory

variable {k m q : ℕ}
    {μ : Measure (Centers k m q × Mat q m)} {σ : Measure (Centers k m q)}
    [IsFiniteMeasure σ] {M : ℝ≥0∞}

/-- On a measurable piece of the second coordinate, the fiber masses give
the density of the restricted first marginal. -/
private theorem piece_mass_sq_le {κ : Kernel (Centers k m q) (Mat q m)} [IsSFiniteKernel κ]
    (hμ : μ = σ ⊗ₘ κ) {S : Set (Mat q m)} (hS : MeasurableSet S)
    (h : HasDensity (μ.restrict (Prod.snd ⁻¹' S)).fst σ M) :
    (∫⁻ x, (κ x S) ^ 2 ∂σ) ≤ M := by
  obtain ⟨f, hf, hν, hM⟩ := h
  have heq : σ.withDensity (fun x ↦ κ x S) = σ.withDensity f := by
    rw [← hν, hμ]
    ext T hT
    rw [withDensity_apply _ hT, Measure.fst_apply hT,
      Measure.restrict_apply (measurable_fst hT)]
    exact (Measure.compProd_apply_prod (μ := σ) (κ := κ) hT hS).symm
  have hae := (withDensity_eq_iff_of_sigmaFinite (κ.measurable_coe hS).aemeasurable
    hf.aemeasurable).mp heq
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hM
  filter_upwards [hae] with x hx using congrArg (fun t : ℝ≥0∞ ↦ t ^ 2) hx

/-- Disintegrate over the reference law by weighting the conditional probability
by the first marginal density. The same kernel realizes the L² bounds for every
measurable piece of the second coordinate, in particular every ball. -/
theorem HasDensity.disintegrate [IsFiniteMeasure μ] (h : HasDensity μ.fst σ M) :
    ∃ κ : Kernel (Centers k m q) (Mat q m), IsSFiniteKernel κ ∧ μ = σ ⊗ₘ κ ∧
      (∀ᵐ x ∂σ, κ x univ ≠ ∞) ∧ (∫⁻ x, (κ x univ) ^ 2 ∂σ) ≤ M ∧
      ∀ S : Set (Mat q m), MeasurableSet S → ∀ L,
        HasDensity (μ.restrict (Prod.snd ⁻¹' S)).fst σ L →
          (∫⁻ x, (κ x S) ^ 2 ∂σ) ≤ L := by
  have : StandardBorelSpace (Mat q m) :=
    inferInstanceAs (StandardBorelSpace (Fin m → Fin q → ℝ))
  obtain ⟨f, hf, hμ, hM⟩ := h
  -- The marginal is finite even when the given square bound is infinite.
  have hfin : (∫⁻ x, f x ∂σ) ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply f .univ, ← hμ]
    exact measure_ne_top _ _
  let g : Centers k m q → ℝ≥0∞ := fun x ↦ (f x).toNNReal
  have hg : Measurable g := measurable_coe_nnreal_ennreal.comp hf.ennreal_toNNReal
  have hgf : g =ᵐ[σ] f := by
    filter_upwards [ae_lt_top hf hfin] with x hx using ENNReal.coe_toNNReal hx.ne
  let w : Centers k m q → Mat q m → ℝ≥0∞ := fun x _ ↦ g x
  have hw : Measurable (Function.uncurry w) := hg.comp measurable_fst
  let κ := μ.condKernel.withDensity w
  have hκ : IsSFiniteKernel κ :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun _ _ ↦ ENNReal.coe_ne_top)
  have hprod : μ = σ ⊗ₘ κ := by
    calc
      μ = μ.fst ⊗ₘ μ.condKernel := (μ.disintegrate μ.condKernel).symm
      _ = σ.withDensity g ⊗ₘ μ.condKernel := by rw [hμ, withDensity_congr_ae hgf]
      _ = σ ⊗ₘ κ := by
        unfold κ
        rw [Measure.withDensity_compProd hg, Measure.compProd_withDensity hw]
  have hmass (x) : κ x univ = g x := by
    unfold κ
    rw [Kernel.withDensity_apply' _ hw]
    change (∫⁻ _ in univ, g x ∂μ.condKernel x) = _
    rw [setLIntegral_const, measure_univ, mul_one]
  refine ⟨κ, hκ, hprod, ?_, ?_, fun _ hS _ hL ↦ piece_mass_sq_le hprod hS hL⟩
  · exact Eventually.of_forall fun x ↦ (hmass x).trans_ne ENNReal.coe_ne_top
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hM
    filter_upwards [hgf] with x hx using by rw [hmass, hx]

end NullSections.FlatSlice
