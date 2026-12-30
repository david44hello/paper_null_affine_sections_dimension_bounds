-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Resolution

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Gaussian evaluation at chart samples and comparison with a projected density -/

variable {k m q : ℕ}

private theorem norm_gaussianWeight_side_le (J : ℕ) (v : E m) :
    ‖gaussianWeight (side J) v‖ ≤ side J ^ (-(m : ℝ)) := by
  have hr := side_pos J
  unfold gaussianWeight
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Integrate the output against the test law and pull it back to the original samples. -/
theorem Chart.gaussian_evaluation (Q : Chart k m) (J : ℕ) :
    Integrable (gaussianAt Q J) Q.joint ∧
    Q.gaussian J = ∫ p, gaussianAt Q J p ∂Q.joint := by
  let P : Sample k m → Tests k m := fun p ↦ (p.1, PA p.1 p.2)
  have hP : Measurable P := measurable_fst.prodMk continuous_PA.measurable
  have hmap : Q.tests = Q.joint.map P :=
    jointOutputMeasure_eq_map_jointSpatialMeasure Q.ξ Q.σ
  let f : Tests k m × Z k m → ℝ := fun p ↦
    gaussianWeight (side J) (p.1.2 - PA p.1.1 p.2)
  have hc : Continuous f := by
    have hw : Continuous (gaussianWeight (m := m) (side J)) := by
      unfold gaussianWeight
      fun_prop
    exact hw.comp ((continuous_snd.comp continuous_fst).sub
      (continuous_PA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  have hi : Integrable f (Q.tests.prod Q.avg) :=
    Integrable.of_bound hc.aestronglyMeasurable (side J ^ (-(m : ℝ)))
      (ae_of_all _ fun _ ↦ norm_gaussianWeight_side_le J _)
  have hi' := hi.integral_prod_left
  rw [hmap] at hi'
  refine ⟨hi'.comp_measurable hP, ?_⟩
  have he : (∫ p, gaussianAt Q J p ∂Q.joint) = ∫ p, f p ∂Q.tests.prod Q.avg := by
    rw [integral_prod _ hi, hmap, integral_map hP.aemeasurable hi'.aestronglyMeasurable]
    rfl
  have h0 (p) : 0 ≤ f p := by
    have hr := side_pos J
    unfold f gaussianWeight
    positivity
  have : ProbabilityTheory.IsSFiniteKernel Q.out := by unfold Chart.out; infer_instance
  rw [he]
  apply (ENNReal.ofReal_eq_ofReal_iff (Q.gaussian_nonneg J) (integral_nonneg h0)).mp
  rw [Q.gaussian_eq, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0),
    lintegral_prod _ hc.measurable.ennreal_ofReal.aemeasurable, Chart.tests,
    lintegral_jointOutputMeasure Q.ξ Q.out hc.measurable.ennreal_ofReal.lintegral_prod_right']
  exact lintegral_congr fun A ↦ gaussian_eq_lintegral Q A (side_pos J)

theorem integrable_gaussianAt (Q : Chart k m) (J : ℕ) :
    Integrable (gaussianAt Q J) Q.joint :=
  (Q.gaussian_evaluation J).1

theorem Chart.gaussian_eq_integral_gaussianAt (Q : Chart k m) (J : ℕ) :
    Q.gaussian J = ∫ p, gaussianAt Q J p ∂Q.joint :=
  (Q.gaussian_evaluation J).2

/-- Only the discarded measure incurs the uniform bound on the integrand. -/
private theorem integral_le_add_lost_mass {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] (hν : ν ≤ μ)
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ u, ‖f u‖ ≤ C) :
    (∫ u, f u ∂μ) ≤ (∫ u, f u ∂ν) + C * ((μ univ).toReal - (ν univ).toReal) := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
  have hlost : Integrable f (μ - ν) := hi.mono_measure Measure.sub_le
  have hsplit := integral_add_measure hlost (hi.mono_measure hν)
  rw [Measure.sub_add_cancel_of_le hν, add_comm] at hsplit
  have hmass : (μ - ν).real univ = (μ univ).toReal - (ν univ).toReal := by
    apply eq_sub_iff_add_eq.mpr
    change (μ - ν).real univ + ν.real univ = μ.real univ
    rw [← measureReal_add_apply, Measure.sub_add_cancel_of_le hν]
  rw [hsplit, ← hmass]
  refine add_le_add le_rfl ?_
  exact (le_abs_self _).trans (norm_integral_le_of_norm_le_const (ae_of_all _ hb))

/-- The retained measure contributes its first marginal convolved with the Gaussian.
The remaining mass contributes at most the height of the Gaussian per unit mass. -/
theorem gaussianAt_le_of_dominated (Q : Chart k m) (J : ℕ) (A : Mat k m) (x : Z k m)
    {τ : Z k m → E q} (hτ : Measurable τ)
    {ν : Measure (E m × E q)} (hν : ν ≤ projectedSource Q A τ)
    {ρ : E m → ℝ≥0} (hρ : Continuous ρ)
    (hmap : ν.map Prod.fst = volume.withDensity (fun y ↦ (ρ y : ℝ≥0∞))) :
    gaussianAt Q J (A, x) ≤
      (∫ u, gaussianWeight (side J) (PA A x - u) * (ρ u : ℝ)) +
      side J ^ (-(m : ℝ)) * (((projectedSource Q A τ) univ).toReal - (ν univ).toReal) := by
  let μ := projectedSource Q A τ
  have : IsFiniteMeasure μ := by unfold μ projectedSource; infer_instance
  let g : E m → ℝ := fun u ↦ gaussianWeight (side J) (PA A x - u)
  have hg : Continuous g := by unfold g gaussianWeight; fun_prop
  let f : E m × E q → ℝ := fun u ↦ g u.1
  have hf : Continuous f := hg.comp continuous_fst
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have horig : gaussianAt Q J (A, x) = ∫ u, f u ∂μ := by
    unfold μ projectedSource
    rw [integral_map (hPA.prodMk hτ).aemeasurable hf.aestronglyMeasurable]
    rfl
  have hret : (∫ u, f u ∂ν) = ∫ u, g u * (ρ u : ℝ) := by
    change (∫ u, g (Prod.fst u) ∂ν) = _
    rw [← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable, hmap,
      integral_withDensity_eq_integral_smul hρ.measurable g]
    exact integral_congr_ae (ae_of_all _ fun u ↦ mul_comm (ρ u : ℝ) (g u))
  rw [horig, ← hret]
  exact integral_le_add_lost_mass (μ := μ) hν hf.measurable
    (fun _ ↦ norm_gaussianWeight_side_le J _)

end NullSections
