-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.SliceCore
import all NullSections.ProjectFlag

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.FlatSlice

open FlagShear

variable {k m q : ℕ}

attribute [local instance] matrixLaw_isFinite

private local instance sfinite_matrixVolume (k m : ℕ) : SFinite (matrixVolume k m) := by
  unfold matrixVolume
  infer_instance

private theorem measurable_sub_mul :
    Measurable (fun p : Mat k q × Mat k m × Mat q m ↦ p.2.1 - p.2.2 * p.1) :=
  (measurable_fst.comp measurable_graphShear).comp measurable_swap

variable (ξ : Measure (Mat k m)) (ρ : Measure (Mat q m))
  [IsFiniteMeasure ξ] [IsFiniteMeasure ρ]

/-- Measurability in the parameter permits the use of almost-everywhere
finiteness of the Fourier square. -/
private theorem measurable_proj_fourier (hcont : Continuous (flat (k := k) (m := m))) :
    Measurable (fun C ↦ flagFourierSquare (proj ξ ρ C)) := by
  let P := fun (C : Mat k q) (p : Mat k m × Mat q m) ↦ flat (p.1 - p.2 * C)
  let F := fun z : E (m*k) × E (m*k) ↦ Complex.exp ((inner ℝ z.1 z.2 : ℂ) * Complex.I)
  have hP : Measurable (Function.uncurry P) := hcont.measurable.comp measurable_sub_mul
  have hF : Measurable F := (show Continuous F by unfold F; fun_prop).measurable
  have hφ : Measurable (fun z : Mat k q × E (m*k) ↦ charFun (proj ξ ρ z.1) z.2) := by
    have he (z : Mat k q × E (m*k)) :
        charFun (proj ξ ρ z.1) z.2 = ∫ p, F (P z.1 p, z.2) ∂ξ.prod ρ := by
      have hp : Measurable (P z.1) := hP.comp measurable_prodMk_left
      have hf : Measurable (fun x ↦ F (x, z.2)) := hF.comp measurable_prodMk_right
      change (∫ x, F (x, z.2) ∂(ξ.prod ρ).map (P z.1)) = _
      exact integral_map hp.aemeasurable hf.aestronglyMeasurable
    simp_rw [he]
    have hi : Measurable (fun u : (Mat k q × E (m*k)) × Mat k m × Mat q m ↦
        F (P u.1.1 u.2, u.1.2)) :=
      hF.comp ((hP.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst))
    exact (hi.stronglyMeasurable.integral_prod_right' (ν := ξ.prod ρ)).measurable
  exact (hφ.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right' (ν := volume)

private def projDensity (p : Centers k m q) : ℝ≥0∞ :=
  ENNReal.ofReal (flagDensityFin (proj ξ ρ p.2) (flat p.1))

private theorem measurable_projDensity (hcont : Continuous (flat (k := k) (m := m))) :
    Measurable (projDensity ξ ρ) := by
  have hm := measurable_density_map (ξ.prod ρ)
    (fun (C : Mat k q) p ↦ flat (p.1 - p.2 * C)) (hcont.measurable.comp measurable_sub_mul)
  exact (hm.comp (measurable_snd.prodMk (hcont.measurable.comp measurable_fst))).ennreal_ofReal

/-- Pull the projected density and its square integral back to matrix coordinates. -/
private theorem projected_density
    (hflat : MeasurePreserving (flat (k := k) (m := m)) (matrixVolume k m) volume)
    (hemb : MeasurableEmbedding (flat (k := k) (m := m)))
    (C : Mat k q) (hC : flagFourierSquare (proj ξ ρ C) ≠ ∞) :
    (ξ.prod ρ).map (fun p : Mat k m × Mat q m ↦ p.1 - p.2 * C) =
      (matrixVolume k m).withDensity (fun A ↦ projDensity ξ ρ (A, C)) ∧
    (∫⁻ A, projDensity ξ ρ (A, C) ^ 2 ∂matrixVolume k m) ≤
      flagDensityFactor (m*k) * flagFourierSquare (proj ξ ρ C) := by
  have : IsFiniteMeasure (proj ξ ρ C) := by unfold proj; infer_instance
  obtain ⟨he, hs⟩ := densityFin_of_fourier (proj ξ ρ C) hC
  have hm := (measurable_flagDensityFin (proj ξ ρ C)).ennreal_ofReal
  refine ⟨?_, (hflat.lintegral_comp (hm.pow_const 2)).le.trans hs⟩
  have hp : Measurable (fun p : Mat k m × Mat q m ↦ p.1 - p.2 * C) :=
    measurable_sub_mul.comp measurable_prodMk_left
  apply hemb.map_injective
  rw [Measure.map_map hflat.measurable hp]
  refine he.trans ?_
  ext T hT
  rw [Measure.map_apply hflat.measurable hT, withDensity_apply _ hT,
    withDensity_apply _ (hflat.measurable hT)]
  exact (hflat.setLIntegral_comp_preimage hT hm).symm

/-- Integrate the fixed-parameter identities before restricting the projected
matrix. The auxiliary law may have unbounded support. -/
private theorem joint_density_uncut
    (hflat : MeasurePreserving (flat (k := k) (m := m)) (matrixVolume k m) volume)
    (hemb : MeasurableEmbedding (flat (k := k) (m := m)))
    (hcont : Continuous (flat (k := k) (m := m))) {M : ℝ≥0∞}
    (h : (∫⁻ C, flagFourierSquare (proj ξ ρ C) ∂matrixLaw k q (1/2)) ≤ M)
    (hM : M ≠ ∞) :
    HasDensity (joint ξ ρ).fst ((matrixVolume k m).prod (matrixLaw k q (1/2)))
      (flagDensityFactor (m*k) * M) := by
  have hd := measurable_projDensity ξ ρ hcont
  have hfin := ae_lt_top (measurable_proj_fourier ξ ρ hcont) (ne_top_of_le_ne_top hM h)
  have hae := hfin.mono fun C hC ↦ projected_density ξ ρ hflat hemb C hC.ne
  refine ⟨projDensity ξ ρ, hd, ?_, ?_⟩
  · have hj : Measurable (fun p : (Mat k m × Mat q m) × Mat k q ↦
        ((p.1.1 - p.1.2 * p.2, p.2), p.1.2)) :=
      (measurable_center.comp measurable_graphShear).prodMk (measurable_snd.comp measurable_fst)
    ext T hT
    rw [Measure.fst_apply hT, joint, Measure.map_apply hj (measurable_fst hT),
      Measure.prod_apply_symm (hj (measurable_fst hT)), withDensity_apply _ hT,
      ← lintegral_indicator hT, lintegral_prod_symm' _ (hd.indicator hT)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with C hC
    let S := (fun A ↦ (A, C)) ⁻¹' T
    have hS : MeasurableSet S := measurable_prodMk_right hT
    have hp : Measurable (fun p : Mat k m × Mat q m ↦ p.1 - p.2 * C) :=
      measurable_sub_mul.comp measurable_prodMk_left
    have he := congrArg (fun μ : Measure (Mat k m) ↦ μ S) hC.1
    rw [Measure.map_apply hp hS, withDensity_apply _ hS, ← lintegral_indicator hS] at he
    exact he
  · rw [lintegral_prod_symm' _ (hd.pow_const 2)]
    calc
      _ ≤ ∫⁻ C, flagDensityFactor (m*k) * flagFourierSquare (proj ξ ρ C)
          ∂matrixLaw k q (1/2) := by
        apply lintegral_mono_ae
        filter_upwards [hae] with C hC using hC.2
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (flagDensityFactor_ne_top _)]
        exact mul_le_mul_right h _

/-- The center law is cut down to the actual parameter box by an indicator.
The restriction on the projected matrix can only decrease the square integral. -/
theorem joint_hasDensity_of_fourier {B : ℝ} (hB : 1 ≤ B)
    (hflat : MeasurePreserving (flat (k := k) (m := m)) (matrixVolume k m) volume)
    (hemb : MeasurableEmbedding (flat (k := k) (m := m)))
    (hcont : Continuous (flat (k := k) (m := m))) {M : ℝ≥0∞}
    (h : (∫⁻ C, flagFourierSquare (proj ξ ρ C) ∂matrixLaw k q (1/2)) ≤ M)
    (hM : M ≠ ∞) :
    HasDensity ((joint ξ ρ).fst.restrict (matBox k m B ×ˢ matBox k q B))
      (centerLaw k m q B) (flagDensityFactor (m*k) * M) := by
  obtain ⟨f, hf, he, hs⟩ := joint_density_uncut ξ ρ hflat hemb hcont h hM
  let S : Set (Centers k m q) := univ ×ˢ matBox k q (1/2)
  have hS : MeasurableSet S :=
    MeasurableSet.univ.prod (SliceEnergy.compact_matBox _ _ _).measurableSet
  have hT : MeasurableSet (matBox k m B ×ˢ matBox k q B) :=
    (SliceEnergy.compact_matBox _ _ _).measurableSet.prod
      (SliceEnergy.compact_matBox _ _ _).measurableSet
  have hsub : matBox k q (1/2) ⊆ matBox k q B :=
    fun _ hC i j ↦ (hC i j).trans (by linarith)
  have hr : (centerLaw k m q B).restrict S =
      ((matrixVolume k m).prod (matrixLaw k q (1/2))).restrict
        (matBox k m B ×ˢ matBox k q B) := by
    have hc : (matrixLaw k q B).restrict (matBox k q (1/2)) = matrixLaw k q (1/2) :=
      Measure.restrict_restrict_of_subset hsub
    have hd : (matrixLaw k q (1/2)).restrict (matBox k q B) = matrixLaw k q (1/2) := by
      rw [matrixLaw, Measure.restrict_restrict (SliceEnergy.compact_matBox k q B).measurableSet,
        inter_eq_self_of_subset_right hsub]
    unfold centerLaw S
    rw [← Measure.prod_restrict, Measure.restrict_univ, hc, ← Measure.prod_restrict, hd]
    rfl
  refine ⟨S.indicator f, hf.indicator hS, ?_, ?_⟩
  · rw [he, restrict_withDensity hT, withDensity_indicator hS, hr]
  · have hp : (fun p ↦ S.indicator f p ^ 2) = S.indicator (fun p ↦ f p ^ 2) := by
      funext p
      by_cases hmem : p ∈ S <;> simp [hmem]
    rw [hp, lintegral_indicator hS, hr]
    exact (setLIntegral_le_lintegral _ _).trans hs

end NullSections.FlatSlice
