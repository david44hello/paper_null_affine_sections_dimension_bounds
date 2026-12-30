-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.MatrixSplit
public import NullSections.Size

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- Pass from joint almost-everywhere validity to almost every spatial section,
using a measurable null cover of the exceptional samples. -/
private theorem ae_sections {k m : ℕ} {P : Chart k m} {f : Sample k m → Prop}
    (h : ∀ᵐ p ∂P.joint, f p) : ∀ᵐ A ∂P.ξ, ∀ᵐ x ∂P.σ A, f (A, x) := by
  obtain ⟨S, hsub, hS, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  rw [Chart.joint, jointSpatialMeasure_apply P.ξ P.σ hS] at hnull
  have hm : Measurable (fun A ↦ P.σ A (Prod.mk A ⁻¹' S)) := by
    have hmass : Measurable (fun A ↦ ((P.σ A).restrict (Prod.mk A ⁻¹' S)) univ) :=
      (restrictSpatialKernel P.σ S hS).measurable_coe MeasurableSet.univ
    simpa only [Measure.restrict_apply_univ] using hmass
  filter_upwards [(lintegral_eq_zero_iff hm).mp hnull] with A hA
  rw [ae_iff]
  exact measure_mono_null (fun x hx ↦ hsub (a := (A, x)) hx) hA

/-- The chart bounds and null sections hold for almost every matrix under full
Lebesgue volume when the spatial kernel is zero outside the chart. -/
theorem good_matrix {m k j : ℕ} {P : Chart k m} {d s B M : ℝ}
    (hv : P.Valid j s B M) (hξ : P.ξ = matrixLaw k m B)
    (hz : ∀ A ∉ matBox k m B, P.σ A = 0)
    (ho : ∀ᵐ A ∂P.ξ, AllScaleBallBound (P.out A) ((m : ℝ) - loss k d) M)
    (hM : 0 < M) :
    ∀ᵐ A ∂matrixVolume k m, P.σ A P.Kᶜ = 0 ∧ P.σ A univ ≤ ENNReal.ofReal M ∧
      AllScaleBallBound (P.out A) ((m : ℝ) - loss k d) M ∧
      (∀ᵐ x ∂P.σ A, Measure.hausdorffMeasure (j : ℝ≥0) (fiber P.K (A, x)) = 0) := by
  have h := hv.onK.and (hv.bounded.and (ho.and (ae_sections hv.zero)))
  rw [hξ, matrixLaw, ae_restrict_iff' (measurableSet_matBox k m B)] at h
  filter_upwards [h] with A hA
  by_cases hbox : A ∈ matBox k m B
  · exact hA hbox
  · have hout : P.out A = 0 := by
      change (P.σ A).map (PA A) = 0
      simp [hz A hbox]
    rw [hout, hz A hbox]
    exact ⟨rfl, (ENNReal.ofReal_pos.mpr hM).le, fun _ _ _ _ ↦ zero_le, ae_iff.mpr rfl⟩

/-- Transfer an arbitrary almost-everywhere property to column replacements
by first transferring the complement of a measurable null cover. -/
theorem replace_ae {k m l : ℕ} (hl : l ≤ k) (U : Ortho k) {f : Mat k m → Prop}
    (h : ∀ᵐ A ∂matrixVolume k m, f A) :
    ∀ᵐ A ∂matrixVolume k m, ∀ᵐ C ∂matrixVolume l m, f (replaceColumns A U C) := by
  obtain ⟨S, hsub, hS, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hgood : Sᶜ ∈ ae (matrixVolume k m) :=
    mem_ae_iff.mpr (by rwa [compl_compl])
  filter_upwards [(replace_ae_iff hl U (f := fun A ↦ A ∈ Sᶜ) hS.compl).mpr hgood] with A hA
  filter_upwards [hA] with C hC
  by_contra hbad
  exact hC (hsub hbad)

end NullSections
