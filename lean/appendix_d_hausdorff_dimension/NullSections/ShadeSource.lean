-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.FullGain

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

namespace Shading

open Tube

theorem SeparatedTubes.input (h : SeparatedTubes) : Input := by
  intro β hβ
  obtain ⟨η,δ,c,hη,hδ,hc,h⟩ := h β hβ
  exact ⟨η,δ,c,hη,hδ,hc,fun t ht hd ht₁ S hS V _ ↦ h t ht hd ht₁ S hS V slopeDir⟩

/-- Bad-direction estimate at every sufficiently small radius. Extraction
of the separated family and the density test are independent of the choice
of the loss parameter. -/
def LevelBound (β κ δ D : ℝ) : Prop :=
  ∀ t M : ℝ, 0 < t → t ≤ δ → t ≤ 1 → 0 < M → ∀ f : E 3 → ℝ≥0∞, Measurable f →
    (∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal M) →
    matrixLaw 1 2 1 {v | ENNReal.ofReal (2*M*t^κ) < maximal (cylinder t) f (slopeDir v)} ≤
      ENNReal.ofReal (D * t ^ (-β)) * volume {y | ENNReal.ofReal (M*t^κ) ≤ f y}

theorem Input.level_of_net (h : Input) {r : ℝ} (hr : 0 < r)
    (hnet : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ S : Set (Mat 1 2),
      ∃ V : Finset (Mat 1 2), (∀ v ∈ V, v ∈ matBox 1 2 1) ∧ (∀ v ∈ V, v ∈ S) ∧
        (∀ v ∈ V, ∀ w ∈ V, v ≠ w → separated t v w) ∧
        matrixLaw 1 2 1 S ≤ ENNReal.ofReal (C * V.card * t ^ 2))
    (hdense : ∀ {t M b : ℝ}, 0 < t → 0 < M → 0 < b → ∀ (ω : Direction 3) (f : E 3 → ℝ≥0∞),
      Measurable f → (∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal M) →
      ENNReal.ofReal (2*M*b) < maximal (cylinder t) f ω →
      ∃ x : E 3, ENNReal.ofReal b * volume (cylinder t ω) ≤
        volume ({y | ENNReal.ofReal (M*b) ≤ f y} ∩ translate x (cylinder t ω))) :
    ∃ β κ δ D : ℝ, 0 < κ ∧ 0 < δ ∧ 0 < D ∧ β + 3*κ ≤ r ∧ LevelBound β κ δ D := by
  obtain ⟨C,hC,hN⟩ := hnet
  let β := r/2
  obtain ⟨η,δ,c,hη,hδ,hc,htubes⟩ := h β (half_pos hr)
  let κ := min η (r/6)
  have hκ : 0 < κ := lt_min hη (by positivity)
  refine ⟨β,κ,δ,C/c,hκ,hδ,by positivity,?_,?_⟩
  · unfold β κ
    linarith [min_le_right η (r/6)]
  intro t M ht hδ' ht₁ hM f hf hbound
  let S := {v | ENNReal.ofReal (2*M*t^κ) < maximal (cylinder t) f (slopeDir v)}
  let T := {y | ENNReal.ofReal (M*t^κ) ≤ f y}
  have hT : MeasurableSet T := measurableSet_le measurable_const hf
  obtain ⟨V,hV,hS,hsep,hvol⟩ := hN t ht ht₁ S
  have htube := htubes t ht hδ' ht₁ T hT V hV hsep
  have hv : ENNReal.ofReal (c * t ^ β * V.card * t ^ 2) ≤ volume T := by
    refine htube fun v hv ↦ ?_
    obtain ⟨x,hx⟩ := hdense ht hM (Real.rpow_pos_of_pos ht κ) _ f hf hbound (hS v hv)
    refine ⟨x, le_trans ?_ hx⟩
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (min_le_left η (r/6)))) _
  refine hvol.trans (le_trans ?_ (mul_le_mul_right hv _))
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg ht.le]
  apply le_of_eq
  congr 1
  have he := Real.rpow_pos_of_pos ht β
  field_simp

end Shading

end NullSections
