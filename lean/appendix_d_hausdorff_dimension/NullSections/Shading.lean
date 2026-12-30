-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SlopeSphere
public import NullSections.PlaneGrid
public import NullSections.Density

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace Shading

open Tube
/-- Separation of unoriented directions, measured by chords. -/
def separated (t : ℝ) (v w : Mat 1 2) : Prop :=
  t ≤ dist (slopeDir v : E 3) (slopeDir w : E 3) ∧
  t ≤ dist (slopeDir v : E 3) (-(slopeDir w : E 3))

/-- Direction-separated form of Guth, Wang and Zahl, Theorem 1.1 and Remark 1.2.
Each shading is the intersection with the same measurable set. We keep a
constant in the conclusion to allow for the volume of a unit cylinder. -/
def Input : Prop :=
  ∀ β : ℝ, 0 < β → ∃ η δ c : ℝ, 0 < η ∧ 0 < δ ∧ 0 < c ∧
    ∀ t : ℝ, 0 < t → t ≤ δ → t ≤ 1 → ∀ (S : Set (E 3)), MeasurableSet S →
    ∀ V : Finset (Mat 1 2), (∀ v ∈ V, v ∈ matBox 1 2 1) →
    (∀ v ∈ V, ∀ w ∈ V, v ≠ w → separated t v w) →
    (∀ v ∈ V, ∃ x : E 3,
      ENNReal.ofReal (t ^ η) * volume (cylinder t (slopeDir v)) ≤
        volume (S ∩ translate x (cylinder t (slopeDir v)))) →
    ENNReal.ofReal (c * t ^ β * V.card * t ^ 2) ≤ volume S

/-- The slope estimate of the mean cylinder average needed for the first
moment argument. The exponent is independent of the amplitude and mass. -/
def Mean (m : ℕ) (r κ : ℝ) : Prop :=
  ∀ B U : ℝ, 0 < B → 0 ≤ U →
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y),
      μ univ ≤ ENNReal.ofReal U →
      ∀ (K M t : ℝ), 1 ≤ K → 1 ≤ M → 0 < t → t ≤ 1 →
      ∀ F : Y → E (m + 1) → ℝ≥0∞, (∀ᵐ a ∂μ, Measurable (F a)) →
        (∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal (B * (K * M))) →
        (∫⁻ a, ∫⁻ x, F a x ^ 2 ∂volume ∂μ) ≤ ENNReal.ofReal (K * t ^ r) →
        (∫⁻ a, ∫⁻ v, maximal (cylinder t) (F a) (slopeDir v) ∂matrixLaw 1 m 1 ∂μ) ≤
          ENNReal.ofReal (C * (K * M * t ^ κ))

end Shading

end NullSections
