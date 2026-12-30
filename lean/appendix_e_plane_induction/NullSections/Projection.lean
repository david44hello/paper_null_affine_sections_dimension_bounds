-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Hypotheses
public import NullSections.Rates
public import NullSections.Library

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m j : ℕ} {P : Chart k m} {d : ℝ}

/-- A property of almost every sample holds for the sample of almost every draw. -/
theorem lift_draw {A : Sample k m → Prop} (h : ∀ᵐ x ∂P.joint, A x) :
    ∀ᵐ ω ∂draws P, A ω.1 := by
  exact ae_of_ae_map measurable_fst.aemeasurable
    (Measure.quasiMeasurePreserving_fst.absolutelyContinuous.ae_le h)

end NullSections
