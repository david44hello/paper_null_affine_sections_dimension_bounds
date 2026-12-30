-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Haar

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory
variable {m k : ℕ}

namespace Chart

/-- Restriction of a chart to a measurable set of samples. The compact set and the direction law
do not change. The individual measures are restricted, and the average and the output measures are
formed anew from them. -/
def cut (P : Chart k m) (S : Set (Sample k m)) (hS : MeasurableSet S) : Chart k m where
  K := P.K
  ξ := P.ξ
  σ := restrictSpatialKernel P.σ S hS
  finiteLaw := P.finiteLaw
  finiteKernel := by
    obtain ⟨C, hc, h⟩ := P.finiteKernel.exists_univ_le
    exact ⟨C, hc, fun A ↦ (Measure.restrict_le_self univ).trans (h A)⟩

/-- The product of the two sampled cell masses has lower exponent at least a at almost every
sample: for every z < a it is at most side n ^ z at all large levels n. -/
def Exponent (P : Chart k m) (a : ℝ) : Prop :=
  ∀ᵐ p ∂P.joint, ∀ z : ℝ, z < a → ∀ᶠ n in atTop, P.product n p ≤ side n ^ z

end Chart

/-- The bound max(m+j, (m+H)/2), where H stands for the Hausdorff dimension of K. -/
def pointBound (m j : ℕ) (H : ℝ) : ℝ := max (m + (j : ℝ)) ((m + H) / 2)

end NullSections
