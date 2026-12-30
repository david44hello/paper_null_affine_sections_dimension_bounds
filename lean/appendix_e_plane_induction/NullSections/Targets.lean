-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Defs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m : ℕ}

/-- Theorem 1.1 of the companion A Hausdorff dimension bound for points on null affine sections,
as a statement about one set K. The measure on Gr is the pushforward of Haar probability. It is
proved from ComparisonInput within the proof of half_bound in ProductExponent.lean. -/
def PointEstimate (K : Set (E (m+k))) (j : ℕ) : Prop :=
  ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
    dimH (nullSet K j V) ≤ ENNReal.ofReal (pointBound m j (dimH K).toReal)

/-- The direction law has a bounded density with respect to the matrix law of the box. -/
def BoundedDensity (P : Chart k m) (B : ℝ) : Prop :=
  ∃ c : ℝ≥0, P.ξ ≤ (c : ℝ≥0∞) • matrixLaw k m B

namespace Labels
variable {d : ℕ}

end Labels

end NullSections
