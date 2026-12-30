-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.TailGain

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-! The first three definitions are named statements that are proved in other files.
Selection is proved in SelectFamily.lean and ProductInput in ProductExponent.lean, both from
ComparisonInput. Transverse is proved in TransverseStep.lean without a cited result. -/

/-- Selection in a bounded chart, Section 2. If m + d is not a bound for sections of zero
j-measure, there is a nonzero family with the three ball exponents of Section 2. Proved from
ComparisonInput in SelectFamily.lean, theorem selection. -/
def Selection : Prop :=
  ∀ (m k j : ℕ) (d : ℝ), 1 ≤ m → 3 ≤ k → 1 ≤ j → (j:ℝ) ≤ d → d < (k:ℝ)/2 →
    ¬Bound m k j (m+d) → ∃ P : Chart k m, Family P j d

/-- Proposition 2.1 with a number U that bounds the sections by (k-1)-planes for every compact
set. Proved in TransverseStep.lean, theorem transverse. -/
def Transverse : Prop :=
  ∀ (m k j b : ℕ) (d U H : ℝ) (P : Chart k m), 1 ≤ m → 3 ≤ k → 1 ≤ j →
    (j:ℝ) ≤ d → d < (k:ℝ)/2 → 1 ≤ b → ∀ hb : b < k, Family P j d →
    (m:ℝ)+d ≤ U → Bound (m+1) (k-1) (max 1 (j-1)) U → Tube P hb.le H →
    min ((m:ℝ)+d) ((m:ℝ)+b) + 2*((m:ℝ)+d-U) ≤ H

/-- Proposition 2.1 of the companion A Hausdorff dimension bound for points on null affine
sections, for one fixed chart with Lebesgue matrix measure. Proved from ComparisonInput in
ProductExponent.lean, theorem product_of_comparison. -/
def ProductInput : Prop :=
  ∀ (m k j : ℕ) (s B M : ℝ) (P : Chart k m), 1 ≤ m → 1 ≤ j → j < k →
    (m:ℝ)+j < s → s < (m:ℝ)+k → 0 < B → 0 < M →
    P.Valid j s B M → P.ξ = matrixLaw k m B → P.Exponent (2*s)

variable {k m : ℕ}

/-- The law of the draws is a finite measure. -/
instance (P : Chart k m) : IsFiniteMeasure (draws P) := by unfold draws; infer_instance

end NullSections
