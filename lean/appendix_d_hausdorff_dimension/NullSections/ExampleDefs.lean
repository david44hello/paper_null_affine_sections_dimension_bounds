-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Geometry

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.Example

abbrev Space := E 5
abbrev CompactSets := TopologicalSpace.NonemptyCompacts Space

/-- Strict separation permits moving each witness a little. -/
def Spaced {d : ℕ} (r : ℝ) (f : Fin d → Space) : Prop :=
  ∀ i j, i ≠ j → r < dist (f i) (f j)

/-- A uniform upper box bound at exponent s on a bounded set. -/
def BoxBound (S : Set Space) (s : ℝ) : Prop :=
  ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ (d : ℕ) (f : Fin d → Space),
    (∀ i, f i ∈ S) → Spaced r f → (d : ℝ) * r ^ s ≤ C

/-- The countable-cover definition of packing dimension. Use bounded closed
pieces and upper box dimension measured by separated points. -/
def packingDim (S : Set Space) : ℝ≥0∞ :=
  ⨅ s : ℝ≥0, ⨅ (_ : ∃ U : ℕ → Set Space, S ⊆ ⋃ i, U i ∧
    ∀ i, IsCompact (U i) ∧ BoxBound (U i) (s : ℝ)), (s : ℝ≥0∞)

def localRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def power (n : ℕ) : ℝ := 5 - localRadius n

/-- A large finite packing near every point, at some positive small scale. -/
def Crowded (K : Set Space) (n : ℕ) : Prop :=
  ∀ x ∈ K, ∃ (r : ℝ) (d : ℕ) (f : Fin d → Space), 0 < r ∧ r ≤ 1 ∧
    (∀ i, f i ∈ K ∩ Metric.ball x (localRadius n)) ∧ Spaced r f ∧
    (n : ℝ) < (d : ℝ) * r ^ power n

/-- A finite packing in a ball about the origin, with room for perturbation. -/
def GridSupply : Prop :=
  ∀ (n : ℕ) (δ : ℝ), 0 < δ →
    ∃ (r : ℝ) (d : ℕ) (f : Fin d → Space), 0 < r ∧ r ≤ 1 ∧
      (∀ i, ‖f i‖ < δ) ∧ Spaced (3*r) f ∧ (n : ℝ) < (d : ℝ) * r ^ power n

end NullSections.Example
