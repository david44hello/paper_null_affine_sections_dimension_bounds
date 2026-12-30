-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Pairing

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m : ℕ}

/-- The mollified pairing of a chart decays like some positive power of the side, for every even
smooth compactly supported probability density. The power can depend on the density.
FlagLimit.lean, theorem deep_of_flag_limits, gives conditions for it. -/
def DeepEstimate (P : Chart k m) : Prop :=
  ∀ ψ : E m → ℝ, SmoothProbDensity m ψ → (∀ v, ψ (-v) = ψ v) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, pairing P ψ n ≤ ENNReal.ofReal (side n ^ c)

/-- The pairing is finite at every level and does not increase when the chart is restricted to a
measurable set of samples. Proved in Domination.lean, theorem pairing_domination. -/
def PairingDomination (P : Chart k m) : Prop :=
  ∀ ψ : E m → ℝ, SmoothProbDensity m ψ → ∀ n : ℕ,
    pairing P ψ n ≠ ∞ ∧ (∀ S : Set (Sample k m), ∀ hS : MeasurableSet S,
      pairing (P.cut S hS) ψ n ≤ pairing P ψ n)

end NullSections
