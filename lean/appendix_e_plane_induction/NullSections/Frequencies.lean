-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Flag

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m q : ℕ}

/-- Disjoint frequency annuli with the unit ball at level zero. -/
def shell (m i : ℕ) : Set (E m) :=
  {ξ | ‖ξ‖ ≤ (2:ℝ)^i ∧ (i = 0 ∨ (2:ℝ)^(i-1) < ‖ξ‖)}

/-- Absolute value of the Fourier transform of a measure at the frequency ξ, with phase 2π. -/
def magnitude (μ : Measure (E m)) (ξ : E m) : ℝ≥0∞ :=
  ENNReal.ofReal ‖charFun μ ((2*Real.pi) • ξ)‖

/-- Integral over the i-th annulus of the product of the two transforms in absolute value. -/
def freqProduct (μ ν : Measure (E m)) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ ξ in shell m i, magnitude μ ξ * magnitude ν ξ

/-- Integral over the i-th annulus of the squared absolute value of the transform. -/
def freqSquare (μ : Measure (E m)) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ ξ in shell m i, (magnitude μ ξ)^2

/-- The smaller of one and the i-th frequency radius times the side at level n. -/
def taper (n i : ℕ) := min 1 (side n * (2:ℝ)^i)

/-- The double integral of the mollifier at level n over the difference u - v, for u in ν and v in
μ. -/
def smoothPair (μ ν : Measure (E m)) (ψ : E m → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ u, ∫⁻ v, ENNReal.ofReal (dilate m ψ (side n) (u-v)) ∂μ ∂ν

/-- Integrated square bounds on each annulus: exponent g for the outputs of the truncated average,
uniformly in the truncation height, and exponent -h for the individual output measures. -/
def FlagEnergy (P : Chart k m) (T : FlagLaws k m q) (g h : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ M i : ℕ,
    (∫⁻ A, ∫⁻ U, freqSquare ((T M A U).map Prod.fst) i ∂frameLaw k ∂P.ξ)
      ≤ ENNReal.ofReal (C * side i ^ g) ∧
    (∫⁻ A, freqSquare (P.out A) i ∂P.ξ) ≤ ENNReal.ofReal (C * side i ^ (-h))

end NullSections
