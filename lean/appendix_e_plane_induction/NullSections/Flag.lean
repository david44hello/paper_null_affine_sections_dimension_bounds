-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Disintegration
public import NullSections.Domination

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m q : ℕ}

/-- A flag projection in graph coordinates, with its output in the first block. -/
def flagMap (hq : q ≤ k) (A : Mat k m) (U : Ortho k) (x : Z k m) : E m × E q :=
  (PA A x, coords hq U x.1)

/-- A measure on the flag coordinates for every truncation height, matrix and frame. -/
abbrev FlagLaws (k m q : ℕ) := ℕ → Mat k m → Ortho k → Measure (E m × E q)

/-- The integral against τ of the mollifier centred at the output u, evaluated in the first flag
coordinate. -/
def flagValue (ψ : E m → ℝ) (n : ℕ) (u : E m) (τ : Measure (E m × E q)) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (dilate m ψ (side n) (u-y.1)) ∂τ

/-- The flag value at the sampled output, for truncation height M and level n, integrated over all
draws. -/
def flagPair (P : Chart k m) (T : FlagLaws k m q) (ψ : E m → ℝ) (M n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, flagValue ψ n (PA ω.1.1 ω.1.2) (T M ω.1.1 ω.2) ∂draws P

/-- A family of measures on the flag coordinates that is measurable in the matrix and the frame.
At almost every draw the measure at height M has density at most M on the projected compact set,
the measures increase with M, and their supremum is the projected average. -/
structure Truncations (P : Chart k m) (hq : q ≤ k) (T : FlagLaws k m q) : Prop where
  measurable : ∀ M, Measurable fun x : Mat k m × Ortho k => T M x.1 x.2
  dominated : ∀ᵐ ω ∂draws P, ∀ M, T M ω.1.1 ω.2 ≤
    (M:ℝ≥0∞) • (volume.prod volume).restrict (flagMap hq ω.1.1 ω.2 '' P.K)
  monotone : ∀ᵐ ω ∂draws P, Monotone (fun M => T M ω.1.1 ω.2)
  full : ∀ᵐ ω ∂draws P, (⨆ M, T M ω.1.1 ω.2) = P.avg.map (flagMap hq ω.1.1 ω.2)

/-- The integrated truncations at consecutive levels differ by at most a power of the side,
uniformly in the truncation height. It follows from FlagEnergy by EnergyModulus in Trace.lean. -/
def FlagModulus (P : Chart k m) (T : FlagLaws k m q) : Prop :=
  ∀ ψ : E m → ℝ, SmoothProbDensity m ψ → (∀ v, ψ (-v) = ψ v) →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ M n : ℕ,
    |(flagPair P T ψ M (n+1)).toReal - (flagPair P T ψ M n).toReal| ≤ C * side n ^ c

end NullSections
