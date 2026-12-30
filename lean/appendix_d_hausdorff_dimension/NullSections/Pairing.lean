-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Tails
public import NullSections.Charge

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m : ℕ}

/-- A restriction with a common spatial record through level J. -/
def Cross (P : Chart k m) (S : Set (Sample k m)) (J : ℕ) (L z : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i ≤ J, P.q i x * P.pOut i y ≤ L * side i ^ z

/-- The mollified pairing of the source and tests of one chart. -/
def pairing (Q : Chart k m) (ψ : E m → ℝ) (l : ℕ) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal (mollifyProj ψ (side l) Q.avg a.1 a.2) ∂jointOutputMeasure Q.ξ Q.out

/-- Product of the recomputed numerator masses divided by the original individual mass. -/
def charge (P Q : Chart k m) (l : ℕ) (p : Sample k m) : ℝ≥0∞ :=
  Q.avg (spatialCube l (spatialCell l p.2)) *
    Q.out p.1 (outputCube l (outputCell l (PA p.1 p.2))) /
      P.σ p.1 (spatialCube l (spatialCell l p.2))

/-- Uniform form of the pairing bound on records. The tolerated record loss and the
required depth may depend on the target loss and comparison depth. -/
def PairingBound (R : ClassOf k m) (z a : ℝ) : Prop :=
  ∀ ψ : E m → ℝ, SmoothProbDensity m ψ → (∀ v, ψ (-v) = ψ v) →
  ∀ D : ℕ, 1 ≤ D → ∀ ε : ℝ, 0 < ε →
    ∃ L : ℕ, D ≤ L ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      ∀ P, R n P → ∀ (S : Set (Sample k m)) (hS : MeasurableSet S),
      ENNReal.ofReal (side n ^ η) * P.mass ≤ P.joint S →
      Cross P S (L*n) (side n ^ (-η)) z →
      ∀ l ≤ D*n, pairing (P.cut S hS) ψ l ≤
        ENNReal.ofReal (side n ^ (-ε) * side l ^ (a - m)) * P.joint S

end NullSections
