-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Defs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m : ℕ}

/-- Theorem 1.1. The measure on Gr is the pushforward of Haar probability. -/
def PointEstimate (K : Set (E (m+k))) (j : ℕ) : Prop :=
  ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
    dimH (nullSet K j V) ≤ ENNReal.ofReal (pointBound m j (dimH K).toReal)

/-- Theorem 1.2. The metric is induced by the operator norm on orthogonal projections. -/
def DirectionEstimate (K : Set (E (m+k))) (j : ℕ) : Prop :=
  ∀ b : ℝ, m + (j : ℝ) ≤ b → b < (dimH K).toReal →
    dimH (exceptional (m := m) (k := k) K j b) ≤
      ENNReal.ofReal ((m : ℝ)*k - directionLoss m (dimH K).toReal b)

/-- Proposition 2.1, explicitly including each measurable joint restriction. -/
def ProductEstimate (P : Chart k m) (s : ℝ) : Prop :=
  P.Exponent (2*s) ∧ ∀ (S : Set (Sample k m)) (hS : MeasurableSet S),
    (P.cut S hS).Exponent (2*s)

namespace Labels
variable {d : ℕ}

/-- Only the two numerators are restricted. -/
def failures (L : Labels k m d) (P : Chart k m) (n : ℕ) (ε s : ℝ) : Set (Sample k m) :=
  {p | side n ^ (-ε) * (L.rows (L.label p)).H ^ (k-2) * side n ^ s * P.f n p <
       (L.part P (L.label p)).product n p}
end Labels

/-- Corollary 4.2, uniform over partitions at each scale. -/
def LabelEstimate (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C ε : ℝ, 0 < B → 0 < M → 1 ≤ C → 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ (P : Chart k m),
      P.Valid j s B M → P.ξ = matrixLaw k m B → P.K ⊆ Metric.closedBall 0 B →
      ∀ {d : ℕ} (L : Labels k m d), L.Fits P n C B →
      P.joint (L.failures P n ε s) ≤ ENNReal.ofReal (side n ^ c)

end NullSections
