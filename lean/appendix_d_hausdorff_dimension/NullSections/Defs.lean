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

/-- Lower dyadic product exponent, in power form. This takes the lower limit over
positive dyadic sides approaching zero, testing every strictly smaller exponent. -/
def Exponent (P : Chart k m) (a : ℝ) : Prop :=
  ∀ᵐ p ∂P.joint, ∀ z : ℝ, z < a → ∀ᶠ n in atTop, P.product n p ≤ side n ^ z

/-- The bad samples for a simultaneous comparison through depth D.
Cross-multiplication keeps the original individual cell mass in the denominator. -/
def bad (P : Chart k m) (n : ℕ) (D ε t : ℝ) : Set (Sample k m) :=
  {p | ∃ l : ℕ, side n ^ D ≤ side l ∧
    side n ^ (-ε) * side l ^ t * P.f l p < P.product l p}

def badProd (P : Chart k m) (n : ℕ) (D ε t : ℝ) : Set (Sample k m) :=
  {p | ∃ l : ℕ, side n ^ D ≤ side l ∧
    side n ^ (-ε) * side l ^ t < P.product l p}

end Chart

/-- One valid chart at depth n, with full box volume and spatial radius at most (side n)^(−C). -/
def Moving (j : ℕ) (s B M C : ℝ) (n : ℕ) (P : Chart k m) : Prop :=
  P.Valid j s B M ∧ P.ξ = matrixLaw k m B ∧ P.K ⊆ Metric.closedBall 0 (side n ^ (-C))

/-- Simultaneous weighted comparison, with uniform constants across problems and index spaces. -/
def UniformComparison (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C D ε : ℝ, 0 < B → 0 < M → 1 ≤ C → 1 ≤ D → 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ {ι : Type} [MeasurableSpace ι] (ρ : Measure ι) (P : ι → Chart k m),
      ρ univ ≤ ENNReal.ofReal (side n ^ (-C)) →
      (∀ i, Moving j s B M C n (P i)) →
      Measurable (fun i ↦ (P i).mass) →
      (∫⁻ i, (P i).mass ∂ρ) ≤ ENNReal.ofReal M →
      weighted ρ P (fun i ↦ (P i).bad n D ε s) ≤ ENNReal.ofReal (side n ^ c)

/-- The two bounds with H the Hausdorff dimension of K. -/
def pointBound (m j : ℕ) (H : ℝ) : ℝ := max (m + (j : ℝ)) ((m + H) / 2)
def directionLoss (m : ℕ) (H b : ℝ) : ℝ := max 0 (min (2*b - m - H) (b - m - 1))
def exceptional (K : Set (E (m+k))) (j : ℕ) (b : ℝ) : Set (Gr (m+k) k) :=
  {V | ENNReal.ofReal b < dimH (nullSet K j V)}

end NullSections
