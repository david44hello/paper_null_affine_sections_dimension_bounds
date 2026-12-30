-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GraphHLS
public import NullSections.Invariant
public import NullSections.AngularPairing

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory
namespace FlagShear

variable {k m q j : ℕ} {B M s θ : ℝ}

/-- A fixed singular graph component. The slice law has a strict exponent
margin, which pays for averaging on slightly smaller balls. -/
structure Component (P : Chart k m) (q : ℕ) (B θ : ℝ) where
  θ₀ : ℝ
  pos : 0 < θ₀
  gap : θ₀ < θ
  plan : Plan P.ξ q
  ν : Kernel (Centers k m q) (Mat q m)
  E : ℝ
  L : ℝ
  finite : IsFiniteKernel ν
  hE : 0 < E
  hL : 0 < L
  balls : ∀ᵐ t ∂centerLaw k m q (B+q), ν t univ ≤ ENNReal.ofReal E ∧
    AllScaleBallBound (ν t) ((m:ℝ)*q-θ₀) E ∧ ∀ᵐ U ∂ν t, U ∈ matBox q m 1
  law : plan.law ≤ ENNReal.ofReal L • tripleLaw (centerLaw k m q (B+q)) ν
  centers : plan.CenterBound (B+q) (ENNReal.ofReal (L*E))

attribute [instance] Component.finite

def SingularZero (k m j : ℕ) : Prop :=
  ∀ (P : Chart k m) (q : ℕ) (s θ B M : ℝ), j ≤ q → q < k → (m:ℝ)+q < s →
    0 < θ → θ < q → θ < s-m-1 → 0 < B → 0 < M →
    P.Valid j s B M → DirectionGrowth P θ → Component P q B θ →
    ∀ z : ℝ, s+m ≤ z → DeepZero (singleChart P) z

def SingularUpper (k m j : ℕ) : Prop :=
  ∀ (P : Chart k m) (s θ B M : ℝ), (m:ℝ)+j < s → s < (m:ℝ)+k →
    0 < θ → θ < s-m-1 → 0 < B → 0 < M → P.Valid j s B M → DirectionGrowth P θ →
    ∀ z : ℝ, s+m ≤ z → z < 2*s-θ → 2 < (z-θ)/2-m →
      DeepZero (singleChart P) z → PositiveOrders (singleChart P) z ((z-θ)/2-m)

end FlagShear

end NullSections
