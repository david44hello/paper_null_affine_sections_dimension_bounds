-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GraphHLS
public import NullSections.FourierBands
public import NullSections.LineEnergy
public import NullSections.PlaneGrid

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlatSlice
open FlagShear ProbabilityTheory

variable {k m q : ℕ}

def flat (A : Mat k m) : E (m*k) :=
  WithLp.toLp 2 fun i ↦ A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def unflat (x : E (m*k)) : Mat k m :=
  Matrix.of fun i j ↦ x (finProdFinEquiv (i,j))

/-- Frequency of U after taking the scalar product of A−UC with x. -/
def dual (C : Mat k q) (x : E (m*k)) : E (m*q) :=
  flat (-(unflat x * C.transpose))

/-- Localize U to radius r about w by a Gaussian of fixed total mass. -/
def bump (w : Mat q m) (r : ℝ) : Measure (Mat q m) :=
  ((volume : Measure (E (m*q))).withDensity (fun x ↦ ENNReal.ofReal (gaussianWeight r x))).map
    (fun x ↦ w + unflat x)

/-- Projection of the product of the given measure and an auxiliary law. -/
def proj (ξ : Measure (Mat k m)) (ρ : Measure (Mat q m)) (C : Mat k q) : Measure (E (m*k)) :=
  (ξ.prod ρ).map fun p ↦ flat (p.1 - p.2 * C)

def joint (ξ : Measure (Mat k m)) (ρ : Measure (Mat q m)) :
    Measure (Centers k m q × Mat q m) :=
  ((ξ.prod ρ).prod (matrixLaw k q (1/2))).map fun p ↦ ((p.1.1 - p.1.2 * p.2, p.2),p.1.2)

/-- The smoothed frequency cost, before summing over scales. -/
def fourierCost (ξ : Measure (Mat k m)) (q : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E (m*k), ENNReal.ofReal (‖charFun (ξ.map flat) x‖ ^ 2) *
    (∫⁻ C, ENNReal.ofReal (bandHeat r (dual C x) ^ 2) ∂matrixLaw k q (1/2))

def HasDensity (μ σ : Measure (Centers k m q)) (M : ℝ≥0∞) : Prop :=
  ∃ f : Centers k m q → ℝ≥0∞, Measurable f ∧ μ = σ.withDensity f ∧
    (∫⁻ x, f x ^ 2 ∂σ) ≤ M

end FlatSlice

end NullSections
