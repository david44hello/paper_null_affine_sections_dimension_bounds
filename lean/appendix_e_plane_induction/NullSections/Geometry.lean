-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Library

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- The graph `k`-plane `ker P_A = {(y, A y) : y ∈ ℝᵏ}` inside `ℝ^{m + k}` via `glueMK`. -/
def graphSubspace {m k : ℕ} (A : Mat k m) : Gr (m + k) k :=
  let γ : E k →ₗ[ℝ] E (m + k) :=
    (glueMK m k).toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.prod LinearMap.id (Matrix.toEuclideanLin A)
  have hinj : Function.Injective γ := fun u v h ↦
    congrArg Prod.fst ((glueMK m k).injective h)
  ⟨LinearMap.range γ, by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp⟩

/-- Half-open dyadic horizontal `k`-cube index at level `j`. -/
def horizCell {k : ℕ} (j : ℕ) (y : E k) : Fin k → ℤ :=
  fun i ↦ ⌊(2 : ℝ) ^ j * y i⌋

end NullSections
