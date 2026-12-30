-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Point
public import NullSections.CapGeometry
public import NullSections.Steps

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m b l j : ℕ}

/-- The unit normal given by the first column of a uniform frame. -/
def normal (hk : 1 ≤ k) (V : Ortho k) : E k :=
  orthIso V (EuclideanSpace.single ⟨0,hk⟩ (1:ℝ))

/-- The graph of A over the horizontal hyperplane orthogonal to the normal. -/
def hyperGraph (hk : 1 ≤ k) (A : Mat k m) (V : Ortho k) : Submodule ℝ (E (m+k)) :=
  Submodule.map ((glueMK m k).toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.prod LinearMap.id (Matrix.toEuclideanLin A)) (Submodule.span ℝ {normal hk V})ᗮ

/-- Mass of the sampled spatial cell after integrating the column of the matrix
in the direction of the normal, with all the other columns fixed. -/
def hyperMass (P : Chart k m) (V : Ortho k) (n : ℕ) (x : Sample k m) : ℝ≥0∞ :=
  ∫⁻ C : Mat 1 m, P.σ (replaceColumns x.1 V C) (spatialCube n (spatialCell n x.2))
    ∂matrixVolume 1 m

/-- The recurrence (2.2). For every η > 0, at almost every draw the conditional cell mass is at
least side n ^ (U+η) at arbitrarily small sides. Proved in Recurrent.lean, theorem recurrent, for
a family and a number U as in Proposition 2.1. -/
def Recurrent (P : Chart k m) (U : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᵐ ω ∂draws P, ∃ᶠ n in atTop,
    ENNReal.ofReal (side n ^ (U+η)) ≤ hyperMass P ω.2 n ω.1

/-- Mass of the pairs of points that are close in the quotient, pass the same hyperplane test at
level a, and have a horizontal displacement transverse to the hyperplane. It is integrated over
the matrix and the two independent frames. -/
def pairCost (P : Chart k m) (hb : b ≤ k) (hk : 1 ≤ k) (a δ R : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ V, ∫⁻ U, ∫⁻ A, ((P.σ A).prod (P.σ A)) {p | ENNReal.ofReal a ≤ hyperMass P V n (A,p.1) ∧
    ENNReal.ofReal a ≤ hyperMass P V n (A,p.2) ∧
    dist (proj hb A U p.1) (proj hb A U p.2) ≤ R*side n ∧
    δ*‖p.2.1-p.1.1‖ ≤ |inner ℝ (normal hk V) (p.2.1-p.1.1)|} ∂P.ξ ∂frameLaw k ∂frameLaw k

/-- The number dens k l d for which D(l) = m + dens k l d in (5.1). -/
def dens (k l : ℕ) (d : ℝ) : ℝ :=
  -loss k d + 2*(1-d/k)*l - (1-2*d/k)*((l:ℝ)*(l-1)/((k:ℝ)-1))

/-- The induction step obtained from Proposition 2.1 and Lemma 3.2. Proved for the bounds of the
paper from ComparisonInput in Assembly.lean, theorem simple_step. -/
def SimpleStep (B : Bounds) : Prop :=
  ∀ (m k j b : ℕ) (d U : ℝ), 1 ≤ m → 1 ≤ j → j < k → 3 ≤ k → 1 ≤ b → b < k →
  (j:ℝ) ≤ d → d < (k:ℝ)/2 → (m:ℝ)+d ≤ U → B (m+1) (k-1) (max 1 (j-1)) U →
  (j:ℝ) < ind k b d → gap m b d U < ind k b d → B m k j (m+d)

/-- The induction step obtained from Proposition 2.1 and the average over the free columns in
Section 5. Proved for the bounds of the paper from the three cited results in Assembly.lean,
theorem higher_step. -/
def HigherStep (B : Bounds) : Prop :=
  ∀ (m k j b : ℕ) (d U : ℝ), 1 ≤ m → 1 ≤ j → j < k → 3 ≤ k → 3 ≤ b → b < k →
  (j:ℝ) ≤ d → d < (k:ℝ)/2 → (m:ℝ)+d ≤ U → B (m+1) (k-1) (max 1 (j-1)) U →
  0 < ind k b d → max (j:ℝ) (loss k d) < dens k b d →
  gap m b d U < (dens k b d - loss k d)/2 → B m k j (m+d)

/-- With one retained coordinate, the norm of the retained part of y is the size of its component
along the normal. -/
theorem coords_one (hk : 1 ≤ k) (V : Ortho k) (y : E k) :
    ‖coords hk V y‖ = |inner ℝ (normal hk V) y| := by
  have hinner : inner ℝ (normal hk V) y = (orthIso V).symm y ⟨0, hk⟩ := by
    calc inner ℝ (normal hk V) y
        = inner ℝ (orthIso V (EuclideanSpace.single ⟨0, hk⟩ (1 : ℝ)))
            (orthIso V ((orthIso V).symm y)) := by
              rw [normal, LinearIsometryEquiv.apply_symm_apply]
      _ = inner ℝ (EuclideanSpace.single ⟨0, hk⟩ (1 : ℝ)) ((orthIso V).symm y) := by
            rw [(orthIso V).inner_map_map]
      _ = (orthIso V).symm y ⟨0, hk⟩ := by
            rw [EuclideanSpace.inner_single_left]
            simp <;> rfl
  rw [hinner, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs]
  congr 1

end NullSections
