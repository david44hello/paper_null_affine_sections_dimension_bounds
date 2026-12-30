-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Library

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace NullSections

/-- The number 2d - k + (1-d/k) b. In Lemma 3.1 S(b) = m + ind k b d, and in Lemma 3.2 D = ind k b
d. -/
def ind (k b : ℕ) (d : ℝ) : ℝ := -loss k d + (1-d/k)*b
/-- The number 2(U-(m+d)) + max(b-d, 0). The second inequality of (4.1) says that D exceeds it. -/
def gap (m b : ℕ) (d U : ℝ) : ℝ := 2*(U-(m+d)) + max ((b:ℝ)-d) 0
/-- A bound can be replaced by any larger number. Proved for the bounds of the paper in
Point.lean, theorem bound_mono. -/
def MonoBound (B : Bounds) : Prop :=
  ∀ {m k j : ℕ} {x y : ℝ}, B m k j x → x ≤ y → B m k j y
/-- The bound m + max(j, k/2) for all 1 ≤ j < k. Proved for the bounds of the paper from
ComparisonInput in ProductExponent.lean, theorem half_bound. -/
def HalfBound (B : Bounds) : Prop :=
  ∀ m k j : ℕ, 1 ≤ m → 1 ≤ j → j < k → B m k j (m + max (j:ℝ) ((k:ℝ)/2))
/-- The bound m + alpha k + 2/3 for sections of zero length and all k ≥ 2. Proved for the bounds
of the paper from ComparisonInput in Assembly.lean, theorem golden_base_bound. -/
def GoldenBase (B : Bounds) : Prop :=
  ∀ m k : ℕ, 1 ≤ m → 2 ≤ k → B m k 1 (m+alpha*k+2/3)
/-- The first projection of Section 6. A bound x with m + j ≤ x < b at plane dimension b holds at
every plane dimension k > b. Proved for the bounds of the paper from ComparisonInput in
Project.lean, theorem energy. -/
def Energy (B : Bounds) : Prop :=
  ∀ (m j b k : ℕ) (x : ℝ), 1 ≤ m → 1 ≤ j → j < b → b < k →
    (m:ℝ)+j ≤ x → x < b → B m b j x → B m k j x
/-- The second projection of Section 6. If plane dimension b has a bound below b + (1-b/s) F,
where m + j ≤ s, b < s, 0 < F < s and F ≤ 2s - m - b - 1, then s is a bound at plane dimension b +
1. Proved for the bounds of the paper from ComparisonInput in Project.lean, theorem whole_ball. -/
def WholeBall (B : Bounds) : Prop :=
  ∀ (m j b : ℕ) (s F x : ℝ), 1 ≤ m → 1 ≤ j → j < b → (m:ℝ)+j ≤ s →
    (b:ℝ) < s → 0 < F → F < s → F ≤ 2*s-m-b-1 →
    x < (b:ℝ)+(1-(b:ℝ)/s)*F → B m b j x → B m (b+1) j s
end NullSections
