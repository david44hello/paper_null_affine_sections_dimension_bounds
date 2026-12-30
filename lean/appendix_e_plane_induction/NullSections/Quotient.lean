-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Point
public import NullSections.Restoration

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- The law of the uniform frame is a probability measure. -/
instance (k : ℕ) : IsProbabilityMeasure (frameLaw k) := by
  refine ⟨?_⟩
  rw [frameLaw, ← TopologicalSpace.PositiveCompacts.coe_top (α := Ortho k)]
  exact Measure.haarMeasure_self

variable {m k l : ℕ}

/-- The identity P_{A'} T = P_A, where A' are the free columns. -/
theorem output_proj (hl : l ≤ k) (A : Mat k m) (U : Ortho k) (x : Z k m) :
    PA (freeColumns hl A U) (proj hl A U x) = PA A x := by
  simp [PA, proj]

/-- The fiber of the projected compact set through a projected sample is the image of the original
fiber. -/
theorem fiber_proj (hl : l ≤ k) (A : Mat k m) (U : Ortho k) (K : Set (Z k m)) (x : Z k m) :
    fiber (proj hl A U '' K) (freeColumns hl A U, proj hl A U x) =
      proj hl A U '' fiber K (A,x) := by
  ext z
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,he⟩
    exact ⟨w,⟨hw,by simpa only [output_proj] using he⟩,rfl⟩
  · rintro ⟨w,⟨hw,he⟩,rfl⟩
    exact ⟨⟨w,hw,rfl⟩,by simpa only [output_proj] using he⟩

/-- The points whose projection lies in the same dyadic cell as the projected sample. -/
def cellPre (hl : l ≤ k) (ω : Draw k m) (n : ℕ) : Set (Z k m) :=
  let T := proj hl ω.1.1 ω.2
  T ⁻¹' spatialCube n (spatialCell n (T ω.1.2))

/-- Individual mass of the sampled cell in the quotient with l free columns. If l is not below k,
no column is discarded and this is the original cell mass. -/
def Fcell (P : Chart k m) (ω : Draw k m) (l n : ℕ) : ℝ :=
  if hl : l < k then (P.σ ω.1.1 (cellPre hl.le ω n)).toReal else P.f n ω.1

/-- Averaged mass of the sampled cell in the quotient with l free columns. It is the Lebesgue
integral over all matrices of free columns, with no normalization. In a Family the individual
measures vanish off a box, so the integral is over a bounded set. -/
def Qcell (P : Chart k m) (ω : Draw k m) (l n : ℕ) : ℝ :=
  if hl : l < k then
    (∫⁻ C : Mat l m, P.σ (replaceColumns ω.1.1 ω.2 C) (cellPre hl.le ω n)
      ∂matrixVolume l m).toReal
  else P.q n ω.1

/-- Output mass of the sampled output cell. It does not depend on the frame. -/
def Pcell (P : Chart k m) (ω : Draw k m) (n : ℕ) := P.pOut n ω.1

/-- The family that Section 2 selects when m+d is not a bound: as SourceFamily, with an individual ball
exponent s₀ strictly above m+d. Positive mass, sections of zero j-dimensional measure, Lebesgue measure on the matrix box and zero outside, ball exponent
m+2d for the average and m+2d-k for almost every projected measure. -/
structure Family (P : Chart k m) (j : ℕ) (d : ℝ) : Prop where
  positive : 0 < P.mass
  chart : ∃ B M s₀ : ℝ, 0 < B ∧ 0 < M ∧ (m:ℝ)+d < s₀ ∧ s₀ < (m:ℝ)+k ∧
    P.Valid j s₀ B M ∧ P.ξ = matrixLaw k m B ∧
    (∀ A ∉ matBox k m B, P.σ A = 0) ∧
    AllScaleBallBound P.avg ((m:ℝ)+2*d) M ∧
    (∀ᵐ A ∂P.ξ, AllScaleBallBound (P.out A) ((m:ℝ)-loss k d) M)

end NullSections
