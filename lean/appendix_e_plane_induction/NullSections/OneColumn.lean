-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Disintegration

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {m k l j : ℕ} {d : ℝ}

/-- The direction law is the matrix law of a box, and the individual measures vanish at every
matrix off the box. -/
def Extended (R : Chart l m) : Prop :=
  ∃ B : ℝ, 0 < B ∧ R.ξ = matrixLaw l m B ∧ ∀ A ∉ matBox l m B, R.σ A = 0

/-- The original family itself satisfies SliceLaw, with all k columns free. -/
theorem setup_slice {P : Chart k m} (hs : Setup P j d) : SliceLaw P j (loss k d) := by
  obtain ⟨B,M,s,hB,hM,hs₀,_,hv,hξ,_,_,ho⟩ := hs.2.2.2.2.2.chart
  have hs' : 0 ≤ s := by
    linarith [hs.2.2.2.1,Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) m]
  exact ⟨B,M,hB,hM,⟨hv.compact,hv.chart,hv.onK,hv.bounded,
    hv.growth.mono fun _ ha => AllScaleBallBound.mono_exp hM.le hs' ha,hv.zero⟩,hξ,ho⟩

end NullSections
