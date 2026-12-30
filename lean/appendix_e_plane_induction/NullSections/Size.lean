-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Transport

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private theorem continuous_of_entries (k m : ℕ) :
    Continuous (Matrix.of : (Fin m → Fin k → ℝ) → Mat k m) :=
  continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)

private theorem compact_entries (k m : ℕ) (B : ℝ) :
    IsCompact (Matrix.of ⁻¹' matBox k m B) := by
  change IsCompact {A : Fin m → Fin k → ℝ | ∀ i j, |A i j| ≤ B}
  simp only [abs_le, forall_and]
  exact isCompact_Icc (a := fun _ _ ↦ -B) (b := fun _ _ ↦ B)

private theorem compact_matBox (k m : ℕ) (B : ℝ) : IsCompact (matBox k m B) := by
  have h := (compact_entries k m B).image (continuous_of_entries k m)
  rwa [image_preimage_eq _ Matrix.of.surjective] at h

/-- The matrix box is a Borel set. -/
theorem measurableSet_matBox (k m : ℕ) (B : ℝ) : MeasurableSet (matBox k m B) :=
  (compact_matBox k m B).measurableSet

/-- The matrix law of a box is a finite measure. -/
instance (k m : ℕ) (B : ℝ) : IsFiniteMeasure (matrixLaw k m B) := by
  constructor
  rw [matrixLaw, Measure.restrict_apply_univ, matrixVolume,
    Measure.map_apply (continuous_of_entries k m).measurable (measurableSet_matBox k m B)]
  exact (compact_entries k m B).measure_lt_top

private theorem continuous_freeColumns {k m l : ℕ} (hl : l ≤ k) :
    Continuous (fun p : Mat k m × Ortho k ↦ freeColumns hl p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  change Continuous (fun p : Mat k m × Ortho k ↦ (p.1 * p.2.val) i (Fin.castLE hl j))
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum _ fun t _ ↦ ?_
  exact (continuous_fst.matrix_elem i t).mul
    ((continuous_subtypeVal.comp continuous_snd).matrix_elem t (Fin.castLE hl j))

/-- One radius bounds the retained columns throughout the chart and over all frames. -/
theorem free_radius {k m l : ℕ} (hl : l ≤ k) (B : ℝ) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ A ∈ matBox k m B, ∀ U : Ortho k, freeColumns hl A U ∈ matBox l m D := by
  have hc := ((compact_matBox k m B).prod (isCompact_univ (X := Ortho k))).image
    (continuous_freeColumns hl)
  obtain ⟨D, hD, hsub⟩ := hc.isBounded.subset_closedBall_lt B 0
  refine ⟨D, hB.trans hD, fun A hA U ↦ ?_⟩
  have h := hsub ⟨(A, U), ⟨hA, mem_univ U⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (hB.trans hD).le] at h
  exact h

/-- Outside the uniform free-column box, every replacement leaves the chart. -/
theorem replace_support {k m l : ℕ} (P : Chart k m) (hl : l ≤ k) (B : ℝ) (hB : 0 < B)
    (h : ∀ A ∉ matBox k m B, P.σ A = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ (A : Mat k m) (U : Ortho k), ∀ C ∉ matBox l m D,
      P.σ (replaceColumns A U C) = 0 := by
  obtain ⟨D, hD, hfree⟩ := free_radius (m := m) hl B hB
  refine ⟨D, hD, fun A U C hC ↦ h _ fun hA ↦ hC ?_⟩
  rw [← freeColumns_replaceColumns hl A U C]
  exact hfree _ hA U

end NullSections
