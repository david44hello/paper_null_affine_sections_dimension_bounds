-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ExampleDefs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.Example

open Metric

private theorem boxBound_five {S : Set Space} (hS : IsCompact S) : BoxBound S 5 := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_ball 0
  have hpos : 0 < volume.real (ball (0 : Space) (1 / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num : (0 : ℝ) < 1 / 2)).ne'
      measure_ball_lt_top.ne
  refine ⟨volume.real (ball (0 : Space) (R + 1)) / volume.real (ball (0 : Space) (1 / 2)),
    fun r hr hr₁ d f hf hsep ↦ ?_⟩
  have hd : Pairwise (fun i j ↦ Disjoint (ball (f i) (r / 2)) (ball (f j) (r / 2))) := by
    intro i j hij
    exact ball_disjoint_ball (by rw [add_halves]; exact (hsep i j hij).le)
  have hsub : (⋃ i, ball (f i) (r / 2)) ⊆ ball (0 : Space) (R + 1) := by
    refine iUnion_subset fun i ↦ ball_subset_ball' ?_
    linarith [mem_ball.mp (hR (hf i))]
  have hvol (i : Fin d) : volume.real (ball (f i) (r / 2)) =
      r ^ (5 : ℝ) * volume.real (ball (0 : Space) (1 / 2)) := by
    rw [show r / 2 = r * (1 / 2) by ring, measureReal_def,
      Measure.addHaar_ball_mul_of_pos volume _ hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), Real.rpow_ofNat,
      measureReal_def]
  apply (le_div_iff₀ hpos).mpr
  calc
    (d : ℝ) * r ^ (5 : ℝ) * volume.real (ball (0 : Space) (1 / 2)) =
        volume.real (⋃ i, ball (f i) (r / 2)) := by
      rw [measureReal_iUnion_fintype (f := fun i ↦ ball (f i) (r / 2)) hd
        (fun _ ↦ measurableSet_ball) (fun _ ↦ measure_ball_lt_top.ne)]
      simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc]
    _ ≤ volume.real (ball (0 : Space) (R + 1)) := measureReal_mono hsub measure_ball_lt_top.ne

/-- Every compact subset of five-dimensional Euclidean space has packing dimension at most five. -/
theorem packing_le_five {S : Set Space} (hS : IsCompact S) : packingDim S ≤ 5 := by
  unfold packingDim
  refine iInf_le_of_le (5 : ℝ≥0) ?_
  refine iInf_le_of_le ⟨fun _ ↦ S, ?_, fun _ ↦ ⟨hS, ?_⟩⟩ ?_
  · exact subset_iUnion (fun _ : ℕ ↦ S) 0
  · simpa using boxBound_five hS
  · simp

end NullSections.Example
