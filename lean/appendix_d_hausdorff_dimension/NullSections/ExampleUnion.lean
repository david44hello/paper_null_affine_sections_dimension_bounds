-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ExamplePacking
public import NullSections.ExampleThin
public import NullSections.ExampleGrid
public import NullSections.ExampleDense
public import NullSections.ExampleLower
public import NullSections.ExampleUpper
public import NullSections.Witness

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.Example

/-- Adjoin a four-dimensional closed ball to a compact set of Hausdorff
dimension zero. Every small-scale packing of the latter remains available. -/
theorem exists_mixed_dimensions :
    ∃ S : Set Space, IsCompact S ∧ dimH S = 4 ∧ packingDim S = 5 := by
  obtain ⟨K, hzero, hcount⟩ := (dense_of_mem_residual (thin_generic.and (crowded_generic grid_supply))).nonempty
  let V := stdSubspace 5 4 (by decide)
  let B := (V.1 : Set Space) ∩ Metric.closedBall 0 1
  have hB : IsCompact B :=
    (isCompact_closedBall _ _).inter_left V.1.isClosed_of_finiteDimensional
  have hd : dimH B = 4 := by
    unfold B
    rw [dimH_subspace_closedBall, V.2]
    norm_num
  have hc : IsCompact ((K : Set Space) ∪ B) := K.isCompact.union hB
  refine ⟨_, hc, ?_, le_antisymm (packing_le_five hc) ?_⟩
  · rw [dimH_union, hzero, hd, max_eq_right (by positivity)]
  · exact five_le_packing K.isCompact K.nonempty subset_union_left hcount

end NullSections.Example
