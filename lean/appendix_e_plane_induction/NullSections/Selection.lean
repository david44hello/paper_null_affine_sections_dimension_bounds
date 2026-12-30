-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.WitnessSets
public import NullSections.SingularAtlas
public import NullSections.Frostman

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {m k j : ℕ} {K : Set (E (m+k))} {s : ℝ}

/-- If the points on null sections of a rotated graph have dimension above s, the matrix lies in
one of the countably many sets of matrices with a witness. -/
theorem cover_by_witnesses (hK : IsCompact K) (hj : 1 ≤ j) (hs : 0 < s)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) (A : Mat k m)
    (hV : ENNReal.ofReal s < dimH (nullSet K j (rotate Q (graphSubspace A)))) :
    ∃ n, A ∈ matricesWithWitness K j s Q n := by
  obtain ⟨C,_,μ,hg,hmem⟩ := spatial_frostman hs _
    (measurableSet_nullSet hK hj (rotate Q (graphSubspace A))) hV
  exact witness_in_piece A Q (C := C) (μ := μ) ⟨hg,hmem⟩

/-- The statement InvariantSelection holds for every compact set and every order j ≥ 1. -/
theorem invariant_selection (hK : IsCompact K) (hj : 1 ≤ j) :
    InvariantSelection m k K j := by
  intro s hs _ hbad
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  by_contra hno
  apply false_of_chartCover (R := fun V ↦ ENNReal.ofReal s < dimH (nullSet K j V))
    (T := matricesWithWitness (m := m) (k := k) K j s) (cover_by_witnesses hK hj hs0)
  · simpa only [not_lt] using hbad
  intro Q n
  by_contra hvol
  exact hno (select_of_volume hK hj hs0 Q n (bot_lt_iff_ne_bot.mpr hvol))

end NullSections
