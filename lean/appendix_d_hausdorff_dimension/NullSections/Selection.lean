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

theorem cover_by_witnesses (hK : IsCompact K) (hj : 1 ≤ j) (hs : 0 < s)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) (A : Mat k m)
    (hV : ENNReal.ofReal s < dimH (nullSet K j (rotate Q (graphSubspace A)))) :
    ∃ n, A ∈ matricesWithWitness K j s Q n := by
  obtain ⟨C,_,μ,hg,hmem⟩ := spatial_frostman hs _
    (measurableSet_nullSet hK hj (rotate Q (graphSubspace A))) hV
  exact witness_in_piece A Q (C := C) (μ := μ) ⟨hg,hmem⟩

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

theorem singular_selection (hK : IsCompact K) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    SingularSelection m k K j := by
  intro s θ hs hsH _ ht hbad
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hn : s < (m:ℝ)+k := hsH.trans_le (by simpa using dimH_toReal_le K)
  have hθ : 0 ≤ (m:ℝ)*k - θ := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [show (0:ℝ) ≤ k by positivity]
  obtain ⟨Q,n,hq⟩ := exists_lt_dimH_of_chartCover
    (R := fun V ↦ ENNReal.ofReal s < dimH (nullSet K j V))
    (T := matricesWithWitness (m := m) (k := k) K j s) (cover_by_witnesses hK hj hs0) hbad
  obtain ⟨u,D,ξ,hu,hD,hfin,hξ,hgood,hg⟩ := matrix_frostman hθ _
    (analytic_witness_piece hK hj hs0 Q n) hq
  have ha : ∀ᵐ A ∂ξ, A ∈ matricesWithWitness K j s Q n := ae_iff.mpr hgood
  obtain ⟨P,M,hξ',hp⟩ := select_chart hK hj Q hs0 (show (1:ℝ) ≤ n+1 by simp)
    (show 0 < (n:ℝ)+1 by positivity) ξ hξ ha
  refine ⟨P,n+1,M,hp,u,D,hu,hD,?_⟩
  rw [hξ']
  exact hg

end NullSections
