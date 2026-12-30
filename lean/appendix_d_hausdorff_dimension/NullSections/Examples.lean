-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Direct
public import NullSections.ShadingGain

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-- For a compact set `K ⊆ E (m + k)` with `1 ≤ m`, `1 ≤ j < k`, and `m ≤ j`, almost every
`k`-plane satisfies the direct Hausdorff dimension bound on its null `j`-sections. -/
theorem null_sections_large_j {m k j : ℕ} (K : Set (E (m + k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (hmj : m ≤ j) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (m + (j : ℝ)) ((m + (dimH K).toReal) / 2)) := by
  refine null_sections_direct K hK hm hj hjk ?_
  have hmj' : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmj
  rw [le_max_iff]
  left
  linarith

/-- For a compact set `K ⊆ E (m + k)` with `1 ≤ m`, `1 ≤ j < k`, and `3 * m ≤ (dimH K).toReal`,
almost every `k`-plane satisfies the direct Hausdorff dimension bound on its null `j`-sections. -/
theorem null_sections_large_dim {m k j : ℕ} (K : Set (E (m + k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (hdim : 3 * (m : ℝ) ≤ (dimH K).toReal) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (m + (j : ℝ)) ((m + (dimH K).toReal) / 2)) := by
  refine null_sections_direct K hK hm hj hjk ?_
  rw [le_max_iff]
  right
  linarith

/-- For a compact set `K ⊆ E 5` with `(dimH K).toReal ≤ 4` under separated-tubes shading,
almost every `3`-plane has null `1`-section set of Hausdorff dimension at most `3`. -/
theorem zero_length_five (K : Set (E 5)) (hK : IsCompact K)
    (hdim : (dimH K).toReal ≤ 4) (shade : Shading.SeparatedTubes) :
    ∀ᵐ V ∂grassmannian 5 3 (by decide), dimH (nullSet K 1 V) ≤ 3 := by
  have h := null_sections_shading (k := 3) (j := 1) K hK (by decide) (by decide) shade
  refine h.mono fun V hV => le_trans hV ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (by simp : ENNReal.ofReal 3 ≤ (3 : ℝ≥0∞))
  exact max_le (by norm_num) (by linarith)

end NullSections
