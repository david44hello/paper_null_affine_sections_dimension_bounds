-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SimpleZero
public import NullSections.ShortRange

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


/-! ### Unconditional results from the elementary projection cap

The cap used here is g/(1+g/H). Translation differences of this function are
bounded by those of g. For q ≥ m, angular averaging pays for the entire
output frequency volume. Any positive decay of the projected square then
suffices. This also works at q = m, including m = j = 1.
-/

variable {k m j : ℕ} {s B M : ℝ}

theorem matrix_zero_of_double (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hs : (m:ℝ)+j < s) (h₂ : 2*(m:ℝ) < s) : MatrixZero k m j s := by
  have hh : (m:ℝ) + (max m j : ℕ) < s := by
    rw [Nat.cast_max,add_max, max_lt_iff]
    exact ⟨by linarith,hs⟩
  intro B M C hB hM _ z _
  exact elementary_matrix_zero hk hm (le_max_left _ _) (le_max_right _ _) hh B M C hB hM z

theorem matrix_zero_of_le (hk : 1 ≤ k) (hm : 1 ≤ m) (hmj : m ≤ j)
    (hs : (m:ℝ)+j < s) : MatrixZero k m j s :=
  matrix_zero_of_double hk hm hs (by linarith [show (m:ℝ) ≤ j by exact_mod_cast hmj])

/-- No outside input. When the first maximum is attained at the paper's
bound, this gives precisely the requested conclusion. -/
theorem elementary_point_bound (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal
        (max (pointBound m j (dimH K).toReal) (max (2*(m:ℝ)) ((dimH K).toReal-2))) := by
  let b := pointBound m j (dimH K).toReal
  refine point_bound_of_matrix_zero K hK hm hj hjk _ (le_max_left b _) ?_ ?_
  · exact sub_le_iff_le_add.mp ((le_max_right _ _).trans (le_max_right _ _))
  intro x hx _
  obtain ⟨hb,h₂,_⟩ := (max_lt_iff.mp hx).imp_right max_lt_iff.mp
  exact matrix_zero_of_double (by omega) hm ((le_max_left _ _).trans_lt hb) h₂

/-- The exact point estimate whenever the target bound is at least twice
the output dimension and at least the ambient set dimension minus two. -/
theorem elementary_point_estimate (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hd : 2*(m:ℝ) ≤ pointBound m j (dimH K).toReal)
    (hg : (dimH K).toReal ≤ pointBound m j (dimH K).toReal + 2) :
    PointEstimate (m := m) (k := k) K j := by
  have h := elementary_point_bound K hK hm hj hjk
  rw [max_eq_left (max_le hd (sub_le_iff_le_add.mpr hg))] at h
  exact h

/-- Theorem 1.1 in the range m ≤ j and H ≤ m+j+2. -/
theorem elementary_points (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hmj : m ≤ j) (hjk : j < k) (hH : (dimH K).toReal ≤ (m:ℝ)+j+2) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (m+(j:ℝ)) ((m+(dimH K).toReal)/2)) :=
  points_of_matrix_zero K hK hm (hm.trans hmj) hjk hH
    fun _ hx _ ↦ matrix_zero_of_le (by omega) hm hmj hx

/-- Theorem 1.1 for one output coordinate, all 1 ≤ j < k and H ≤ 5. -/
theorem one_output_points (K : Set (E (1+k))) (hK : IsCompact K)
    (hj : 1 ≤ j) (hjk : j < k) (hH : (dimH K).toReal ≤ 5) :
    PointEstimate (m := 1) (k := k) K j := by
  apply elementary_point_estimate K hK le_rfl hj hjk
  · apply le_trans _ (le_max_left _ _)
    have : (1:ℝ) ≤ j := by exact_mod_cast hj
    push_cast
    linarith
  · have h := le_max_right ((1:ℕ)+(j:ℝ)) (((1:ℕ)+(dimH K).toReal)/2)
    unfold pointBound
    push_cast at *
    linarith

/-- The zero-length conclusion of Theorem 1.1 in codimension one. -/
theorem length_zero_one_output (K : Set (E (1+k))) (hK : IsCompact K)
    (hk : 1 < k) (hH : (dimH K).toReal ≤ 3) :
    ∀ᵐ V ∂grassmannian (1+k) k (Nat.le_add_left k 1),
      dimH (nullSet K 1 V) ≤ 2 := by
  have h := one_output_points K hK le_rfl hk (by linarith)
  have he : pointBound 1 1 (dimH K).toReal = 2 := by
    simp only [pointBound,Nat.cast_one]
    rw [max_eq_left (by linarith)]
    norm_num
  simpa only [PointEstimate,he,ENNReal.ofReal_ofNat] using h

/-- Proposition 2.1, including all restrictions, for s > 2m and either
s ≤ m+2 or s+2 > m+k. -/
theorem elementary_product (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (h₂ : 2*(m:ℝ) < s) (hr : s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2)
    (P : Chart k m) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hd : BoundedDensity P B) : ProductEstimate P s :=
  (matrix_zero_of_double (by omega) hm hs h₂).product hm hj hjk hs hr hB hM hv hd

/-- Proposition 4.1 in the same range, for arbitrary indexing measures. -/
theorem elementary_comparison (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (h₂ : 2*(m:ℝ) < s) (hr : s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2) :
    UniformComparison k m j s :=
  (matrix_zero_of_double (k := k) (by omega) hm hs h₂).uniform hm hj hjk hs hr

/-- Corollary 4.2 with the denominator of the original individual measure. -/
theorem elementary_labels (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (h₂ : 2*(m:ℝ) < s) (hr : s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2) :
    LabelEstimate k m j s :=
  (matrix_zero_of_double (k := k) (by omega) hm hs h₂).labels hm hj hjk hs hr

end NullSections
