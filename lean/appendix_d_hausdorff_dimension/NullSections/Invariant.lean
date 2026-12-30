-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GraphWave
public import NullSections.Elementary
public import NullSections.HeatReduction

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


/-! ### Invariant directions

The translated maximal inequality is an explicit input throughout this file.
It is unnecessary for the ranges proved directly in Elementary. The positive-order induction is proved in Derivative. -/

open FlagShear.Plan

variable {k m j : ℕ} {s B M : ℝ}

/-- The small positive convolution for all ordinary charts, with support
allowed to vary polynomially in the original side. -/
theorem matrix_zero (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (wave : Tube.WaveKakeya (m+1)) :
    MatrixZero k m j s := by
  intro B M C hB hM _ z hz
  have hk : 1 ≤ k := by omega
  obtain ⟨M',hc⟩ := large_common k m j s B M C (le_trans (by positivity) hs.le) hM
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨p⟩ := exists_deepParams (z := z) hs (le_refl 0)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨l,hl⟩ := exists_nat_gt ((z-(m+(j:ℝ)))/2)
  have hlo : (s-(m+(j:ℝ)))/2 < l := by linarith [show (0:ℝ) ≤ m by positivity]
  have hD : 1 ≤ B+j := by linarith
  have he := graph_first_moment (j := j) (B := B) wave hk hm hj hc.pos hD p hlo
  have hb := graph_construction hk hm hj hB hc (fun _ _ hp ↦ hp.1.2.1) p l hl
    DeepChain.large_support he
  exact deep_zero_of_bands hb le_rfl hc.pos hc.valid

/-- A uniform bound with an additional H−2 term, valid for all dimensions. -/
theorem invariant_bound (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (wave : Tube.WaveKakeya (m+1)) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal
        (max (pointBound m j (dimH K).toReal) ((dimH K).toReal-2)) := by
  refine point_bound_of_matrix_zero K hK hm hj hjk _ (le_max_left _ _)
    (sub_le_iff_le_add.mp (le_max_right _ _)) ?_
  exact fun _ hx _ ↦ matrix_zero hm hj hjk
    ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hx)) wave

/-- Theorem 1.1 wherever the proposed bound is at least H−2. -/
theorem invariant_points (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hH : (dimH K).toReal ≤ pointBound m j (dimH K).toReal + 2)
    (wave : Tube.WaveKakeya (m+1)) : PointEstimate (m := m) (k := k) K j := by
  have h := invariant_bound K hK hm hj hjk wave
  rw [max_eq_left (sub_le_iff_le_add.mpr hH)] at h
  exact h

/-- The point estimate in every case up to ambient Hausdorff dimension m+4. -/
theorem invariant_points_four (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (hH : (dimH K).toReal ≤ (m:ℝ)+4)
    (wave : Tube.WaveKakeya (m+1)) : PointEstimate (m := m) (k := k) K j := by
  refine invariant_points K hK hm hj hjk ?_ wave
  have hb : ((m:ℝ)+(dimH K).toReal)/2 ≤ pointBound m j (dimH K).toReal := le_max_right _ _
  linarith

/-- Theorem 1.1 at j = 1. For compact K with dimH K ≤ m+2, m ≥ 1 and k ≥ 2,
Corollary 9.1 of the wave preprint in dimension m+1 gives the bound m+1 for
almost every direction, regardless of packing dimension. -/
theorem zero_length (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hk : 1 < k) (hH : (dimH K).toReal ≤ (m:ℝ)+2)
    (wave : Tube.WaveKakeya (m+1)) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K 1 V) ≤ ENNReal.ofReal ((m:ℝ)+1) := by
  have h := invariant_points_four K hK hm le_rfl hk (by linarith) wave
  simpa only [PointEstimate,pointBound,Nat.cast_one,
    max_eq_left (by linarith : ((m:ℝ)+(dimH K).toReal)/2 ≤ m+1)] using h

/-- Proposition 2.1 for s ≤ m+2 or s+2 > m+k, including all joint restrictions. -/
theorem invariant_product (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hr : s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2)
    (P : Chart k m) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hd : BoundedDensity P B) (wave : Tube.WaveKakeya (m+1)) :
    ProductEstimate P s := (matrix_zero hm hj hjk hs wave).product hm hj hjk hs hr hB hM hv hd

/-- Proposition 4.1 in the same range. -/
theorem invariant_comparison (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hr : s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2)
    (wave : Tube.WaveKakeya (m+1)) : UniformComparison k m j s :=
  (matrix_zero hm hj hjk hs wave).uniform hm hj hjk hs hr

/-- Corollary 4.2 in the same range. -/
theorem invariant_labels (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hr : s ≤ (m:ℝ)+2 ∨ (m:ℝ)+k < s+2)
    (wave : Tube.WaveKakeya (m+1)) : LabelEstimate k m j s :=
  (matrix_zero hm hj hjk hs wave).labels hm hj hjk hs hr

/-- Fully proved ordinary step up to a gain of two. The positive derivative estimates above this range are supplied separately. -/
def UpperOrders (k m j : ℕ) (s : ℝ) : Prop :=
  s > (m:ℝ)+2 → s+2 ≤ (m:ℝ)+k →
    ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
    ∀ z : ℝ, s+m ≤ z → z < 2*s → 2 < z/2-m →
      PositiveOrders (largeProblems k m j s B M C) z (z/2-m)

theorem matrix_gain (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (hs : (m:ℝ)+j < s)
    (wave : Tube.WaveKakeya (m+1)) (h : UpperOrders k m j s) : MatrixGain k m j s := by
  have hz := matrix_zero hm hj hjk hs wave
  rcases le_or_gt s ((m:ℝ)+2) with hs' | hs'
  · exact hz.gain (by omega) hm (.inl hs')
  rcases lt_or_ge ((m:ℝ)+k) (s+2) with h' | h'
  · exact hz.gain (by omega) hm (.inr h')
  intro B M C hB hM hC z hlo hhi
  have h0 := hz B M C hB hM hC z hlo
  rcases le_or_gt (z/2-m) 2 with hl | hl
  · exact h0.gain hl
  exact gain_of_zero_and_orders h0 (h hs' h' B M C hB hM hC z hlo hhi hl)

end NullSections
