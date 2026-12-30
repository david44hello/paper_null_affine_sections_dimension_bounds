-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Initial
public import NullSections.Labels
public import NullSections.Selection
public import NullSections.SlicePiece

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


/-! # Dimension and mass comparisons

The remaining convolution estimates are explicitly conditional in this file.
The hypotheses are mathematical propositions on the restricted charts.
The results below do not constitute unconditional proofs of the five claims.
-/

variable {k m j : ℕ} {s B M : ℝ}

/-- Proposition 2.1 reduced to the return from the finer scale for matrix volume,
including almost sure limits under arbitrary fixed joint restrictions. -/
theorem product_given_return (P : Chart k m) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hjk : j < k) (hs : (m:ℝ)+j < s) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hd : BoundedDensity P B) (h : MatrixReturn k m j s) :
    (∀ᵐ p ∂P.joint, ((2*s:ℝ) : EReal) ≤ P.lowerLogExponent p) ∧
      ∀ (S : Set (Sample k m)) (hS : MeasurableSet S),
      ∀ᵐ p ∂(P.cut S hS).joint, ((2*s:ℝ) : EReal) ≤ (P.cut S hS).lowerLogExponent p := by
  rw [← productEstimate_iff_lowerLogExponent]
  exact (matrix_steps (h.pairing (by omega) hm) (le_trans (by positivity) hs.le)).product
    hj hs hB hM hv hd

/-- Theorem 1.1 given the matrix return estimate in the stated s range. -/
theorem point_estimate_given_return (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (h : ∀ s : ℝ, (m:ℝ)+j < s → s < (m:ℝ)+k → MatrixReturn k m j s) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (m+(j:ℝ)) ((m+(dimH K).toReal)/2)) :=
  point_from_steps K hm hj (invariant_selection hK hj) fun x hx hn ↦
    matrix_steps ((h x hx hn).pairing (by omega) hm) (le_trans (by positivity) hx.le)

/-- Theorem 1.2 given the flag disintegration and the pairings on one sliced piece. -/
theorem direction_estimate_given_flag_bounds (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j)
    (h : ∀ (s θ : ℝ) (q : ℕ) (hq : q < k),
      (m:ℝ)+j < s → s < (m:ℝ)+k → 0 < θ → θ < s-m-1 → j ≤ q → θ < q →
      (m:ℝ)+q < s → s ≤ (m:ℝ)+q+1 →
      FlagDisintegration k m q θ hq.le ∧ FlagPairing k m j q s θ hq.le)
    (b : ℝ) (hb : m+(j:ℝ) ≤ b) (hH : b < (dimH K).toReal) :
    dimH {V : Gr (m+k) k | ENNReal.ofReal b < dimH (nullSet K j V)} ≤
      ENNReal.ofReal ((m:ℝ)*k - max 0 (min (2*b-m-(dimH K).toReal) (b-m-1))) := by
  refine direction_from_steps K (singular_selection hK hm hj) ?_ b hb hH
  intro x θ q hq hx hn ht ht' hjq htq hqx hx'
  obtain ⟨hp,he⟩ := h x θ q hq hx hn ht ht' hjq htq hqx hx'
  exact ⟨sliceSelection_of_flagDisintegration hp,
    singular_steps he (le_trans (by positivity) hx.le)⟩

/-- Proposition 4.1 given the matrix return estimate. -/
theorem uniform_given_return (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (hs : (m:ℝ)+j < s)
    (h : MatrixReturn k m j s) : UniformComparison k m j s :=
  (matrix_steps (h.pairing (by omega) hm) (le_trans (by positivity) hs.le)).uniform hj hs

/-- Corollary 4.2 given precisely the same return estimate as Proposition 4.1. -/
theorem labels_given_return (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (hs : (m:ℝ)+j < s)
    (h : MatrixReturn k m j s) : LabelEstimate k m j s :=
  labels_of_uniform (by omega) (lt_of_le_of_lt (by positivity) hs)
    (uniform_given_return hm hj hjk hs h)

end NullSections
