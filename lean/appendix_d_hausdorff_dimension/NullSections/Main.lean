-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.AngularPairing
public import NullSections.FlagInput
public import NullSections.Core

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {s B M : ℝ}

/-- Proposition 2.1, conditional only on the deep Gaussian differences. -/
theorem product_of_gain (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (P : Chart k m) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hd : BoundedDensity P B) (gain : MatrixGain k m j s) :
    (∀ᵐ p ∂P.joint, ((2*s:ℝ) : EReal) ≤ P.lowerLogExponent p) ∧
      ∀ (S : Set (Sample k m)) (hS : MeasurableSet S),
      ∀ᵐ p ∂(P.cut S hS).joint, ((2*s:ℝ) : EReal) ≤ (P.cut S hS).lowerLogExponent p :=
  product_given_return P hm hj hjk hs hB hM hv hd
    (gain.matrix_return (by omega) hm ((le_add_of_nonneg_right (Nat.cast_nonneg j)).trans_lt hs))

/-- Theorem 1.1 reduced to the deep Gaussian differences. -/
theorem points_of_gain (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (gain : ∀ s : ℝ, (m:ℝ)+j < s → s < (m:ℝ)+k → MatrixGain k m j s) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (m+(j:ℝ)) ((m+(dimH K).toReal)/2)) :=
  point_estimate_given_return K hK hm hj hjk fun x hx hn ↦
    (gain x hx hn).matrix_return (by omega) hm
      ((le_add_of_nonneg_right (Nat.cast_nonneg j)).trans_lt hx)

/-- Theorem 1.2 reduced to the finite-energy slicing input and the deep Gaussian
differences on a sliced piece. In particular the unsigned singular estimate is proved. -/
theorem directions_of_gain (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (_hjk : j < k)
    (slice : ∀ (q : ℕ) (hq : q < k) (θ : ℝ), 0 < θ → θ < q → FlagSlicing m k q θ hq.le)
    (gain : ∀ (s θ : ℝ) (q : ℕ) (hq : q < k),
      (m:ℝ)+j < s → s < (m:ℝ)+k → 0 < θ → θ < s-m-1 → j ≤ q → θ < q →
      (m:ℝ)+q < s → s ≤ (m:ℝ)+q+1 → SlicedGain k m j q s θ hq.le)
    (b : ℝ) (hb : m+(j:ℝ) ≤ b) (hH : b < (dimH K).toReal) :
    dimH {V : Gr (m+k) k | ENNReal.ofReal b < dimH (nullSet K j V)} ≤
      ENNReal.ofReal ((m:ℝ)*k - max 0 (min (2*b-m-(dimH K).toReal) (b-m-1))) := by
  refine direction_estimate_given_flag_bounds K hK hm hj ?_ b hb hH
  intro x θ q hq hx hn ht ht' hjq htq hqx hx'
  have htk : θ < k := htq.trans (Nat.cast_lt.mpr hq)
  exact ⟨(slice q hq θ ht htq).disintegrate hm htk,
    (gain x θ q hq hx hn ht ht' hjq htq hqx hx').flag_pairing
      (by omega) hm (by linarith) ht htk⟩

/-- Proposition 4.1 from the same matrix gain as Proposition 2.1. -/
theorem uniform_of_gain (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (gain : MatrixGain k m j s) : UniformComparison k m j s :=
  uniform_given_return hm hj hjk hs
    (gain.matrix_return (by omega) hm ((le_add_of_nonneg_right (Nat.cast_nonneg j)).trans_lt hs))

/-- Corollary 4.2. Everything between the uniform comparison and this statement
is unconditional. -/
theorem labels_of_gain (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (gain : MatrixGain k m j s) : LabelEstimate k m j s :=
  labels_of_uniform (by omega) (lt_of_le_of_lt (by positivity) hs)
    (uniform_of_gain hm hj hjk hs gain)

end NullSections
