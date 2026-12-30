-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Derivative
public import NullSections.SingularZero
public import NullSections.SingularLow

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


/-! # Hausdorff dimension and mass comparison on null sections

The translated maximal estimate is an explicit hypothesis in each result.
The proof of the slicing estimate needed for the singular law is in
SliceBox. The same derivative induction applies to both direction laws.
-/

open TraceInduction FlagShear

variable {k m j : ℕ} {s B M : ℝ}

/-- Theorem 1.1. Fix compact K, m ≥ 1 and integer 1 ≤ j < k. Given Corollary 9.1
of the wave preprint in dimension m+1, the upper bound holds for almost every k-plane. -/
theorem null_sections (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (wave : Tube.WaveKakeya (m+1)) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (m+(j:ℝ)) ((m+(dimH K).toReal)/2)) :=
  points_of_gain K hK hm hj hjk fun _ hx _ ↦
    matrix_gain hm hj hjk hx wave (DerivativeStep.matrix (derivativeStep k m) hm hj hjk hx wave)

/-- Theorem 1.2. For compact K, m ≥ 1, integer 1 ≤ j < k and m+j ≤ b < dimH K,
assume Corollary 9.1 of the wave preprint in dimension m+1. The estimate applies
to the directions where the point set has dimension strictly greater than b. -/
theorem exceptional_directions (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (wave : Tube.WaveKakeya (m+1))
    (b : ℝ) (hb : m+(j:ℝ) ≤ b) (hH : b < (dimH K).toReal) :
    dimH {V : Gr (m+k) k | ENNReal.ofReal b < dimH (nullSet K j V)} ≤
      ENNReal.ofReal ((m:ℝ)*k - max 0 (min (2*b-m-(dimH K).toReal) (b-m-1))) := by
  refine directions_of_singular K hK hm hj hjk (singular_zero hm hj wave) ?_ b hb hH
  intro P s θ B M hs _ hθ _ hB hM hv hg z hlo _ ha hz
  exact DerivativeStep.singular (derivativeStep k m) (by omega) hm hB hM hv hs hθ hg hlo ha hz

/-- Proposition 2.1. Assume m ≥ 1, integer 1 ≤ j < k, m+j < s < m+k, B,M > 0,
a valid chart with bounded density on the B-box, and Corollary 9.1 of the wave
preprint in dimension m+1. The product has lower exponent at least 2s almost
surely, also under each fixed measurable joint restriction. -/
theorem mass_product (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (_hn : s < (m:ℝ)+k)
    (P : Chart k m) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hd : BoundedDensity P B)
    (wave : Tube.WaveKakeya (m+1)) :
    (∀ᵐ p ∂P.joint, ((2*s:ℝ) : EReal) ≤ P.lowerLogExponent p) ∧
      ∀ (S : Set (Sample k m)) (hS : MeasurableSet S),
      ∀ᵐ p ∂(P.cut S hS).joint, ((2*s:ℝ) : EReal) ≤ (P.cut S hS).lowerLogExponent p :=
  product_of_gain hm hj hjk hs P hB hM hv hd (matrix_gain hm hj hjk hs wave
    (DerivativeStep.matrix (derivativeStep k m) hm hj hjk hs wave))

/-- Proposition 4.1. For small dyadic r, one weighted estimate for all dyadic r^D ≤ T ≤ 1. -/
theorem moving_comparison (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (_hn : s < (m:ℝ)+k)
    (wave : Tube.WaveKakeya (m+1)) :
    UniformComparison k m j s :=
  uniform_of_gain hm hj hjk hs (matrix_gain hm hj hjk hs wave
    (DerivativeStep.matrix (derivativeStep k m) hm hj hjk hs wave))

/-- Corollary 4.2. The individual spatial denominator precedes the label restriction. -/
theorem moving_labels (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hn : s < (m:ℝ)+k)
    (wave : Tube.WaveKakeya (m+1)) :
    LabelEstimate k m j s :=
  labels_of_uniform (by omega) (lt_of_le_of_lt (by positivity) hs)
    (moving_comparison hm hj hjk hs hn wave)

end NullSections
