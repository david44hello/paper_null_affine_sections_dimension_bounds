-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.FullGain
public import NullSections.Elementary
public import NullSections.FamilyMeasurable
public import NullSections.HaarDensity

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {s B M : ℝ}

/-- The elementary projection estimate gives the entire induction above
twice the output dimension. -/
theorem direct_gain (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hd : 2*(m:ℝ) < s) : MatrixGain k m j s :=
  MatrixZero.full_gain (matrix_zero_of_double (by omega) hm hs hd)
    (by omega) hm (le_trans (by positivity) hs.le)

/-- Theorem 1.1 for compact K, m ≥ 1 and integer 1 ≤ j < k whenever the proposed
bound is at least 2m. This includes j ≥ m or dimH K ≥ 3m. No outside estimate. -/
theorem null_sections_direct (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hd : 2*(m:ℝ) ≤ max (m+(j:ℝ)) ((m+(dimH K).toReal)/2)) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (m+(j:ℝ)) ((m+(dimH K).toReal)/2)) := by
  change PointEstimate (m := m) (k := k) K j
  by_contra h
  obtain ⟨s,hs,hsH,hH,hfail⟩ := point_threshold hm h
  have h₂ := hd.trans_lt (max_lt hs (show ((m:ℝ)+(dimH K).toReal)/2 < s by linarith))
  obtain ⟨P,B,M,hP,hξ⟩ := invariant_selection hK hj s hs hsH hfail
  have he := product_of_gain hm hj hjk hs P hP.bpos hP.mpos hP.valid hξ (direct_gain hm hj hjk hs h₂)
  exact hH.not_ge (hP.forces K ((productEstimate_iff_lowerLogExponent P s).mpr he).1)

/-- Proposition 2.1 for m ≥ 1, integer 1 ≤ j < k, s > max(m+j,2m), B,M > 0
and a valid chart with bounded density on the B-box. The bound holds almost
surely, also after each measurable restriction. No outside estimate or upper
restriction on s. -/
theorem mass_product_direct (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hd : 2*(m:ℝ) < s)
    (P : Chart k m) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hξ : BoundedDensity P B) :
    (∀ᵐ p ∂P.joint, ((2*s:ℝ) : EReal) ≤ P.lowerLogExponent p) ∧
      ∀ (S : Set (Sample k m)) (hS : MeasurableSet S),
      ∀ᵐ p ∂(P.cut S hS).joint, ((2*s:ℝ) : EReal) ≤ (P.cut S hS).lowerLogExponent p :=
  product_of_gain hm hj hjk hs P hB hM hv hξ (direct_gain hm hj hjk hs hd)

/-- Proposition 4.1 and Corollary 4.2 for m ≥ 1, integer 1 ≤ j < k and
s > max(m+j,2m). Keep the chart, family, mass and label conditions of
MeasurableRatio and RatioLabels with B,M,ε > 0, C ≥ 1 and, for the family,
D ≥ 1. No outside estimate or upper restriction on s. -/
theorem ratios_direct (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hd : 2*(m:ℝ) < s) :
    MeasurableRatio k m j s ∧ RatioLabels k m j s :=
  ⟨(uniform_of_gain hm hj hjk hs (direct_gain hm hj hjk hs hd)).ratio.measurable,
    (labels_of_gain hm hj hjk hs (direct_gain hm hj hjk hs hd)).ratio⟩

end NullSections
