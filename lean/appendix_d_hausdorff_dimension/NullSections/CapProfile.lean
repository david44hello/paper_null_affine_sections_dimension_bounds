-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SourceProfile
public import NullSections.ProjectedBounds

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear.Plan
variable {k m q : ℕ} {s D K : ℝ} {Q : Chart k m} {J : ℕ}
open CapIncrement

def cutoffWeight (L : ℝ) (n i : ℕ) := min 1 ((side n / side i)^L)

theorem cutoffWeight_nonneg (L : ℝ) (n i : ℕ) : 0 ≤ cutoffWeight L n i :=
  le_min zero_le_one (Real.rpow_nonneg (div_nonneg (side_pos _).le (side_pos _).le) _)

theorem capTerm_weight (s d L : ℝ) (J : ℕ) (P : ℕ → ℝ) (n i : ℕ) :
    cutoffWeight L n i * capTerm s d 0 J P 0 i = capTerm s d L J P n i := by
  simp only [capTerm, cutoffWeight, Real.rpow_zero, min_self, one_mul, mul_assoc]

theorem Profile.summable (h : Profile Q q D s K J) (hs : (m:ℝ)+q < s) :
    ∀ᵐ p ∂centerLaw k m q D, Summable (fun i ↦ bandNorm Q i p) :=
  ae_series_summable (measurable_bandNorm Q) (bandNorm_nonneg Q)
    (fun _ ↦ mul_nonneg h.1 (capTerm_nonneg _ _ _ _ _ _ _))
    ((capTerm_summable hs 0 J Q.avgBallSup 0).mul_left K) h.2

theorem Profile.integrated (h : Profile Q q D s K J) (hs : (m:ℝ)+q < s)
    (L : ℝ) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) {F : Centers k m q → ℝ≥0∞}
    (hF : ∀ᵐ p ∂centerLaw k m q D,
      F p ≤ ENNReal.ofReal ((A * ∑' i, cutoffWeight L n i * bandNorm Q i p)^2)) :
    (∫⁻ p, F p ∂centerLaw k m q D) ≤
      ENNReal.ofReal ((A * K * ∑' i, capTerm s (m+(q:ℝ)) L J Q.avgBallSup n i)^2) := by
  let w i := A * cutoffWeight L n i
  let b i := K * capTerm s (m+(q:ℝ)) 0 J Q.avgBallSup 0 i
  have he : (fun i ↦ w i * b i) =
      fun i ↦ A*K * capTerm s (m+(q:ℝ)) L J Q.avgBallSup n i := by
    funext i
    unfold w b
    rw [mul_mul_mul_comm, capTerm_weight]
  have hsum : Summable (fun i ↦ w i * b i) := by
    rw [he]
    exact (capTerm_summable hs L J Q.avgBallSup n).mul_left _
  have hm (i) : Measurable (bandNorm (q := q) Q i) := measurable_bandNorm Q i
  have hb (i) : 0 ≤ b i := mul_nonneg h.1 (capTerm_nonneg _ _ _ _ _ _ _)
  have h' : ∀ᵐ p ∂centerLaw k m q D, F p ≤ ENNReal.ofReal ((∑' i, w i * bandNorm Q i p)^2) := by
    filter_upwards [hF] with p hp
    simpa only [w,mul_assoc,tsum_mul_left] using hp
  have heq := integrated_weighted_series hm (bandNorm_nonneg Q) hb h.2 w
    (fun i ↦ mul_nonneg hA (cutoffWeight_nonneg _ _ _)) hsum h'
  rw [he, tsum_mul_left] at heq
  exact heq

theorem Profile.total (h : Profile Q q D s K J) (hs : (m:ℝ)+q < s)
    {A : ℝ} (hA : 0 ≤ A) {F : Centers k m q → ℝ≥0∞}
    (hF : ∀ᵐ p ∂centerLaw k m q D,
      F p ≤ ENNReal.ofReal ((A * ∑' i, bandNorm Q i p)^2)) :
    (∫⁻ p, F p ∂centerLaw k m q D) ≤
      ENNReal.ofReal ((A * K * dyadicPowerConst ((s-(m+(q:ℝ)))/2))^2) := by
  have h' : ∀ᵐ p ∂centerLaw k m q D, F p ≤ ENNReal.ofReal
      ((A * ∑' i, cutoffWeight 0 0 i * bandNorm Q i p)^2) := by
    simpa only [cutoffWeight, Real.rpow_zero, min_self, one_mul] using hF
  have hx := h.integrated hs 0 0 hA h'
  refine hx.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ ?_ 2))
  · exact mul_nonneg (mul_nonneg hA h.1) (tsum_nonneg (capTerm_nonneg _ _ _ _ _ _))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA h.1)
  have ht := hasSum_side_rpow (half_pos (sub_pos.mpr hs))
  rw [← ht.tsum_eq]
  exact (capTerm_summable hs 0 J Q.avgBallSup 0).tsum_le_tsum (capTerm_le _ _ _ _ _ _) ht.summable

end FlagShear.Plan

end NullSections
