-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GaussianDop
public import NullSections.CapMatch

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {b : ℕ → X → ℝ} {A : ℕ → ℝ}

/-- A countable sum of L² bounds controls both absolute convergence and the
square of the sum. Neither a choice of L² representatives nor a measurability
hypothesis on the quantity dominated by the sum is needed. -/
theorem lintegral_series_sq (hm : ∀ i, Measurable (b i))
    (h0 : ∀ i x, 0 ≤ b i x) (hA : ∀ i, 0 ≤ A i) (hs : Summable A)
    (h : ∀ i, (∫⁻ x, ENNReal.ofReal ((b i x)^2) ∂μ) ≤ ENNReal.ofReal (A i ^ 2)) :
    (∫⁻ x, (∑' i, ENNReal.ofReal (b i x)) ^ 2 ∂μ) ≤ ENNReal.ofReal ((∑' i, A i)^2) := by
  have hpair (i j : ℕ) : (∫⁻ x, ENNReal.ofReal (b i x) * ENNReal.ofReal (b j x) ∂μ) ≤
      ENNReal.ofReal (A i) * ENNReal.ofReal (A j) := by
    have h' (n : ℕ) := (h n).trans_eq (mul_one _).symm
    have hc := dop_cauchy (show Measurable (fun x ↦ (b i x)^2) by exact (hm i).pow_const 2)
      (show Measurable (fun x ↦ (b j x)^2) by exact (hm j).pow_const 2)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (zero_le_one : (0:ℝ) ≤ 1) (sq_nonneg (A i))
      (sq_nonneg (A j)) (h' i) (h' j)
    simpa only [one_mul,mul_one,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (h0 _ _),
      Real.sqrt_sq (hA _), ENNReal.ofReal_mul (hA _), ENNReal.ofReal_mul (h0 _ _)] using hc
  simp_rw [sq,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  have hmeas (i j : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (b i x) * ENNReal.ofReal (b j x)) :=
    (hm i).ennreal_ofReal.mul (hm j).ennreal_ofReal
  rw [lintegral_tsum (fun i ↦ (Measurable.tsum (hmeas i)).aemeasurable),
    ENNReal.ofReal_mul (tsum_nonneg hA),ENNReal.ofReal_tsum_of_nonneg hA hs,
    ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro i
  dsimp only
  rw [lintegral_tsum (fun j ↦ (hmeas i j).aemeasurable), ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (hpair i)

theorem ae_series_summable (hm : ∀ i, Measurable (b i))
    (h0 : ∀ i x, 0 ≤ b i x) (hA : ∀ i, 0 ≤ A i) (hs : Summable A)
    (h : ∀ i, (∫⁻ x, ENNReal.ofReal ((b i x)^2) ∂μ) ≤ ENNReal.ofReal (A i ^ 2)) :
    ∀ᵐ x ∂μ, Summable (fun i ↦ b i x) := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_series_sq hm h0 hA hs h)
  have hmeas : Measurable (fun x ↦ (∑' i, ENNReal.ofReal (b i x)) ^ 2) :=
    (Measurable.tsum fun i ↦ (hm i).ennreal_ofReal).pow_const 2
  filter_upwards [ae_lt_top hmeas hfin] with x hx
  have hn := (ENNReal.pow_ne_top_iff.mp hx.ne).resolve_right (by decide)
  exact (ENNReal.summable_toReal hn).congr fun i ↦ ENNReal.toReal_ofReal (h0 i _)

theorem integrated_series_bound (hm : ∀ i, Measurable (b i))
    (h0 : ∀ i x, 0 ≤ b i x) (hA : ∀ i, 0 ≤ A i) (hs : Summable A)
    (h : ∀ i, (∫⁻ x, ENNReal.ofReal ((b i x)^2) ∂μ) ≤ ENNReal.ofReal (A i ^ 2))
    {F : X → ℝ≥0∞} (hF : ∀ᵐ x ∂μ, F x ≤ ENNReal.ofReal ((∑' i, b i x)^2)) :
    (∫⁻ x, F x ∂μ) ≤ ENNReal.ofReal ((∑' i, A i)^2) := by
  refine le_trans (lintegral_mono_ae ?_) (lintegral_series_sq hm h0 hA hs h)
  filter_upwards [hF,ae_series_summable hm h0 hA hs h] with x hx hsx
  rwa [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ h0 i x) hsx,
    ← ENNReal.ofReal_pow (tsum_nonneg fun i ↦ h0 i x)]

/-- Apply a scalar weight to each projected frequency contribution. -/
theorem integrated_weighted_series (hm : ∀ i, Measurable (b i))
    (h0 : ∀ i x, 0 ≤ b i x) (hA : ∀ i, 0 ≤ A i)
    (h : ∀ i, (∫⁻ x, ENNReal.ofReal ((b i x)^2) ∂μ) ≤ ENNReal.ofReal (A i ^ 2))
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : Summable (fun i ↦ w i * A i))
    {F : X → ℝ≥0∞} (hF : ∀ᵐ x ∂μ, F x ≤ ENNReal.ofReal ((∑' i, w i * b i x)^2)) :
    (∫⁻ x, F x ∂μ) ≤ ENNReal.ofReal ((∑' i, w i * A i)^2) := by
  refine integrated_series_bound (b := fun i x ↦ w i * b i x)
    (fun i ↦ measurable_const.mul (hm i)) (fun i x ↦ mul_nonneg (hw i) (h0 i x))
    (fun i ↦ mul_nonneg (hw i) (hA i)) hs ?_ hF
  intro i
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (h i) _

end NullSections
