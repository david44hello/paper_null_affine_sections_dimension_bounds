-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Frequencies

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m : ℕ}

private theorem young_ofReal {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal x * ENNReal.ofReal y ≤
      ENNReal.ofReal w * ENNReal.ofReal x ^ 2 +
      ENNReal.ofReal w⁻¹ * ENNReal.ofReal y ^ 2 := by
  have h : x * y ≤ w * x ^ 2 + w⁻¹ * y ^ 2 := by
    apply le_of_mul_le_mul_left _ hw
    rw [mul_add, ← mul_assoc w w⁻¹, mul_inv_cancel₀ hw.ne']
    nlinarith [sq_nonneg (w * x - y), mul_nonneg hw.le (mul_nonneg hx hy)]
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_pow hy,
    ← ENNReal.ofReal_mul hw.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

private theorem shell_young (μ ν : Measure (E m)) [IsFiniteMeasure μ] (i : ℕ)
    {w : ℝ} (hw : 0 < w) :
    freqProduct μ ν i ≤ ENNReal.ofReal w * freqSquare μ i +
      ENNReal.ofReal w⁻¹ * freqSquare ν i := by
  have hsmul : Continuous (fun ξ : E m => (2 * Real.pi) • ξ) := by fun_prop
  have hchar : Continuous (charFun μ) := continuous_charFun
  have hm : Measurable (magnitude μ) :=
    (hchar.comp hsmul).norm.measurable.ennreal_ofReal
  unfold freqProduct freqSquare
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (f := fun ξ => ENNReal.ofReal w * magnitude μ ξ ^ 2)
      (measurable_const.mul (hm.pow_const _)) _]
  exact lintegral_mono fun ξ => young_ofReal hw (norm_nonneg _) (norm_nonneg _)

/-- Joint measurability in the matrix and frequency follows by integrating
the Fourier phase against the output kernel pulled back along the first projection. -/
private theorem measurable_output_square (P : Chart k m) (i : ℕ) :
    Measurable (fun A => freqSquare (P.out A) i) := by
  have hf : Measurable (fun z : Mat k m × E m => z.1) := measurable_fst
  let κ := (pushPAKernel P.σ).comap _ hf
  have hc : Continuous (fun z : (Mat k m × E m) × E m =>
      Complex.exp (↑(inner ℝ z.2 ((2 * Real.pi) • z.1.2)) * Complex.I)) := by
    fun_prop
  have hm : Measurable (fun z : Mat k m × E m => magnitude (P.out z.1) z.2) :=
    (hc.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable.norm.ennreal_ofReal
  exact (hm.pow_const (2 : ℕ)).lintegral_prod_right' (ν := volume.restrict (shell m i))

-- Only the output term needs to be measurable in the two outer integrals.
private theorem integrate_young {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f a b : α → ℝ≥0∞} {w : ℝ} (hb : Measurable b)
    (h : ∀ x, f x ≤ ENNReal.ofReal w * a x + ENNReal.ofReal w⁻¹ * b x) :
    (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal w * (∫⁻ x, a x ∂μ) +
      ENNReal.ofReal w⁻¹ * (∫⁻ x, b x ∂μ) := by
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_right _ (g := fun x => ENNReal.ofReal w⁻¹ * b x) (measurable_const.mul hb),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The integrated square bounds on a shell give a bound on the integrated product of the two
transforms, uniform in the truncation height. -/
theorem energy_product {k m q : ℕ} {P : Chart k m} {T : FlagLaws k m q} {g h : ℝ}
    (finite : ∀ r A U, IsFiniteMeasure (T r A U)) (en : FlagEnergy P T g h) :
    ∃ C : ℝ, 0 < C ∧ ∀ M i : ℕ,
      (∫⁻ A, ∫⁻ U, freqProduct ((T M A U).map Prod.fst) (P.out A) i ∂frameLaw k ∂P.ξ) ≤
        ENNReal.ofReal (C * side i ^ ((g-h)/2)) := by
  obtain ⟨C, hC, hE⟩ := en
  refine ⟨2 * C, by positivity, fun M i => ?_⟩
  obtain ⟨ha, hb⟩ := hE M i
  let w := side i ^ (-((g+h)/2))
  have hs := side_pos i
  have hw : 0 < w := Real.rpow_pos_of_pos hs _
  calc
    _ ≤ ENNReal.ofReal w * (∫⁻ A, ∫⁻ U, freqSquare ((T M A U).map Prod.fst) i
            ∂frameLaw k ∂P.ξ) +
        ENNReal.ofReal w⁻¹ * (∫⁻ A, freqSquare (P.out A) i ∂P.ξ) := by
      refine integrate_young P.ξ (measurable_output_square P i) fun A => ?_
      have hU (U : Ortho k) := by
        have := finite M A U
        exact shell_young ((T M A U).map Prod.fst) (P.out A) i hw
      simpa only [lintegral_const, measure_univ, mul_one] using
        integrate_young (frameLaw k) measurable_const hU
    _ ≤ ENNReal.ofReal w * ENNReal.ofReal (C * side i ^ g) +
        ENNReal.ofReal w⁻¹ * ENNReal.ofReal (C * side i ^ (-h)) :=
      add_le_add (mul_le_mul_right ha _) (mul_le_mul_right hb _)
    _ = _ := by
      have ha' : w * (C * side i ^ g) = C * side i ^ ((g-h)/2) := by
        rw [mul_left_comm, ← Real.rpow_add hs, show -((g+h)/2) + g = (g-h)/2 by ring]
      have hb' : w⁻¹ * (C * side i ^ (-h)) = C * side i ^ ((g-h)/2) := by
        rw [mul_left_comm, ← Real.rpow_neg hs.le, ← Real.rpow_add hs,
          show -(-((g+h)/2)) + -h = (g-h)/2 by ring]
      rw [← ENNReal.ofReal_mul hw.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le),
        ha', hb', two_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]

end NullSections
