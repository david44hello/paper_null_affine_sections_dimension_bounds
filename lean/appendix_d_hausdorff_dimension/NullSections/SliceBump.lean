-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SliceCore

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlatSlice

open FlagShear
attribute [local instance] matrixLaw_isFinite

variable {k m q : ℕ} {r : ℝ}

private local instance matBorel (a b : ℕ) :
    @BorelSpace (Mat a b) (inferInstance : EMetricSpace (Mat a b)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin b → Fin a → ℝ))

private local instance matCountable (a b : ℕ) :
    SecondCountableTopology (Mat a b) :=
  inferInstanceAs (SecondCountableTopology (Fin b → Fin a → ℝ))

private theorem integrable_density (d : ℕ) (hr : 0 < r) :
    IsFiniteMeasure ((volume : Measure (E d)).withDensity
      (fun x ↦ ENNReal.ofReal (gaussianWeight r x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hi := integrable_gaussianWeight (m := d) hr
  have hg : 0 ≤ᵐ[volume] gaussianWeight (m := d) r :=
    ae_of_all _ fun x ↦ by change 0 ≤ gaussianWeight r x; unfold gaussianWeight; positivity
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hg).mpr hi)

theorem bump_finite (w : Mat q m) (hr : 0 < r) : IsFiniteMeasure (bump w r) := by
  have := integrable_density (m*q) hr
  unfold bump
  infer_instance

/-- A translation changes the Gaussian transform by a unit phase. -/
theorem bump_fourier (hr : 0 < r) (w : Mat q m) (x : E (m*q))
    (hf : Continuous (flat (m := m) (k := q)))
    (hg : Continuous (unflat (m := m) (k := q)))
    (he : ∀ y : E (m*q), flat (w + unflat y) = flat w + y) :
    (∫ U, bandWave (flat U) x ∂bump w r) =
      bandWave (flat w) x * ((bandGaussianMass (m*q) * bandHeat r x : ℝ) : ℂ) := by
  have hmeas : Measurable (fun x : E (m*q) ↦ ENNReal.ofReal (gaussianWeight r x)) := by
    unfold gaussianWeight
    fun_prop
  have hw : Continuous (fun U : Mat q m ↦ bandWave (flat U) x) := by
    unfold bandWave
    fun_prop
  have hg' : Continuous (fun x : E (m*q) ↦ w + unflat x) := continuous_const.add hg
  rw [bump, integral_map hg'.measurable.aemeasurable hw.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← fourier_gaussianWeight hr x, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ gaussianWeight r y by unfold gaussianWeight; positivity),
    Complex.real_smul, he]
  unfold bandWave
  rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem proj_fourier (hr : 0 < r) (w : Mat q m) (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ]
    (C : Mat k q) (x : E (m*k))
    (hf : Continuous (flat (m := m) (k := k)))
    (hf' : Continuous (flat (m := m) (k := q)))
    (hg : Continuous (unflat (m := m) (k := q)))
    (he : ∀ y : E (m*q), flat (w + unflat y) = flat w + y)
    (hid : ∀ (A : Mat k m) (U : Mat q m),
      inner ℝ (flat (A - U*C)) x = inner ℝ (flat A) x + inner ℝ (flat U) (dual C x)) :
    ‖charFun (proj ξ (bump w r) C) x‖ ^ 2 =
      bandGaussianMass (m*q) ^ 2 * ‖charFun (ξ.map flat) x‖ ^ 2 *
        bandHeat r (dual C x) ^ 2 := by
  have := bump_finite w hr
  have hproj : Continuous (fun p : Mat k m × Mat q m ↦ flat (p.1 - p.2 * C)) := by
    exact hf.comp (continuous_fst.sub (continuous_snd.matrix_mul continuous_const))
  have hchar : charFun (proj ξ (bump w r) C) x =
      charFun (ξ.map flat) x * (∫ U, bandWave (flat U) (dual C x) ∂bump w r) := by
    rw [proj, charFun_apply, charFun_apply, integral_map hproj.measurable.aemeasurable (by fun_prop),
      integral_map hf.measurable.aemeasurable (by fun_prop)]
    refine Eq.trans ?_ (integral_prod_mul (μ := ξ) (ν := bump w r)
      (fun A ↦ bandWave (flat A) x) (fun U ↦ bandWave (flat U) (dual C x)))
    apply integral_congr_ae
    filter_upwards with p
    simp only [bandWave,hid,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [hchar,bump_fourier hr w _ hf' hg he,norm_mul,norm_mul,norm_bandWave,one_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
  ring

/-- Tonelli turns the average over the projection parameter into angular damping. -/
theorem avg_fourier (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] (w : Mat q m) (r : ℝ)
    (hd : Continuous (fun p : Mat k q × E (m*k) ↦ dual p.1 p.2))
    (h : ∀ C x, ‖charFun (proj ξ (bump w r) C) x‖ ^ 2 =
      bandGaussianMass (m*q) ^ 2 * ‖charFun (ξ.map flat) x‖ ^ 2 * bandHeat r (dual C x) ^ 2) :
    (∫⁻ C, flagFourierSquare (proj ξ (bump w r) C) ∂matrixLaw k q (1/2)) =
      ENNReal.ofReal (bandGaussianMass (m*q)^2) * fourierCost ξ q r := by
  have hmeas : Measurable (fun p : Mat k q × E (m*k) ↦
      ENNReal.ofReal (bandGaussianMass (m*q)^2 * ‖charFun (ξ.map flat) p.2‖^2 *
        bandHeat r (dual p.1 p.2)^2)) := by
    have hc := (continuous_charFun (μ := ξ.map flat)).comp
      (continuous_snd (X := Mat k q))
    unfold bandHeat
    apply Measurable.ennreal_ofReal
    exact ((continuous_const.mul (hc.norm.pow 2)).mul
      ((Real.continuous_exp.comp ((continuous_const.mul (hd.norm.pow 2)).neg.div_const _)).pow 2)).measurable
  simp only [flagFourierSquare,h]
  rw [lintegral_lintegral_swap hmeas.aemeasurable,fourierCost,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun C ↦ ENNReal.ofReal_mul (by positivity)

end FlatSlice

end NullSections
