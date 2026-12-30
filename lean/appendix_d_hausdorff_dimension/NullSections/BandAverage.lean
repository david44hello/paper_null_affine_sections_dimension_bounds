-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GraphPlan
public import NullSections.DyadicTest

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory
namespace FlagShear.Plan

variable {k m q j : ℕ} {Q : Chart k m} {s B M : ℝ}

/-- Joint measurement of the Gaussian band difference. -/
theorem measurable_bandDifference {X : Type} [MeasurableSpace X] {g : X → E m → ℝ}
    (hg : Measurable (Function.uncurry g)) (J : ℕ) :
    Measurable (fun p : X × E m ↦ bandDifference J p.2 (g p.1)) := by
  have hw : Continuous (gaussianWeight (m := m) (side J)) := by
    unfold gaussianWeight
    fun_prop
  have h₁ : Measurable (fun z : (X × E m) × E m ↦ gaussianWeight (side J) (z.1.2-z.2)) :=
    hw.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have h₂ : Measurable (fun z : (X × E m) × E m ↦ g z.1.1 z.2 - g z.1.1 z.1.2) :=
    (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
      (hg.comp measurable_fst)
  exact ((h₁.mul h₂).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem out_univ (Q : Chart k m) (A : Mat k m) :
    Q.out A univ = Q.σ A univ := by
  have hpa : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  change ((Q.σ A).map (PA A)) univ = _
  rw [Measure.map_apply hpa MeasurableSet.univ, preimage_univ]

theorem integral_out_mass (a : Plan Q.ξ q) : (∫⁻ t, Q.σ (direction t) univ ∂a.law) = Q.mass := by
  have he := lintegral_map (μ := a.law) (Q.σ.measurable_coe MeasurableSet.univ)
    (measurable_direction (q := q))
  rw [a.marginal] at he
  rw [← he, Q.mass_eq,Q.avg_apply MeasurableSet.univ]

/-- Sign can depend on the flag. The ball bound is checked only on the
original law, before estimating the remaining source square. -/
theorem test_average (a : Plan Q.ξ q) (hv : Q.Valid j s B M) (hM : 0 ≤ M)
    {ν : Params k m q → Measure (E m)} (hν : ∀ᵐ t ∂a.law, IsFiniteMeasure (ν t))
    (n J : ℕ) (hg : Measurable (Function.uncurry (fun t ↦ dyadicBands (ν t) n)))
    (hf : Measurable (fun t ↦ amplitudeSquare (ν t) n))
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hsrc : (∫⁻ t, ENNReal.ofReal (amplitudeSquare (ν t) n) ∂a.law) ≤ ENNReal.ofReal X)
    (hmass : Q.mass ≤ ENNReal.ofReal Y) :
    (∫⁻ w, ENNReal.ofReal |bandDifference J (PA (direction w.1) w.2)
        (dyadicBands (ν w.1) n)| ∂samples Q a) ≤
      ENNReal.ofReal (fourierBandDiffConst m 2 * middleWeight J n *
        √(X * (side n ^ (-(m:ℝ)) * Q.effectiveOutput M n * Y))) := by
  let K := fourierBandDiffConst m 2 * middleWeight J n
  let T := side n ^ (-(m:ℝ)) * Q.effectiveOutput M n
  let f := fun t ↦ amplitudeSquare (ν t) n
  let g := fun t : Params k m q ↦ T * (Q.σ (direction t) univ).toReal
  have hK : 0 ≤ K := mul_nonneg (fourierBandDiffConst_nonneg _ _) (middleWeight_nonneg _ _)
  have he := Q.effectiveOutput_nonneg hM n
  have ht := side_pos n
  have hT : 0 ≤ T := mul_nonneg (Real.rpow_nonneg ht.le _) he
  have hgm : Measurable g :=
    measurable_const.mul ((Q.σ.measurable_coe MeasurableSet.univ).comp
      measurable_direction).ennreal_toReal
  have hgb : (∫⁻ t, ENNReal.ofReal (g t) ∂a.law) ≤ ENNReal.ofReal (T*Y) * 1 := by
    rw [mul_one, ENNReal.ofReal_mul hT]
    unfold g
    simp_rw [ENNReal.ofReal_mul hT, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,integral_out_mass a]
    exact mul_le_mul_right hmass _
  have hcs := dop_cauchy hf hgm (fun _ ↦ amplitudeSquare_nonneg _ _)
    (fun _ ↦ mul_nonneg hT ENNReal.toReal_nonneg) hK hX (mul_nonneg hT hY)
    (by simpa only [mul_one] using hsrc : (∫⁻ t, ENNReal.ofReal (f t) ∂a.law) ≤
      ENNReal.ofReal X * 1) hgb
  rw [mul_one] at hcs
  have htest := (measurable_bandDifference hg J).abs.ennreal_ofReal
  have hmap := a.lintegral_tests (f := fun p ↦
    ENNReal.ofReal |bandDifference J p.2 (dyadicBands (ν p.1) n)|) htest
  rw [hmap]
  apply le_trans _ hcs
  apply lintegral_mono_ae
  filter_upwards [hν,a.ae_direction hv.ae_out_ball_le_effectiveOutput] with t hfin hb
  have : IsFiniteMeasure (ν t) := hfin
  have : IsFiniteMeasure (Q.out (direction t)) := by
    constructor
    rw [out_univ]
    exact measure_lt_top _ _
  have hball (u : E m) :
      (Q.out (direction t)).real (Metric.closedBall u (side n)) ≤ Q.effectiveOutput M n :=
    ENNReal.toReal_le_of_le_ofReal he (hb n u)
  have h := test_dyadicBand (ν t) (Q.out (direction t)) n J hball
  rw [Measure.real, out_univ] at h
  exact h

end FlagShear.Plan

end NullSections
