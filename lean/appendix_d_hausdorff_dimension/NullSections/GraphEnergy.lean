-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GraphBands
public import NullSections.BandAverage

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory

namespace FlagShear

attribute [local instance] matrixLaw_isFinite
variable {k m q j : ℕ} {s B D M H : ℝ} {Q : Chart k m}

theorem box_integral_le {g : Params k m q → ℝ≥0∞} (hg : Measurable g)
    (hD : 1 ≤ D) :
    (∫⁻ t, g t ∂boxLaw k m q D) ≤
      ∫⁻ c, ∫⁻ U, g (c.1,c.2,U) ∂matrixLaw q m 1 ∂centerLaw k m q D := by
  have hmc : Measurable (fun p : Centers k m q × Mat q m ↦ g (p.1.1,p.1.2,p.2)) :=
    hg.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [boxLaw, centerLaw, lintegral_prod _ hg.aemeasurable,
    lintegral_prod _ hmc.lintegral_prod_right'.aemeasurable]
  refine lintegral_mono fun A ↦ ?_
  have hA : Measurable (fun t ↦ g (A,t)) := hg.comp measurable_prodMk_left
  rw [lintegral_prod _ hA.aemeasurable]
  exact lintegral_mono' (matrixLaw_mono hD) le_rfl

namespace Plan

variable {a : Plan Q.ξ q} {f : Envelope k m q}

def annularSquare (Q : Chart k m) (H D : ℝ) (f : Envelope k m q) (n : ℕ) :=
  ∫⁻ c, energyOn (region (m+q) (flagAnnulusRadius q m) (side n))
    ((clippedCenter Q H f c).map flagCoords) ∂centerLaw k m q D

/-- Finiteness on almost all intermediate projections before sampling the
original direction. It suffices to know that the envelope is nonnegative. -/
theorem center_finite (hv : Q.Valid j s B M) (hM : 0 ≤ M) (hs : (m:ℝ)+q < s)
    (hH : 0 < H) (hf : ∀ c y, 0 ≤ f c y) (D : ℝ) :
    ∀ᵐ c ∂centerLaw k m q D, IsFiniteMeasure (clippedCenter Q H f c) := by
  obtain ⟨_,_,_,_,hp⟩ := projectFlag_L2 (m := m) (q := q) k D (s := s) (by push_cast; exact hs)
  filter_upwards [(hp Q.avg _ (mul_nonneg hM ENNReal.toReal_nonneg) (hv.avg_growth hM)).1]
    with c hc
  apply isFiniteMeasure_of_le (Q.avg.map (projectFlag c.1 c.2))
  rw [hc.1]
  apply withDensity_mono
  refine ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal ?_
  exact (le_abs_self _).trans ((CapQuotient.abs_cap_le hH (hf c x)).trans_eq
    (abs_of_nonneg (src_nonneg _ c x)))

theorem output_square_le (ha : a.law ≤ boxLaw k m q D) (hD : 1 ≤ D)
    (hfinite : ∀ᵐ c ∂centerLaw k m q D, IsFiniteMeasure (clippedCenter Q H f c))
    (hf : Measurable (Function.uncurry f)) {n : ℕ} (hn : 0 < n) :
    (∫⁻ t, ENNReal.ofReal (amplitudeSquare (output Q H f t) n) ∂a.law) ≤
      flagAnnulusConst q m * ENNReal.ofReal (side n ^ q) * annularSquare Q H D f n := by
  let g := fun t ↦ energyOn (outputBand m n) (output Q H f t)
  have hg : Measurable g := measurable_energyOn (ν := output Q H f)
    (measurable_output_charFun Q H hf) _
  have hcenter : ∀ᵐ t ∂a.law, IsFiniteMeasure (clippedCenter Q H f (center t)) := by
    have hb : a.CenterBound D (matrixLaw q m 1 univ) := by
      have hl := Measure.map_mono ha measurable_center
      rw [boxLaw_center] at hl
      refine hl.trans (Measure.le_iff.mpr fun T _ ↦ ?_)
      exact mul_le_mul_right (Measure.prod_mono le_rfl (matrixLaw_mono hD) T) _
    exact hb.ae hfinite
  calc
    _ ≤ ∫⁻ t, g t ∂a.law := by
      apply lintegral_mono_ae
      filter_upwards [hcenter] with t ht
      have : IsFiniteMeasure (clippedCenter Q H f (center t)) := ht
      have : IsFiniteMeasure (output Q H f t) := by rw [output_eq]; infer_instance
      exact amplitudeSquare_le _ _
    _ ≤ ∫⁻ t, g t ∂boxLaw k m q D := lintegral_mono' ha le_rfl
    _ ≤ _ := by
      refine (box_integral_le hg hD).trans ?_
      unfold annularSquare
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
        (flagAnnulusConst_ne_top _ _) ENNReal.ofReal_ne_top)]
      apply lintegral_mono_ae
      filter_upwards [hfinite] with c hc
      have : IsFiniteMeasure (clippedCenter Q H f c) := hc
      have hb : outputBand m n = region m 2 (side n) := by
        ext x
        simp [outputBand,region,hn.ne']
      simp only [g, output_eq, hb, center, Prod.mk.eta]
      exact flagAnnulus_le _ (side_pos n)

theorem measurable_amplitudeSquare (Q : Chart k m) (H : ℝ) {f : Envelope k m q}
    (hf : Measurable (Function.uncurry f)) (n : ℕ) :
    Measurable (fun t ↦ amplitudeSquare (output Q H f t) n) :=
  (((measurable_amplitude (measurable_output_charFun Q H hf) n).norm.pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

/-- The zero band needs only a bound on the output mass and the frequency
volume. In particular no negative power of the frequency is used here. -/
theorem output_square_zero_le (hν : ∀ᵐ t ∂a.law, output Q H f t univ ≤ Q.avg univ) :
    (∫⁻ t, ENNReal.ofReal (amplitudeSquare (output Q H f t) 0) ∂a.law) ≤
      volume (Metric.closedBall (0 : E m) 2) * (Q.avg univ)^2 * Q.ξ univ := by
  have hu : a.law univ = Q.ξ univ := by
    have h := congrArg (fun μ : Measure (Mat k m) ↦ μ univ) a.marginal
    simpa only [Measure.map_apply measurable_direction MeasurableSet.univ, preimage_univ] using h
  have hb : outputBand m 0 = Metric.closedBall (0 : E m) 2 := by
    ext x
    simp [outputBand,side,Metric.mem_closedBall]
  rw [← hu,← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [hν] with t ht
  let ν := output Q H f t
  have : IsFiniteMeasure ν := ⟨ht.trans_lt (measure_lt_top _ _)⟩
  refine (amplitudeSquare_le ν 0).trans ?_
  rw [hb,mul_comm,← setLIntegral_const]
  refine lintegral_mono fun ξ ↦ ?_
  calc
    _ ≤ ENNReal.ofReal ((ν.real univ)^2) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le _) 2)
    _ = (ν univ)^2 := by
      rw [ENNReal.ofReal_pow measureReal_nonneg,Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := pow_le_pow_left ht 2

end Plan
end FlagShear

end NullSections
