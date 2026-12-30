-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.DirectBand

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m q j : ℕ} {s B D M H α Z Y K c : ℝ} {Q : Chart k m} {U : ℝ≥0∞}

/-- If every band has an absolute first-moment gain, the split into two
frequency ranges is unnecessary. -/
theorem Resolution.Represents.all_bands {F : Resolution Q q}
    (rep : F.Represents) (hv : Q.Valid j s B M) (hjq : j ≤ q)
    (J : ℕ) (hK : 0 ≤ K) (hc : 0 ≤ c) (hc₂ : c ≤ 2) (hcα : c < α)
    (hb : ∀ n, (∫ w, ‖F.diff J w n‖ ∂F.law) ≤ K * middleWeight J n * side n ^ α) :
    Q.gaussian J ≤ K * side J ^ c * dyadicPowerConst (α-c) +
      side J ^ (-(m:ℝ)) * (∫ w, F.lost w ∂F.law) := by
  obtain ⟨hint,hgauss⟩ := Q.gaussian_evaluation J
  have hga : Integrable (gaussianAt Q J) (F.law.map F.point) := F.marginal ▸ hint
  rw [hgauss,← F.marginal,integral_map F.point_meas.aemeasurable hga.aestronglyMeasurable]
  let A := side J ^ (-(m:ℝ))
  have hi : Integrable (fun x ↦ gaussianAt Q J (F.point x)) F.law :=
    hga.comp_measurable F.point_meas
  have hl := rep.loss_integrable.const_mul (side J ^ (-(m:ℝ)))
  have hg := (hasSum_side_rpow (sub_pos.mpr hcα)).mul_left (K * side J ^ c)
  rw [← hg.tsum_eq, ← integral_const_mul, ← sub_le_iff_le_add, ← integral_sub hi hl]
  refine integral_le_costs (F := fun n w ↦ F.diff J w n) (hi.sub hl)
    (rep.diff_integrable J) hg.summable ?_ ?_
  · intro i
    have hJ := side_pos J
    have ht := side_pos i
    refine (hb i).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (deep_multiplier_le (div_pos hJ ht) hc hc₂) hK) (Real.rpow_nonneg ht.le α)).trans_eq ?_)
    rw [Real.div_rpow hJ.le ht.le,Real.rpow_sub ht]
    ring
  filter_upwards [rep.aux_lip,rep.dominated,rep.continuous,rep.projection,rep.series,
    rep.smooth,rep.bounded_band,rep.summable,rep.vanishes hv hjq]
    with w hw hdom hcont hproj hsum hsm hb' hs hz
  obtain ⟨_,hlip⟩ := hw
  refine ⟨_,sub_le_iff_le_add.mpr (gaussianAt_le_of_dominated Q J (F.point w).1 (F.point w).2
    hlip.continuous.measurable hdom hcont hproj),?_⟩
  exact band_recombine J (F.loc w) hsm hb' hs hsum hz

namespace FlagShear.Plan

variable {a : Plan Q.ξ q} {f : Envelope k m q}

theorem SampleSquares.gaussian_le (h : SampleSquares Q a H f Z α)
    (hZ : 0 ≤ Z) (hY : 0 ≤ Y) (hm : Q.mass ≤ ENNReal.ofReal Y)
    (hf : Measurable (Function.uncurry f)) (hfin : ∀ᵐ t ∂a.law, IsFiniteMeasure (output Q H f t))
    (hw : (raw Q a H f).Weak) (hv : Q.Valid j s B M) (hjq : j ≤ q)
    (J : ℕ) (hc : 0 ≤ c) (hc₂ : c ≤ 2) (hcα : c < α) :
    Q.gaussian J ≤ fourierBandDiffConst m 2 * √(Z*Y) * side J ^ c * dyadicPowerConst (α-c) +
      side J ^ (-(m:ℝ)) * (∫ w, (Q.avg univ).toReal -
        (clipped Q H f w.1 univ).toReal ∂samples Q a) := by
  have hb := h.control hZ hY hm hf hfin hw
  have hs := hw.ae_summable (C := fourierBandConst m 2 * √(Z*Y)) (hc.trans_lt hcα)
    0 (fun n _ ↦ (hb n).1)
  have rep := hw.represents hs
  have hK := mul_nonneg (fourierBandDiffConst_nonneg m 2) (Real.sqrt_nonneg (Z*Y))
  refine (rep.all_bands hv hjq J hK hc hc₂ hcα ?_).trans_eq ?_
  · intro i
    exact ((hb i).2 J).trans_eq (by ring)
  congr 2
  apply integral_congr_ae
  filter_upwards [hw.ae_source_mass] with w hw'
  change ((raw Q a H f).source w univ).toReal - _ = _
  rw [hw']
  rfl

theorem SampleSquares.gaussian_cap (h : SampleSquares Q a H f Z α)
    (hZ : 0 ≤ Z) (hY : 0 ≤ Y) (hm : Q.mass ≤ ENNReal.ofReal Y)
    (ha : a.CenterBound D U) (hv : Q.Valid j s B M) (hM : 0 ≤ M) (hs : (m:ℝ)+q < s)
    (hjq : j ≤ q) (hH : 0 < H) (hg : MemLp (pull (src Q q)) 2 (jointLaw Q a))
    (hf : Majorant Q a f) (J : ℕ) (hc : 0 ≤ c) (hc₂ : c ≤ 2) (hcα : c < α) :
    Q.gaussian J ≤ fourierBandDiffConst m 2 * √(Z*Y) * side J ^ c * dyadicPowerConst (α-c) +
      side J ^ (-(m:ℝ)) * (lpNorm (pull (src Q q)) 2 (jointLaw Q a) *
        lpNorm (pull f) 2 (jointLaw Q a) / H) := by
  refine (h.gaussian_le hZ hY hm hf.measurable (ha.output_finite hv hM hs hH hf)
    (ha.weak hv hM hs hH hf) hv hjq J hc hc₂ hcα).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha.loss hv hM hs hH hg hf)
    (Real.rpow_nonneg (side_pos _).le _))

end FlagShear.Plan

end NullSections
