-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Shading
public import NullSections.GraphWave
import all NullSections.LineMoment
import all NullSections.LineSum

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Graph first moments from the cylinder mean

The line and projection estimates
preserve the given exponent until the comparison with `p.kappa`.
-/

namespace LineMoment

open FlagShear.Plan

/-- Use the cylinder exponent also for the spatial tail of the lifted band. -/
private theorem first_moment_of_mean {m : ℕ} {r κ U : ℝ}
    (mean : Shading.Mean m r κ) (hU : 1 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y),
      μ univ ≤ ENNReal.ofReal U →
      ∀ (K M : ℝ) (n : ℕ), 1 ≤ K → 1 ≤ M → 1 ≤ n →
      ∀ ν : Y → Measure (E m × E 1),
        (∀ᵐ a ∂μ, ν a ≤ ENNReal.ofReal (K * M) • volume) →
        (∀ᵐ a ∂μ, ν a univ ≤ ENNReal.ofReal K) →
        (∀ᵐ a ∂μ, ∀ᵐ p ∂ν a, ‖flagCoords p‖ ≤ K) →
        (∫⁻ a, ∫⁻ x, ‖LineKernel.lift (ν a) n x‖ₑ ^ 2 ∂volume ∂μ) ≤
          ENNReal.ofReal (K * side n ^ r) →
        (∫⁻ a, ∫⁻ v, ENNReal.ofReal (bandSize ((ν a).map (FlagShear.project v)) n)
            ∂matrixLaw 1 m 1 ∂μ) ≤
          ENNReal.ofReal (C * K ^ 2 * M * side n ^ κ) := by
  obtain ⟨B, L, hB, hL, hb⟩ := band_estimates m κ
  have hu := zero_le_one.trans hU
  obtain ⟨A, hA, hc⟩ := mean B U hB hu
  have hH := mul_pos hB Real.pi_pos
  refine ⟨L * A + B * Real.pi * 2 ^ m * U, by positivity, ?_⟩
  intro Y _ μ hμ K M n hK hM hn ν hν hmass hs he
  let F := fun a x ↦ ‖LineKernel.lift (ν a) n x‖ₑ
  have hf : ∀ᵐ a ∂μ, Measurable (F a) := by
    filter_upwards [hmass] with a ha
    have := finite_of_mass ha
    exact (LineKernel.continuous_lift (ν a) n).measurable.eNorm
  have hbound : ∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal (B * (K * M)) := by
    filter_upwards [hν, hmass, hs] with a ha hm hsupport
    exact ae_of_all _ (hb K M n hK hM hn (ν a) ha hm hsupport).1
  have hg := hc μ hμ K M (side n) hK hM (side_pos n) (side_le_one n) F hf hbound he
  have hd : 0 < K * M * side n ^ κ :=
    mul_pos (mul_pos (zero_lt_one.trans_le hK) (zero_lt_one.trans_le hM))
      (Real.rpow_pos_of_pos (side_pos n) κ)
  refine (integrate_majorant hu hμ hK hd hA hL hH hg ?_).trans_eq ?_
  · filter_upwards [hν, hmass, hs] with a ha hm hsupport
    filter_upwards [ae_iff.mpr (matrixLaw_compl_matBox 1 m 1)] with v hv
    exact (hb K M n hK hM hn (ν a) ha hm hsupport).2 v hv
  · congr 1
    ring

end LineMoment

namespace LineSum

open FlagShear.Plan LineSupport

attribute [local instance] matrixLaw_isFinite

/-- Average over the intermediate projections using the product parameter space. -/
private theorem first_moment_of_mean {m : ℕ} {s κ U : ℝ}
    (mean : Shading.Mean m (s - (m + 1 : ℝ)) κ) (h : ℕ) (hU : 1 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [MeasurableSpace X] (ρ : Measure X),
      ρ univ ≤ ENNReal.ofReal U →
      ∀ (K H : ℝ) (n : ℕ), 1 ≤ K → 1 ≤ H → 1 ≤ n →
      ∀ μ : X → Measure (E m × E (h+1)), Measurable μ →
        (∀ᵐ x ∂ρ, μ x ≤ ENNReal.ofReal H • volume) →
        (∀ᵐ x ∂ρ, μ x univ ≤ ENNReal.ofReal K) →
        (∀ᵐ x ∂ρ, ∀ᵐ y ∂μ x, ‖flagCoords y‖ ≤ K) →
        (∫⁻ x, ∫⁻ ζ in {ζ : E (m+(h+1)) | 1/2 ≤ side n * ‖ζ‖ ∧
            side n * ‖ζ‖ ≤ LineEnergy.radius m h},
          ENNReal.ofReal (‖charFun ((μ x).map flagCoords) ζ‖ ^ 2) ∂volume ∂ρ) ≤
            ENNReal.ofReal (K * side n ^ (s - (m : ℝ) - (h + 1 : ℝ))) →
        (∫⁻ x, ∫⁻ W : Mat h (m+1), ∫⁻ v,
          ENNReal.ofReal (bandSize ((projected (μ x) W).map (FlagShear.project v)) n)
            ∂matrixLaw 1 m 1 ∂matrixLaw h (m+1) 2 ∂ρ) ≤
          ENNReal.ofReal (C * K ^ (2 + (h - 1)) * H * side n ^ κ) := by
  let A := max (supportConst m h) (max (densityConst h) (LineEnergy.boxConst h (m+1)).toReal)
  have hsA : supportConst m h ≤ A := le_max_left _ _
  have hdA : densityConst h ≤ A := le_max_of_le_right (le_max_left _ _)
  have heA : (LineEnergy.boxConst h (m+1)).toReal ≤ A := le_max_of_le_right (le_max_right _ _)
  have hA := (one_le_supportConst m h).trans hsA
  have ha := zero_lt_one.trans_le hA
  have hU' : 1 ≤ U * (2 * 2) ^ ((m+1) * h) :=
    one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ (by norm_num))
  obtain ⟨C, hC, hc⟩ := LineMoment.first_moment_of_mean mean hU'
  refine ⟨C * A ^ 2, by positivity, ?_⟩
  intro X _ ρ hρ K H n hK hH hn μ hμ hd hmass hs he
  let ν := fun z : X × Mat h (m+1) ↦ projected (μ z.1) z.2
  have hk := zero_le_one.trans hK
  have hbox : ∀ᵐ W ∂matrixLaw h (m+1) 2, W ∈ matBox h (m+1) 2 :=
    ae_iff.mpr (matrixLaw_compl_matBox _ _ _)
  have hd' : ∀ᵐ z ∂ρ.prod (matrixLaw h (m+1) 2),
      ν z ≤ ENNReal.ofReal (A * K * (K ^ (h - 1) * H)) • volume := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd,
      Measure.quasiMeasurePreserving_fst.ae hs] with z hdz hsz
    exact (projected_le hdz hsz hk z.2).trans (density_le hdA hK hH)
  have hm' : ∀ᵐ z ∂ρ.prod (matrixLaw h (m+1) 2), ν z univ ≤ ENNReal.ofReal (A * K) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmass] with z hz
    exact (projected_mass _ _).le.trans (hz.trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hk hA)))
  have hs' : ∀ᵐ z ∂ρ.prod (matrixLaw h (m+1) 2), ∀ᵐ y ∂ν z, ‖flagCoords y‖ ≤ A * K := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae hbox] with z hsz hz
    exact (ae_projected hsz hz).mono fun _ hy ↦ hy.trans (mul_le_mul_of_nonneg_right hsA hk)
  have hb := hc _ (product_mass m h hU hρ) (A * K) (K ^ (h - 1) * H) n
    (one_le_mul_of_one_le_of_one_le hA hK)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) hH) hn ν hd' hm' hs'
    (averaged_energy heA hn hmass he)
  rw [lintegral_prod _ (aemeasurable_average hμ hmass n)] at hb
  refine hb.trans_eq ?_
  congr 1
  rw [pow_add]
  ring

end LineSum

namespace FlagShear.Plan

variable {k m q j : ℕ} {s z B D M : ℝ} {l : ℕ}
attribute [local instance] matrixLaw_isFinite

/-- The cylinder mean controls the graph first moment at every required
exponent `p.kappa ≤ κ`, with the same polynomial line budget. -/
theorem graph_first_of_mean {κ : ℝ} (mean : Shading.Mean m (s - ((m:ℝ)+1)) κ)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q) (hM : 0 < M) (hD : 1 ≤ D)
    (p : DeepParams m q s z 0) (hl : (s-(m+(q:ℝ)))/2 < l) (hκ : p.kappa ≤ κ) :
    GraphFirstMoment k m q j s B M D p.kappa l := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  let ρ := centerLaw k m (h+1) D
  let U := (ρ univ).toReal + 1
  have hU : 1 ≤ U := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hρ : ρ univ ≤ ENNReal.ofReal U := by
    refine (ENNReal.ofReal_toReal (measure_ne_top ρ univ)).symm.le.trans ?_
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  obtain ⟨C, hC, hline⟩ := LineSum.first_moment_of_mean mean h hU
  let b := 2 + (h - 1)
  refine ⟨M * C, b, by positivity, ?_⟩
  intro Q a R K H J n ha hv hR hmassQ hr hH hn hprof
  let q := h.succ
  let T := lineBudget k m q l s M D R K
  obtain ⟨ht, hmt, hrt, het⟩ := lineBudget_bounds k m q l s M (zero_le_one.trans hD) hr K
  have hpos := zero_lt_one.trans_le hH
  have hfin := center_fourier_ae hk (hm.trans (Nat.le_add_right m q)) (zero_lt_one.trans_le hD)
    hv hM.le p.dim_lt_s
  let f := fullEnv Q q l
  have hfm := measurable_fullEnv Q q l
  have hf := fullEnv_nonneg (q := q) Q l
  have he := hprof.cap_square p.dim_lt_s hfin hpos l n (LineEnergy.radius m h)
  have hweight := recordSquare_le Q q hprof.1 p.dim_lt_s l J n hl
  have ht' := side_pos n
  have hsq := he.trans (ENNReal.ofReal_le_ofReal (hweight.trans
    (mul_le_mul_of_nonneg_right het (by positivity))))
  have hpow : s-((m:ℝ)+q) = s-(m:ℝ)-((h:ℝ)+1) := by unfold q; push_cast; ring
  rw [hpow] at hsq
  have hvol : ∀ᵐ c ∂ρ, clippedCenter Q H f c ≤ ENNReal.ofReal H • volume :=
    (hprof.env_dominates p.dim_lt_s hfin l).mono fun c hc ↦ clippedCenter_le_volume hpos hc
  have hmass (c : Centers k m q) : clippedCenter Q H f c univ ≤ ENNReal.ofReal T := by
    refine ((clippedCenter_le_projectFlag Q hpos hf c) univ).trans ?_
    rw [Measure.map_apply (continuous_projectFlag _ _).measurable MeasurableSet.univ,
      preimage_univ, ← Chart.mass_eq]
    exact hmassQ.trans (ENNReal.ofReal_le_ofReal hmt)
  have hnorm := (ae_clippedCenter_norm_le hv hR (zero_le_one.trans hD) hpos hf).mono
    fun c hc ↦ hc.mono fun y hy ↦ hy.trans hrt
  have hstep := hline ρ hρ T H n ht hH hn (clippedCenter Q H f)
    (measurable_clippedCenter _ _ hfm) hvol (ae_of_all _ hmass) hnorm hsq
  have hfinite := ae_of_all ρ (clippedCenter_finite Q hpos hf)
  refine (sample_lintegral_bandSize_le ha hD hv hfm hfinite n).trans
    ((mul_le_mul_right hstep _).trans ?_)
  rw [← ENNReal.ofReal_mul hM.le]
  have hside := Real.rpow_le_rpow_of_exponent_ge ht' (side_le_one n) hκ
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hside
    (by positivity : 0 ≤ C * T ^ b * H)) hM.le).trans_eq ?_
  unfold T b q
  ring

end FlagShear.Plan

end NullSections
