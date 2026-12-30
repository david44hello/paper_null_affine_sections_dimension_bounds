-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.MovingModel
public import NullSections.GraphMoment
public import NullSections.LineSum

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear.Plan

variable {k m q j : ℕ} {s z θ B D M : ℝ} {l : ℕ}
attribute [local instance] matrixLaw_isFinite

theorem lineBudget_bounds (k m q l : ℕ) (s M : ℝ) {D R : ℝ} (hD : 0 ≤ D) (hR : 1 ≤ R) (K : ℝ) :
    let T := lineBudget k m q l s M D R K
    1 ≤ T ∧ M*M ≤ T ∧ centerRadius k m q D R ≤ T ∧
    projectedFactor s (m+(q:ℝ)) l ^ 2 * (gainFactor (m+q) l * K)^2 ≤ T := by
  intro T
  have hpos := zero_le_one.trans hR
  have h₁ := le_centerRadius k m q hD hpos
  have h₂ : 0 ≤ projectedFactor s (m+(q:ℝ)) l ^ 2 * (gainFactor (m+q) l * K)^2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold T lineBudget
  unfold centerRadius at *
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

/-- First moment in graph coordinates, with a polynomial dependence on the
radius of the source. The input from the wave paper is used only here. -/
theorem graph_first_moment (wave : Tube.WaveKakeya (m+1)) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hq : 1 ≤ q) (hM : 0 < M) (hD : 1 ≤ D) (p : DeepParams m q s z 0)
    (hl : (s-(m+(q:ℝ)))/2 < l) :
    GraphFirstMoment k m q j s B M D p.kappa l := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  let ρ := centerLaw k m (h+1) D
  let U := (ρ univ).toReal + 1
  have hU : 1 ≤ U := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hρ : ρ univ ≤ ENNReal.ofReal U := by
    refine (ENNReal.ofReal_toReal (measure_ne_top ρ univ)).symm.le.trans ?_
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  obtain ⟨C,hC,hline⟩ := LineSum.first_moment.{0} wave hm h s p.eps_pos hU
  let b := 2 + (h - 1)
  refine ⟨M*C,b,by positivity,?_⟩
  intro Q a R K H J n ha hv hR hm' hr hH hn hprof
  let q := h.succ
  let T := lineBudget k m q l s M D R K
  obtain ⟨ht,hmt,hrt,het⟩ := lineBudget_bounds k m q l s M (zero_le_one.trans hD) hr K
  have hpos := zero_lt_one.trans_le hH
  have hfin := center_fourier_ae hk (show 1 ≤ m+q by omega) (zero_lt_one.trans_le hD)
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
      preimage_univ,← Chart.mass_eq]
    exact hm'.trans (ENNReal.ofReal_le_ofReal hmt)
  have hnorm := (ae_clippedCenter_norm_le hv hR (zero_le_one.trans hD) hpos hf).mono
    fun c hc ↦ hc.mono fun y hy ↦ hy.trans hrt
  have hstep := hline ρ hρ T H n ht hH hn (clippedCenter Q H f)
    (measurable_clippedCenter _ _ hfm) hvol (ae_of_all _ hmass) hnorm hsq
  have hfinite := ae_of_all ρ (clippedCenter_finite Q hpos hf)
  refine (sample_lintegral_bandSize_le ha hD hv hfm hfinite n).trans
    ((mul_le_mul_right hstep _).trans ?_)
  rw [← ENNReal.ofReal_mul hM.le]
  have hκ : p.kappa ≤ (s-((m:ℝ)+1)-p.ε)/((m:ℝ)+1) := by
    simp only [DeepParams.kappa,singularKappa,mul_zero,sub_zero]
    exact min_le_left _ _
  have he' := Real.rpow_le_rpow_of_exponent_ge ht' (side_le_one n) hκ
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he'
    (by positivity : 0 ≤ C * T ^ b * H)) hM.le).trans_eq ?_
  unfold T b q
  ring

end FlagShear.Plan

end NullSections
