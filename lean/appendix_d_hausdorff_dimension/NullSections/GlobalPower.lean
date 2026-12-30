-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GraphWave
public import NullSections.PowerMoment
public import NullSections.BoxMoment

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

namespace FlagShear.Plan

variable {k m q j : ℕ} {s θ z B M D : ℝ} {l : ℕ} {R K : ℝ}
attribute [local instance] matrixLaw_isFinite

/-- The full graph power moment for the center law and the unit matrix box.
Fixing the support radius and profile bound makes the constant uniform in the
chart, clipping height, record depth and band. -/
theorem graph_power (wave : Tube.WaveKakeya (m+1)) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hq : 1 ≤ q) (hM : 0 < M) (hD : 1 ≤ D) (p : DeepParams m q s z θ)
    (hl : (s-(m+(q:ℝ)))/2 < (l:ℝ)) (hR : 1 ≤ R) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (H : ℝ) (J n : ℕ),
      Q.Valid j s B M → Q.K ⊆ Metric.closedBall 0 R →
      Q.mass ≤ ENNReal.ofReal (M*M) → 1 ≤ H → 1 ≤ n → Profile Q q D s K J →
      (∫⁻ w, ∫⁻ U, ENNReal.ofReal (bandSize (output Q H (fullEnv Q q l)
        (w.1,w.2,U)) n) ^ (m+1) ∂matrixLaw q m 1 ∂centerLaw k m q D) ≤
        ENNReal.ofReal (C * H ^ (m+1) * side n ^ (s-((m:ℝ)+1)-p.ε)) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  let q := h.succ
  let ρ := centerLaw k m q D
  let U := (ρ univ).toReal + 1
  have hU : 1 ≤ U := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hρ : ρ univ ≤ ENNReal.ofReal U := by
    refine (ENNReal.ofReal_toReal (measure_ne_top ρ univ)).symm.le.trans ?_
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  obtain ⟨C,hC,hline⟩ := PowerMoment.projected_power_moment.{0} wave hm h s p.eps_pos hU
  let T := lineBudget k m q l s M D R K
  obtain ⟨ht,hmt,hrt,het⟩ := lineBudget_bounds k m q l s M (zero_le_one.trans hD) hR K
  have ht0 : 0 < T := zero_lt_one.trans_le ht
  refine ⟨C * T ^ (2 * m + 1 + (h - 1) * (m + 1)), mul_pos hC (pow_pos ht0 _), ?_⟩
  intro Q H J n hv hball hmass hH hn hprof
  have hpos := zero_lt_one.trans_le hH
  let f := fullEnv Q q l
  have hf := fullEnv_nonneg (q := q) Q l
  have hfin := center_fourier_ae hk (show 1 ≤ m+q by omega) (zero_lt_one.trans_le hD)
    hv hM.le p.dim_lt_s
  have he := hprof.cap_square p.dim_lt_s hfin hpos l n (LineEnergy.radius m h)
  have hweight := recordSquare_le Q q hK p.dim_lt_s l J n hl
  have ht' := side_pos n
  have hsq := he.trans (ENNReal.ofReal_le_ofReal (hweight.trans
    (mul_le_mul_of_nonneg_right het (by positivity))))
  have hpow : s-((m:ℝ)+q) = s-(m:ℝ)-((h:ℝ)+1) := by unfold q; push_cast; ring
  rw [hpow] at hsq
  have hvol : ∀ᵐ c ∂ρ, clippedCenter Q H f c ≤ ENNReal.ofReal H • volume :=
    (hprof.env_dominates p.dim_lt_s hfin l).mono fun c hc ↦ clippedCenter_le_volume hpos hc
  have htotal (c : Centers k m q) : clippedCenter Q H f c univ ≤ ENNReal.ofReal T := by
    refine ((clippedCenter_le_projectFlag Q hpos hf c) univ).trans ?_
    rw [Measure.map_apply (continuous_projectFlag _ _).measurable MeasurableSet.univ,
      preimage_univ, ← Chart.mass_eq]
    exact hmass.trans (ENNReal.ofReal_le_ofReal hmt)
  have hnorm := (ae_clippedCenter_norm_le hv hball (zero_le_one.trans hD) hpos hf).mono
    fun c hc ↦ hc.mono fun y hy ↦ hy.trans hrt
  refine le_trans ?_ (hline ρ hρ T H n ht hH hn (clippedCenter Q H f)
    (measurable_clippedCenter _ _ (measurable_fullEnv Q q l)) hvol (ae_of_all _ htotal) hnorm hsq)
  refine lintegral_mono fun w ↦ ?_
  have : IsFiniteMeasure (clippedCenter Q H f w) := clippedCenter_finite Q hpos hf w
  simp only [output_eq, center, Prod.mk.eta]
  exact power_project_le (clippedCenter Q H f w) n

end FlagShear.Plan

end NullSections
