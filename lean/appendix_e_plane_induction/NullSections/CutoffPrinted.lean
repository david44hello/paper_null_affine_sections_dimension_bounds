-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.HigherTube
public import NullSections.FlagIndex

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {b m : ℕ}

private theorem cp_output_finite (R : Chart b m) :
    IsFiniteMeasure (jointOutputMeasure R.ξ R.out) := by
  have h : jointOutputMeasure R.ξ R.out =
      R.joint.map (fun p : Sample b m => (p.1, PA p.1 p.2)) :=
    jointOutputMeasure_eq_map_jointSpatialMeasure R.ξ R.σ
  rw [h]
  infer_instance

private theorem cp_mollify_measurable {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) (r : ℝ)
    (μ : Measure (Z b m)) [IsFiniteMeasure μ] :
    Measurable (fun a : Mat b m × E m => mollifyProj ψ r μ a.1 a.2) := by
  have hc : Continuous (fun p : (Mat b m × E m) × Z b m =>
      dilate m ψ r (p.1.2 - PA p.1.1 p.2)) :=
    continuous_const.mul (hs.1.continuous.comp
      (((continuous_snd.comp continuous_fst).sub
        (continuous_PA.comp ((continuous_fst.comp continuous_fst).prodMk
          continuous_snd))).const_smul r⁻¹))
  exact hc.stronglyMeasurable.integral_prod_right.measurable

private theorem cp_side_mul (L n : ℕ) (t : ℝ) : side (L*n) ^ t = side n ^ ((L:ℝ)*t) := by
  have h : side (L*n) = side n ^ (L:ℝ) := by
    rw [Real.rpow_natCast]
    unfold side
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [h, ← Real.rpow_mul (side_pos n).le]

/-- The integral of the trace is at most the pairing plus an error that tends to zero. -/
private theorem cp_trace_zero {R : Chart b m} {T : Mat b m × E m → ℝ} (hT : IsTrace R T)
    {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ)
    (hp : Tendsto (fun n => pairing R ψ n) atTop (𝓝 0)) :
    ∫⁻ a, ENNReal.ofReal (T a) ∂jointOutputMeasure R.ξ R.out = 0 := by
  have := cp_output_finite R
  set Λ := jointOutputMeasure R.ξ R.out with hΛ
  have hbound : ∀ n : ℕ, ∫⁻ a, ENNReal.ofReal (T a) ∂Λ ≤ pairing R ψ n +
      eLpNorm (fun a => mollifyProj ψ (side n) R.avg a.1 a.2 - T a) 2 Λ *
        Λ univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal) := by
    intro n
    have hm := cp_mollify_measurable hs (side n) R.avg
    have hd : AEStronglyMeasurable
        (fun a => mollifyProj ψ (side n) R.avg a.1 a.2 - T a) Λ :=
      hm.aestronglyMeasurable.sub hT.1
    calc
      ∫⁻ a, ENNReal.ofReal (T a) ∂Λ ≤
          ∫⁻ a, (ENNReal.ofReal (mollifyProj ψ (side n) R.avg a.1 a.2) +
            ‖mollifyProj ψ (side n) R.avg a.1 a.2 - T a‖ₑ) ∂Λ := by
        refine lintegral_mono fun a => ?_
        rw [Real.eNorm_eq_ofReal_abs]
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        linarith [neg_abs_le (mollifyProj ψ (side n) R.avg a.1 a.2 - T a)]
      _ = pairing R ψ n +
          eLpNorm (fun a => mollifyProj ψ (side n) R.avg a.1 a.2 - T a) 1 Λ := by
        rw [lintegral_add_left hm.ennreal_ofReal, eLpNorm_one_eq_lintegral_eNorm hd]
        rfl
      _ ≤ _ := by
        gcongr
        exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hd
  have hfin : Λ univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hlim := hp.add (ENNReal.Tendsto.mul_const (hT.2.2 ψ hs) (Or.inr hfin))
  rw [zero_mul, add_zero] at hlim
  exact le_antisymm (ge_of_tendsto' hlim hbound) zero_le

/-- A bound on a range of sides with an arbitrarily small loss gives the bound at every side. -/
private theorem cp_rescale {F : ℕ → ℝ≥0∞} {a β γ : ℝ} (ha : 0 < a) (hγ : β < γ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ n : ℕ, side l ^ a ≤ side n →
      F n ≤ ENNReal.ofReal (side l ^ (-ε) * side n ^ γ)) :
    ∀ᶠ n in atTop, F n ≤ ENNReal.ofReal (side n ^ β) := by
  obtain ⟨L, hL⟩ := exists_nat_ge (max 1 a⁻¹)
  have hL1 : (1:ℝ) ≤ L := (le_max_left _ _).trans hL
  have hL0 : (0:ℝ) < L := by linarith
  have hLa : 1 ≤ (L:ℝ) * a := (inv_le_iff_one_le_mul₀ ha).mp ((le_max_right _ _).trans hL)
  have hLn : 0 < L := by exact_mod_cast hL0
  have hlim : Tendsto (fun n : ℕ => L*n) atTop atTop := tendsto_id.const_mul_atTop' hLn
  filter_upwards [hlim.eventually (h ((γ-β)/L) (div_pos (sub_pos.mpr hγ) hL0))] with n hn
  have h1 : side (L*n) ^ a ≤ side n := by
    rw [cp_side_mul]
    exact (Real.rpow_le_rpow_of_exponent_ge (side_pos n) (side_le_one n) hLa).trans_eq
      (Real.rpow_one _)
  refine (hn n h1).trans_eq ?_
  rw [cp_side_mul, ← Real.rpow_add (side_pos n)]
  congr 2
  field_simp
  ring

/-- CutoffInput follows from the cited statement CutoffPrinted. The assumed power decay of the
mollified pairing makes the trace vanish. -/
theorem cutoff_input (printed : CutoffPrinted) : CutoffInput := by
  intro b m R g h B M hm hb hB hM hh hK hξ hon hmass havg hout hhg hdeep ψ hs heven β hβ
  rcases eq_or_ne R.mass 0 with hzero | hzero
  · exact Eventually.of_forall fun n => (pairing_zero R hzero ψ n).le.trans zero_le
  have hgb : g ≤ b := avg_dim_bound (pos_iff_ne_zero.mpr hzero) (hh.trans_lt hhg) hM havg
  obtain ⟨T, hT, hrange⟩ :=
    printed b m R g h B M hm hb hB hM hh hgb hhg hK hξ hon hmass havg hout
  have hp : Tendsto (fun n => pairing R ψ n) atTop (𝓝 0) := by
    obtain ⟨c, hc, hbound⟩ := hdeep ψ hs heven
    have hlim := ENNReal.tendsto_ofReal (side_power_small hc)
    rw [ENNReal.ofReal_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) hbound
  obtain ⟨γ, hγ, hγ'⟩ := exists_between (max_lt (show 0 < (g-h)/2 by linarith) hβ)
  obtain ⟨a, ha, hbound⟩ := hrange (cp_trace_zero hT hs hp) ψ hs γ
    ((le_max_left _ _).trans_lt hγ) hγ'
  exact cp_rescale ha ((le_max_right _ _).trans_lt hγ) hbound

end NullSections
