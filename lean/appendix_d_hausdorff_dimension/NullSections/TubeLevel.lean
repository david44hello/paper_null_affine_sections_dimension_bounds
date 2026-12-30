-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.FlagShear
public import NullSections.Shading
public import NullSections.Tube

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.Shading

/-! ### Level sets of cylinder averages in three dimensions -/

/-- Charge the threshold everywhere and the amplitude bound on the exceptional set. -/
private theorem lintegral_le_level {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ≥0∞} {a C : ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (h : ∀ᵐ x ∂μ, g x ≤ C) (hout : ∀ x ∉ s, g x ≤ a) :
    (∫⁻ x, g x ∂μ) ≤ a * μ univ + C * μ s := by
  calc
    _ ≤ ∫⁻ x, a + s.indicator (fun _ ↦ C) x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      by_cases hxs : x ∈ s
      · rw [indicator_of_mem hxs]
        exact hx.trans le_add_self
      · exact (hout x hxs).trans le_self_add
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hs]

/-- A large maximal average gives a translate on which the level set has density
at least `b`. The strict hypothesis suffices even if the supremum is not attained. -/
theorem dense_tube {t M b : ℝ} (ht : 0 < t) (hM : 0 < M) (hb : 0 < b)
    (ω : Tube.Direction 3) (f : E 3 → ℝ≥0∞) (hf : Measurable f)
    (h : ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal M)
    (hbig : ENNReal.ofReal (2 * M * b) < Tube.maximal (Tube.cylinder t) f ω) :
    ∃ x : E 3, ENNReal.ofReal b * volume (Tube.cylinder t ω) ≤
      volume ({y | ENNReal.ofReal (M * b) ≤ f y} ∩ Tube.translate x (Tube.cylinder t ω)) := by
  obtain ⟨h0, htop⟩ := Tube.cylinder_volume ht ω
  rw [Tube.maximal, ENNReal.lt_div_iff_mul_lt (.inl h0) (.inl htop)] at hbig
  obtain ⟨x, hx⟩ := lt_iSup_iff.mp hbig
  refine ⟨x, ?_⟩
  have hS : MeasurableSet {y | ENNReal.ofReal (M * b) ≤ f y} :=
    measurableSet_le measurable_const hf
  have hupper := lintegral_le_level (g := f) (a := ENNReal.ofReal (M * b))
    (μ := volume.restrict (Tube.translate x (Tube.cylinder t ω))) hS
    (ae_restrict_of_ae h) (fun _ hy ↦ le_of_not_ge hy)
  rw [Measure.restrict_apply_univ, Tube.volume_translate, Measure.restrict_apply hS] at hupper
  by_contra! hsmall
  apply hx.not_ge
  refine hupper.trans ?_
  rw [show 2 * M * b = M * b + M * b by ring, ENNReal.ofReal_add (by positivity)
    (by positivity), add_mul]
  refine add_le_add le_rfl ?_
  conv_rhs => rw [ENNReal.ofReal_mul hM.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsmall.le bot_le

private theorem maximal_le {t M : ℝ} (ht : 0 < t) (f : E 3 → ℝ≥0∞)
    (h : ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal M) (ω : Tube.Direction 3) :
    Tube.maximal (Tube.cylinder t) f ω ≤ ENNReal.ofReal M := by
  obtain ⟨h0, htop⟩ := Tube.cylinder_volume ht ω
  rw [Tube.maximal, ENNReal.div_le_iff h0 htop]
  refine iSup_le fun x ↦ ?_
  calc
    _ ≤ ∫⁻ _ in Tube.translate x (Tube.cylinder t ω), ENNReal.ofReal M :=
      lintegral_mono_ae (ae_restrict_of_ae h)
    _ = _ := by rw [setLIntegral_const, Tube.volume_translate]

private theorem slope_mass : matrixLaw 1 2 1 univ = ENNReal.ofReal 4 := by
  rw [FlagShear.matrixLaw_univ, mul_one, mul_one, ← ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- The slope law on the unit box has total mass four. -/
theorem mean_le_trivial {t M : ℝ} (ht : 0 < t) (hM : 0 < M) (f : E 3 → ℝ≥0∞)
    (h : ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal M) :
    (∫⁻ v, Tube.maximal (Tube.cylinder t) f (slopeDir v) ∂matrixLaw 1 2 1) ≤
      ENNReal.ofReal (4 * M) := by
  calc
    _ ≤ ∫⁻ _, ENNReal.ofReal M ∂matrixLaw 1 2 1 :=
      lintegral_mono fun v ↦ maximal_le ht f h (slopeDir v)
    _ = _ := by rw [lintegral_const, slope_mass, ← ENNReal.ofReal_mul hM.le, mul_comm M]

/-- Convert the measure bound on bad slopes into a mean bound using the square
integral of a single amplitude. -/
theorem mean_le {t M b D : ℝ} (ht : 0 < t) (hM : 0 < M) (hb : 0 < b) (hD : 0 ≤ D)
    (f : E 3 → ℝ≥0∞) (hf : Measurable f) (h : ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal M)
    (hbad : matrixLaw 1 2 1 {v | ENNReal.ofReal (2 * M * b) <
      Tube.maximal (Tube.cylinder t) f (slopeDir v)} ≤
        ENNReal.ofReal D * volume {y | ENNReal.ofReal (M * b) ≤ f y}) :
    (∫⁻ v, Tube.maximal (Tube.cylinder t) f (slopeDir v) ∂matrixLaw 1 2 1) ≤
      ENNReal.ofReal (8 * M * b) +
        ENNReal.ofReal (D / (M * b ^ 2)) * ∫⁻ x, f x ^ 2 ∂volume := by
  let g (v : Mat 1 2) := Tube.maximal (Tube.cylinder t) f (slopeDir v)
  have hg : Measurable g :=
    Tube.measurable_maximal (F := fun _ : Mat 1 2 ↦ f) (Tube.isOpen_cylinder t)
      measurable_slopeDir (hf.comp measurable_snd)
  have hS : MeasurableSet {v | ENNReal.ofReal (2 * M * b) < g v} :=
    measurableSet_lt measurable_const hg
  have hupper := lintegral_le_level (μ := matrixLaw 1 2 1) (g := g)
    (a := ENNReal.ofReal (2 * M * b)) hS
    (ae_of_all _ fun v ↦ maximal_le ht f h (slopeDir v)) (fun _ hv ↦ le_of_not_gt hv)
  refine hupper.trans (add_le_add ?_ ?_)
  · rw [slope_mass, ← ENNReal.ofReal_mul (by positivity),
      show 2 * M * b * 4 = 8 * M * b by ring]
  · have hsq : ENNReal.ofReal (M * b) ^ 2 * volume {y | ENNReal.ofReal (M * b) ≤ f y} ≤
        ∫⁻ x, f x ^ 2 ∂volume := by
      refine le_trans ?_ (mul_meas_ge_le_lintegral (hf.pow_const (2 : ℕ))
        (ENNReal.ofReal (M * b) ^ 2))
      refine mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le
      intro y hy
      change ENNReal.ofReal (M * b) ≤ f y at hy
      exact pow_le_pow_left₀ bot_le hy 2
    have hcoeff : ENNReal.ofReal M * ENNReal.ofReal D =
        ENNReal.ofReal (D / (M * b ^ 2)) * ENNReal.ofReal (M * b) ^ 2 := by
      rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    refine (mul_le_mul_of_nonneg_left hbad bot_le).trans ?_
    rw [← mul_assoc, hcoeff, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq bot_le

end NullSections.Shading
