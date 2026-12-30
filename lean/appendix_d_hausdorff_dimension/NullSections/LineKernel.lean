-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LineLift

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.LineKernel

/-! ### The physical kernel of the rectangular line band

For every positive band index the frequency rectangle is a dilation of
one smooth compactly supported function in flag coordinates. We absorb
the change from characteristic-function to Fourier units into the fixed
profile, so the physical length scale is exactly `side n`.
-/

open scoped RealInnerProductSpace FourierTransform ContDiff Real

variable {m : ℕ}

/-- The original complex line band in Euclidean coordinates. -/
def lift (ν : Measure (E m × E 1)) (n : ℕ) (x : E (m + 1)) : ℂ :=
  LineLift.band ν n ((glueMK m 1).symm x).swap

/-- Horizontal band-pass multiplier before dyadic scaling. -/
def horizontal (ξ : E m) : ℝ :=
  cutoffChi ξ - cutoffChi ((2 : ℝ) • ξ)

/-- The unit frequency rectangle in characteristic-function units. -/
def rectangle (m : ℕ) (w : E (m + 1)) : ℝ :=
  horizontal ((glueMK m 1).symm w).2 * LineLift.low m 0 ((glueMK m 1).symm w).1

theorem rectangle_dilate {n : ℕ} (hn : 1 ≤ n) (w : E m × E 1) :
    rectangle m (side n • flagCoords w) = dyadicCutoff n w.1 * LineLift.low m n w.2 := by
  have hh : horizontal (side n • w.1) = dyadicCutoff n w.1 := by
    cases n with
    | zero => omega
    | succ k =>
      have hs : 2 * side (k + 1) = side k := by
        simp only [side, zpow_neg, zpow_natCast, pow_succ]
        field_simp
      rw [horizontal, smul_smul, hs, dyadicCutoff]
  have hv : LineLift.lowScale m 0 * side n = LineLift.lowScale m n := by
    rw [LineLift.lowScale, LineLift.lowScale, show side 0 = 1 by simp [side]]
    ring
  rw [rectangle, flagCoords, ← map_smul, ContinuousLinearEquiv.symm_apply_apply]
  change horizontal (side n • w.1) * LineLift.low m 0 (side n • w.2) = _
  rw [hh, LineLift.low, smul_smul, hv]
  rfl

theorem contDiff_rectangle (m : ℕ) : ContDiff ℝ ∞ (rectangle m) := by
  have hh : ContDiff ℝ ∞ (horizontal (m := m)) :=
    contDiff_cutoffChi.sub (contDiff_cutoffChi.comp
      (f := fun ξ : E m ↦ (2 : ℝ) • ξ) (by fun_prop))
  have hv : ContDiff ℝ ∞ (LineLift.low m 0) :=
    contDiff_cutoffChi.comp (f := fun η : E 1 ↦ LineLift.lowScale m 0 • η) (by fun_prop)
  exact (hh.comp (glueMK m 1).symm.contDiff.snd).mul (hv.comp (glueMK m 1).symm.contDiff.fst)

theorem hasCompactSupport_rectangle (m : ℕ) : HasCompactSupport (rectangle m) := by
  have hh : HasCompactSupport (horizontal (m := m)) :=
    hasCompactSupport_cutoffChi.comp₂_left
      (hasCompactSupport_cutoffChi.comp_smul (by norm_num : (2 : ℝ) ≠ 0))
      (m := fun a b : ℝ ↦ a - b) (sub_zero _)
  have hv : HasCompactSupport (LineLift.low m 0) :=
    hasCompactSupport_cutoffChi.comp_smul (LineLift.lowScale_pos m 0).ne'
  refine HasCompactSupport.of_support_subset_isCompact
    ((hv.isCompact.prod hh.isCompact).image (glueMK m 1).continuous) ?_
  intro w hw
  refine ⟨(glueMK m 1).symm w, ⟨subset_closure ?_, subset_closure ?_⟩,
    (glueMK m 1).apply_symm_apply _⟩
  · exact fun hz ↦ hw (mul_eq_zero_of_right _ hz)
  · exact fun hz ↦ hw (mul_eq_zero_of_left hz _)

/-- Fixed multiplier in Mathlib's Fourier convention. -/
def profile (m : ℕ) : SchwartzMap (E (m + 1)) ℂ :=
  (((hasCompactSupport_rectangle m).comp_smul (by positivity : 2 * π ≠ 0)).comp_left
    (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ((contDiff_rectangle m).comp
        (f := fun w : E (m + 1) ↦ (2 * π) • w) (by fun_prop)))

/-- The single Schwartz kernel used at all positive levels. -/
def kernel (m : ℕ) : SchwartzMap (E (m + 1)) ℂ := 𝓕⁻ (profile m)

theorem kernel_eq (m : ℕ) (x : E (m + 1)) :
    kernel m x = ∫ w, ↑(((2 * π) ^ (m + 1))⁻¹ * rectangle m w) *
      Complex.exp (↑⟪x, w⟫ * Complex.I) := by
  let f (w : E (m + 1)) := (↑(rectangle m w) : ℂ) * Complex.exp (↑⟪x, w⟫ * Complex.I)
  calc
    _ = ∫ w, f ((2 * π) • w) := by
      rw [kernel, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [f]
      rw [inner_smul_right, real_inner_comm x, smul_eq_mul, mul_comm]
      rfl
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg _ f (2 * π) (hR := by positivity),
        finrank_euclideanSpace_fin, Complex.real_smul, ← integral_const_mul]
      simp only [f, Complex.ofReal_mul, mul_assoc]

/-- Dilation with the physical Jacobian in dimension `m + 1`. -/
def scaledKernel (m n : ℕ) (x : E (m + 1)) : ℂ :=
  ((side n) ^ (m + 1))⁻¹ • kernel m ((side n)⁻¹ • x)

theorem scaledKernel_eq (m n : ℕ) (x : E (m + 1)) :
    scaledKernel m n x =
      ∫ w, ↑(((2 * π) ^ (m + 1))⁻¹ * rectangle m (side n • w)) *
        Complex.exp (↑⟪x, w⟫ * Complex.I) := by
  rw [scaledKernel, kernel_eq]
  rw (occs := .pos [1]) [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)]
  rw [← Measure.integral_comp_smul_of_nonneg _ _ (side n) (hR := (side_pos n).le)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [real_inner_smul_left, inner_smul_right, inv_mul_cancel_left₀ (side_pos n).ne']

/-! ### From the characteristic function to convolution -/

private theorem flagEmbedding : MeasurableEmbedding (flagCoords (m := m) (q := 1)) :=
  (glueMK m 1).toHomeomorph.measurableEmbedding.comp (Homeomorph.prodComm _ _).measurableEmbedding

variable (ν : Measure (E m × E 1)) [IsFiniteMeasure ν]

private theorem integral_charFun {f : E (m + 1) → ℂ} (hc : Continuous f) (hi : Integrable f)
    (x : E (m + 1)) :
    (∫ w, f w * charFun (ν.map flagCoords) (-w) * Complex.exp (↑⟪x, w⟫ * Complex.I)) =
      ∫ p, ∫ w, f w * Complex.exp (↑⟪x - flagCoords p, w⟫ * Complex.I) ∂volume ∂ν := by
  let G (w : E (m + 1)) (p : E m × E 1) :=
    f w * Complex.exp (↑⟪x - flagCoords p, w⟫ * Complex.I)
  have hg : Integrable (Function.uncurry G) (volume.prod ν) := by
    have hcg : Continuous (Function.uncurry G) := by
      have hp := continuous_flagCoords (m := m) (q := 1)
      unfold Function.uncurry G
      fun_prop
    refine (hi.norm.comp_fst ν).mono' hcg.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, G, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have heq (w : E (m + 1)) : f w * charFun (ν.map flagCoords) (-w) *
      Complex.exp (↑⟪x, w⟫ * Complex.I) = ∫ p, G w p ∂ν := by
    rw [charFun_apply, integral_map continuous_flagCoords.measurable.aemeasurable
      (by fun_prop), ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [G]
    rw [mul_assoc, ← Complex.exp_add, inner_neg_right, inner_sub_left, Complex.ofReal_sub,
      Complex.ofReal_neg, ← add_mul, neg_add_eq_sub]
  simp_rw [heq]
  exact integral_integral_swap hg

/-- Exact complex convolution for the rectangular band at every positive level. -/
theorem lift_eq_integral {n : ℕ} (hn : 1 ≤ n) (x : E (m + 1)) :
    lift ν n x = ∫ p, scaledKernel m n (x - flagCoords p) ∂ν := by
  let f (w : E (m + 1)) : ℂ := ↑(((2 * π) ^ (m + 1))⁻¹ * rectangle m (side n • w))
  have hc : Continuous f := Complex.continuous_ofReal.comp (continuous_const.mul
    ((contDiff_rectangle m).continuous.comp (f := fun w : E (m + 1) ↦ side n • w) (by fun_prop)))
  have hs : HasCompactSupport f :=
    ((hasCompactSupport_rectangle m).comp_smul (side_pos n).ne').comp_left
      (g := fun t : ℝ ↦ (↑(((2 * π) ^ (m + 1))⁻¹ * t) : ℂ)) (by simp)
  calc
    _ = ∫ w, f w * charFun (ν.map flagCoords) (-w) * Complex.exp (↑⟪x, w⟫ * Complex.I) := by
      refine Eq.trans ?_ (volume_flagCoords.integral_comp (flagEmbedding (m := m)) _)
      unfold lift LineLift.band
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      have hx : flagCoords ((glueMK m 1).symm x).swap = x :=
        (glueMK m 1).apply_symm_apply _
      dsimp only [f, LineLift.amplitude]
      rw [hx, rectangle_dilate hn, mul_assoc (((2 * π) ^ (m + 1))⁻¹ : ℝ)]
    _ = _ := by
      rw [integral_charFun ν hc (hc.integrable_of_hasCompactSupport hs)]
      exact integral_congr_ae (ae_of_all _ fun p ↦ (scaledKernel_eq m n (x - flagCoords p)).symm)

/-! ### Uniform bound by the density -/

theorem integrable_scaledKernel (m n : ℕ) : Integrable (scaledKernel m n) :=
  ((kernel m).integrable.comp_smul (inv_ne_zero (side_pos n).ne')).smul ((side n ^ (m + 1))⁻¹)

theorem integral_norm_scaledKernel (m n : ℕ) :
    (∫ y, ‖scaledKernel m n y‖) = ∫ y, ‖kernel m y‖ := by
  have hr := side_pos n
  simp only [scaledKernel, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (side n ^ (m + 1))⁻¹)]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg _ (fun y ↦ ‖kernel m y‖) hr.le,
    finrank_euclideanSpace_fin, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

/-- No spatial support assumption is needed for the uniform estimate. -/
theorem norm_lift_le {H : ℝ} (hH : 0 ≤ H) (hν : ν ≤ ENNReal.ofReal H • volume)
    {n : ℕ} (hn : 1 ≤ n) (x : E (m + 1)) :
    ‖lift ν n x‖ ≤ (∫ y, ‖kernel m y‖) * H := by
  have hi : Integrable (fun p : E m × E 1 ↦ ‖scaledKernel m n (x - flagCoords p)‖) :=
    volume_flagCoords.integrable_comp_of_integrable
      ((integrable_scaledKernel m n).norm.comp_sub_left x)
  rw [lift_eq_integral ν hn]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_measure hν (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hi.smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hH, smul_eq_mul,
    volume_flagCoords.integral_comp flagEmbedding (fun y ↦ ‖scaledKernel m n (x - y)‖),
    integral_sub_left_eq_self (fun y ↦ ‖scaledKernel m n y‖), integral_norm_scaledKernel, mul_comm]

/-! ### Rapid decay away from the source -/

/-- The dimensional power offsets the Jacobian of the physical dilation. -/
theorem scaledKernel_decay (m n D : ℕ) (z : E (m + 1)) :
    ‖z‖ ^ (m + 1 + D) * ‖scaledKernel m n z‖ ≤
      SchwartzMap.seminorm ℝ (m + 1 + D) 0 (kernel m) * side n ^ D := by
  have hs := side_pos n
  have hw := (kernel m).norm_pow_mul_le_seminorm ℝ (m + 1 + D) ((side n)⁻¹ • z)
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (side n)⁻¹), mul_pow, inv_pow,
    pow_add (side n) (m + 1) D] at hw
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw (pow_nonneg hs.le D))
  rw [scaledKernel, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (side n ^ (m + 1))⁻¹)]
  field_simp

/-- The two extra powers pay for the spatial weight uniformly in the support radius. -/
theorem norm_scaledKernel_sub_le (n D : ℕ) {x y : E (m + 1)} (hxy : 2 * ‖y‖ + 2 < ‖x‖) :
    ‖scaledKernel m n (x - y)‖ ≤
      5 * SchwartzMap.seminorm ℝ (m + 1 + (D + 2)) 0 (kernel m) * side n ^ D /
        (1 + ‖x‖ ^ 2) := by
  have htri := norm_le_norm_sub_add x y
  have hz : 1 ≤ ‖x - y‖ := by linarith [norm_nonneg y]
  have hx : ‖x‖ ≤ 2 * ‖x - y‖ := by linarith
  let N := m + 1 + (D + 2)
  have hweight : 1 + ‖x‖ ^ 2 ≤ 5 * ‖x - y‖ ^ N := by
    calc
      _ ≤ 5 * ‖x - y‖ ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2, one_le_pow₀ hz (n := 2)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by unfold N; omega)) (by norm_num)
  let S := SchwartzMap.seminorm ℝ N 0 (kernel m)
  have hS : 0 ≤ S := apply_nonneg _ _
  rw [le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ 5 * ‖x - y‖ ^ N * ‖scaledKernel m n (x - y)‖ :=
      mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ ≤ 5 * (S * side n ^ (D + 2)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (scaledKernel_decay m n (D + 2) (x - y)) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (side_pos n).le (side_le_one n) (by omega)) (by positivity)

/-- Only finite mass and the almost-everywhere support bound enter the tail. -/
theorem norm_lift_tail (D : ℕ) {R : ℝ} (hν : ∀ᵐ p ∂ν, ‖flagCoords p‖ ≤ R)
    {n : ℕ} (hn : 1 ≤ n) {x : E (m + 1)} (hx : 2 * R + 2 < ‖x‖) :
    ‖lift ν n x‖ ≤ 5 * SchwartzMap.seminorm ℝ (m + 1 + (D + 2)) 0 (kernel m) *
      ν.real univ * side n ^ D / (1 + ‖x‖ ^ 2) := by
  rw [lift_eq_integral ν hn]
  have hb : ∀ᵐ p ∂ν, ‖scaledKernel m n (x - flagCoords p)‖ ≤
      5 * SchwartzMap.seminorm ℝ (m + 1 + (D + 2)) 0 (kernel m) * side n ^ D /
        (1 + ‖x‖ ^ 2) := by
    filter_upwards [hν] with p hp
    exact norm_scaledKernel_sub_le n D (by linarith)
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by ring)

/-- A common positive constant, chosen before the measure, the density bound,
the support radius, and the dyadic scale. -/
theorem exists_lift_bounds (m D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (E m × E 1)) [IsFiniteMeasure μ] {H R : ℝ},
      0 ≤ H → μ ≤ ENNReal.ofReal H • volume → (∀ᵐ p ∂μ, ‖flagCoords p‖ ≤ R) →
      ∀ n : ℕ, 1 ≤ n → ∀ x : E (m + 1),
        ‖lift μ n x‖ ≤ C * H ∧
        (2 * R + 2 < ‖x‖ → ‖lift μ n x‖ ≤ C * μ.real univ * side n ^ D / (1 + ‖x‖ ^ 2)) := by
  let A := ∫ y, ‖kernel m y‖
  let B := 5 * SchwartzMap.seminorm ℝ (m + 1 + (D + 2)) 0 (kernel m)
  let C := max 1 (max A B)
  have hA : A ≤ C := (le_max_left A B).trans (le_max_right _ _)
  have hB : B ≤ C := (le_max_right A B).trans (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro μ _ H R hH hμ hs n hn x
  refine ⟨(norm_lift_le μ hH hμ hn x).trans (mul_le_mul_of_nonneg_right hA hH), ?_⟩
  intro hx
  refine (norm_lift_tail μ D hs hn hx).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB measureReal_nonneg) (pow_nonneg (side_pos n).le D))
      (by positivity)

end NullSections.LineKernel
