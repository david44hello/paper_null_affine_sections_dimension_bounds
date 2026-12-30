-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.ProjectFlag
public import NullSections.FlagShear
public import NullSections.CutoffBand

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.LineLift

/-! ### A one-dimensional Fourier slice in graph coordinates

The last frequency is cut off on a ball containing every slice
η = -vᵀξ of the horizontal band for v in the unit matrix box.
We invert in η before integrating along the line. Translation invariance
of the resulting kernel's L¹ norm allows arbitrary finite input measures.
-/

open scoped RealInnerProductSpace FourierTransform ContDiff Real

variable {m : ℕ}

/-- The extra frequency scale in the chart of dimension m + 1. -/
def lowScale (m n : ℕ) : ℝ := side n / (2 * ((m : ℝ) + 1))

theorem lowScale_pos (m n : ℕ) : 0 < lowScale m n := by
  unfold lowScale side
  positivity

def low (m n : ℕ) (η : E 1) : ℝ := cutoffChi (lowScale m n • η)

/-- Frequency amplitude in characteristic-function units. -/
def amplitude (ν : Measure (E m × E 1)) (n : ℕ) (w : E m × E 1) : ℂ :=
  ↑(((2 * π) ^ (m + 1))⁻¹ * dyadicCutoff n w.1 * low m n w.2) *
    charFun (ν.map flagCoords) (-(flagCoords w))

/-- The complex physical band, independent of the direction of projection. -/
def band (ν : Measure (E m × E 1)) (n : ℕ) (p : E m × E 1) : ℂ :=
  ∫ w, amplitude ν n w * Complex.exp (↑⟪flagCoords p, flagCoords w⟫ * Complex.I)

private theorem flag_inner (p w : E m × E 1) :
    ⟪flagCoords p, flagCoords w⟫ = ⟪p.1, w.1⟫ + ⟪p.2, w.2⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, flagCoords, glueMK]
  simp

private theorem transpose_norm_le {v : Mat 1 m} (hv : v ∈ matBox 1 m 1) (ξ : E m) :
    ‖Matrix.toEuclideanLin v.transpose ξ‖ ≤ (m : ℝ) * ‖ξ‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  change (∑ i, v i 0 * ξ i) ^ 2 ≤ _
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * ‖ξ‖)]
  calc
    _ ≤ ∑ i, |v i 0 * ξ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, ‖ξ‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hv i 0)).trans (PiLp.norm_apply_le ξ i)
    _ = _ := by simp

theorem low_eq_one {v : Mat 1 m} (hv : v ∈ matBox 1 m 1) (n : ℕ) {ξ : E m}
    (hξ : dyadicCutoff n ξ ≠ 0) :
    low m n (-(Matrix.toEuclideanLin v.transpose ξ)) = 1 := by
  have hξ' := mem_ball_zero_iff.mp (support_dyadicCutoff n hξ)
  apply cutoffChi_one
  rw [norm_smul, Real.norm_of_nonneg (lowScale_pos m n).le, norm_neg]
  calc
    _ ≤ lowScale m n * (((m : ℝ) + 1) * 2 ^ (n + 1)) := by
      refine mul_le_mul_of_nonneg_left ((transpose_norm_le hv ξ).trans ?_) (lowScale_pos m n).le
      exact mul_le_mul (by linarith) hξ'.le (norm_nonneg _) (by positivity)
    _ = 1 := by
      rw [lowScale, side, zpow_neg, zpow_natCast, pow_succ]
      field_simp

/-! ### Partial inversion in the last variable -/

private theorem continuous_low (m n : ℕ) : Continuous (low m n) :=
  continuous_cutoffChi.comp (f := fun η : E 1 ↦ lowScale m n • η) (by fun_prop)

private theorem compact_low (m n : ℕ) : HasCompactSupport (low m n) :=
  hasCompactSupport_cutoffChi.comp_smul (lowScale_pos m n).ne'

-- Scale by 2π here to use Mathlib's Fourier transform without rescaling space.
private def profile (m n : ℕ) : SchwartzMap (E 1) ℂ :=
  (((compact_low m n).comp_smul (by positivity : 2 * π ≠ 0)).comp_left
    (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffChi.comp
        (f := fun η : E 1 ↦ lowScale m n • ((2 * π) • η)) (by fun_prop)))

private def kernel (m n : ℕ) : SchwartzMap (E 1) ℂ := 𝓕⁻ (profile m n)

private theorem kernel_eq (m n : ℕ) (y : E 1) :
    kernel m n y =
      ∫ η : E 1, ↑((2 * π)⁻¹ * low m n η) * Complex.exp (↑⟪y, η⟫ * Complex.I) := by
  let f (η : E 1) := (↑(low m n η) : ℂ) * Complex.exp (↑⟪y, η⟫ * Complex.I)
  calc
    _ = ∫ η, f ((2 * π) • η) := by
      rw [kernel, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      dsimp only [f]
      rw [inner_smul_right, real_inner_comm y, smul_eq_mul, mul_comm]
      rfl
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg _ f (2 * π) (hR := by positivity),
        finrank_euclideanSpace_fin, pow_one, Complex.real_smul, ← integral_const_mul]
      simp only [f, Complex.ofReal_mul, mul_assoc]

private theorem kernel_slice (m n : ℕ) (a : E 1) :
    (∫ y, Complex.exp (↑⟪y, a⟫ * Complex.I) * kernel m n y) = ↑(low m n (-a)) := by
  let b := (2 * π)⁻¹ • (-a)
  calc
    _ = 𝓕 (kernel m n : E 1 → ℂ) b := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [b]
      rw [inner_smul_right, inner_neg_right, neg_mul, ← mul_assoc,
        neg_mul, mul_inv_cancel₀ (by positivity : 2 * π ≠ 0), neg_one_mul, neg_neg, smul_eq_mul]
    _ = profile m n b := by rw [← SchwartzMap.fourier_coe, kernel]; simp
    _ = _ := by
      change (↑(low m n ((2 * π) • b)) : ℂ) = _
      rw [show (2 * π) • b = -a from smul_inv_smul₀ (by positivity : 2 * π ≠ 0) _]

/-! ### Invert the last variable before taking a line integral -/

private def horizontal (n : ℕ) (ξ : E m) : ℂ := ↑(((2 * π) ^ m)⁻¹ * dyadicCutoff n ξ)

private def vertical (m n : ℕ) (η : E 1) : ℂ := ↑((2 * π)⁻¹ * low m n η)

private def term (n : ℕ) (x ξ : E m) : ℂ :=
  horizontal n ξ * Complex.exp (↑⟪x, ξ⟫ * Complex.I)

private theorem continuous_horizontal (n : ℕ) : Continuous (horizontal (m := m) n) :=
  Complex.continuous_ofReal.comp (continuous_const.mul (continuous_dyadicCutoff n))

private theorem integrable_horizontal (n : ℕ) : Integrable (horizontal (m := m) n) :=
  (continuous_horizontal n).integrable_of_hasCompactSupport
    ((hasCompactSupport_dyadicCutoff n).comp_left
      (g := fun t : ℝ ↦ (↑(((2 * π) ^ m)⁻¹ * t) : ℂ)) (by simp))

private theorem continuous_vertical (m n : ℕ) : Continuous (vertical m n) :=
  Complex.continuous_ofReal.comp (continuous_const.mul (continuous_low m n))

private theorem integrable_vertical (m n : ℕ) : Integrable (vertical m n) :=
  (continuous_vertical m n).integrable_of_hasCompactSupport
    ((compact_low m n).comp_left (g := fun t : ℝ ↦ (↑((2 * π)⁻¹ * t) : ℂ)) (by simp))

variable (ν : Measure (E m × E 1)) [IsFiniteMeasure ν]

theorem continuous_amplitude (n : ℕ) : Continuous (amplitude ν n) := by
  unfold amplitude
  exact (Complex.continuous_ofReal.comp ((continuous_const.mul
    ((continuous_dyadicCutoff n).comp continuous_fst)).mul
      ((continuous_low m n).comp continuous_snd))).mul
    (continuous_charFun.comp continuous_flagCoords.neg)

omit [IsFiniteMeasure ν] in
theorem hasCompactSupport_amplitude (n : ℕ) : HasCompactSupport (amplitude ν n) := by
  have hc : IsCompact (tsupport (dyadicCutoff (m := m) n) ×ˢ tsupport (low m n)) :=
    IsCompact.prod (hasCompactSupport_dyadicCutoff n) (compact_low m n)
  refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hc.isClosed)
  rintro ⟨ξ, η⟩ h
  change amplitude ν n (ξ, η) ≠ 0 at h
  constructor
  · apply subset_closure
    exact fun hz ↦ h (by simp [amplitude, show dyadicCutoff n ξ = 0 from hz])
  · apply subset_closure
    exact fun hz ↦ h (by simp [amplitude, show low m n η = 0 from hz])

theorem integrable_amplitude (n : ℕ) : Integrable (amplitude ν n) :=
  (continuous_amplitude ν n).integrable_of_hasCompactSupport (hasCompactSupport_amplitude ν n)

private theorem partial_inversion (n : ℕ) (p : E m × E 1) (ξ : E m) :
    (∫ η : E 1, amplitude ν n (ξ, η) *
      Complex.exp (↑⟪flagCoords p, flagCoords (ξ, η)⟫ * Complex.I)) =
    ∫ z, term n (p.1 - z.1) ξ * kernel m n (p.2 - z.2) ∂ν := by
  let G (η : E 1) (z : E m × E 1) :=
    term n (p.1 - z.1) ξ * (vertical m n η *
      Complex.exp (↑⟪p.2 - z.2, η⟫ * Complex.I))
  have hg : Integrable (Function.uncurry G) (volume.prod ν) := by
    have hc : Continuous (Function.uncurry G) := by
      have hv := continuous_vertical m n
      unfold Function.uncurry G term
      fun_prop
    refine (((integrable_vertical m n).norm.const_mul ‖horizontal n ξ‖).comp_fst ν).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    simp only [Function.uncurry, G, term, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, le_refl]
  have hexp (η : E 1) : amplitude ν n (ξ, η) *
      Complex.exp (↑⟪flagCoords p, flagCoords (ξ, η)⟫ * Complex.I) = ∫ z, G η z ∂ν := by
    rw [amplitude, charFun_apply, integral_map continuous_flagCoords.measurable.aemeasurable
      (by fun_prop), ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [G, term]
    have hphase : -(⟪z.1, ξ⟫ + ⟪z.2, η⟫) + (⟪p.1, ξ⟫ + ⟪p.2, η⟫) =
        ⟪p.1 - z.1, ξ⟫ + ⟪p.2 - z.2, η⟫ := by simp only [inner_sub_left]; ring
    simp only [inner_neg_right, flag_inner]
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hphase,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    simp only [horizontal, vertical, pow_succ, mul_inv, Complex.ofReal_mul]
    ring
  simp_rw [hexp]
  rw [integral_integral_swap hg]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [G]
  rw [integral_const_mul, kernel_eq]
  rfl

private theorem band_eq_iterated (n : ℕ) (p : E m × E 1) :
    band ν n p =
      ∫ ξ, ∫ z, term n (p.1 - z.1) ξ * kernel m n (p.2 - z.2) ∂ν := by
  let f (w : E m × E 1) :=
    amplitude ν n w * Complex.exp (↑⟪flagCoords p, flagCoords w⟫ * Complex.I)
  have hc : Continuous f := (continuous_amplitude ν n).mul (by
    have h := continuous_flagCoords (m := m) (q := 1)
    fun_prop)
  have hi : Integrable f (volume.prod volume) :=
    hc.integrable_of_hasCompactSupport (hasCompactSupport_amplitude ν n).mul_right
  exact (integral_prod f hi).trans (integral_congr_ae (ae_of_all _ (partial_inversion ν n p)))

/-! ### Absolute integrability along lines -/

-- Pair the first frequency with the source point. The remaining variable is
-- the line parameter, so the absolute integral in it is translation invariant.
private def lineTerm (v : Mat 1 m) (n : ℕ) (x : E m)
    (w : E m × E m × E 1) (y : E 1) : ℂ :=
  term n (x + Matrix.toEuclideanLin v y - w.2.1) w.1 * kernel m n (y - w.2.2)

private theorem integrable_lineTerm (v : Mat 1 m) (n : ℕ) (x : E m) :
    Integrable (Function.uncurry (lineTerm v n x)) ((volume.prod ν).prod volume) := by
  have hc : Continuous (Function.uncurry (lineTerm v n x)) := by
    have hh := continuous_horizontal (m := m) n
    have hk := (kernel m n).continuous
    have hv := (Matrix.toEuclideanLin v).continuous_of_finiteDimensional
    unfold Function.uncurry lineTerm term
    fun_prop
  have hn (w : E m × E m × E 1) (y : E 1) :
      ‖lineTerm v n x w y‖ = ‖horizontal n w.1‖ * ‖kernel m n (y - w.2.2)‖ := by
    simp only [lineTerm, term, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine (integrable_prod_iff hc.aestronglyMeasurable).2 ⟨ae_of_all _ fun w ↦ ?_, ?_⟩
  · have hi : Integrable (fun y ↦ kernel m n (y - w.2.2)) :=
      (measurePreserving_sub_right volume w.2.2).integrable_comp_of_integrable
        (kernel m n).integrable
    refine (hi.norm.const_mul ‖horizontal n w.1‖).mono'
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    exact ae_of_all _ fun y ↦ (hn w y).le
  · simp only [Function.uncurry, hn, integral_const_mul,
      integral_sub_right_eq_self (fun y ↦ ‖kernel m n y‖)]
    exact ((integrable_horizontal (m := m) n).norm.comp_fst ν).mul_const _

private theorem band_line_ae (v : Mat 1 m) (n : ℕ) (x : E m) :
    (fun y ↦ band ν n (x + Matrix.toEuclideanLin v y, y)) =ᵐ[volume]
      fun y ↦ ∫ w, lineTerm v n x w y ∂volume.prod ν := by
  filter_upwards [(integrable_lineTerm ν v n x).prod_left_ae] with y hy
  rw [band_eq_iterated]
  exact (integral_prod _ hy).symm

/-- Every line integral used below is absolutely convergent, for any slope. -/
theorem integrable_band_line (v : Mat 1 m) (n : ℕ) (x : E m) :
    Integrable (fun y ↦ band ν n (x + Matrix.toEuclideanLin v y, y)) :=
  (integrable_lineTerm ν v n x).integral_prod_right.congr (band_line_ae ν v n x).symm

/-! ### The Fourier slice -/

private theorem integral_lineTerm (v : Mat 1 m) (n : ℕ) (x ξ : E m) (z : E m × E 1) :
    (∫ y, lineTerm v n x (ξ, z) y) =
      term n (x - FlagShear.project v z) ξ * ↑(low m n (-(Matrix.toEuclideanLin v.transpose ξ))) := by
  have hadj : Matrix.toEuclideanLin v.transpose = (Matrix.toEuclideanLin v).adjoint := by
    simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint v
  rw [← integral_add_right_eq_self (lineTerm v n x (ξ, z)) z.2, ← kernel_slice,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [lineTerm, term]
  have hshift : x + Matrix.toEuclideanLin v (y + z.2) - z.1 =
      x - FlagShear.project v z + Matrix.toEuclideanLin v y := by
    rw [map_add, FlagShear.project]
    abel
  rw [add_sub_cancel_right, hshift, inner_add_left, hadj, LinearMap.adjoint_inner_right,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  simp only [mul_assoc]

omit [IsFiniteMeasure ν] in
private theorem integral_project_term (v : Mat 1 m) (n : ℕ) (x ξ : E m) :
    (∫ z, term n (x - FlagShear.project v z) ξ ∂ν) =
      bandAmplitude (ν.map (FlagShear.project v)) n ξ *
        Complex.exp (↑⟪x, ξ⟫ * Complex.I) := by
  rw [bandAmplitude, charFun_apply,
    integral_map (FlagShear.continuous_project v).measurable.aemeasurable (by fun_prop),
    ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [term, horizontal]
  rw [mul_assoc, ← Complex.exp_add, inner_neg_right, inner_sub_left, Complex.ofReal_sub,
    Complex.ofReal_neg, ← add_mul, neg_add_eq_sub]

/-- For an arbitrary slope, integrating the band along the line restricts the
last multiplier to η = -vᵀξ. The line parameter carries ordinary volume. -/
theorem integral_band_line (v : Mat 1 m) (n : ℕ) (x : E m) :
    (∫ y, band ν n (x + Matrix.toEuclideanLin v y, y)) =
      ∫ ξ, bandAmplitude (ν.map (FlagShear.project v)) n ξ *
        Complex.exp (↑⟪x, ξ⟫ * Complex.I) * ↑(low m n (-(Matrix.toEuclideanLin v.transpose ξ))) := by
  have hi := integrable_lineTerm ν v n x
  rw [integral_congr_ae (band_line_ae ν v n x), ← integral_integral_swap hi]
  refine (integral_prod (fun w ↦ ∫ y, lineTerm v n x w y) hi.integral_prod_left).trans ?_
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [integral_lineTerm, integral_mul_const, integral_project_term]

/-- On the matrix box the restricted multiplier is one throughout the band. -/
theorem integral_band_line_of_mem_matBox {v : Mat 1 m} (hv : v ∈ matBox 1 m 1)
    (n : ℕ) (x : E m) :
    (∫ y, band ν n (x + Matrix.toEuclideanLin v y, y)) =
      ∫ ξ, bandAmplitude (ν.map (FlagShear.project v)) n ξ *
        Complex.exp (↑⟪x, ξ⟫ * Complex.I) := by
  rw [integral_band_line]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  by_cases hξ : dyadicCutoff n ξ = 0
  · simp [bandAmplitude, hξ]
  · simp only [low_eq_one hv n hξ, Complex.ofReal_one, mul_one]

/-- Exact one-line representation of the projected real dyadic band. -/
theorem dyadicBands_project {v : Mat 1 m} (hv : v ∈ matBox 1 m 1) (n : ℕ) (x : E m) :
    dyadicBands (ν.map (FlagShear.project v)) n x =
      (∫ y, band ν n (x + Matrix.toEuclideanLin v y, y)).re := by
  rw [integral_band_line_of_mem_matBox ν hv]
  rfl

theorem abs_dyadicBands_project_le {v : Mat 1 m} (hv : v ∈ matBox 1 m 1) (n : ℕ) (x : E m) :
    |dyadicBands (ν.map (FlagShear.project v)) n x| ≤
      ∫ y, ‖band ν n (x + Matrix.toEuclideanLin v y, y)‖ := by
  rw [dyadicBands_project ν hv]
  exact (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)

end NullSections.LineLift
