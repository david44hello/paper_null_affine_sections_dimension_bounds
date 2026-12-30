-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.BandVanishing

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

-- Smooth dyadic cutoffs and their weak limit.
/-! ### Smooth dyadic frequency cutoffs and weak reconstruction of a finite measure -/

open scoped RealInnerProductSpace FourierTransform ContDiff
open scoped Real

variable {m : ℕ}

/-- The squared norm makes the radial profile smooth even at the origin. -/
def cutoffChi (ξ : E m) : ℝ := Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)

/-- The zeroth band is a ball. Each later band is a difference of two low passes. -/
def dyadicCutoff : ℕ → E m → ℝ
  | 0, ξ => cutoffChi ξ
  | n + 1, ξ => cutoffChi (side (n + 1) • ξ) - cutoffChi (side n • ξ)

/-- Frequency density for the characteristic-function convention. -/
def bandAmplitude (ν : Measure (E m)) (n : ℕ) (ξ : E m) : ℂ :=
  ↑(((2 * π) ^ m)⁻¹ * dyadicCutoff n ξ) * charFun ν (-ξ)

/-- Real physical bands, with the positive sign in the inversion integral. -/
def dyadicBands (ν : Measure (E m)) (n : ℕ) (x : E m) : ℝ :=
  (∫ ξ, bandAmplitude ν n ξ * Complex.exp (↑⟪x, ξ⟫ * Complex.I)).re

theorem contDiff_cutoffChi : ContDiff ℝ ∞ (cutoffChi (m := m)) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem continuous_cutoffChi : Continuous (cutoffChi (m := m)) :=
  contDiff_cutoffChi.continuous

theorem cutoffChi_radial {ξ η : E m} (h : ‖ξ‖ = ‖η‖) : cutoffChi ξ = cutoffChi η := by
  simp only [cutoffChi, h]

theorem cutoffChi_mem_Icc (ξ : E m) : cutoffChi ξ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutoffChi_one {ξ : E m} (h : ‖ξ‖ ≤ 1) : cutoffChi ξ = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg ξ]

theorem cutoffChi_zero {ξ : E m} (h : 2 ≤ ‖ξ‖) : cutoffChi ξ = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith

theorem support_cutoffChi :
    Function.support (cutoffChi (m := m)) = Metric.ball 0 2 := by
  ext ξ
  rw [Function.mem_support, Metric.mem_ball, dist_zero_right]
  constructor
  · exact fun hn ↦ lt_of_not_ge (fun h ↦ hn (cutoffChi_zero h))
  · intro h
    exact (Real.smoothTransition.pos_of_pos (by nlinarith [norm_nonneg ξ] :
      0 < (4 - ‖ξ‖ ^ 2) / 3)).ne'

theorem tsupport_cutoffChi :
    tsupport (cutoffChi (m := m)) = Metric.closedBall 0 2 := by
  rw [tsupport, support_cutoffChi, closure_ball _ (by norm_num)]

theorem hasCompactSupport_cutoffChi : HasCompactSupport (cutoffChi (m := m)) := by
  rw [HasCompactSupport, tsupport_cutoffChi]
  exact isCompact_closedBall _ _

private lemma norm_side_smul (n : ℕ) (ξ : E m) :
    ‖side n • ξ‖ = ‖ξ‖ / (2 : ℝ) ^ n := by
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ side n by unfold side; positivity)]
  simp [side, div_eq_mul_inv, mul_comm]

theorem contDiff_dyadicCutoff (n : ℕ) : ContDiff ℝ ∞ (dyadicCutoff (m := m) n) := by
  cases n with
  | zero => exact contDiff_cutoffChi
  | succ n =>
    change ContDiff ℝ ∞ (fun ξ : E m ↦ cutoffChi (side (n + 1) • ξ) - cutoffChi (side n • ξ))
    have hs (k : ℕ) : ContDiff ℝ ∞ (fun ξ : E m ↦ cutoffChi (side k • ξ)) :=
      contDiff_cutoffChi.comp (f := fun ξ : E m ↦ side k • ξ) (by fun_prop)
    exact (hs _).sub (hs _)

theorem continuous_dyadicCutoff (n : ℕ) : Continuous (dyadicCutoff (m := m) n) :=
  (contDiff_dyadicCutoff n).continuous

theorem dyadicCutoff_radial (n : ℕ) {ξ η : E m} (h : ‖ξ‖ = ‖η‖) :
    dyadicCutoff n ξ = dyadicCutoff n η := by
  cases n with
  | zero => exact cutoffChi_radial h
  | succ n =>
    simp only [dyadicCutoff]
    exact congrArg₂ (· - ·) (cutoffChi_radial (by rw [norm_smul, norm_smul, h]))
      (cutoffChi_radial (by rw [norm_smul, norm_smul, h]))

theorem dyadicCutoff_mem_Icc (n : ℕ) (ξ : E m) :
    dyadicCutoff n ξ ∈ Icc (0 : ℝ) 1 := by
  cases n with
  | zero => exact cutoffChi_mem_Icc ξ
  | succ n =>
    rw [dyadicCutoff]
    refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (cutoffChi_mem_Icc _).1 |>.trans
      (cutoffChi_mem_Icc _).2⟩
    apply Real.smoothTransition.monotone
    have h : ‖side (n + 1) • ξ‖ ≤ ‖side n • ξ‖ := by
      rw [norm_side_smul, norm_side_smul]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
    gcongr

theorem dyadicCutoff_zero_of_le_norm (n : ℕ) {ξ : E m} (h : 2 ^ (n + 1) ≤ ‖ξ‖) :
    dyadicCutoff n ξ = 0 := by
  have hz (k : ℕ) (hk : k ≤ n) : cutoffChi (side k • ξ) = 0 := by
    apply cutoffChi_zero
    rw [norm_side_smul, le_div_iff₀ (by positivity), mul_comm, ← pow_succ]
    exact (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hk)).trans h
  cases n with
  | zero => exact cutoffChi_zero (by simpa using h)
  | succ n => rw [dyadicCutoff, hz _ le_rfl, hz _ (Nat.le_succ _), sub_self]

theorem dyadicCutoff_succ_zero_of_norm_le (n : ℕ) {ξ : E m} (h : ‖ξ‖ ≤ 2 ^ n) :
    dyadicCutoff (n + 1) ξ = 0 := by
  have ho (k : ℕ) (hk : n ≤ k) : cutoffChi (side k • ξ) = 1 := by
    apply cutoffChi_one
    rw [norm_side_smul, div_le_iff₀ (by positivity), one_mul]
    exact h.trans (pow_le_pow_right₀ (by norm_num) hk)
  rw [dyadicCutoff, ho _ (Nat.le_succ _), ho _ le_rfl, sub_self]

theorem support_dyadicCutoff (n : ℕ) :
    Function.support (dyadicCutoff (m := m) n) ⊆ Metric.ball 0 (2 ^ (n + 1)) := by
  intro ξ h
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_not_ge fun hl ↦ h (dyadicCutoff_zero_of_le_norm n hl)

theorem support_dyadicCutoff_succ (n : ℕ) :
    Function.support (dyadicCutoff (m := m) (n + 1)) ⊆
      {ξ | 2 ^ n < ‖ξ‖ ∧ ‖ξ‖ < 2 ^ (n + 2)} := by
  intro ξ h
  exact ⟨lt_of_not_ge fun hl ↦ h (dyadicCutoff_succ_zero_of_norm_le n hl),
    lt_of_not_ge fun hl ↦ h (dyadicCutoff_zero_of_le_norm _ hl)⟩

theorem tsupport_dyadicCutoff (n : ℕ) :
    tsupport (dyadicCutoff (m := m) n) ⊆ Metric.closedBall 0 (2 ^ (n + 1)) :=
  closure_minimal ((support_dyadicCutoff n).trans Metric.ball_subset_closedBall)
    Metric.isClosed_closedBall

theorem tsupport_dyadicCutoff_succ (n : ℕ) :
    tsupport (dyadicCutoff (m := m) (n + 1)) ⊆
      {ξ | 2 ^ n ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ (n + 2)} := by
  refine closure_minimal (fun ξ h ↦ ?_) ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  obtain ⟨hl, hu⟩ := support_dyadicCutoff_succ n h
  exact ⟨hl.le, hu.le⟩

theorem hasCompactSupport_dyadicCutoff (n : ℕ) :
    HasCompactSupport (dyadicCutoff (m := m) n) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_dyadicCutoff n)

theorem sum_dyadicCutoff (N : ℕ) (ξ : E m) :
    ∑ n ∈ Finset.range (N + 1), dyadicCutoff n ξ = cutoffChi (side N • ξ) := by
  induction N with
  | zero => simp [dyadicCutoff, side]
  | succ N ih => rw [Finset.sum_range_succ, ih, dyadicCutoff, add_sub_cancel]

/-! ### Amplitudes and physical bands -/

variable (ν : Measure (E m)) [IsFiniteMeasure ν]

theorem continuous_bandAmplitude (n : ℕ) : Continuous (bandAmplitude ν n) := by
  unfold bandAmplitude
  exact (Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_dyadicCutoff n))).mul
    (continuous_charFun.comp continuous_id.neg)

omit [IsFiniteMeasure ν] in
theorem hasCompactSupport_bandAmplitude (n : ℕ) : HasCompactSupport (bandAmplitude ν n) := by
  have h : HasCompactSupport (fun ξ : E m ↦ ↑(((2 * π) ^ m)⁻¹ * dyadicCutoff n ξ) : E m → ℂ) :=
    (hasCompactSupport_dyadicCutoff n).comp_left
      (g := fun t : ℝ ↦ (↑(((2 * π) ^ m)⁻¹ * t) : ℂ)) (by simp)
  exact h.mul_right

theorem integrable_bandAmplitude (n : ℕ) : Integrable (bandAmplitude ν n) :=
  (continuous_bandAmplitude ν n).integrable_of_hasCompactSupport
    (hasCompactSupport_bandAmplitude ν n)

omit [IsFiniteMeasure ν] in
theorem norm_bandAmplitude_le (n : ℕ) (ξ : E m) :
    ‖bandAmplitude ν n ξ‖ ≤ ((2 * π) ^ m)⁻¹ * ν.real univ := by
  obtain ⟨h0, h1⟩ := dyadicCutoff_mem_Icc n ξ
  rw [bandAmplitude, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) h1)
    (norm_charFun_le _) (norm_nonneg _) (by positivity)

private lemma invIntegral_eq (f : E m → ℂ) (x : E m) :
    (∫ ξ, f ξ * Complex.exp (↑⟪x, ξ⟫ * Complex.I)) = 𝓕⁻ f ((2 * π)⁻¹ • x) := by
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  refine ae_of_all _ fun ξ ↦ ?_
  dsimp only
  rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * π ≠ 0),
    one_mul, real_inner_comm, smul_eq_mul, mul_comm]

/-- All spatial derivatives exist because the frequency amplitude is compactly supported.
No moment assumptions on the measure are needed. -/
theorem contDiff_dyadicBands (n : ℕ) : ContDiff ℝ ∞ (dyadicBands ν n) := by
  have hf : ContDiff ℝ ∞ (𝓕 (bandAmplitude ν n)) := by
    apply Real.contDiff_fourier
    intro k _
    have hc := (continuous_id.norm.pow k).mul (continuous_bandAmplitude ν n).norm
    exact hc.integrable_of_hasCompactSupport (hasCompactSupport_bandAmplitude ν n).norm.mul_left
  unfold dyadicBands
  simp only [invIntegral_eq, Real.fourierInv_eq_fourier_neg]
  exact Complex.reCLM.contDiff.comp
    (hf.comp (f := fun x : E m ↦ -((2 * π)⁻¹ • x)) (by fun_prop))

theorem continuous_dyadicBands (n : ℕ) : Continuous (dyadicBands ν n) :=
  (contDiff_dyadicBands ν n).continuous

omit [IsFiniteMeasure ν] in
theorem abs_dyadicBands_le (n : ℕ) (x : E m) :
    |dyadicBands ν n x| ≤ ∫ ξ, ‖bandAmplitude ν n ξ‖ := by
  rw [dyadicBands, invIntegral_eq, Real.fourierInv_eq_fourier_neg]
  exact (Complex.abs_re_le_norm _).trans (Real.norm_fourier_le_integral_norm _ _)

omit [IsFiniteMeasure ν] in
theorem dyadicBands_bounded (n : ℕ) : ∃ C : ℝ, ∀ x, |dyadicBands ν n x| ≤ C :=
  ⟨_, abs_dyadicBands_le ν n⟩

omit [IsFiniteMeasure ν] in
/-- Uniform in space and in the band index after removing the volume growth. -/
theorem scaled_abs_dyadicBands_le (n : ℕ) (x : E m) :
    side n ^ m * |dyadicBands ν n x| ≤
      ((2 * π) ^ m)⁻¹ * ν.real univ * volume.real (Metric.ball (0 : E m) 2) := by
  let g (ξ : E m) := bandAmplitude ν n ξ * Complex.exp (↑⟪x, ξ⟫ * Complex.I)
  have hz (ξ : E m) (h : ξ ∉ Metric.ball 0 (2 ^ (n + 1))) : g ξ = 0 := by
    have h0 : dyadicCutoff n ξ = 0 :=
      not_ne_iff.mp fun hn ↦ h (support_dyadicCutoff n hn)
    simp [g, bandAmplitude, h0]
  have hb : |dyadicBands ν n x| ≤ ((2 * π) ^ m)⁻¹ * ν.real univ *
      volume.real (Metric.ball (0 : E m) (2 ^ (n + 1))) := by
    refine (Complex.abs_re_le_norm (∫ ξ, g ξ)).trans ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top (fun ξ _ ↦ ?_)
    unfold g
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact norm_bandAmplitude_le ν n ξ
  refine (mul_le_mul_of_nonneg_left hb (by unfold side; positivity)).trans_eq ?_
  simp only [measureReal_def]
  rw [pow_succ, Measure.addHaar_ball_mul_of_pos volume (0 : E m) (r := 2 ^ n) (by positivity),
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    side, zpow_neg, zpow_natCast, inv_pow]
  field_simp

/-- Partial sums end in a single smooth low pass. -/
theorem sum_dyadicBands (N : ℕ) (x : E m) :
    ∑ n ∈ Finset.range (N + 1), dyadicBands ν n x =
      (∫ ξ, ↑(((2 * π) ^ m)⁻¹ * cutoffChi (side N • ξ)) * charFun ν (-ξ) *
        Complex.exp (↑⟪x, ξ⟫ * Complex.I)).re := by
  let g (n : ℕ) (ξ : E m) := bandAmplitude ν n ξ * Complex.exp (↑⟪x, ξ⟫ * Complex.I)
  have hi (n : ℕ) : Integrable (g n) := by
    have hc : Continuous (g n) := (continuous_bandAmplitude ν n).mul (by fun_prop)
    exact hc.integrable_of_hasCompactSupport (hasCompactSupport_bandAmplitude ν n).mul_right
  unfold dyadicBands
  rw [← Complex.re_sum, ← integral_finsetSum _ (f := g) (fun n _ ↦ hi n)]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun ξ ↦ ?_
  simp only [g, bandAmplitude, ← Finset.sum_mul, ← Complex.ofReal_sum,
    ← Finset.mul_sum, sum_dyadicCutoff]

/-! ### The mass-one kernel from Schwartz inversion -/

private def chiSchwartz : SchwartzMap (E m) ℂ :=
  (hasCompactSupport_cutoffChi.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp contDiff_cutoffChi)

private def chiKernel (z : E m) : ℝ := (𝓕⁻ (chiSchwartz (m := m)) z).re

private lemma continuous_chiKernel : Continuous (chiKernel (m := m)) :=
  Complex.continuous_re.comp (𝓕⁻ (chiSchwartz (m := m))).continuous

private lemma integrable_chiKernel : Integrable (chiKernel (m := m)) :=
  (𝓕⁻ (chiSchwartz (m := m))).integrable.re

private lemma bounded_chiKernel : ∃ C : ℝ, ∀ z : E m, ‖chiKernel z‖ ≤ C := by
  let K := 𝓕⁻ (chiSchwartz (m := m))
  refine ⟨SchwartzMap.seminorm ℝ 0 0 K, fun z ↦ ?_⟩
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (K.norm_le_seminorm ℝ z)

private lemma integral_chiKernel : (∫ z : E m, chiKernel z) = 1 := by
  let K := 𝓕⁻ (chiSchwartz (m := m))
  have hk : (∫ z, K z) = 1 := by
    calc
      _ = 𝓕 (K : E m → ℂ) 0 := by simp [Real.fourier_eq']
      _ = chiSchwartz (0 : E m) := by
        rw [← SchwartzMap.fourier_coe]
        simp [K]
      _ = 1 := by
        change (↑(cutoffChi (0 : E m)) : ℂ) = 1
        rw [cutoffChi_one (by simp), Complex.ofReal_one]
  change (∫ z, Complex.reCLM (K z)) = 1
  rw [Complex.reCLM.integral_comp_comm K.integrable, hk]
  simp

/-- The dilation in frequency contributes the Jacobian, and the phase contributes
the extra factor of `2π` converting to Mathlib's Fourier convention. -/
private lemma rescaled_chiKernel {r : ℝ} (hr : 0 < r) (x : E m) :
    (∫ ξ, ↑(((2 * π) ^ m)⁻¹ * cutoffChi (r • ξ)) *
      Complex.exp (↑⟪x, ξ⟫ * Complex.I)).re =
    (((2 * π * r) ^ m)⁻¹) * chiKernel ((2 * π * r)⁻¹ • x) := by
  let f (η : E m) := (↑(cutoffChi η) : ℂ) * Complex.exp (↑⟪r⁻¹ • x, η⟫ * Complex.I)
  have heq (ξ : E m) : ↑(((2 * π) ^ m)⁻¹ * cutoffChi (r • ξ)) *
      Complex.exp (↑⟪x, ξ⟫ * Complex.I) = ((2 * π) ^ m)⁻¹ • f (r • ξ) := by
    dsimp only [f]
    rw [real_inner_smul_left, inner_smul_right, inv_mul_cancel_left₀ hr.ne',
      Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  have hk : (∫ η, f η).re = chiKernel ((2 * π * r)⁻¹ • x) := by
    unfold chiKernel
    rw [SchwartzMap.fourierInv_coe, mul_inv, ← smul_smul, ← invIntegral_eq]
    rfl
  simp_rw [heq]
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg _ f r (hR := hr.le),
    finrank_euclideanSpace_fin, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
    hk]
  simp only [mul_pow, mul_inv, mul_assoc]

/-! ### Convolution representation -/

private lemma invIntegral_charFun {f : E m → ℂ} (hc : Continuous f) (hi : Integrable f)
    (x : E m) :
    (∫ ξ, f ξ * charFun ν (-ξ) * Complex.exp (↑⟪x, ξ⟫ * Complex.I)).re =
      ∫ y, (∫ ξ, f ξ * Complex.exp (↑⟪x - y, ξ⟫ * Complex.I)).re ∂ν := by
  let G (ξ y : E m) := f ξ * Complex.exp (↑⟪x - y, ξ⟫ * Complex.I)
  have hg : Integrable (Function.uncurry G) (volume.prod ν) := by
    have hcg : Continuous (Function.uncurry G) := by
      unfold Function.uncurry G
      fun_prop
    refine (hi.norm.comp_fst ν).mono' hcg.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, G, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have heq (ξ : E m) : f ξ * charFun ν (-ξ) * Complex.exp (↑⟪x, ξ⟫ * Complex.I) =
      ∫ y, G ξ y ∂ν := by
    rw [charFun_apply, ← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ fun y ↦ ?_
    dsimp only [G]
    rw [mul_assoc, ← Complex.exp_add, inner_neg_right, inner_sub_left, Complex.ofReal_sub,
      Complex.ofReal_neg, ← add_mul, neg_add_eq_sub]
  simp_rw [heq]
  rw [integral_integral_swap hg]
  exact (Complex.reCLM.integral_comp_comm hg.integral_prod_right).symm

private lemma sum_dyadicBands_kernel (N : ℕ) (x : E m) :
    ∑ n ∈ Finset.range (N + 1), dyadicBands ν n x =
      ∫ y, ((2 * π * side N) ^ m)⁻¹ *
        chiKernel ((2 * π * side N)⁻¹ • (x - y)) ∂ν := by
  have hr : 0 < side N := by unfold side; positivity
  let f (ξ : E m) : ℂ := ↑(((2 * π) ^ m)⁻¹ * cutoffChi (side N • ξ))
  have hc : Continuous f := Complex.continuous_ofReal.comp (continuous_const.mul
    (continuous_cutoffChi.comp (f := fun ξ : E m ↦ side N • ξ) (by fun_prop)))
  have hf : HasCompactSupport f :=
    (hasCompactSupport_cutoffChi.comp_smul hr.ne').comp_left
      (g := fun t : ℝ ↦ (↑(((2 * π) ^ m)⁻¹ * t) : ℂ)) (by simp)
  rw [sum_dyadicBands, invIntegral_charFun ν hc (hc.integrable_of_hasCompactSupport hf)]
  exact integral_congr_ae (ae_of_all _ (fun y ↦ rescaled_chiKernel hr (x - y)))

private lemma translate_rescale_chiKernel (φ : E m → ℝ) (y : E m) {t : ℝ} (ht : 0 < t) :
    (∫ x, φ x * ((t ^ m)⁻¹ * chiKernel (t⁻¹ • (x - y)))) =
      ∫ z, φ (t • z + y) * chiKernel z := by
  let g (z : E m) := φ (t • z + y) * chiKernel z
  calc
    _ = (t ^ m)⁻¹ * ∫ x, g (t⁻¹ • x) := by
      rw [← integral_add_right_eq_self (fun x : E m ↦
        φ x * ((t ^ m)⁻¹ * chiKernel (t⁻¹ • (x - y)))) y, ← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ ?_
      simp only [g, add_sub_cancel_right, smul_inv_smul₀ ht.ne', mul_left_comm]
    _ = _ := by
      rw [Measure.integral_comp_inv_smul_of_nonneg _ g ht.le,
        finrank_euclideanSpace_fin, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

private lemma integral_mul_sum_dyadicBands {φ : E m → ℝ} (hc : Continuous φ)
    (hs : HasCompactSupport φ) (N : ℕ) :
    (∫ x, φ x * (∑ n ∈ Finset.range (N + 1), dyadicBands ν n x)) =
      ∫ y, ∫ z, φ ((2 * π * side N) • z + y) * chiKernel z ∂volume ∂ν := by
  let t := 2 * π * side N
  have ht : 0 < t := by unfold t side; positivity
  let H (x y : E m) := φ x * ((t ^ m)⁻¹ * chiKernel (t⁻¹ • (x - y)))
  have hi : Integrable (Function.uncurry H) (volume.prod ν) := by
    obtain ⟨C, hC⟩ := bounded_chiKernel (m := m)
    have hφ := hc.integrable_of_hasCompactSupport (μ := volume) hs
    have hH : Continuous (Function.uncurry H) := by
      have hk := continuous_chiKernel (m := m)
      unfold Function.uncurry H
      fun_prop
    refine ((hφ.norm.mul_const (‖(t ^ m)⁻¹‖ * C)).comp_fst ν).mono'
      hH.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, H, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
      (norm_nonneg _)
  simp_rw [sum_dyadicBands_kernel, ← integral_const_mul]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun y ↦ translate_rescale_chiKernel φ y ht)

/-! ### Weak convergence -/

/-- After the change of variables, the majorant on the fixed product space is
`sup |φ| * |chiKernel z|`, integrable even when the measure has unbounded support. -/
private lemma tendsto_test_chiKernel {φ : E m → ℝ} (hc : Continuous φ)
    (hs : HasCompactSupport φ) :
    Tendsto (fun N : ℕ ↦ ∫ y, ∫ z, φ ((2 * π * side N) • z + y) * chiKernel z ∂volume ∂ν)
      atTop (𝓝 (∫ y, φ y ∂ν)) := by
  let g (t : ℝ) (p : E m × E m) := φ (t • p.2 + p.1) * chiKernel p.2
  obtain ⟨a, ha⟩ := hc.norm.exists_forall_ge_of_hasCompactSupport hs.norm
  let B (p : E m × E m) := ‖φ a‖ * ‖chiKernel p.2‖
  have hB : Integrable B (ν.prod volume) :=
    ((integrable_chiKernel (m := m)).norm.comp_snd ν).const_mul _
  have hcont (t : ℝ) : Continuous (g t) := by
    have hk := continuous_chiKernel (m := m)
    unfold g
    fun_prop
  have hbound (t : ℝ) : ∀ᵐ p ∂ν.prod volume, ‖g t p‖ ≤ B p :=
    ae_of_all _ fun p ↦ by
      dsimp only [g, B]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _)
  have heq (t : ℝ) : (∫ p, g t p ∂ν.prod volume) =
      ∫ y, ∫ z, φ (t • z + y) * chiKernel z ∂volume ∂ν :=
    integral_prod _ (hB.mono' (hcont t).aestronglyMeasurable (hbound t))
  have ht : Tendsto (fun N ↦ 2 * π * side N) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ side n) atTop (𝓝 0) := by
      simpa [side, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    simpa using h.const_mul (2 * π)
  have hlim : Tendsto (fun N ↦ ∫ p, g (2 * π * side N) p ∂ν.prod volume)
      atTop (𝓝 (∫ p, g 0 p ∂ν.prod volume)) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun N ↦ (hcont _).aestronglyMeasurable) hB (fun N ↦ hbound _)
      (ae_of_all _ fun p ↦ ?_)
    have hcp : Continuous (fun t ↦ g t p) := by unfold g; fun_prop
    exact (hcp.tendsto 0).comp ht
  simp_rw [heq] at hlim
  simpa only [zero_smul, zero_add, integral_const_mul, integral_chiKernel, mul_one] using hlim

/-- Dyadic Fourier reconstruction of any finite positive measure on Euclidean space. -/
theorem bandWeakLimit_dyadicBands : BandWeakLimit (dyadicBands ν) ν := by
  intro φ hc hs
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [integral_mul_sum_dyadicBands ν hc hs]
  exact tendsto_test_chiKernel ν hc hs

end NullSections
