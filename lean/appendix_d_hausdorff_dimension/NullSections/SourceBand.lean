-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.ProjectFlag
public import NullSections.DyadicTest
public import NullSections.GraphBands

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Averaged square integrals of the dyadic bands of a flag projection

Plancherel reduces each physical band to its frequency amplitude. On positive
levels the support annulus lies where the multiplier of `projectFlag_SE` has
a uniform lower bound. The zeroth band uses only the total mass and, when
the source has bounded support, a covering by unit balls.
-/

open scoped FourierTransform Real

variable {k m q d : ℕ}

/-- The characteristic function is jointly measurable in the two matrices and frequency. -/
theorem measurable_flagLaw_charFun (μ : Measure (Z k m)) [IsFiniteMeasure μ] :
    Measurable (fun z : (Mat k m × Mat k q) × E (m+q) ↦ charFun (flagLaw μ z.1) z.2) := by
  have hp : Measurable (fun z : (Mat k m × Mat k q) × Z k (m+q) ↦
      PA (flagMatrix z.1) z.2) :=
    continuous_PA.measurable.comp ((volume_flagMatrix.measurable.comp measurable_fst).prodMk
      measurable_snd)
  simp_rw [flagLaw_eq]
  simpa only [withDensity_const, one_smul] using
    FlagShear.Plan.measurable_charFun_withDensity (μ.map (flagLift q))
      (g := fun (_ : Mat k m × Mat k q) _ ↦ 1) (P := fun p ↦ PA (flagMatrix p))
      measurable_const (fun _ _ ↦ ENNReal.one_lt_top) hp

/-- Joint measurability in the flag parameters and the physical variable. -/
theorem measurable_flagLaw_dyadicBands (μ : Measure (Z k m)) [IsFiniteMeasure μ] (i : ℕ) :
    Measurable (fun z : (Mat k m × Mat k q) × E (m+q) ↦ dyadicBands (flagLaw μ z.1) i z.2) :=
  FlagShear.Plan.measurable_dyadicBands (measurable_flagLaw_charFun μ) i

/-! ### Plancherel for the complex frequency amplitude -/

open scoped ContDiff in
/-- As in `CapSpectrum`, test against smooth compactly supported functions to
identify the pointwise transform with the Fourier isometry on L². -/
private theorem source_fourier_ae {f : E d → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure (E d))) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
    exact (Real.Lp.fourierTransform _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro u hu huc
  have hs : HasCompactSupport (Complex.ofRealCLM ∘ u) := huc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ u) := by fun_prop
  let φ := hs.toSchwartzMap hd
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h₂.toLp f)) φ := by simp [φ]
    _ = ∫ x, 𝓕 φ x • (h₂.toLp f) x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
    _ = ∫ x, 𝓕 φ x • f x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, φ x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (E d))
        Real.continuous_fourierChar continuous_inner φ.integrable hf
    _ = _ := by simp [φ]

/-- The angular frequency convention introduces the factor `(2π)^d`. -/
private theorem source_plancherel {f : E d → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (∫⁻ x, ENNReal.ofReal (‖𝓕 f ((-2 * π)⁻¹ • x)‖ ^ 2)) =
      ENNReal.ofReal ((2 * π) ^ d) * ENNReal.ofReal (∫ ξ, ‖f ξ‖ ^ 2) := by
  let F := h₂.toLp f
  have hae := source_fourier_ae hf h₂
  have hF : MemLp (𝓕 f) 2 := (Lp.memLp (𝓕 F)).ae_eq hae
  have hs : (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ ξ, ‖f ξ‖ ^ 2 := by
    calc
      _ = ∫ x, ‖𝓕 F x‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hae] with x hx
        rw [← hx]
      _ = ∫ ξ, ‖F ξ‖ ^ 2 := by
        apply Complex.ofRealLI.injective
        have h := Lp.inner_fourier_eq F F
        rw [L2.inner_def, L2.inner_def] at h
        simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using h
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with ξ hξ
        rw [← hξ]
  have hi : Integrable (fun x ↦ ‖𝓕 f ((-2 * π)⁻¹ • x)‖ ^ 2) :=
    hF.norm.integrable_sq.comp_smul (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _),
    Measure.integral_comp_inv_smul volume (fun y ↦ ‖𝓕 f y‖ ^ 2), hs,
    finrank_euclideanSpace_fin, smul_eq_mul, abs_pow, abs_mul, abs_of_pos Real.pi_pos]
  norm_num [ENNReal.ofReal_mul (show 0 ≤ (2 * π) ^ d by positivity)]

/-- Taking the real part of the inverse transform can only decrease its energy. -/
theorem lintegral_dyadicBands_sq_le (ν : Measure (E d)) [IsFiniteMeasure ν] (i : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖dyadicBands ν i x‖ ^ 2)) ≤
      ENNReal.ofReal ((2 * π) ^ d) * ENNReal.ofReal (amplitudeSquare ν i) := by
  have h₂ : MemLp (bandAmplitude ν i) 2 :=
    (memLp_two_iff_integrable_sq_norm (continuous_bandAmplitude ν i).aestronglyMeasurable).mpr
      (integrable_bandAmplitude_sq ν i)
  refine le_trans ?_ (source_plancherel (integrable_bandAmplitude ν i) h₂).le
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  have he : dyadicBands ν i x = (𝓕 (bandAmplitude ν i) ((-2 * π)⁻¹ • x)).re := by
    rw [dyadicBands, Real.fourier_eq']
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    rw [real_inner_smul_right, mul_inv_cancel_left₀ (by positivity : -2 * π ≠ 0),
      real_inner_comm, smul_eq_mul, mul_comm]
  rw [he, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

/-! ### Annular bands -/

private theorem source_weight_lower (N : ℕ) {t u : ℝ} (hlo : 1/2 ≤ t * u)
    (hhi : t * u ≤ 2) :
    1 ≤ (4 ^ (2 * N) * Real.exp 2) * ((t ^ 2 * u ^ 2) ^ (2 * N) *
      Real.exp (-(4 : ℝ)⁻¹ ^ N * (t ^ 2 * u ^ 2) / 2)) := by
  let x := t ^ 2 * u ^ 2
  have hl : 1 ≤ 4 * x := by unfold x; rw [← mul_pow]; nlinarith
  have hu : x ≤ 4 := by unfold x; rw [← mul_pow]; nlinarith
  have hδ : (4 : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he : 1 ≤ Real.exp 2 * Real.exp (-(4 : ℝ)⁻¹ ^ N * x / 2) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith [mul_le_mul_of_nonneg_right hδ (show 0 ≤ x by unfold x; positivity)]
  have hp : 1 ≤ (4 * x) ^ (2 * N) := one_le_pow₀ hl
  rw [mul_pow] at hp
  exact (one_le_mul_of_one_le_of_one_le hp he).trans_eq (by unfold x; ac_rfl)

/-- On a nonzero band the spectral weight stays uniformly away from zero. -/
private theorem source_amplitude_le_SE (ν : Measure (E d)) [IsFiniteMeasure ν]
    (N : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    ENNReal.ofReal (amplitudeSquare ν i) ≤ ENNReal.ofReal (4 ^ (2 * N) * Real.exp 2) *
      ENNReal.ofReal (KPlane.SE N (side i) ν) := by
  let t := side i
  let w (ξ : E d) := (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * N) *
    Real.exp (-(4 : ℝ)⁻¹ ^ N * (t ^ 2 * ‖ξ‖ ^ 2) / 2)
  have hSE : KPlane.SE N (side i) ν = ∫ ξ, ‖charFun ν ξ‖ ^ 2 * w ξ := by
    simp only [KPlane.SE, t, w, mul_assoc]
  have hint : Integrable (fun ξ ↦ ‖charFun ν ξ‖ ^ 2 * w ξ) :=
    spectral_integrable N ν (side_pos i)
  refine (amplitudeSquare_le ν i).trans ?_
  rw [hSE, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ by unfold w; positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (outputBand d i) _)
  refine setLIntegral_mono' (measurableSet_outputBand d i) fun ξ hξ ↦ ?_
  have hlo : 1/2 ≤ t * ‖ξ‖ := hξ.1.resolve_left (by omega)
  have hw : 1 ≤ (4 ^ (2 * N) * Real.exp 2) * w ξ := source_weight_lower N hlo hξ.2
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (le_mul_of_one_le_right (sq_nonneg _) hw).trans_eq (mul_left_comm _ _ _)

/-- Uniform source energy at every positive dyadic level. The estimate keeps
one factor of total mass, so a separate mass bound is unnecessary. -/
theorem projectFlag_dyadicBands (hk : 1 ≤ k) (hd : 1 ≤ m+q) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (i : ℕ) (X : ℝ),
      1 ≤ i → (∀ x, μ (Metric.closedBall x (side i)) ≤ ENNReal.ofReal X) →
      (∫⁻ p, ∫⁻ x, ENNReal.ofReal (‖dyadicBands (flagLaw μ p) i x‖ ^ 2) ∂volume
        ∂((matrixLaw k m B).prod (matrixLaw k q B))) ≤
        ENNReal.ofReal (C * side i ^ (-((m+q : ℕ) : ℝ)) * X) * μ univ := by
  obtain ⟨S, hS, hSE⟩ := projectFlag_SE hk hd hB
  let N := k+m+q
  let D := (2 * π) ^ (m+q) * (4 ^ (2 * N) * Real.exp 2)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * (S+1), by positivity, ?_⟩
  intro μ _ i X hi hball
  have ht := side_pos i
  have hx : ENNReal.ofReal (max X 0) = ENNReal.ofReal X := by simp
  have havg := hSE μ (side i) (max X 0) ht (le_max_right _ _) (by rw [hx]; exact hball)
  let r := side i ^ (-((m+q : ℕ) : ℝ))
  have hr : 0 ≤ r := Real.rpow_nonneg ht.le _
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal D * ENNReal.ofReal (KPlane.SE N (side i) (flagLaw μ p))
        ∂((matrixLaw k m B).prod (matrixLaw k q B)) := by
      refine lintegral_mono fun p ↦ (lintegral_dyadicBands_sq_le _ i).trans ?_
      unfold D
      rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact mul_le_mul_right (source_amplitude_le_SE _ N hi) _
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (S * r * max X 0) * μ univ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right havg _
    _ ≤ ENNReal.ofReal (D * (S+1) * r * X) * μ univ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hD.le, ← mul_assoc D, ← mul_assoc D,
        ENNReal.ofReal_mul (show 0 ≤ D * S * r by positivity), hx,
        ENNReal.ofReal_mul (show 0 ≤ D * (S+1) * r by positivity)]
      gcongr
      exact le_add_of_nonneg_right zero_le_one

/-! ### The low-frequency ball -/

private theorem source_amplitude_zero (ν : Measure (E d)) [IsFiniteMeasure ν] :
    ENNReal.ofReal (amplitudeSquare ν 0) ≤
      (ν univ)^2 * volume (Metric.closedBall (0 : E d) 2) := by
  have hball : outputBand d 0 = Metric.closedBall (0 : E d) 2 := by
    ext ξ
    simp [outputBand, side, Metric.mem_closedBall]
  refine (amplitudeSquare_le ν 0).trans ?_
  rw [hball, ← setLIntegral_const]
  refine lintegral_mono fun ξ ↦ ?_
  refine (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2)).trans ?_
  rw [ENNReal.ofReal_pow measureReal_nonneg, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

attribute [local instance] matrixLaw_isFinite

/-- At level zero no ball or support hypothesis is needed. The constant
includes the volume of the two matrix boxes. -/
theorem projectFlag_dyadicBands_zero (k m q : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ],
      (∫⁻ p, ∫⁻ x, ENNReal.ofReal (‖dyadicBands (flagLaw μ p) 0 x‖ ^ 2) ∂volume
        ∂((matrixLaw k m B).prod (matrixLaw k q B))) ≤
        ENNReal.ofReal C * (μ univ)^2 := by
  let P := (matrixLaw k m B).prod (matrixLaw k q B)
  let V := volume (Metric.closedBall (0 : E (m+q)) 2)
  let A := ENNReal.ofReal ((2 * π) ^ (m+q)) * V * P univ
  have hV : V ≠ ∞ := measure_closedBall_lt_top.ne
  have hA : A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV)
    (measure_ne_top P _)
  refine ⟨A.toReal + 1, by positivity, ?_⟩
  intro μ _
  calc
    _ ≤ ∫⁻ _p, ENNReal.ofReal ((2 * π) ^ (m+q)) * ((μ univ)^2 * V) ∂P := by
      refine lintegral_mono fun p ↦ (lintegral_dyadicBands_sq_le _ 0).trans ?_
      refine mul_le_mul_right ?_ _
      exact (source_amplitude_zero (flagLaw μ p)).trans_eq (by rw [flagLaw_univ])
    _ = A * (μ univ)^2 := by rw [lintegral_const]; unfold A; ac_rfl
    _ ≤ _ := mul_le_mul_left ((ENNReal.ofReal_toReal hA).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))) _

/-- Cover the support by unit balls to trade one factor of the mass for
the unit-scale ball bound, at cost `R^(k+m)` in the source dimension. -/
theorem projectFlag_dyadicBands_zero_of_ball (k m q : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (R X : ℝ),
      1 ≤ R → μ (Metric.closedBall 0 R)ᶜ = 0 →
      (∀ x, μ (Metric.closedBall x 1) ≤ ENNReal.ofReal X) →
      (∫⁻ p, ∫⁻ x, ENNReal.ofReal (‖dyadicBands (flagLaw μ p) 0 x‖ ^ 2) ∂volume
        ∂((matrixLaw k m B).prod (matrixLaw k q B))) ≤
        ENNReal.ofReal (C * R ^ (k+m) * X) * μ univ := by
  obtain ⟨C, hC, hzero⟩ := projectFlag_dyadicBands_zero k m q B
  let D := ((2 * (k+1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m+1) + 1 : ℕ) : ℝ) ^ m
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C * (D * 2 ^ (k+m)), by positivity, ?_⟩
  intro μ _ R X hR hs hball
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let L := ⌈R⌉₊
  have hL : 1 ≤ L := Nat.ceil_pos.mpr hR₀
  have h₁ : R ≤ (L : ℝ) * 1 := by rw [mul_one]; exact Nat.le_ceil _
  have h₂ : (L : ℝ) ≤ 2 * R :=
    (Nat.ceil_lt_add_one hR₀.le).le.trans (by linarith)
  obtain ⟨s, hc, hcov⟩ := KPlane.cover_Z k m 0 zero_lt_one L hL
  have hcard : (s.card : ℝ) ≤ D * 2 ^ (k+m) * R ^ (k+m) := by
    rw [mul_assoc, ← mul_pow]
    exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ _) hD.le)
  have hm : μ univ ≤ ENNReal.ofReal (D * 2 ^ (k+m) * R ^ (k+m) * X) := by
    calc
      _ = μ (Metric.closedBall 0 R) := by
        rw [← measure_add_measure_compl measurableSet_closedBall, hs, add_zero]
      _ ≤ μ (⋃ x ∈ s, Metric.closedBall x 1) :=
        measure_mono ((Metric.closedBall_subset_closedBall h₁).trans hcov)
      _ ≤ ∑ x ∈ s, μ (Metric.closedBall x 1) := measure_biUnion_finset_le s _
      _ ≤ ∑ _x ∈ s, ENNReal.ofReal X := Finset.sum_le_sum fun x _ ↦ hball x
      _ = ENNReal.ofReal (s.card : ℝ) * ENNReal.ofReal X := by simp
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard) _
  refine (hzero μ).trans ?_
  rw [sq, ← mul_assoc, mul_assoc C, mul_assoc C, ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_left (mul_le_mul_right hm _) _

/-- Joint L² membership for the physical bands with both matrix parameters. -/
theorem memLp_flagLaw_dyadicBands (hk : 1 ≤ k) (hd : 1 ≤ m+q) {B : ℝ} (hB : 0 < B)
    (μ : Measure (Z k m)) [IsFiniteMeasure μ] (i : ℕ) :
    MemLp (fun z : (Mat k m × Mat k q) × E (m+q) ↦ dyadicBands (flagLaw μ z.1) i z.2)
      2 (((matrixLaw k m B).prod (matrixLaw k q B)).prod volume) := by
  have hm := measurable_flagLaw_dyadicBands (q := q) μ i
  have hs := hm.norm.pow_const 2
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine ⟨hs.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr ?_⟩
  rw [lintegral_prod _ hs.ennreal_ofReal.aemeasurable]
  rcases i with _ | i
  · obtain ⟨_, _, hzero⟩ := projectFlag_dyadicBands_zero k m q B
    exact (hzero μ).trans_lt (by finiteness)
  · obtain ⟨_, _, havg⟩ := projectFlag_dyadicBands hk hd hB
    have hb (x : Z k m) : μ (Metric.closedBall x (side (i+1))) ≤
        ENNReal.ofReal (μ univ).toReal := by
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact measure_mono (subset_univ _)
    exact (havg μ (i+1) _ (Nat.succ_pos i) hb).trans_lt (by finiteness)

end NullSections
