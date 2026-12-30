-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.WeightedTrace
public import NullSections.TraceSquare

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Dyadic reconstruction and physical squares of weighted heat traces -/

open scoped FourierTransform Real

variable {k m : ℕ} {u : ℝ} {w : Z k m → ℝ}

/-- The part of the weighted trace at dyadic level `n`, in angular frequency. -/
def Chart.traceBand (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m)) (u : ℝ)
    (n : ℕ) (A : Mat k m) (v : E m) : ℝ :=
  (2 * π) ^ (-(m : ℝ) / 2) * (∫ ξ : E m,
    traceBandMultiplier L n u ξ * weightedChar Q.avg w A ξ *
      Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I)).re

theorem continuous_traceBandMultiplier_joint (L : List (Fin m)) (n : ℕ) :
    Continuous (fun p : ℝ × E m ↦ traceBandMultiplier L n p.1 p.2) := by
  have hp : Continuous (fun ξ : E m ↦ (L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod) := by
    induction L with
    | nil => exact continuous_const (y := (1 : ℂ))
    | cons i L ih =>
      have hc : Continuous (fun ξ : E m ↦ ξ i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      exact (continuous_const.mul (Complex.continuous_ofReal.comp hc)).mul ih
  have h := hp.mul (Complex.continuous_ofReal.comp (continuous_dyadicCutoff n))
  exact (h.comp continuous_snd).mul (by fun_prop)

theorem continuous_traceBandMultiplier (L : List (Fin m)) (n : ℕ) (u : ℝ) :
    Continuous (traceBandMultiplier L n u) :=
  Continuous.uncurry_left (f := traceBandMultiplier L n) u
    (continuous_traceBandMultiplier_joint L n)

theorem hasCompactSupport_traceBandMultiplier (L : List (Fin m)) (n : ℕ) (u : ℝ) :
    HasCompactSupport (traceBandMultiplier L n u) := by
  have hc : HasCompactSupport (fun ξ : E m ↦ (dyadicCutoff n ξ : ℂ)) :=
    (hasCompactSupport_dyadicCutoff n).comp_left (g := Complex.ofReal) (by simp)
  unfold traceBandMultiplier
  exact hc.mul_left.mul_right

/-- The level, heat time, matrix and output may all vary measurably. -/
theorem Chart.measurable_traceBand_joint (Q : Chart k m) (hw : Measurable w)
    (L : List (Fin m)) :
    Measurable (fun p : ℕ × ℝ × Tests k m ↦ Q.traceBand w L p.2.1 p.1 p.2.2.1 p.2.2.2) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  have he : Continuous (fun z : (ℝ × Tests k m) × E m ↦
      Complex.exp ((inner ℝ z.1.2.2 z.2 : ℂ) * Complex.I)) := by fun_prop
  have hf := (((continuous_traceBandMultiplier_joint L n).measurable.comp
    (measurable_fst.fst.prodMk measurable_snd)).mul ((measurable_weightedChar Q.avg hw).comp
      (measurable_fst.snd.fst.prodMk measurable_snd))).mul he.measurable
  exact measurable_const.mul (Complex.continuous_re.measurable.comp
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable)

/-- Joint measurability in the matrix and output, even without a bound on the weight. -/
theorem Chart.measurable_traceBand (Q : Chart k m) (hw : Measurable w)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) :
    Measurable (fun p : Tests k m ↦ Q.traceBand w L u n p.1 p.2) :=
  (Q.measurable_traceBand_joint hw L).comp
    (show Measurable (fun p : Tests k m ↦ (n, u, p)) from
      measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-! ### Reconstruction -/

/-- At a fixed frequency the cutoff series is eventually zero and sums to one. -/
theorem hasSum_dyadicCutoff (ξ : E m) : HasSum (fun n ↦ dyadicCutoff n ξ) 1 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖ξ‖ (by norm_num : (1 : ℝ) < 2)
  have h : ‖side N • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (side_pos N).le, side, zpow_neg, zpow_natCast,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact hN.le
  rw [← cutoffChi_one h, ← sum_dyadicCutoff]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [Finset.mem_range] at hn
  cases n with
  | zero => omega
  | succ n =>
    exact dyadicCutoff_succ_zero_of_norm_le n
      (hN.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)))

private theorem hasSum_cutoff_integral {f : E m → ℂ} (hf : Integrable f) :
    HasSum (fun n ↦ ∫ ξ, (dyadicCutoff n ξ : ℂ) * f ξ) (∫ ξ, f ξ) := by
  refine hasSum_integral_of_dominated_convergence (f := f)
    (F := fun n ξ ↦ (dyadicCutoff n ξ : ℂ) * f ξ)
    (fun n ξ ↦ dyadicCutoff n ξ * ‖f ξ‖) ?_ ?_ ?_ ?_ ?_
  · exact fun n ↦ (Complex.continuous_ofReal.comp
      (continuous_dyadicCutoff n)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · refine fun n ↦ ae_of_all _ fun ξ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dyadicCutoff_mem_Icc n ξ).1]
  · exact ae_of_all _ fun ξ ↦ ((hasSum_dyadicCutoff ξ).mul_right _).summable
  · simp_rw [fun ξ : E m ↦ ((hasSum_dyadicCutoff ξ).mul_right ‖f ξ‖).tsum_eq, one_mul]
    exact hf.norm
  · exact ae_of_all _ fun ξ ↦ by
      simpa only [Complex.ofReal_one, one_mul] using
        (Complex.hasSum_ofReal.mpr (hasSum_dyadicCutoff ξ)).mul_right (f ξ)

open scoped ComplexConjugate in
/-- Radial cutoffs preserve conjugate symmetry, so taking the real part loses nothing. -/
theorem Chart.traceBand_eq_fourier (Q : Chart k m) (w : Z k m → ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) (v : E m) :
    (Q.traceBand w L u n A v : ℂ) =
      ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) * ∫ ξ : E m,
        traceBandMultiplier L n u ξ * weightedChar Q.avg w A ξ *
          Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I) := by
  let f (ξ : E m) := traceBandMultiplier L n u ξ * weightedChar Q.avg w A ξ *
    Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I)
  have hneg (ξ : E m) : f (-ξ) = conj (f ξ) := by
    have hp : (L.map (fun i ↦ Complex.I * ((-ξ) i : ℂ))).prod =
        conj ((L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod) := by
      induction L with
      | nil => simp
      | cons i L ih => simp only [List.map_cons, List.prod_cons, ih]; simp
    simp only [f, traceBandMultiplier, hp, dyadicCutoff_radial n (norm_neg ξ), norm_neg,
      weightedChar, map_mul, Complex.conj_ofReal, ← integral_conj, ← Complex.exp_conj]
    simp
  have hc : conj (∫ ξ, f ξ) = ∫ ξ, f ξ := by
    rw [← integral_conj]
    simp_rw [← hneg]
    exact integral_neg_eq_self _ _
  rw [traceBand, Complex.ofReal_mul]
  exact congrArg (fun z : ℂ ↦ ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) * z)
    (Complex.conj_eq_iff_re.mp hc)

/-- Summation is unconditional for every integrable real source weight. -/
theorem Chart.hasSum_traceBand (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (hu : 0 < u) (A : Mat k m) (v : E m) :
    HasSum (fun n ↦ Q.traceBand w L u n A v) (Q.weightedTrace w L u A v) := by
  let f (ξ : E m) := (L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod *
    Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I) * weightedChar Q.avg w A ξ *
      (Real.exp (-(u * ‖ξ‖ ^ 2) / 2) : ℂ)
  have hi : Integrable f := Q.integrable_weightedTrace_fourier hw L hu A v
  have he (n : ℕ) (ξ : E m) : traceBandMultiplier L n u ξ * weightedChar Q.avg w A ξ *
      Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I) = (dyadicCutoff n ξ : ℂ) * f ξ := by
    unfold traceBandMultiplier f
    ac_rfl
  apply Complex.hasSum_ofReal.mp
  simp_rw [Q.traceBand_eq_fourier, he, Q.weightedTrace_eq_fourier hw L hu]
  exact (hasSum_cutoff_integral hi).mul_left _

theorem Chart.hasSum_traceBand_of_bounded (Q : Chart k m) (hw : Measurable w)
    {M : ℝ} (hb : ∀ y, |w y| ≤ M) (L : List (Fin m)) (hu : 0 < u)
    (A : Mat k m) (v : E m) :
    HasSum (fun n ↦ Q.traceBand w L u n A v) (Q.weightedTrace w L u A v) :=
  Q.hasSum_traceBand (Integrable.of_bound hw.aestronglyMeasurable M
    (ae_of_all _ fun y ↦ by simpa using hb y)) L hu A v

/-! ### Continuity and domination on a fixed band -/

private local instance matrixFirstCountable : FirstCountableTopology (Mat k m) :=
  inferInstanceAs (FirstCountableTopology (Fin m → Fin k → ℝ))

namespace BandTrace

private def source (w : Z k m → ℝ) (A : Mat k m) (ξ : E m) (y : Z k m) : ℂ :=
  (w y : ℂ) * Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I)

private theorem source_norm (w : Z k m → ℝ) (A : Mat k m) (ξ : E m) (y : Z k m) :
    ‖source w A ξ y‖ = ‖w y‖ := by
  rw [source, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

private theorem source_integrable {μ : Measure (Z k m)} (hw : Integrable w μ)
    (A : Mat k m) (ξ : E m) : Integrable (source w A ξ) μ := by
  have hA : Continuous (PA A) := continuous_PA.comp (continuous_const.prodMk continuous_id)
  have he : Continuous (fun y ↦ Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I)) :=
    by fun_prop
  exact hw.norm.mono' ((hw.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
    he.aestronglyMeasurable) (ae_of_all _ fun y ↦ (source_norm w A ξ y).le)

end BandTrace

open BandTrace

theorem continuous_weightedChar {μ : Measure (Z k m)} (hw : Integrable w μ) :
    Continuous (fun p : Mat k m × E m ↦ weightedChar μ w p.1 p.2) := by
  refine continuous_of_dominated (F := fun p : Mat k m × E m ↦ source w p.1 p.2)
    (fun p ↦ (source_integrable hw p.1 p.2).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun y ↦ (source_norm w p.1 p.2 y).le) hw.norm
    (ae_of_all _ fun y ↦ ?_)
  have hA : Continuous (fun p : Mat k m × E m ↦ PA p.1 y) :=
    continuous_PA.comp (continuous_fst.prodMk continuous_const)
  unfold source
  fun_prop

theorem norm_weightedChar_le {μ : Measure (Z k m)} (hw : Integrable w μ)
    (A : Mat k m) (ξ : E m) : ‖weightedChar μ w A ξ‖ ≤ ∫ y, ‖w y‖ ∂μ :=
  norm_integral_le_of_norm_le hw.norm (ae_of_all _ fun y ↦ (source_norm w A ξ y).le)

namespace BandTrace

variable {Q : Chart k m}

private def frequency (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m)) (u : ℝ)
    (n : ℕ) (p : Tests k m) (ξ : E m) : ℂ :=
  traceBandMultiplier L n u ξ * weightedChar Q.avg w p.1 ξ *
    Complex.exp ((inner ℝ p.2 ξ : ℂ) * Complex.I)

private def major (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m)) (u : ℝ)
    (n : ℕ) (ξ : E m) : ℝ :=
  ‖traceBandMultiplier L n u ξ‖ * ∫ y, ‖w y‖ ∂Q.avg

private theorem frequency_continuous (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) :
    Continuous (fun z : Tests k m × E m ↦ frequency Q w L u n z.1 z.2) := by
  have he : Continuous (fun z : Tests k m × E m ↦
      Complex.exp ((inner ℝ z.1.2 z.2 : ℂ) * Complex.I)) := by fun_prop
  exact (((continuous_traceBandMultiplier L n u).comp continuous_snd).mul
    ((continuous_weightedChar hw).comp (continuous_fst.fst.prodMk continuous_snd))).mul he

private theorem frequency_bound (hw : Integrable w Q.avg) (L : List (Fin m)) (u : ℝ)
    (n : ℕ) (p : Tests k m) (ξ : E m) :
    ‖frequency Q w L u n p ξ‖ ≤ major Q w L u n ξ := by
  rw [frequency, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_weightedChar_le hw p.1 ξ) (norm_nonneg _)

private theorem major_integrable (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m))
    (u : ℝ) (n : ℕ) : Integrable (major Q w L u n) :=
  ((continuous_traceBandMultiplier L n u).integrable_of_hasCompactSupport
    (hasCompactSupport_traceBandMultiplier L n u)).norm.mul_const _

private theorem frequency_integrable (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) :
    Integrable (frequency Q w L u n p) :=
  (major_integrable Q w L u n).mono' ((frequency_continuous hw L u n).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ (frequency_bound hw L u n p))

end BandTrace

/-- Compact frequency support also permits zero or negative heat time on one band. -/
theorem Chart.continuous_traceBand (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) :
    Continuous (fun p : Tests k m ↦ Q.traceBand w L u n p.1 p.2) := by
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  exact continuous_of_dominated (F := frequency Q w L u n)
    (fun p ↦ (frequency_integrable hw L u n p).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ (frequency_bound hw L u n p)) (major_integrable Q w L u n)
    (ae_of_all _ fun _ ↦ (frequency_continuous hw L u n).comp
      (continuous_id.prodMk continuous_const))

/-! ### Angular Plancherel and the matrix average -/

namespace BandTrace

private theorem continuous_fourier {f : E m → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
  exact (Real.Lp.fourierTransform _).continuous

open scoped ContDiff in
/-- Identify the integral transform with the L² isometry by testing against
smooth compactly supported functions, as in `SourceBand`. -/
private theorem fourier_ae {f : E m → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure (E m))) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (continuous_fourier hf).locallyIntegrable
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
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (E m))
        Real.continuous_fourierChar continuous_inner φ.integrable hf
    _ = _ := by simp [φ]

private theorem lintegral_sq {f : E m → ℂ} (hf : AEStronglyMeasurable f volume) :
    (∫⁻ x, ‖f x‖ₑ ^ 2) = eLpNorm f 2 volume ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  norm_num [ENNReal.rpow_two] at h
  exact h.symm

/-- The dilation converts mathlib's Fourier convention to angular frequency. -/
theorem angular_plancherel {f : E m → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (∫⁻ v, ENNReal.ofReal (‖𝓕 f ((-2 * π)⁻¹ • v)‖ ^ 2)) =
      ENNReal.ofReal ((2 * π) ^ m) * ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 2) := by
  have hc := continuous_fourier hf
  have hg : Measurable (fun ξ ↦ ‖𝓕 f ξ‖ₑ ^ 2) := hc.measurable.eNorm.pow_const 2
  have hs : (∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2) = ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
    rw [lintegral_sq hc.aestronglyMeasurable, lintegral_sq hf.aestronglyMeasurable,
      ← eLpNorm_congr_ae (fourier_ae hf h₂), ← Lp.eNorm_def, ← ofReal_norm,
      Lp.norm_fourier_eq, ofReal_norm, Lp.eNorm_toLp]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← lintegral_map hg (measurable_const_smul ((-2 * π)⁻¹)),
    Measure.map_addHaar_smul _ (by positivity), lintegral_smul_measure, hs, inv_pow, inv_inv]
  simp [abs_pow, abs_mul, abs_of_pos Real.pi_pos]

private theorem inverse_eq_fourier (f : E m → ℂ) (v : E m) :
    (∫ ξ, f ξ * Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I)) =
      𝓕 f ((-2 * π)⁻¹ • v) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, mul_inv_cancel_left₀ (by positivity : -2 * π ≠ 0),
    real_inner_comm, smul_eq_mul, mul_comm]

private theorem normalized_plancherel {f : E m → ℂ} (hc : Continuous f) (hs : HasCompactSupport f)
    {g : E m → ℝ} (hg : ∀ v, (g v : ℂ) = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) *
      ∫ ξ, f ξ * Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I)) :
    (∫⁻ v, ENNReal.ofReal (‖g v‖ ^ 2)) = ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ 2) := by
  have he (v : E m) : ‖g v‖ ^ 2 =
      ((2 * π) ^ (-(m : ℝ) / 2)) ^ 2 * ‖𝓕 f ((-2 * π)⁻¹ • v)‖ ^ 2 := by
    rw [← Complex.norm_real, hg v, inverse_eq_fourier, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow]
  have hn : ((2 * π) ^ (-(m : ℝ) / 2)) ^ 2 * (2 * π) ^ m = 1 := by
    rw [sq, ← Real.rpow_add (by positivity), ← Real.rpow_natCast, ← Real.rpow_add (by positivity),
      show -(m : ℝ) / 2 + -(m : ℝ) / 2 + (m : ℝ) = 0 by ring, Real.rpow_zero]
  simp_rw [he, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    angular_plancherel (hc.integrable_of_hasCompactSupport hs) (hc.memLp_of_hasCompactSupport hs),
    ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), hn, ENNReal.ofReal_one, one_mul]

end BandTrace

/-- The normalization in `weightedTrace` cancels the angular Jacobian exactly. -/
theorem Chart.traceBand_plancherel (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) :
    (∫⁻ v, ENNReal.ofReal (‖Q.traceBand w L u n A v‖ ^ 2)) =
      ∫⁻ ξ, ENNReal.ofReal (‖traceBandMultiplier L n u ξ * weightedChar Q.avg w A ξ‖ ^ 2) := by
  have hA : Continuous (weightedChar Q.avg w A) :=
    Continuous.uncurry_left (f := weightedChar Q.avg w) A (continuous_weightedChar hw)
  exact normalized_plancherel (g := Q.traceBand w L u n A)
    (f := traceBandMultiplier L n u * weightedChar Q.avg w A)
    ((continuous_traceBandMultiplier L n u).mul hA)
    ((hasCompactSupport_traceBandMultiplier L n u).mul_right (f' := weightedChar Q.avg w A))
    (Q.traceBand_eq_fourier w L u n A)

/-- Positive levels have heat decay and the derivative cost of their outer radius.
The constant is uniform in the chart, weight, derivative list, time and level. -/
theorem traceBand_square (hk : 1 ≤ k) (hm : 1 ≤ m) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (n : ℕ) (X : ℝ), 0 < n →
      (∀ x, Q.avg (Metric.ball x (side n)) ≤ ENNReal.ofReal X) →
      ∀ (S : Set (Z k m)) (w : Z k m → ℝ), MeasurableSet S → Measurable w →
      (∀ y, |w y| ≤ 1) → (∀ y ∉ S, w y = 0) →
      ∀ (L : List (Fin m)) (u : ℝ), 0 ≤ u →
      (∫⁻ A, ∫⁻ v, ENNReal.ofReal (‖Q.traceBand w L u n A v‖ ^ 2)
        ∂volume ∂matrixLaw k m B) ≤
      ENNReal.ofReal C * ENNReal.ofReal
        (((2 / side n) ^ L.length * Real.exp (-u / (8 * side n ^ 2))) ^ 2 *
          side n ^ (-(m : ℝ)) * X) * Q.avg S := by
  obtain ⟨C, hC, h⟩ := weightedChar_multiplier_square hk hm hB
  refine ⟨C, hC, ?_⟩
  intro Q n X hn hball S w hS hw hb hs L u hu
  have hi : Integrable w Q.avg := Integrable.of_bound hw.aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by simpa using hb y)
  simp_rw [Q.traceBand_plancherel hi]
  refine (h Q.avg n X hn hball S w hS hw hb hs L u hu).trans_eq ?_
  rw [← ENNReal.ofReal_mul hC.le]
  congr 2
  ac_rfl

/-! ### Differentiation along output and matrix coordinates -/

namespace BandTrace

variable {Q : Chart k m} {w' : Z k m → ℝ} {H : Mat k m}

/-- The same compactly supported majorant works all along the parameter line. -/
private theorem trace_deriv (hw : Integrable w Q.avg) (hw' : Integrable w' Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : ℝ → Tests k m) (i : Fin m) (s : ℝ)
    (hd : ∀ ξ x, HasDerivAt (fun r ↦ frequency Q w L u n (p r) ξ)
      (frequency Q w' (i :: L) u n (p x) ξ) x) :
    HasDerivAt (fun r ↦ Q.traceBand w L u n (p r).1 (p r).2)
      (Q.traceBand w' (i :: L) u n (p s).1 (p s).2) s := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r ↦ frequency Q w L u n (p r))
    (F' := fun r ↦ frequency Q w' (i :: L) u n (p r))
    (bound := major Q w' (i :: L) u n) (univ_mem : (univ : Set ℝ) ∈ 𝓝 s)
    (Eventually.of_forall fun r ↦ (frequency_integrable hw L u n (p r)).aestronglyMeasurable)
    (frequency_integrable hw L u n (p s))
    (frequency_integrable hw' (i :: L) u n (p s)).aestronglyMeasurable
    (ae_of_all _ fun ξ r _ ↦ frequency_bound hw' (i :: L) u n (p r) ξ)
    (major_integrable Q w' _ u n) (ae_of_all _ fun ξ r _ ↦ hd ξ r)
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h.2).const_mul _

private theorem output_deriv (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m))
    (u : ℝ) (n : ℕ) (A : Mat k m) (v ξ : E m) (i : Fin m) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ frequency Q w L u n (A, v + EuclideanSpace.single i r) ξ)
      (frequency Q w (i :: L) u n (A, v + EuclideanSpace.single i s) ξ) s := by
  have hx : HasDerivAt (fun r : ℝ ↦ inner ℝ (v + EuclideanSpace.single i r) ξ) (ξ i) s := by
    simpa only [inner_add_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul] using
      (((hasDerivAt_id' s).mul_const (ξ i)).const_add (inner ℝ v ξ))
  have he := (hx.ofReal_comp.mul_const Complex.I).cexp.const_mul
    (traceBandMultiplier L n u ξ * weightedChar Q.avg w A ξ)
  convert he using 1
  · rfl
  simp only [frequency, traceBandMultiplier, List.map_cons, List.prod_cons]
  ring

private def rowWeight (H : Mat k m) (i : Fin m) (w : Z k m → ℝ) (y : Z k m) : ℝ :=
  (∑ l, H i l * y.1 l) * w y

private theorem phase_row (A : Mat k m) (y : Z k m) (ξ : E m) (i : Fin m)
    (hH : ∀ j ≠ i, ∀ l, H j l = 0) (r : ℝ) :
    inner ℝ (PA (A + r • H) y) (-ξ) =
      inner ℝ (PA A y) (-ξ) + r * ((∑ l, H i l * y.1 l) * ξ i) := by
  have hs : Matrix.toEuclideanLin H y.1 = EuclideanSpace.single i (∑ l, H i l * y.1 l) := by
    ext j
    change (∑ l, H j l * y.1 l) = _
    by_cases hj : j = i
    · subst j
      simp [EuclideanSpace.single]
    · simp [hH j hj, EuclideanSpace.single, hj]
  unfold PA
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs, ← sub_sub,
    inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial,
    PiLp.neg_apply]
  ring

private theorem source_deriv (w : Z k m → ℝ) (A : Mat k m) (ξ : E m)
    (i : Fin m) (hH : ∀ j ≠ i, ∀ l, H j l = 0) (y : Z k m) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ source w (A + r • H) ξ y)
      (Complex.I * (ξ i : ℂ) * source (rowWeight H i w) (A + s • H) ξ y) s := by
  have hx : HasDerivAt (fun r : ℝ ↦ inner ℝ (PA (A + r • H) y) (-ξ))
      ((∑ l, H i l * y.1 l) * ξ i) s := by
    simp_rw [phase_row A y ξ i hH]
    simpa only [one_mul] using
      (((hasDerivAt_id' s).mul_const ((∑ l, H i l * y.1 l) * ξ i)).const_add
        (inner ℝ (PA A y) (-ξ)))
  convert (hx.ofReal_comp.mul_const Complex.I).cexp.const_mul (w y : ℂ) using 1
  · rfl
  simp only [source, rowWeight, Complex.ofReal_mul]
  ring

private theorem weightedChar_deriv (hw : Integrable w Q.avg) (A : Mat k m) (ξ : E m)
    (i : Fin m) (hH : ∀ j ≠ i, ∀ l, H j l = 0)
    (hl : Integrable (rowWeight H i w) Q.avg) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ weightedChar Q.avg w (A + r • H) ξ)
      (Complex.I * (ξ i : ℂ) * weightedChar Q.avg (rowWeight H i w) (A + s • H) ξ) s := by
  let B := fun r : ℝ ↦ A + r • H
  let a := rowWeight H i w
  let c := Complex.I * (ξ i : ℂ)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r ↦ source w (B r) ξ) (F' := fun r y ↦ c * source a (B r) ξ y)
    (bound := fun y ↦ ‖c‖ * ‖a y‖) (univ_mem : (univ : Set ℝ) ∈ 𝓝 s)
    (Eventually.of_forall fun r ↦ (source_integrable hw (B r) ξ).aestronglyMeasurable)
    (source_integrable hw (B s) ξ)
    ((source_integrable hl (B s) ξ).const_mul c).aestronglyMeasurable
    (ae_of_all _ fun y r _ ↦ by rw [norm_mul, source_norm])
    (hl.norm.const_mul ‖c‖) (ae_of_all _ fun y r _ ↦ source_deriv w A ξ i hH y r)
  rw [integral_const_mul] at h
  exact h.2

private theorem matrix_deriv (hw : Integrable w Q.avg) (L : List (Fin m))
    (u : ℝ) (n : ℕ) (A : Mat k m) (v ξ : E m) (i : Fin m) (hH : ∀ j ≠ i, ∀ l, H j l = 0)
    (hl : Integrable (rowWeight H i w) Q.avg) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ frequency Q w L u n (A + r • H, v) ξ)
      (frequency Q (rowWeight H i w) (i :: L) u n (A + s • H, v) ξ) s := by
  have he := ((weightedChar_deriv hw A ξ i hH hl s).const_mul
    (traceBandMultiplier L n u ξ)).mul_const (Complex.exp ((inner ℝ v ξ : ℂ) * Complex.I))
  convert he using 1
  · rfl
  simp only [frequency, traceBandMultiplier, List.map_cons, List.prod_cons]
  ring

end BandTrace

/-- Output differentiation prepends the chosen coordinate to the multiplier. -/
theorem Chart.hasDerivAt_traceBand (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) (v : E m) (i : Fin m) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Q.traceBand w L u n A (v + EuclideanSpace.single i r))
      (Q.traceBand w (i :: L) u n A (v + EuclideanSpace.single i s)) s :=
  trace_deriv hw hw L u n (fun r ↦ (A, v + EuclideanSpace.single i r)) i s
    (fun ξ ↦ output_deriv Q w L u n A v ξ i)

/-- A direction in a single matrix row inserts that row's horizontal moment. -/
theorem Chart.hasDerivAt_traceBand_row (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) (v : E m) (i : Fin m) (H : Mat k m)
    (hH : ∀ j ≠ i, ∀ l, H j l = 0)
    (hl : Integrable (fun y ↦ (∑ l, H i l * y.1 l) * w y) Q.avg) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Q.traceBand w L u n (A + r • H) v)
      (Q.traceBand (fun y ↦ (∑ l, H i l * y.1 l) * w y) (i :: L) u n (A + s • H) v) s :=
  trace_deriv hw hl L u n (fun r ↦ (A + r • H, v)) i s
    (fun ξ ↦ matrix_deriv hw L u n A v ξ i hH hl)

/-- Varying a single entry of the projection matrix. -/
theorem Chart.hasDerivAt_traceBand_matrix (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) (v : E m) (i : Fin m) (l : Fin k)
    (hl : Integrable (fun y ↦ y.1 l * w y) Q.avg) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Q.traceBand w L u n (A + r • Matrix.single i l 1) v)
      (Q.traceBand (fun y ↦ y.1 l * w y) (i :: L) u n (A + s • Matrix.single i l 1) v) s := by
  let H : Mat k m := Matrix.single i l 1
  have hH : ∀ j ≠ i, ∀ a, H j a = 0 := by
    intro j hj a
    simp [H, Matrix.single, Ne.symm hj]
  have he (y : Z k m) : (∑ a, H i a * y.1 a) = y.1 l := by
    simp [H, Matrix.single, ite_mul]
  have hi : Integrable (fun y ↦ (∑ a, H i a * y.1 a) * w y) Q.avg := by
    simpa only [he] using hl
  simpa only [he] using Q.hasDerivAt_traceBand_row hw L u n A v i H hH hi s

theorem Chart.hasDerivAt_traceBand_zero (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) (v : E m) (i : Fin m) :
    HasDerivAt (fun r : ℝ ↦ Q.traceBand w L u n A (v + EuclideanSpace.single i r))
      (Q.traceBand w (i :: L) u n A v) 0 := by
  have hz : EuclideanSpace.single i (0 : ℝ) = (0 : E m) := by
    ext j
    simp [EuclideanSpace.single]
  simpa only [hz, add_zero] using Q.hasDerivAt_traceBand hw L u n A v i 0

theorem Chart.hasDerivAt_traceBand_matrix_zero (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) (v : E m) (i : Fin m) (l : Fin k)
    (hl : Integrable (fun y ↦ y.1 l * w y) Q.avg) :
    HasDerivAt (fun r : ℝ ↦ Q.traceBand w L u n (A + r • Matrix.single i l 1) v)
      (Q.traceBand (fun y ↦ y.1 l * w y) (i :: L) u n A v) 0 := by
  simpa only [zero_smul, add_zero] using Q.hasDerivAt_traceBand_matrix hw L u n A v i l hl 0

theorem Chart.traceBand_cons (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) (v : E m) (i : Fin m) :
    Q.traceBand w (i :: L) u n A v =
      deriv (fun r : ℝ ↦ Q.traceBand w L u n A (v + EuclideanSpace.single i r)) 0 :=
  (Q.hasDerivAt_traceBand_zero hw L u n A v i).deriv.symm

theorem Chart.deriv_traceBand_matrix (Q : Chart k m) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) (v : E m) (i : Fin m) (l : Fin k)
    (hl : Integrable (fun y ↦ y.1 l * w y) Q.avg) :
    deriv (fun r : ℝ ↦ Q.traceBand w L u n (A + r • Matrix.single i l 1) v) 0 =
      Q.traceBand (fun y ↦ y.1 l * w y) (i :: L) u n A v :=
  (Q.hasDerivAt_traceBand_matrix_zero hw L u n A v i l hl).deriv

end NullSections
