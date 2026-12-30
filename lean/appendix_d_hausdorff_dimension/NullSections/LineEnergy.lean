-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LineLift

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.LineEnergy

/-! ### Volume square of the lifted line band

The main estimate is `volume_square_le`, with constants `boxConst h (m+1)`
and `radius m h`. In flag coordinates the band is a rescaled complex Fourier transform.
Its multiplier is supported in an annulus even though the last coordinate
is only low-pass. We then average the whole annulus over the radius-two
matrix box, including the case of an empty block of columns.

The pointwise Fourier identification follows `CapSpectrum`. The matrix
translation argument adapts `FlagAnnulus` to a larger box and arbitrary
outer radius.
-/

open scoped FourierTransform Real
open LineLift

variable {d m h : ℕ}

/-! ### Plancherel in angular frequency -/

private theorem continuous_fourier {f : E d → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
  exact (Real.Lp.fourierTransform _).continuous

open scoped ContDiff in
/-- Identify the pointwise Fourier integral with the L² isometry by testing
against smooth compactly supported functions. -/
private theorem fourier_ae {f : E d → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure (E d))) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (continuous_fourier hf).locallyIntegrable
  intro u hu huc
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ u) := huc.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ u) := by fun_prop
  let φ := hc.toSchwartzMap hs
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

private theorem lintegral_sq {f : E d → ℂ} (hf : AEStronglyMeasurable f volume) :
    (∫⁻ x, ‖f x‖ₑ ^ 2) = eLpNorm f 2 volume ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  norm_num [ENNReal.rpow_two] at h
  exact h.symm

private theorem fourier_sq {f : E d → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [lintegral_sq (continuous_fourier hf).aestronglyMeasurable,
    lintegral_sq hf.aestronglyMeasurable, ← eLpNorm_congr_ae (fourier_ae hf h₂),
    ← Lp.eNorm_def, ← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm, Lp.eNorm_toLp]

private theorem scaled_fourier_sq {f : E d → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (∫⁻ x, ‖𝓕 f ((-2 * π)⁻¹ • x)‖ₑ ^ 2) =
      ENNReal.ofReal ((2 * π) ^ d) * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  have hg : Measurable (fun ξ ↦ ‖𝓕 f ξ‖ₑ ^ 2) :=
    (continuous_fourier hf).measurable.eNorm.pow_const 2
  rw [← lintegral_map hg (measurable_const_smul ((-2 * π)⁻¹)),
    Measure.map_addHaar_smul _ (by positivity), lintegral_smul_measure, fourier_sq hf h₂]
  rw [inv_pow, inv_inv]
  simp [abs_pow, abs_mul, abs_of_pos Real.pi_pos]

/-- The inverse of the coordinate concatenation for a single line. -/
def split (m : ℕ) : E (m+1) ≃ₜ E m × E 1 :=
  (glueMK m 1).symm.toHomeomorph.trans (Homeomorph.prodComm _ _)

@[simp] theorem flagCoords_split (x : E (m+1)) : flagCoords (split m x) = x :=
  (glueMK m 1).apply_symm_apply x

@[simp] theorem split_flagCoords (w : E m × E 1) : split m (flagCoords w) = w := by
  change ((glueMK m 1).symm (glueMK m 1 w.swap)).swap = w
  rw [ContinuousLinearEquiv.symm_apply_apply, Prod.swap_swap]

private theorem band_eq_fourier (ν : Measure (E m × E 1)) (n : ℕ) (x : E (m+1)) :
    band ν n (split m x) = 𝓕 (amplitude ν n ∘ split m) ((-2 * π)⁻¹ • x) := by
  have he : MeasurableEmbedding (flagCoords (m := m) (q := 1)) :=
    (split m).symm.measurableEmbedding
  rw [band, Real.fourier_eq', ← volume_flagCoords.integral_comp he]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [split_flagCoords, flagCoords_split, real_inner_smul_right,
    mul_inv_cancel_left₀ (by positivity : -2 * π ≠ 0), smul_eq_mul, mul_comm, real_inner_comm]

/-- Exact complex Plancherel identity for the band in ordinary Euclidean volume. -/
theorem band_plancherel (ν : Measure (E m × E 1)) [IsFiniteMeasure ν] (n : ℕ) :
    (∫⁻ x : E (m+1), ‖band ν n (split m x)‖ₑ ^ 2) =
      ENNReal.ofReal ((2 * π) ^ (m+1)) *
        ∫⁻ ξ, ‖amplitude ν n (split m ξ)‖ₑ ^ 2 := by
  have hc := (continuous_amplitude ν n).comp (split m).continuous
  have hs := (hasCompactSupport_amplitude ν n).comp_homeomorph (split m)
  simp_rw [band_eq_fourier]
  exact scaled_fourier_sq (hc.integrable_of_hasCompactSupport hs)
    (hc.memLp_of_hasCompactSupport hs)

/-! ### The annulus before the matrix average -/

/-- Sum of the horizontal and vertical cutoff radii at unit scale. -/
def bandRadius (m : ℕ) : ℝ := 2 + 4 * ((m : ℝ) + 1)

private theorem amplitude_mem (ν : Measure (E m × E 1)) {n : ℕ} (hn : 0 < n)
    {w : E m × E 1} (hw : amplitude ν n w ≠ 0) :
    1/2 ≤ side n * ‖flagCoords w‖ ∧ side n * ‖flagCoords w‖ ≤ bandRadius m := by
  have hξ : dyadicCutoff n w.1 ≠ 0 := fun hz ↦ hw (by simp [amplitude, hz])
  have hη : low m n w.2 ≠ 0 := fun hz ↦ hw (by simp [amplitude, hz])
  have ht := side_pos n
  constructor
  · have hlo : 1/2 ≤ side n * ‖w.1‖ := by
      cases n with
      | zero => omega
      | succ k =>
        have h := (support_dyadicCutoff_succ k hξ).1
        simp only [side, zpow_neg, zpow_natCast, inv_mul_eq_div, pow_succ]
        rw [le_div_iff₀ (by positivity)]
        linarith
    refine hlo.trans (mul_le_mul_of_nonneg_left ?_ ht.le)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [flagCoords_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have hx : side n * ‖w.1‖ ≤ 2 := by
      have h := mem_ball_zero_iff.mp (support_dyadicCutoff n hξ)
      rw [pow_succ] at h
      rw [side, zpow_neg, zpow_natCast, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have hy : side n * ‖w.2‖ ≤ 4 * ((m : ℝ) + 1) := by
      have h : ‖lowScale m n • w.2‖ < 2 :=
        lt_of_not_ge fun hg ↦ hη (cutoffChi_zero hg)
      rw [norm_smul, Real.norm_of_nonneg (lowScale_pos m n).le, lowScale,
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h
      linarith
    have hs : ‖flagCoords w‖ ≤ ‖w.1‖ + ‖w.2‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [flagCoords_norm_sq]
      nlinarith [mul_nonneg (norm_nonneg w.1) (norm_nonneg w.2)]
    exact (mul_le_mul_of_nonneg_left hs ht.le).trans (by rw [mul_add]; exact add_le_add hx hy)

private theorem amplitude_sq_le (ν : Measure (E m × E 1)) (n : ℕ) (w : E m × E 1) :
    ENNReal.ofReal ((2 * π) ^ (m+1)) * ‖amplitude ν n w‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖charFun (ν.map flagCoords) (flagCoords w)‖ ^ 2) := by
  let D := (2 * π) ^ (m+1)
  have hD : 1 ≤ D := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have ha : D * ‖amplitude ν n w‖ ≤ ‖charFun (ν.map flagCoords) (flagCoords w)‖ := by
    obtain ⟨hx, hx'⟩ := dyadicCutoff_mem_Icc n w.1
    have hy : low m n w.2 ∈ Icc (0 : ℝ) 1 := cutoffChi_mem_Icc _
    rw [amplitude, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr hD'.le) hx) hy.1),
      charFun_neg, RCLike.norm_conj, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hD'.ne', one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right hx hy.2).trans hx')
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hD'.le,
    sq, sq, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul ha
    ((le_mul_of_one_le_left (norm_nonneg _) hD).trans ha) (norm_nonneg _) (norm_nonneg _))

private theorem measurable_annulus (d : ℕ) (t R : ℝ) :
    MeasurableSet {ξ : E d | 1/2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ R} := by
  have hm : Measurable (fun ξ : E d ↦ t * ‖ξ‖) := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

/-- At positive scales the horizontal cutoff excludes zero frequency. -/
theorem band_square_le (ν : Measure (E m × E 1)) [IsFiniteMeasure ν] {n : ℕ} (hn : 0 < n) :
    (∫⁻ x : E (m+1), ‖band ν n (split m x)‖ₑ ^ 2) ≤
      ∫⁻ ξ in {ξ : E (m+1) | 1/2 ≤ side n * ‖ξ‖ ∧ side n * ‖ξ‖ ≤ bandRadius m},
        ENNReal.ofReal (‖charFun (ν.map flagCoords) ξ‖ ^ 2) := by
  rw [band_plancherel, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (measurable_annulus _ _ _)]
  refine lintegral_mono fun ξ ↦ ?_
  by_cases hw : amplitude ν n (split m ξ) = 0
  · simp [hw]
  have hmem := amplitude_mem ν hn hw
  rw [flagCoords_split] at hmem
  rw [indicator_of_mem hmem]
  simpa only [flagCoords_split] using amplitude_sq_le ν n (split m ξ)

/-! ### Annular projection estimate for the radius-two matrix box -/

variable {q : ℕ}

attribute [local instance] matrixLaw_isFinite

/-- Cost of averaging over the radius-two matrix box after unit translations. -/
def boxConst (q d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ q) * (flagUnitVol q)⁻¹ * matrixLaw q d 3 univ

theorem boxConst_pos (q d : ℕ) : 0 < boxConst q d :=
  ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (ENNReal.inv_ne_zero.mpr measure_closedBall_lt_top.ne)).ne'
    (FlagShear.matrixLaw_univ_pos q d (by norm_num)).ne'

theorem boxConst_ne_top (q d : ℕ) : boxConst q d ≠ ∞ := by
  have hv : flagUnitVol q ≠ 0 := (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'
  unfold boxConst
  finiteness

private def dualTail (U : Mat q d) (ξ : E d) : E q :=
  -Matrix.toEuclideanLin U.transpose ξ

private theorem dualTail_apply (U : Mat q d) (ξ : E d) (j : Fin q) :
    dualTail U ξ j = -∑ i, U i j * ξ i := rfl

private theorem continuous_dualTail :
    Continuous fun p : Mat q d × E d ↦ dualTail p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  change Continuous fun p : Mat q d × E d ↦ -∑ i, p.1 i j * p.2 i
  refine Continuous.neg (continuous_finsetSum _ fun i _ ↦ ?_)
  exact (continuous_fst.matrix_elem i j).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)

private theorem flag_inner (x y : E d × E q) :
    inner ℝ (flagCoords x) (flagCoords y) =
      inner ℝ x.1 y.1 + inner ℝ x.2 y.2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, flagCoords, glueMK]
  simp

private theorem project_inner (U : Mat q d) (x : E d × E q) (ξ : E d) :
    inner ℝ (FlagShear.project U x) ξ =
      inner ℝ (flagCoords x) (flagCoords (ξ, dualTail U ξ)) := by
  have hadj : Matrix.toEuclideanLin U.transpose = (Matrix.toEuclideanLin U).adjoint := by
    simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint U
  rw [flag_inner, FlagShear.project, inner_sub_left]
  simp only [dualTail, hadj, inner_neg_right, LinearMap.adjoint_inner_right, sub_eq_add_neg]

private theorem charFun_project (ν : Measure (E d × E q)) (U : Mat q d) (ξ : E d) :
    charFun (ν.map (FlagShear.project U)) ξ =
      charFun (ν.map flagCoords) (flagCoords (ξ, dualTail U ξ)) := by
  rw [charFun_apply, charFun_apply,
    integral_map (FlagShear.continuous_project U).measurable.aemeasurable (by fun_prop),
    integral_map continuous_flagCoords.measurable.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [project_inner])

private theorem dualTail_norm_sq_le {U : Mat q d} (hU : U ∈ matBox q d 2) (ξ : E d) :
    ‖dualTail U ξ‖ ^ 2 ≤ (q : ℝ) * ((d : ℝ) * (4 * ‖ξ‖ ^ 2)) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin q, (d : ℝ) * (4 * ‖ξ‖ ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [dualTail_apply, neg_sq]
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ U i j * ξ i)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) (hU i j) 2
    _ = _ := by simp

private theorem lift_mem {U : Mat q d} (hU : U ∈ matBox q d 2)
    {t R : ℝ} (ht : 0 < t) {ξ : E d} (hlo : 1/2 ≤ t * ‖ξ‖) (hhi : t * ‖ξ‖ ≤ R) :
    1/2 ≤ t * ‖flagCoords (ξ, dualTail U ξ)‖ ∧
      t * ‖flagCoords (ξ, dualTail U ξ)‖ ≤ R * Real.sqrt (1 + 4 * (q : ℝ) * d) := by
  constructor
  · refine hlo.trans (mul_le_mul_of_nonneg_left ?_ ht.le)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [flagCoords_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have h : ‖flagCoords (ξ, dualTail U ξ)‖ ≤ ‖ξ‖ * Real.sqrt (1 + 4 * (q : ℝ) * d) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [flagCoords_norm_sq, mul_pow, Real.sq_sqrt (by positivity)]
      exact (add_le_add le_rfl (dualTail_norm_sq_le hU ξ)).trans_eq (by dsimp; ring)
    refine (mul_le_mul_of_nonneg_left h ht.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhi (Real.sqrt_nonneg _)

/-- Factor the translating matrix through a single coordinate, so both factors
are in their unit boxes. Subtraction shifts the dual frequency by a. -/
private theorem dualTail_translate {ξ : E d} (hξ : ξ ≠ 0) {a : E q}
    (ha : a ∈ Metric.closedBall (0 : E q) ‖ξ‖) {f : E q → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U, f (dualTail U ξ) ∂matrixLaw q d 2) ≤
      ∫⁻ U, f (dualTail U ξ - a) ∂matrixLaw q d 3 := by
  let R : Mat 1 d := Matrix.of fun i _ ↦ ξ i / ‖ξ‖
  let S : Mat q 1 := Matrix.of fun _ j ↦ a j / ‖ξ‖
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hR : R ∈ matBox 1 d 1 := by
    intro i j
    change |ξ i / ‖ξ‖| ≤ 1
    rw [abs_div, abs_of_pos hn, div_le_one hn]
    exact PiLp.norm_apply_le ξ i
  have hS : S ∈ matBox q 1 1 := by
    intro i j
    change |a j / ‖ξ‖| ≤ 1
    rw [abs_div, abs_of_pos hn, div_le_one hn]
    exact (PiLp.norm_apply_le a j).trans (mem_closedBall_zero_iff.mp ha)
  have hshift (U : Mat q d) : dualTail (U - R * S) ξ = dualTail U ξ + a := by
    ext j
    have hsum : ∑ i, (U - R * S) i j * ξ i =
        ∑ i, U i j * ξ i - a j / ‖ξ‖ ^ 2 * ∑ i, (ξ i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, R, S, Matrix.of_apply]
      ring
    rw [dualTail_apply, hsum, ← EuclideanSpace.real_norm_sq_eq, div_mul_cancel₀ _ (by positivity),
      PiLp.add_apply, dualTail_apply]
    ring
  have hsub : Measurable (fun U : Mat q d ↦ U - R * S) :=
    (Homeomorph.subRight (R * S)).continuous.measurable
  have hg : Measurable (fun U : Mat q d ↦ f (dualTail U ξ - a)) :=
    hf.comp ((continuous_dualTail.comp (continuous_id.prodMk continuous_const)).measurable.sub
      measurable_const)
  have hμ : (matrixLaw q d 2).map (fun U ↦ U - R * S) ≤ matrixLaw q d 3 := by
    simpa only [Nat.cast_one, show (2 : ℝ) + 1 = 3 by norm_num] using
      FlagShear.map_sub_matrixLaw_le 2 hS hR
  refine le_trans ?_ (lintegral_mono' hμ le_rfl)
  rw [lintegral_map hg hsub]
  simp only [hshift, add_sub_cancel_right, le_refl]

/-- The q-dimensional ball volume accounts for the full frequency Jacobian. -/
private theorem dualTail_average {ξ : E d} (hξ : ξ ≠ 0) {f : E q → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (‖ξ‖ ^ q) * flagUnitVol q *
        (∫⁻ U, f (dualTail U ξ) ∂matrixLaw q d 2) ≤
      matrixLaw q d 3 univ * ∫⁻ η, f η := by
  have hvol : volume (Metric.closedBall (0 : E q) ‖ξ‖) =
      ENNReal.ofReal (‖ξ‖ ^ q) * flagUnitVol q := by
    rw [Measure.addHaar_closedBall' volume _ (norm_nonneg ξ), finrank_euclideanSpace_fin]
    rfl
  have hm : Measurable (fun p : E q × Mat q d ↦ f (dualTail p.2 ξ - p.1)) :=
    hf.comp ((continuous_dualTail.measurable.comp (measurable_snd.prodMk measurable_const)).sub
      measurable_fst)
  calc
    _ = ∫⁻ _a in Metric.closedBall (0 : E q) ‖ξ‖,
        ∫⁻ U, f (dualTail U ξ) ∂matrixLaw q d 2 := by rw [setLIntegral_const, hvol, mul_comm]
    _ ≤ ∫⁻ a in Metric.closedBall (0 : E q) ‖ξ‖,
        ∫⁻ U, f (dualTail U ξ - a) ∂matrixLaw q d 3 :=
      setLIntegral_mono' measurableSet_closedBall fun _ ha ↦ dualTail_translate hξ ha hf
    _ ≤ ∫⁻ a, ∫⁻ U, f (dualTail U ξ - a) ∂matrixLaw q d 3 := setLIntegral_le_lintegral _ _
    _ = ∫⁻ U, ∫⁻ a, f (dualTail U ξ - a) ∂volume ∂matrixLaw q d 3 :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ _U, (∫⁻ η, f η) ∂matrixLaw q d 3 :=
      lintegral_congr fun U ↦ lintegral_sub_left_eq_self f (dualTail U ξ)
    _ = _ := by rw [lintegral_const, mul_comm]

private theorem dualTail_scaled {t : ℝ} (ht : 0 < t) {ξ : E d} (hlo : 1/2 ≤ t * ‖ξ‖)
    {f : E q → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U, f (dualTail U ξ) ∂matrixLaw q d 2) ≤
      boxConst q d * ENNReal.ofReal (t ^ q) * ∫⁻ η, f η := by
  have hξ : ξ ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hlo
    norm_num at hlo
  let c := ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (t ^ q)
  have hc : 1 ≤ c * ENNReal.ofReal (‖ξ‖ ^ q) := by
    unfold c
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← mul_pow, ← mul_pow, ENNReal.one_le_ofReal]
    exact one_le_pow₀ (by linarith)
  have hv : (flagUnitVol q)⁻¹ * flagUnitVol q = 1 :=
    ENNReal.inv_mul_cancel (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  calc
    _ ≤ (c * ENNReal.ofReal (‖ξ‖ ^ q)) *
        (∫⁻ U, f (dualTail U ξ) ∂matrixLaw q d 2) := le_mul_of_one_le_left' hc
    _ = (c * (flagUnitVol q)⁻¹) * (ENNReal.ofReal (‖ξ‖ ^ q) * flagUnitVol q *
        (∫⁻ U, f (dualTail U ξ) ∂matrixLaw q d 2)) := by
      rw [← one_mul (c * _), ← hv]
      ac_rfl
    _ ≤ c * (flagUnitVol q)⁻¹ * (matrixLaw q d 3 univ * ∫⁻ η, f η) :=
      mul_le_mul_right (dualTail_average hξ hf) _
    _ = _ := by unfold c boxConst; ac_rfl

/-- Tonelli over the output annulus, followed by the volume-preserving
concatenation of the two frequency blocks. -/
private theorem lift_lintegral_le (R : ℝ) {t : ℝ} (ht : 0 < t)
    {F : E (d+q) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ U, ∫⁻ ξ in {ξ : E d | 1/2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ R},
      F (flagCoords (ξ, dualTail U ξ)) ∂volume ∂matrixLaw q d 2) ≤
    boxConst q d * ENNReal.ofReal (t ^ q) * ∫⁻ ζ, F ζ := by
  let A := {ξ : E d | 1/2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ R}
  let K := boxConst q d * ENNReal.ofReal (t ^ q)
  have hm : Measurable (fun p : E d × E q ↦ F (flagCoords p)) :=
    hF.comp continuous_flagCoords.measurable
  have hU : Measurable (fun p : Mat q d × E d ↦ F (flagCoords (p.2, dualTail p.1 p.2))) :=
    hm.comp (measurable_snd.prodMk continuous_dualTail.measurable)
  calc
    _ = ∫⁻ ξ in A, ∫⁻ U, F (flagCoords (ξ, dualTail U ξ)) ∂matrixLaw q d 2 :=
      lintegral_lintegral_swap hU.aemeasurable
    _ ≤ ∫⁻ ξ in A, K * ∫⁻ η : E q, F (flagCoords (ξ, η)) := by
      refine setLIntegral_mono' (measurable_annulus d t R) fun ξ hξ ↦ ?_
      exact dualTail_scaled ht hξ.1 (hm.comp measurable_prodMk_left)
    _ ≤ ∫⁻ ξ : E d, K * ∫⁻ η : E q, F (flagCoords (ξ, η)) := setLIntegral_le_lintegral _ _
    _ = K * ∫⁻ p : E d × E q, F (flagCoords p) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (boxConst_ne_top _ _)
        ENNReal.ofReal_ne_top)]
      exact congrArg (K * ·) (lintegral_prod _ hm.aemeasurable).symm
    _ = _ := congrArg (K * ·) (volume_flagCoords.lintegral_comp hF)

/-- Annular energy for any outer radius and projections in the radius-two box.
The constants are independent of the scale and of the finite positive measure.
The inner cutoff excludes zero, so no dimension hypothesis is needed. -/
theorem project_annulus_le (ν : Measure (E d × E q)) [IsFiniteMeasure ν]
    (R : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫⁻ U, ∫⁻ ξ in {ξ : E d | 1/2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ R},
      ENNReal.ofReal (‖charFun (ν.map (FlagShear.project U)) ξ‖ ^ 2)
        ∂volume ∂matrixLaw q d 2) ≤
    boxConst q d * ENNReal.ofReal (t ^ q) *
      ∫⁻ ζ in {ζ : E (d+q) | 1/2 ≤ t * ‖ζ‖ ∧ t * ‖ζ‖ ≤ R * Real.sqrt (1 + 4 * (q : ℝ) * d)},
        ENNReal.ofReal (‖charFun (ν.map flagCoords) ζ‖ ^ 2) := by
  let B := {ζ : E (d+q) | 1/2 ≤ t * ‖ζ‖ ∧ t * ‖ζ‖ ≤ R * Real.sqrt (1 + 4 * (q : ℝ) * d)}
  let F := fun ζ ↦ ENNReal.ofReal (‖charFun (ν.map flagCoords) ζ‖ ^ 2)
  have hF : Measurable F := (measurable_charFun.norm.pow_const 2).ennreal_ofReal
  have hB : MeasurableSet B := measurable_annulus _ _ _
  rw [← lintegral_indicator hB F]
  refine le_trans ?_ (lift_lintegral_le R ht (hF.indicator hB))
  refine lintegral_mono_ae ?_
  filter_upwards [ae_iff.mpr (matrixLaw_compl_matBox q d 2)] with U hU
  refine setLIntegral_mono' (measurable_annulus d t R) fun ξ hξ ↦ ?_
  have hmem : flagCoords (ξ, dualTail U ξ) ∈ B := lift_mem hU ht hξ.1 hξ.2
  rw [charFun_project, indicator_of_mem hmem]

/-! ### Averaged volume square in the intermediate chart -/

/-- Outer frequency radius after lifting the chart annulus by the transpose. -/
def radius (m h : ℕ) : ℝ :=
  bandRadius m * Real.sqrt (1 + 4 * (h : ℝ) * ((m+1 : ℕ) : ℝ))

theorem radius_ge_two (m h : ℕ) : 2 ≤ radius m h := by
  have hb : 2 ≤ bandRadius m := le_add_of_nonneg_right (by positivity)
  refine hb.trans ?_
  unfold radius bandRadius
  exact le_mul_of_one_le_right (by positivity)
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))

@[simp] theorem map_split_flagCoords (ν : Measure (E (m+1))) :
    (ν.map (split m)).map flagCoords = ν := by
  rw [Measure.map_map continuous_flagCoords.measurable (split m).measurable,
    show flagCoords ∘ split m = id from funext flagCoords_split, Measure.map_id]

/-- The volume square of the complex line band averaged over all centers
in the radius-two matrix box. Both constants are independent of the measure
and scale. The proof also applies when h = 0. -/
theorem volume_square_le (μ : Measure (E (m+1) × E h)) [IsFiniteMeasure μ]
    {n : ℕ} (hn : 0 < n) :
    (∫⁻ W : Mat h (m+1), ∫⁻ x : E (m+1),
      ‖LineLift.band ((μ.map (FlagShear.project W)).map
        (fun y ↦ ((glueMK m 1).symm y).swap)) n (((glueMK m 1).symm x).swap)‖ₑ ^ 2
        ∂volume ∂matrixLaw h (m+1) 2) ≤
    boxConst h (m+1) * ENNReal.ofReal (side n ^ h) *
      ∫⁻ ζ in {ζ : E (m+1+h) | 1/2 ≤ side n * ‖ζ‖ ∧ side n * ‖ζ‖ ≤ radius m h},
        ENNReal.ofReal (‖charFun (μ.map flagCoords) ζ‖ ^ 2) := by
  refine le_trans ?_ (project_annulus_le μ (bandRadius m) (side_pos n))
  refine lintegral_mono fun W ↦ ?_
  have hb := band_square_le ((μ.map (FlagShear.project W)).map (split m)) hn
  rw [map_split_flagCoords] at hb
  exact hb

end NullSections.LineEnergy
