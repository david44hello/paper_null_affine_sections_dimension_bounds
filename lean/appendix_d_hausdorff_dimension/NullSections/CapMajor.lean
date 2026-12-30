-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open scoped ContDiff

/-! ### Polynomial majorants for the cap quotient

After dividing the kernel on a line by its central value, its denominator is a
power of a quadratic with constant coefficient one. The two remaining coefficients
vary over a compact set for directions of norm at most one. This yields estimates
uniform in the center, before rescaling and passing the derivatives under the integral.
-/

variable {d : ℕ} {t : ℝ}

/-- The unnormalized positive radial majorant at scale one. -/
def capKernel (x : E d) : ℝ := ((1 + ‖x‖ ^ 2) ^ (d + 1))⁻¹

/-- Its mass-preserving dilation to scale `t`. -/
def capKernelAt (t : ℝ) (x : E d) : ℝ := (t ^ d)⁻¹ * capKernel (t⁻¹ • x)

theorem capKernel_eq_rpow (x : E d) :
    capKernel x = (1 + ‖x‖ ^ 2) ^ (-((d : ℝ) + 1)) := by
  rw [Real.rpow_neg (by positivity), ← Nat.cast_add_one, Real.rpow_natCast]
  rfl

theorem capKernelAt_eq_rpow (ht : 0 < t) (x : E d) :
    capKernelAt t x = t ^ (-(d : ℝ)) * capKernel (t⁻¹ • x) := by
  rw [Real.rpow_neg ht.le, Real.rpow_natCast]
  rfl

theorem capKernel_pos (x : E d) : 0 < capKernel x := by
  unfold capKernel
  positivity

theorem capKernelAt_pos (ht : 0 < t) (x : E d) : 0 < capKernelAt t x :=
  mul_pos (by positivity) (capKernel_pos _)

theorem capKernel_nonneg (x : E d) : 0 ≤ capKernel x := (capKernel_pos x).le

theorem capKernelAt_nonneg (ht : 0 < t) (x : E d) : 0 ≤ capKernelAt t x :=
  (capKernelAt_pos ht x).le

theorem contDiff_capKernel : ContDiff ℝ ∞ (capKernel (d := d)) := by
  have h : ContDiff ℝ ∞ (fun x : E d ↦ 1 + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact (h.pow (d + 1)).inv (by intro x; dsimp; positivity)

theorem contDiff_capKernelAt (t : ℝ) : ContDiff ℝ ∞ (capKernelAt (d := d) t) :=
  contDiff_const.mul (contDiff_capKernel.comp
    (show ContDiff ℝ ∞ (fun x : E d ↦ t⁻¹ • x) by fun_prop))

theorem contDiff_capKernelAt_line (t : ℝ) (x e : E d) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ capKernelAt t (x + r • e)) :=
  (contDiff_capKernelAt t).comp (contDiff_const.add (contDiff_id.smul contDiff_const))

theorem integrable_capKernel : Integrable (capKernel (d := d)) := by
  have h : (Module.finrank ℝ (E d) : ℝ) < 2 * ((d : ℝ) + 1) := by
    simp only [E, finrank_euclideanSpace_fin]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have h' : -(2 * ((d : ℝ) + 1)) / 2 = -((d : ℝ) + 1) := by ring
  simpa only [h', ← capKernel_eq_rpow] using
    (integrable_rpow_neg_one_add_norm_sq (μ := volume) h)

theorem integrable_capKernelAt (ht : 0 < t) : Integrable (capKernelAt (d := d) t) :=
  (integrable_capKernel.comp_smul (inv_ne_zero ht.ne')).const_mul _

theorem integral_capKernelAt (ht : 0 < t) :
    (∫ x : E d, capKernelAt t x) = ∫ x : E d, capKernel x := by
  unfold capKernelAt
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem integral_norm_capKernelAt (ht : 0 < t) :
    (∫ x : E d, ‖capKernelAt t x‖) = ∫ x : E d, ‖capKernel x‖ := by
  simp only [Real.norm_eq_abs, abs_of_pos (capKernelAt_pos ht _), abs_of_pos (capKernel_pos _)]
  exact integral_capKernelAt ht

/-! Differentiating a smooth family of functions in just the last variable preserves
joint smoothness, even if we only have smoothness at the point of interest. -/

private theorem smooth_param_deriv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : P → ℝ → ℝ) (p : P × ℝ) (hF : ContDiffAt ℝ ∞ (Function.uncurry F) p) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun q : P × ℝ ↦ iteratedDeriv j (F q.1) q.2) p := by
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hF
  | succ j ih =>
    let G : P × ℝ → ℝ → ℝ := fun q ↦ iteratedDeriv j (F q.1)
    have hG : ContDiffAt ℝ ∞ (Function.uncurry G) (p, p.2) := by
      have hproj : ContDiffAt ℝ ∞ (fun z : (P × ℝ) × ℝ ↦ (z.1.1, z.2)) (p, p.2) := by
        fun_prop
      exact ih.comp (f := fun z : (P × ℝ) × ℝ ↦ (z.1.1, z.2)) (p, p.2) hproj
    simp only [iteratedDeriv_succ]
    exact (ContDiffAt.fderiv (f := G) (g := Prod.snd) hG contDiffAt_snd
      (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

/-- The quadratic on a line, divided by its constant coefficient. -/
private def profile (d : ℕ) (p : ℝ × ℝ) (r : ℝ) : ℝ :=
  ((1 + 2 * r * p.1 + r ^ 2 * p.2) ^ (d + 1))⁻¹

private theorem continuous_profile_deriv (d j : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv j (profile d p) 0) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have h : ContDiffAt ℝ ∞ (Function.uncurry (profile d)) (p, 0) := by
    unfold Function.uncurry profile
    apply ContDiffAt.inv
    · fun_prop
    · simp
  exact ((smooth_param_deriv _ _ h j).comp p
    (show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ (q, (0 : ℝ))) p by fun_prop)).continuousAt

private theorem profile_bound (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ n, ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) 1,
      |iteratedDeriv j (profile d p) 0| ≤ C := by
  have hb (j : ℕ) := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_bound_of_continuousOn
    (continuous_profile_deriv d j).continuousOn
  choose B hB using hb
  refine ⟨1 + ∑ j ∈ Finset.range (n + 1), |B j|, by positivity, ?_⟩
  intro j hj p hp
  rw [← Real.norm_eq_abs]
  exact (hB j p hp).trans ((le_abs_self _).trans (le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (f := fun k ↦ |B k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))))

private def lineParams (x e : E d) : ℝ × ℝ :=
  (inner ℝ x e / (1 + ‖x‖ ^ 2), ‖e‖ ^ 2 / (1 + ‖x‖ ^ 2))

private theorem lineParams_mem (x e : E d) (he : ‖e‖ ≤ 1) :
    lineParams x e ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  simp only [lineParams, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1 + ‖x‖ ^ 2 by positivity),
    abs_of_nonneg (sq_nonneg ‖e‖)]
  constructor
  · apply div_le_one_of_le₀ _ (by positivity)
    refine (abs_real_inner_le_norm x e).trans ?_
    nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)]
  · apply div_le_one_of_le₀ _ (by positivity)
    nlinarith [norm_nonneg e, sq_nonneg ‖x‖]

private theorem kernel_line_eq (x e : E d) (r : ℝ) :
    capKernel (x + r • e) = capKernel x * profile d (lineParams x e) r := by
  have heq : 1 + ‖x + r • e‖ ^ 2 = (1 + ‖x‖ ^ 2) *
      (1 + 2 * r * (lineParams x e).1 + r ^ 2 * (lineParams x e).2) := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [lineParams]
    have h : 0 < 1 + ‖x‖ ^ 2 := by positivity
    field_simp
    ring
  unfold capKernel profile
  rw [heq, mul_pow, mul_inv]

private theorem kernel_line_bound (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ n, ∀ x e : E d, ‖e‖ ≤ 1 →
      |iteratedDeriv j (fun r : ℝ ↦ capKernel (x + r • e)) 0| ≤ C * capKernel x := by
  obtain ⟨C, hC, h⟩ := profile_bound d n
  refine ⟨C, hC, fun j hj x e he ↦ ?_⟩
  simp_rw [kernel_line_eq x e, iteratedDeriv_const_mul_field]
  rw [abs_mul, abs_of_pos (capKernel_pos x), mul_comm C]
  exact mul_le_mul_of_nonneg_left (h j hj _ (lineParams_mem x e he)) (capKernel_pos x).le

/-- A single constant controls all orders through `n`, all scales and all unit-ball
directions. -/
theorem capKernelAt_deriv_bound (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ j ≤ n, ∀ x e : E d, ‖e‖ ≤ 1 →
      |iteratedDeriv j (fun r : ℝ ↦ capKernelAt t (x + r • e)) 0| ≤
        C * t ^ (-(j : ℝ)) * capKernelAt t x := by
  obtain ⟨C, hC, h⟩ := kernel_line_bound d n
  refine ⟨C, hC, fun t ht j hj x e he ↦ ?_⟩
  let f := fun r : ℝ ↦ capKernel (t⁻¹ • x + r • e)
  have hf : ContDiff ℝ j f := contDiff_capKernel.of_le (by simp) |>.comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))
  have heq : (fun r : ℝ ↦ capKernelAt t (x + r • e)) =
      fun r : ℝ ↦ (t ^ d)⁻¹ * f (t⁻¹ * r) := by
    funext r
    simp only [capKernelAt, f, smul_add, mul_smul]
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hf]
  simp only [mul_zero]
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < (t ^ d)⁻¹ by positivity),
    abs_of_pos (show 0 < (t⁻¹) ^ j by positivity), Real.rpow_neg ht.le, Real.rpow_natCast]
  calc
    _ ≤ (t ^ d)⁻¹ * ((t⁻¹) ^ j * (C * capKernel (t⁻¹ • x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h j hj _ e he)
        (by positivity)) (by positivity)
    _ = _ := by rw [inv_pow]; unfold capKernelAt; ring

theorem capKernelAt_le (ht : 0 < t) (x : E d) : capKernelAt t x ≤ (t ^ d)⁻¹ := by
  apply mul_le_of_le_one_right (by positivity)
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))

theorem integral_capKernel_pos (d : ℕ) : 0 < ∫ x : E d, capKernel x :=
  integral_pos_of_integrable_nonneg_ne_zero contDiff_capKernel.continuous integrable_capKernel
    (fun x ↦ (capKernel_pos x).le) (capKernel_pos (0 : E d)).ne'

theorem lpNorm_capKernelAt (ht : 0 < t) :
    lpNorm (capKernelAt (d := d) t) 1 volume = lpNorm (capKernel (d := d)) 1 volume := by
  rw [lpNorm_one_eq_integral_norm (integrable_capKernelAt ht).1,
    lpNorm_one_eq_integral_norm integrable_capKernel.1, integral_norm_capKernelAt ht]

/-! ### Convolution against the absolute value of a band

We only need square integrability of the input. In particular, the band may be
complex-valued. -/

variable {F : Type*} [NormedAddCommGroup F] {g : E d → F}

/-- The majorant before multiplying by the reproducer-dependent constant. -/
def capMajor (t : ℝ) (g : E d → F) (x : E d) : ℝ :=
  ∫ y, capKernelAt t (x - y) * ‖g y‖

theorem capMajor_nonneg (ht : 0 < t) (g : E d → F) (x : E d) : 0 ≤ capMajor t g x :=
  integral_nonneg fun _ ↦ mul_nonneg (capKernelAt_pos ht _).le (norm_nonneg _)

private theorem integrable_weighted_sq (ht : 0 < t) (hg : MemLp g 2 volume) (x : E d) :
    Integrable (fun y ↦ capKernelAt t (x - y) * ‖g y‖ ^ 2) := by
  have hk := (integrable_capKernelAt ht).comp_sub_left x
  refine (hg.norm.integrable_sq.const_mul ((t ^ d)⁻¹)).mono'
    (hk.1.mul hg.norm.integrable_sq.1) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (capKernelAt_pos ht _).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (capKernelAt_le ht _) (sq_nonneg _)

theorem integrable_capMajor_integrand (ht : 0 < t) (hg : MemLp g 2 volume) (x : E d) :
    Integrable (fun y ↦ capKernelAt t (x - y) * ‖g y‖) := by
  have hk := (integrable_capKernelAt ht).comp_sub_left x
  refine (hk.add (integrable_weighted_sq ht hg x)).mono'
    (hk.1.mul hg.norm.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (capKernelAt_pos ht _).le (norm_nonneg _))]
  simpa only [Pi.add_apply, mul_add, mul_one] using mul_le_mul_of_nonneg_left
    (show ‖g y‖ ≤ 1 + ‖g y‖ ^ 2 by nlinarith [sq_nonneg (‖g y‖ - 1)])
    (capKernelAt_pos ht (x - y)).le

theorem aestronglyMeasurable_capMajor (ht : 0 < t) (hg : MemLp g 2 volume) :
    AEStronglyMeasurable (capMajor t g) volume :=
  hg.norm.aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℝ ℝ).flip
    (integrable_capKernelAt ht).1

/-- Weighted Cauchy-Schwarz, obtained by integrating the square of the centered band. -/
theorem capMajor_sq_le (ht : 0 < t) (hg : MemLp g 2 volume) (x : E d) :
    capMajor t g x ^ 2 ≤ (∫ z : E d, capKernel z) *
      ∫ y, capKernelAt t (x - y) * ‖g y‖ ^ 2 := by
  let M := ∫ z : E d, capKernel z
  let D := capMajor t g x
  let w := fun y ↦ capKernelAt t (x - y)
  have hw : Integrable w := (integrable_capKernelAt ht).comp_sub_left x
  have hm : (∫ y, w y) = M := (integral_sub_left_eq_self (capKernelAt t) volume x).trans
    (integral_capKernelAt ht)
  have h₁ := integrable_capMajor_integrand ht hg x
  have h₂ := integrable_weighted_sq ht hg x
  have h : (∫ y, (2 * M * D) * (w y * ‖g y‖)) ≤
      ∫ y, M ^ 2 * (w y * ‖g y‖ ^ 2) + D ^ 2 * w y := by
    refine integral_mono (h₁.const_mul _) ((h₂.const_mul _).add (hw.const_mul _)) fun y ↦ ?_
    change (2 * M * D) * (w y * ‖g y‖) ≤ M ^ 2 * (w y * ‖g y‖ ^ 2) + D ^ 2 * w y
    have hy : 0 ≤ w y := (capKernelAt_pos ht _).le
    nlinarith only [mul_nonneg hy (sq_nonneg (M * ‖g y‖ - D))]
  rw [integral_add (h₂.const_mul _) (hw.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, hm] at h
  change 2 * M * D * D ≤ M ^ 2 * (∫ y, w y * ‖g y‖ ^ 2) + D ^ 2 * M at h
  change D ^ 2 ≤ M * ∫ y, w y * ‖g y‖ ^ 2
  apply le_of_mul_le_mul_left _ (show 0 < M from integral_capKernel_pos d)
  linarith only [h]

private theorem integrable_sq_majorant (ht : 0 < t) (hg : MemLp g 2 volume) :
    Integrable (fun x : E d ↦ (∫ z : E d, capKernel z) *
      ∫ y, capKernelAt t (x - y) * ‖g y‖ ^ 2) :=
  (hg.norm.integrable_sq.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ).flip
    (integrable_capKernelAt ht)).const_mul _

theorem memLp_capMajor (ht : 0 < t) (hg : MemLp g 2 volume) :
    MemLp (capMajor t g) 2 volume := by
  have h := aestronglyMeasurable_capMajor ht hg
  refine (memLp_two_iff_integrable_sq h).mpr ((integrable_sq_majorant ht hg).mono'
    (by simp only [sq]; exact h.mul h) (Eventually.of_forall fun x ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact capMajor_sq_le ht hg x

theorem integral_sq_capMajor_le (ht : 0 < t) (hg : MemLp g 2 volume) :
    (∫ x, capMajor t g x ^ 2) ≤ (∫ z : E d, capKernel z) ^ 2 * ∫ y, ‖g y‖ ^ 2 := by
  have heq : (∫ x : E d, ∫ y, capKernelAt t (x - y) * ‖g y‖ ^ 2) =
      (∫ z : E d, capKernelAt t z) * ∫ y, ‖g y‖ ^ 2 :=
    integral_convolution (ContinuousLinearMap.mul ℝ ℝ).flip hg.norm.integrable_sq
      (integrable_capKernelAt ht)
  refine (integral_mono (memLp_capMajor ht hg).integrable_sq (integrable_sq_majorant ht hg)
    (capMajor_sq_le ht hg)).trans_eq ?_
  rw [integral_const_mul, heq, integral_capKernelAt ht, sq, mul_assoc]

private theorem sq_lpNorm_two (hf : MemLp g 2 volume) :
    lpNorm g 2 volume ^ 2 = ∫ y, ‖g y‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num [← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The sharp Young inequality for this majorant, with no dependence on the scale. -/
theorem lpNorm_capMajor_le (ht : 0 < t) (hg : MemLp g 2 volume) :
    lpNorm (capMajor t g) 2 volume ≤ lpNorm (capKernel (d := d)) 1 volume * lpNorm g 2 volume := by
  apply le_of_sq_le_sq _ (mul_nonneg lpNorm_nonneg lpNorm_nonneg)
  rw [sq_lpNorm_two (memLp_capMajor ht hg), mul_pow, sq_lpNorm_two hg,
    lpNorm_one_eq_integral_norm integrable_capKernel.1]
  simp only [Real.norm_eq_abs, sq_abs, abs_of_pos (capKernel_pos _)]
  exact integral_sq_capMajor_le ht hg

/-! ### Taking line derivatives under the integral -/

/-- Moving the center by at most one scale costs a fixed factor. -/
theorem capKernelAt_add_le (ht : 0 < t) (x h : E d) (hh : ‖h‖ ≤ t) :
    capKernelAt t (x + h) ≤ (3 : ℝ) ^ (d + 1) * capKernelAt t x := by
  have hh' : ‖t⁻¹ • h‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    exact (inv_mul_le_iff₀ ht).mpr (by simpa using hh)
  have hx : ‖t⁻¹ • x‖ ≤ ‖t⁻¹ • (x + h)‖ + 1 := by
    have h₁ := norm_sub_le (t⁻¹ • (x + h)) (t⁻¹ • h)
    rw [← smul_sub, add_sub_cancel_right] at h₁
    exact h₁.trans (by gcongr)
  have hq : 1 + ‖t⁻¹ • x‖ ^ 2 ≤ 3 * (1 + ‖t⁻¹ • (x + h)‖ ^ 2) := by
    nlinarith [sq_nonneg (‖t⁻¹ • (x + h)‖ - 1), pow_le_pow_left₀ (norm_nonneg _) hx 2]
  unfold capKernelAt capKernel
  rw [mul_left_comm (3 ^ (d + 1) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hq _

private def kernelJet (t : ℝ) (e : E d) (j : ℕ) (x : E d) : ℝ :=
  iteratedDeriv j (fun r : ℝ ↦ capKernelAt t (x + r • e)) 0

private theorem continuous_kernelJet (t : ℝ) (e : E d) (j : ℕ) :
    Continuous (kernelJet t e j) := by
  let f := fun (x : E d) (r : ℝ) ↦ capKernelAt t (x + r • e)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    (contDiff_capKernelAt t).comp
      (show ContDiff ℝ ∞ (fun p : E d × ℝ ↦ p.1 + p.2 • e) by fun_prop)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  exact ((smooth_param_deriv f (x, 0) hf.contDiffAt j).comp x
    (show ContDiffAt ℝ ∞ (fun y : E d ↦ (y, (0 : ℝ))) x by fun_prop)).continuousAt

private theorem kernelJet_line (t : ℝ) (x e : E d) (j : ℕ) (r : ℝ) :
    kernelJet t e j (x + r • e) =
      iteratedDeriv j (fun s : ℝ ↦ capKernelAt t (x + s • e)) r := by
  have h := congrFun (iteratedDeriv_comp_const_add j
    (fun s : ℝ ↦ capKernelAt t (x + s • e)) r) 0
  simpa only [kernelJet, add_zero, add_smul, add_assoc] using h

private theorem hasDerivAt_kernelJet (t : ℝ) (x e : E d) (j : ℕ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ kernelJet t e j (x + s • e))
      (kernelJet t e (j + 1) (x + r • e)) r := by
  simp only [kernelJet_line, iteratedDeriv_succ]
  exact ((contDiff_capKernelAt_line t x e).differentiable_iteratedDeriv j (by simp) r).hasDerivAt

private theorem kernelJet_bound (ht : 0 < t) {e : E d} (he : ‖e‖ ≤ 1) (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |kernelJet t e j x| ≤ B * capKernelAt t x := by
  obtain ⟨C, hC, h⟩ := capKernelAt_deriv_bound d j
  exact ⟨C * t ^ (-(j : ℝ)), by positivity, fun x ↦ h t ht j le_rfl x e he⟩

theorem integrable_iteratedDeriv_capKernelAt (ht : 0 < t)
    {e : E d} (he : ‖e‖ ≤ 1) (j : ℕ) :
    Integrable (fun x ↦ iteratedDeriv j (fun r : ℝ ↦ capKernelAt t (x + r • e)) 0) := by
  obtain ⟨B, _, h⟩ := kernelJet_bound ht he j
  exact ((integrable_capKernelAt ht).const_mul B).mono'
    (continuous_kernelJet t e j).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (h x))

private theorem integrable_kernelJet_mul (ht : 0 < t) (hg : MemLp g 2 volume)
    {e : E d} (he : ‖e‖ ≤ 1) (j : ℕ) (x : E d) :
    Integrable (fun y ↦ kernelJet t e j (x - y) * ‖g y‖) := by
  obtain ⟨B, _, h⟩ := kernelJet_bound ht he j
  have hc : Continuous (fun y ↦ kernelJet t e j (x - y)) :=
    (continuous_kernelJet t e j).comp (continuous_const.sub continuous_id)
  refine ((integrable_capMajor_integrand ht hg x).const_mul B).mono'
    (hc.aestronglyMeasurable.mul hg.norm.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)

/-- Common integrable bound for all centers in a ball of radius `t`. -/
private theorem kernelJet_dominated (ht : 0 < t) (hg : MemLp g 2 volume)
    {e : E d} (he : ‖e‖ ≤ 1) (j : ℕ) (x : E d) :
    ∃ b : E d → ℝ, Integrable b ∧ ∀ z ∈ Metric.ball x t, ∀ y,
      ‖kernelJet t e j (z - y) * ‖g y‖‖ ≤ b y := by
  obtain ⟨B, hB, h⟩ := kernelJet_bound ht he j
  refine ⟨_, (integrable_capMajor_integrand ht hg x).const_mul (B * 3 ^ (d + 1)),
    fun z hz y ↦ ?_⟩
  have hz' : ‖z - x‖ ≤ t := by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hz).le
  have hK := capKernelAt_add_le ht (x - y) (z - x) hz'
  rw [show x - y + (z - x) = z - y by abel] at hK
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), ← mul_assoc, mul_assoc B]
  exact mul_le_mul_of_nonneg_right
    ((h _).trans (mul_le_mul_of_nonneg_left hK hB.le)) (norm_nonneg _)

private def majorJet (t : ℝ) (g : E d → F) (e : E d) (j : ℕ) (x : E d) : ℝ :=
  ∫ y, kernelJet t e j (x - y) * ‖g y‖

private theorem majorJet_zero (t : ℝ) (g : E d → F) (e : E d) :
    majorJet t g e 0 = capMajor t g := by
  funext x
  simp only [majorJet, kernelJet, iteratedDeriv_zero, zero_smul, add_zero, capMajor]

private theorem continuous_majorJet (ht : 0 < t) (hg : MemLp g 2 volume)
    {e : E d} (he : ‖e‖ ≤ 1) (j : ℕ) : Continuous (majorJet t g e j) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨b, hb, h⟩ := kernelJet_dominated ht hg he j x
  refine continuousAt_of_dominated
    (F := fun z y ↦ kernelJet t e j (z - y) * ‖g y‖)
    (Eventually.of_forall fun z ↦ (integrable_kernelJet_mul ht hg he j z).1)
    (eventually_of_mem (Metric.ball_mem_nhds x ht) fun z hz ↦ Eventually.of_forall (h z hz)) hb
    (Eventually.of_forall fun y ↦ ?_)
  exact ((continuous_kernelJet t e j).comp (continuous_id.sub continuous_const)).continuousAt.mul
    continuousAt_const

theorem continuous_capMajor (ht : 0 < t) (hg : MemLp g 2 volume) :
    Continuous (capMajor t g) := by
  rw [← majorJet_zero t g 0]
  exact continuous_majorJet ht hg (by simp) 0

private theorem hasDerivAt_majorJet (ht : 0 < t) (hg : MemLp g 2 volume)
    {e : E d} (he : ‖e‖ ≤ 1) (j : ℕ) (x : E d) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ majorJet t g e j (x + s • e))
      (majorJet t g e (j + 1) (x + r • e)) r := by
  let f := fun (i : ℕ) (s : ℝ) (y : E d) ↦ kernelJet t e i (x + s • e - y) * ‖g y‖
  have hi (i : ℕ) (s : ℝ) : Integrable (f i s) :=
    integrable_kernelJet_mul ht hg he i (x + s • e)
  obtain ⟨b, hb, h⟩ := kernelJet_dominated ht hg he (j + 1) (x + r • e)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f j) (F' := f (j + 1))
    (Metric.ball_mem_nhds r ht) (Eventually.of_forall fun s ↦ (hi j s).1) (hi j r)
    (hi (j + 1) r).1 (Eventually.of_forall fun y s hs ↦ ?_) hb
    (Eventually.of_forall fun y s _ ↦ ?_)).2
  · refine h (x + s • e) ?_ y
    rw [Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) he).trans_lt
      (by simpa only [dist_eq_norm] using Metric.mem_ball.mp hs)
  · have heq (u : ℝ) : x + u • e - y = x - y + u • e := by abel
    simp only [f, heq]
    exact (hasDerivAt_kernelJet t (x - y) e j s).mul_const _

private theorem majorJet_line (ht : 0 < t) (hg : MemLp g 2 volume)
    {e : E d} (he : ‖e‖ ≤ 1) (j : ℕ) (x : E d) :
    iteratedDeriv j (fun r : ℝ ↦ capMajor t g (x + r • e)) =
      fun r ↦ majorJet t g e j (x + r • e) := by
  induction j with
  | zero => rw [iteratedDeriv_zero, majorJet_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun r ↦ (hasDerivAt_majorJet ht hg he j x r).deriv

/-- Exact integral formula at the center of each line. -/
theorem iteratedDeriv_capMajor_eq_integral (ht : 0 < t) (hg : MemLp g 2 volume)
    {e : E d} (he : ‖e‖ ≤ 1) (j : ℕ) (x : E d) :
    iteratedDeriv j (fun r : ℝ ↦ capMajor t g (x + r • e)) 0 =
      ∫ y, iteratedDeriv j (fun r : ℝ ↦ capKernelAt t (x - y + r • e)) 0 * ‖g y‖ := by
  simp only [majorJet_line ht hg he j x, zero_smul, add_zero, majorJet, kernelJet]

private theorem contDiff_capMajor_line_unit (ht : 0 < t) (hg : MemLp g 2 volume)
    {e : E d} (he : ‖e‖ ≤ 1) (x : E d) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ capMajor t g (x + r • e)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [majorJet_line ht hg he]
  exact fun r ↦ (hasDerivAt_majorJet ht hg he j x r).differentiableAt

theorem contDiff_capMajor_line (ht : 0 < t) (hg : MemLp g 2 volume) (x e : E d) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ capMajor t g (x + r • e)) := by
  by_cases he : e = 0
  · simp only [he, smul_zero, add_zero]
    exact contDiff_const
  have hu : ‖‖e‖⁻¹ • e‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ‖e‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
  have h := (contDiff_capMajor_line_unit ht hg hu x).comp
    (show ContDiff ℝ ∞ (fun r : ℝ ↦ r * ‖e‖) by fun_prop)
  simpa only [Function.comp_def, ← mul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr he),
    mul_one] using h

theorem continuous_iteratedDeriv_capMajor (ht : 0 < t) (hg : MemLp g 2 volume)
    {e : E d} (he : ‖e‖ ≤ 1) (j : ℕ) :
    Continuous (fun x ↦ iteratedDeriv j (fun r : ℝ ↦ capMajor t g (x + r • e)) 0) := by
  simp only [majorJet_line ht hg he, zero_smul, add_zero]
  exact continuous_majorJet ht hg he j

/-- Every derivative is dominated by a multiple of the very same positive convolution. -/
theorem capMajor_deriv_bound (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ (g : E d → F), MemLp g 2 volume →
      ∀ j ≤ n, ∀ x e : E d, ‖e‖ ≤ 1 →
        |iteratedDeriv j (fun r : ℝ ↦ capMajor t g (x + r • e)) 0| ≤
          C * t ^ (-(j : ℝ)) * capMajor t g x := by
  obtain ⟨C, hC, h⟩ := capKernelAt_deriv_bound d n
  refine ⟨C, hC, fun t ht g hg j hj x e he ↦ ?_⟩
  rw [iteratedDeriv_capMajor_eq_integral ht hg he, ← Real.norm_eq_abs]
  unfold capMajor
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_capMajor_integrand ht hg x).const_mul _)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h t ht j hj _ e he) (norm_nonneg _)

/-- The line derivatives also satisfy the required bandwise `L²` estimate. -/
theorem capMajor_deriv_L2_bound (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ (g : E d → F), MemLp g 2 volume →
      ∀ j ≤ n, ∀ e : E d, ‖e‖ ≤ 1 →
        let D := fun x ↦ iteratedDeriv j (fun r : ℝ ↦ capMajor t g (x + r • e)) 0
        MemLp D 2 volume ∧ lpNorm D 2 volume ≤ C * t ^ (-(j : ℝ)) * lpNorm g 2 volume := by
  obtain ⟨C, hC, h⟩ := capMajor_deriv_bound (F := F) d n
  let M := lpNorm (capKernel (d := d)) 1 volume
  have hM : 0 < M := by
    unfold M
    rw [lpNorm_one_eq_integral_norm integrable_capKernel.1]
    simp only [Real.norm_eq_abs, abs_of_pos (capKernel_pos _)]
    exact integral_capKernel_pos d
  refine ⟨C * M, mul_pos hC hM, fun t ht g hg j hj e he ↦ ?_⟩
  let B := C * t ^ (-(j : ℝ))
  have hB : 0 < B := by unfold B; positivity
  have hbound (x : E d) :
      ‖iteratedDeriv j (fun r : ℝ ↦ capMajor t g (x + r • e)) 0‖ ≤ (B • capMajor t g) x :=
    (Real.norm_eq_abs _).trans_le (h t ht g hg j hj x e he)
  have hm := (memLp_capMajor ht hg).const_smul B
  refine ⟨hm.mono' (continuous_iteratedDeriv_capMajor ht hg he j).aestronglyMeasurable
    (Eventually.of_forall hbound), (lpNorm_mono_real hm hbound).trans ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hB]
  refine (mul_le_mul_of_nonneg_left (lpNorm_capMajor_le ht hg) hB.le).trans_eq ?_
  change B * (M * lpNorm g 2 volume) = _
  unfold B
  ring

end NullSections
