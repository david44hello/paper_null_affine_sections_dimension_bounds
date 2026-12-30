-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.CapMajor
public import NullSections.CutoffReproduce
public import NullSections.CapQuotient
public import NullSections.CapSpectrum

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

-- Derivatives of consecutive dyadic caps.
namespace CapIncrement

open scoped ContDiff
open CapQuotient

variable {d l : ℕ}

/-! ### Derivatives of increments of finite dyadic caps

`major ν l i` is the band majorant and `capped ν l M i` uses the two sums over
`n < i`. The zeroth increment therefore starts at zero and uses the low pass.
`iteratedDeriv_increment_le` bounds each directional derivative by the new
majorant alone. The constants depend only on dimension and maximal order.
`spectral_bounds` gives a common amplitude for the two Fourier estimates.
-/

/-- The multiplier in the reproducing estimate, including the order zero estimate. -/
def reproductionConst (d l : ℕ) : ℝ := (dyadicBands_reproduction_estimate d l).choose

theorem reproductionConst_pos (d l : ℕ) : 0 < reproductionConst d l :=
  (dyadicBands_reproduction_estimate d l).choose_spec.1

/-- The nonnegative majorant of one physical band. -/
def major (ν : Measure (E d)) (l i : ℕ) (x : E d) : ℝ :=
  reproductionConst d l * capMajor (side i) (dyadicBands ν i) x

def prefixSum (f : ℕ → E d → ℝ) (i : ℕ) (x : E d) : ℝ :=
  ∑ n ∈ Finset.range i, f n x

def capped (ν : Measure (E d)) (l : ℕ) (M : ℝ) (i : ℕ) : E d → ℝ :=
  cap M (prefixSum (dyadicBands ν) i) (prefixSum (major ν l) i)

def increment (ν : Measure (E d)) (l : ℕ) (M : ℝ) (i : ℕ) : E d → ℝ :=
  capped ν l M (i + 1) - capped ν l M i

@[simp] theorem capped_zero (ν : Measure (E d)) (l : ℕ) (M : ℝ) : capped ν l M 0 = 0 := by
  funext x
  simp [capped, cap, prefixSum]

theorem sum_increment (ν : Measure (E d)) (l : ℕ) (M : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, increment ν l M i = capped ν l M k := by
  unfold increment
  rw [Finset.sum_range_sub, capped_zero, sub_zero]

/-- Spatial function obtained by taking the pure derivative along `e`. -/
def directional (f : E d → ℝ) (e : E d) (j : ℕ) (x : E d) : ℝ :=
  iteratedDeriv j (fun t : ℝ ↦ f (x + t • e)) 0

@[simp] theorem directional_zero (f : E d → ℝ) (e : E d) : directional f e 0 = f := by
  funext x
  simp [directional]

private theorem scale_pos (n : ℕ) : 0 < side n := by unfold side; positivity

theorem major_nonneg (ν : Measure (E d)) (l i : ℕ) (x : E d) : 0 ≤ major ν l i x :=
  mul_nonneg (reproductionConst_pos d l).le (capMajor_nonneg (scale_pos i) _ x)

theorem prefixMajor_nonneg (ν : Measure (E d)) (l i : ℕ) (x : E d) :
    0 ≤ prefixSum (major ν l) i x :=
  Finset.sum_nonneg fun n _ ↦ major_nonneg ν l n x

variable (ν : Measure (E d)) [IsFiniteMeasure ν]

theorem directional_band_le (i j : ℕ) (hj : j ≤ l) (x e : E d) (he : ‖e‖ ≤ 1) :
    |directional (dyadicBands ν i) e j x| ≤ major ν l i x * (side i)⁻¹ ^ j := by
  have h := (dyadicBands_reproduction_estimate d l).choose_spec.2 ν i j hj x e he
  unfold major capMajor
  rw [mul_right_comm]
  simp only [capKernelAt_eq_rpow (scale_pos i), capKernel_eq_rpow, Real.norm_eq_abs]
  exact h

theorem abs_dyadicBands_le_major (l i : ℕ) (x : E d) :
    |dyadicBands ν i x| ≤ major ν l i x := by
  simpa using directional_band_le ν i 0 (Nat.zero_le l) x 0 (by simp)

theorem abs_prefixSum_le (l i : ℕ) (x : E d) :
    |prefixSum (dyadicBands ν) i x| ≤ prefixSum (major ν l) i x :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun n _ ↦ abs_dyadicBands_le_major ν l n x)

/-! ### Integrability of the actual bands

The inverse Fourier transform of each cutoff is Schwartz. Convolving its rescaling
with the finite measure gives the band. Boundedness then also gives L² membership. -/

section Band
open scoped RealInnerProductSpace FourierTransform Real

private theorem integrable_inverse_band (f : SchwartzMap (E d) ℂ) :
    Integrable (fun x : E d ↦
      (∫ ξ, f ξ * charFun ν (-ξ) * Complex.exp (↑⟪x, ξ⟫ * Complex.I)).re) := by
  let K (x : E d) := (𝓕⁻ f ((2 * π)⁻¹ • x)).re
  have hK : Integrable K :=
    (𝓕⁻ f).integrable.re.comp_smul (by positivity : (2 * π)⁻¹ ≠ 0)
  have hconv : Integrable (fun x : E d ↦ ∫ y, 1 * K (x - y) ∂ν) :=
    ((integrable_const (μ := ν) (1 : ℝ)).convolution_integrand
      (ContinuousLinearMap.mul ℝ ℝ) hK).integral_prod_left
  simp only [one_mul] at hconv
  refine hconv.congr (ae_of_all _ fun x ↦ ?_)
  let F (ξ y : E d) := f ξ * Complex.exp (↑⟪x - y, ξ⟫ * Complex.I)
  have hi : Integrable (Function.uncurry F) (volume.prod ν) := by
    have hc : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F
      fun_prop
    refine (f.integrable.norm.comp_fst ν).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, F, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have heq (ξ : E d) : f ξ * charFun ν (-ξ) * Complex.exp (↑⟪x, ξ⟫ * Complex.I) =
      ∫ y, F ξ y ∂ν := by
    rw [charFun_apply, ← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ fun y ↦ ?_
    dsimp only [F]
    rw [mul_assoc, ← Complex.exp_add, inner_neg_right, inner_sub_left, Complex.ofReal_sub,
      Complex.ofReal_neg, ← add_mul, neg_add_eq_sub]
  dsimp only
  simp_rw [heq]
  rw [integral_integral_swap hi]
  refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm hi.integral_prod_right)
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  change (𝓕⁻ f ((2 * π)⁻¹ • (x - y))).re = (∫ ξ, F ξ y).re
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun ξ ↦ ?_
  dsimp only [F]
  rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * π ≠ 0),
    one_mul, real_inner_comm, smul_eq_mul, mul_comm]

theorem integrable_band (i : ℕ) : Integrable (dyadicBands ν i) := by
  let f (ξ : E d) : ℂ := ↑(((2 * π) ^ d)⁻¹ * dyadicCutoff i ξ)
  have hc : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_dyadicCutoff i))
  have hs : HasCompactSupport f :=
    (hasCompactSupport_dyadicCutoff i).comp_left
      (g := fun r : ℝ ↦ (↑(((2 * π) ^ d)⁻¹ * r) : ℂ)) (by simp)
  exact integrable_inverse_band ν (hs.toSchwartzMap hc)

theorem memLp_band (i : ℕ) : MemLp (dyadicBands ν i) 2 volume := by
  have h := integrable_band ν i
  obtain ⟨B, hB⟩ := dyadicBands_bounded ν i
  rw [memLp_two_iff_integrable_sq h.1]
  simp only [sq]
  exact h.mul_bdd h.1 (c := B) (ae_of_all _ fun x ↦ by simpa using hB x)

end Band

theorem integrable_major (l i : ℕ) : Integrable (major ν l i) :=
  ((integrable_band ν i).norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ).flip
    (integrable_capKernelAt (scale_pos i))).const_mul _

theorem memLp_major (l i : ℕ) : MemLp (major ν l i) 2 volume :=
  (memLp_capMajor (scale_pos i) (memLp_band ν i)).const_smul (reproductionConst d l)

/-! ### A common derivative bound at the newest scale -/

def relativeConst (d l : ℕ) : ℝ :=
  max 1 (capMajor_deriv_bound (F := ℝ) d l).choose

theorem one_le_relativeConst (d l : ℕ) : 1 ≤ relativeConst d l := le_max_left _ _

theorem relativeConst_pos (d l : ℕ) : 0 < relativeConst d l :=
  zero_lt_one.trans_le (one_le_relativeConst d l)

private theorem directional_band_relative (i j : ℕ) (hj : j ≤ l) (x e : E d) (he : ‖e‖ ≤ 1) :
    |directional (dyadicBands ν i) e j x| ≤
      relativeConst d l * major ν l i x * (side i)⁻¹ ^ j := by
  refine (directional_band_le ν i j hj x e he).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (major_nonneg ν l i x) (one_le_relativeConst d l))
    (pow_nonneg (inv_nonneg.mpr (scale_pos i).le) j)

theorem directional_major_le (i j : ℕ) (hj : j ≤ l) (x e : E d) (he : ‖e‖ ≤ 1) :
    |directional (major ν l i) e j x| ≤
      relativeConst d l * major ν l i x * (side i)⁻¹ ^ j := by
  have ht := scale_pos i
  have h := (capMajor_deriv_bound (F := ℝ) d l).choose_spec.2
    (side i) ht _ (memLp_band ν i) j hj x e he
  rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← inv_pow] at h
  have h0 := reproductionConst_pos d l
  have h1 := capMajor_nonneg ht (dyadicBands ν i) x
  unfold directional major
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos h0]
  refine (mul_le_mul_of_nonneg_left h h0.le).trans ?_
  rw [mul_left_comm (relativeConst d l), mul_assoc (reproductionConst d l),
    mul_right_comm (relativeConst d l)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) h1) h0.le

private theorem smooth_band (n j : ℕ) (x e : E d) :
    ContDiff ℝ j (fun t : ℝ ↦ dyadicBands ν n (x + t • e)) :=
  (contDiff_infty.mp (contDiff_dyadicBands ν n) j).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))

private theorem smooth_major (l n j : ℕ) (x e : E d) :
    ContDiff ℝ j (fun t : ℝ ↦ major ν l n (x + t • e)) :=
  contDiff_const.mul (contDiff_infty.mp
    (contDiff_capMajor_line (scale_pos n) (memLp_band ν n) x e) j)

private theorem smooth_prefix {f : ℕ → E d → ℝ} {x e : E d} {j : ℕ}
    (hs : ∀ n, ContDiff ℝ j (fun t : ℝ ↦ f n (x + t • e))) (k : ℕ) :
    ContDiff ℝ j (fun t : ℝ ↦ prefixSum f k (x + t • e)) :=
  ContDiff.sum (f := fun n (t : ℝ) ↦ f n (x + t • e)) fun n _ ↦ hs n

private theorem inv_scale_mono {n i : ℕ} (h : n ≤ i) : (side n)⁻¹ ≤ (side i)⁻¹ := by
  simp only [side, zpow_neg, zpow_natCast, inv_inv]
  exact pow_le_pow_right₀ (by norm_num) h

omit [IsFiniteMeasure ν] in
/-- Both the old and new sums obey the relative estimate at frequency `(side i)⁻¹`.
The sum of all earlier majorants remains on the right, without a factor of `i`. -/
private theorem directional_prefix_le {f : ℕ → E d → ℝ} {x e : E d} {j k i : ℕ}
    (hk : k ≤ i + 1)
    (hs : ∀ n, ContDiff ℝ j (fun t : ℝ ↦ f n (x + t • e)))
    (hb : ∀ n, |directional (f n) e j x| ≤
      relativeConst d l * major ν l n x * (side n)⁻¹ ^ j) :
    |directional (prefixSum f k) e j x| ≤
      relativeConst d l * prefixSum (major ν l) k x * (side i)⁻¹ ^ j := by
  unfold directional prefixSum
  rw [iteratedDeriv_fun_sum (f := fun n (t : ℝ) ↦ f n (x + t • e))
    (fun n _ ↦ (hs n).contDiffAt), Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hni := Nat.le_of_lt_succ ((Finset.mem_range.mp hn).trans_le hk)
  exact (hb n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr (scale_pos n).le) (inv_scale_mono hni) j)
    (mul_nonneg (relativeConst_pos d l).le (major_nonneg ν l n x)))

private theorem prefix_sub_line (f : ℕ → E d → ℝ) (i : ℕ) (x e : E d) :
    (fun t : ℝ ↦ prefixSum f (i + 1) (x + t • e)) -
      (fun t : ℝ ↦ prefixSum f i (x + t • e)) = fun t : ℝ ↦ f i (x + t • e) := by
  funext t
  simp [prefixSum, Finset.sum_range_succ]

theorem abs_capped_le {M : ℝ} (hM : 0 < M) (l i : ℕ) (x : E d) :
    |capped ν l M i x| ≤ M :=
  abs_cap_le_M hM (abs_prefixSum_le ν l i x)

theorem smooth_capped {M : ℝ} (hM : 0 < M) (l i j : ℕ) (x e : E d) :
    ContDiff ℝ j (fun t : ℝ ↦ capped ν l M i (x + t • e)) :=
  contDiff_cap hM (smooth_prefix (fun n ↦ smooth_band ν n j x e) i)
    (smooth_prefix (fun n ↦ smooth_major ν l n j x e) i)
    (fun t ↦ prefixMajor_nonneg ν l i (x + t • e))

theorem smooth_increment {M : ℝ} (hM : 0 < M) (l i j : ℕ) (x e : E d) :
    ContDiff ℝ j (fun t : ℝ ↦ increment ν l M i (x + t • e)) :=
  (smooth_capped ν hM l (i + 1) j x e).sub (smooth_capped ν hM l i j x e)

/-! ### The nonlinear increment -/

private theorem incrementFactor_mono {C : ℝ} (hC : 0 ≤ C) {j l : ℕ} (hj : j ≤ l) :
    incrementFactor j C ≤ incrementFactor l C := by
  have hpow : (2 : ℝ) ^ j ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hj
  have hq : quotientFactor j C ≤ quotientFactor l C := by
    unfold quotientFactor
    refine (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right hpow hC) 1) j).trans ?_
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hj
  have hq0 := quotientFactor_nonneg j hC
  have hq1 := quotientFactor_nonneg l hC
  unfold incrementFactor
  gcongr

/-- Uniform in the order up to `l`, the finite measure, the band and the cap height. -/
def derivativeConst (d l : ℕ) : ℝ :=
  incrementFactor l (relativeConst d l) * relativeConst d l

theorem derivativeConst_pos (d l : ℕ) : 0 < derivativeConst d l := by
  have hc := relativeConst_pos d l
  unfold derivativeConst incrementFactor quotientFactor
  positivity

/-- The derivative of a consecutive cap difference is controlled by the *new*
majorant alone. The signed bands and the majorants use the same scale in the
quotient rule, even for the first increment from the empty sum. -/
theorem iteratedDeriv_increment_le {M : ℝ} (hM : 0 < M)
    (i j : ℕ) (hj : j ≤ l) (x e : E d) (he : ‖e‖ ≤ 1) :
    |iteratedDeriv j (fun t : ℝ ↦ increment ν l M i (x + t • e)) 0| ≤
      derivativeConst d l * (side i)⁻¹ ^ j * major ν l i x := by
  have hR := (inv_pos.mpr (scale_pos i)).le
  have hC := (relativeConst_pos d l).le
  have hB := mul_nonneg hC (major_nonneg ν l i x)
  have hd (k : ℕ) (hk : k ≤ i + 1) (r : ℕ) (hr : r ≤ j) :=
    directional_prefix_le ν hk (fun n ↦ smooth_major ν l n r x e)
      (fun n ↦ directional_major_le ν n r (hr.trans hj) x e he)
  have hg (r : ℕ) (hr : r ≤ j) :=
    directional_prefix_le ν (Nat.le_succ i) (fun n ↦ smooth_band ν n r x e)
      (fun n ↦ directional_band_relative ν n r (hr.trans hj) x e he)
  have h := iteratedDeriv_cap_sub_le (x := 0) hM hR hC hB
    (smooth_prefix (fun n ↦ smooth_band ν n j x e) (i + 1))
    (smooth_prefix (fun n ↦ smooth_major ν l n j x e) (i + 1))
    (smooth_prefix (fun n ↦ smooth_band ν n j x e) i)
    (smooth_prefix (fun n ↦ smooth_major ν l n j x e) i)
    (fun t ↦ prefixMajor_nonneg ν l (i + 1) (x + t • e))
    (fun t ↦ prefixMajor_nonneg ν l i (x + t • e))
    (fun r _ hr ↦ by
      simpa only [directional, zero_smul, add_zero] using hd (i + 1) le_rfl r hr)
    (fun r _ hr ↦ by
      simpa only [directional, zero_smul, add_zero] using hd i (Nat.le_succ i) r hr)
    (fun r hr ↦ by simpa only [directional, zero_smul, add_zero] using hg r hr)
    (fun r hr ↦ by
      rw [prefix_sub_line]
      exact directional_band_relative ν i r (hr.trans hj) x e he)
    (fun r hr ↦ by
      rw [prefix_sub_line]
      exact directional_major_le ν i r (hr.trans hj) x e he)
  refine h.trans ?_
  unfold derivativeConst
  rw [mul_right_comm (incrementFactor l _ * _), mul_assoc (incrementFactor l _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (incrementFactor_mono hC hj) hB) (pow_nonneg hR j)

/-! ### Measurability in the spatial variable and norm bounds -/

theorem continuous_major (l i : ℕ) : Continuous (major ν l i) :=
  continuous_const.mul (continuous_capMajor (scale_pos i) (memLp_band ν i))

theorem continuous_capped {M : ℝ} (hM : 0 < M) (l i : ℕ) : Continuous (capped ν l M i) := by
  have hg : Continuous (prefixSum (dyadicBands ν) i) :=
    continuous_finsetSum _ fun n _ ↦ continuous_dyadicBands ν n
  have hd : Continuous (prefixSum (major ν l) i) :=
    continuous_finsetSum _ fun n _ ↦ continuous_major ν l n
  exact hg.div (continuous_const.add (hd.div_const M))
    fun x ↦ (denom_pos hM (prefixMajor_nonneg ν l i x)).ne'

theorem continuous_increment {M : ℝ} (hM : 0 < M) (l i : ℕ) :
    Continuous (increment ν l M i) :=
  (continuous_capped ν hM l (i + 1)).sub (continuous_capped ν hM l i)

/-- Taking limits of difference quotients only needs smoothness along each line. -/
private theorem measurable_iterated {F : E d → ℝ → ℝ}
    (hm : ∀ t, Measurable (fun x ↦ F x t))
    (hs : ∀ x (n : ℕ), ContDiff ℝ n (F x)) (j : ℕ) (t : ℝ) :
    Measurable (fun x ↦ iteratedDeriv j (F x) t) := by
  induction j generalizing t with
  | zero => simpa using hm t
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    refine measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ))
      (f := fun r x ↦ r⁻¹ • (iteratedDeriv j (F x) (t + r) - iteratedDeriv j (F x) t))
      (fun r ↦ (show Measurable (fun _ : E d ↦ r⁻¹) from measurable_const).smul
        ((ih (t + r)).sub (ih t))) (tendsto_pi_nhds.mpr ?_)
    intro x
    exact ((hs x (j + 1)).differentiable_iteratedDeriv j
      (Nat.cast_lt.mpr j.lt_succ_self) t).hasDerivAt.tendsto_slope_zero

theorem measurable_directional_increment {M : ℝ} (hM : 0 < M) (l i j : ℕ) (e : E d) :
    Measurable (directional (increment ν l M i) e j) :=
  measurable_iterated (F := fun x (t : ℝ) ↦ increment ν l M i (x + t • e))
    (fun t ↦ ((continuous_increment ν hM l i).comp
      (continuous_id.add (continuous_const (y := t • e)))).measurable)
    (fun x n ↦ smooth_increment ν hM l i n x e) j 0

theorem lpNorm_directional_le_major {M : ℝ} (hM : 0 < M)
    (i j : ℕ) (hj : j ≤ l) (e : E d) (he : ‖e‖ ≤ 1)
    {p : ℝ≥0∞} {μ : Measure (E d)} (hmaj : MemLp (major ν l i) p μ) :
    MemLp (directional (increment ν l M i) e j) p μ ∧
    lpNorm (directional (increment ν l M i) e j) p μ ≤
      derivativeConst d l * (side i)⁻¹ ^ j * lpNorm (major ν l i) p μ := by
  let B := derivativeConst d l * (side i)⁻¹ ^ j
  have hB : 0 < B := mul_pos (derivativeConst_pos d l) (pow_pos (inv_pos.mpr (scale_pos i)) _)
  have hb (x : E d) : ‖directional (increment ν l M i) e j x‖ ≤ (B • major ν l i) x :=
    (Real.norm_eq_abs _).trans_le (iteratedDeriv_increment_le ν hM i j hj x e he)
  have hm := hmaj.const_smul B
  refine ⟨hm.mono' (measurable_directional_increment ν hM l i j e).aestronglyMeasurable
    (ae_of_all _ hb), (lpNorm_mono_real hm hb).trans_eq ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hB]

/-- Common convolution constant for L¹ and L². -/
def majorNormConst (d l : ℕ) : ℝ :=
  reproductionConst d l * lpNorm (capKernel (d := d)) 1 volume

theorem majorNormConst_pos (d l : ℕ) : 0 < majorNormConst d l := by
  refine mul_pos (reproductionConst_pos d l) ?_
  rw [lpNorm_one_eq_integral_norm integrable_capKernel.1]
  simp only [Real.norm_of_nonneg (capKernel_nonneg _)]
  exact integral_capKernel_pos d

theorem lpNorm_one_major (l i : ℕ) :
    lpNorm (major ν l i) 1 volume =
      majorNormConst d l * lpNorm (dyadicBands ν i) 1 volume := by
  have hconv : (∫ x, capMajor (side i) (dyadicBands ν i) x) =
      (∫ x : E d, capKernelAt (side i) x) * ∫ y, ‖dyadicBands ν i y‖ :=
    integral_convolution (ContinuousLinearMap.mul ℝ ℝ).flip (integrable_band ν i).norm
      (integrable_capKernelAt (scale_pos i))
  rw [majorNormConst, lpNorm_one_eq_integral_norm (integrable_major ν l i).1,
    lpNorm_one_eq_integral_norm integrable_capKernel.1,
    lpNorm_one_eq_integral_norm (integrable_band ν i).1]
  simp only [Real.norm_of_nonneg (major_nonneg ν l i _),
    Real.norm_of_nonneg (capKernel_nonneg _)]
  unfold major
  rw [integral_const_mul, hconv, integral_capKernelAt (scale_pos i), mul_assoc]

theorem lpNorm_two_major_le (l i : ℕ) :
    lpNorm (major ν l i) 2 volume ≤
      majorNormConst d l * lpNorm (dyadicBands ν i) 2 volume := by
  change lpNorm (reproductionConst d l • capMajor (side i) (dyadicBands ν i)) 2 volume ≤ _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (reproductionConst_pos d l).le,
    majorNormConst, mul_assoc]
  exact mul_le_mul_of_nonneg_left (lpNorm_capMajor_le (scale_pos i) (memLp_band ν i))
    (reproductionConst_pos d l).le

/-- Uniform L¹ and L² prefactor for the spatial derivatives. -/
def normConst (d l : ℕ) : ℝ := derivativeConst d l * majorNormConst d l

theorem normConst_pos (d l : ℕ) : 0 < normConst d l :=
  mul_pos (derivativeConst_pos d l) (majorNormConst_pos d l)

private theorem lpNorm_directional_le {M : ℝ} (hM : 0 < M)
    (i j : ℕ) (hj : j ≤ l) (e : E d) (he : ‖e‖ ≤ 1) {p : ℝ≥0∞}
    (hmaj : MemLp (major ν l i) p volume)
    (hb : lpNorm (major ν l i) p volume ≤
      majorNormConst d l * lpNorm (dyadicBands ν i) p volume) :
    MemLp (directional (increment ν l M i) e j) p volume ∧
    lpNorm (directional (increment ν l M i) e j) p volume ≤
      normConst d l * (side i)⁻¹ ^ j * lpNorm (dyadicBands ν i) p volume := by
  obtain ⟨hm, h⟩ := lpNorm_directional_le_major ν hM i j hj e he hmaj
  have hc := mul_nonneg (derivativeConst_pos d l).le
    (pow_nonneg (inv_nonneg.mpr (scale_pos i).le) j)
  refine ⟨hm, h.trans ((mul_le_mul_of_nonneg_left hb hc).trans_eq ?_)⟩
  unfold normConst
  ring

theorem lpNorm_one_directional_increment_le {M : ℝ} (hM : 0 < M)
    (i j : ℕ) (hj : j ≤ l) (e : E d) (he : ‖e‖ ≤ 1) :
    Integrable (directional (increment ν l M i) e j) ∧
    lpNorm (directional (increment ν l M i) e j) 1 volume ≤
      normConst d l * (side i)⁻¹ ^ j * lpNorm (dyadicBands ν i) 1 volume := by
  rw [← memLp_one_iff_integrable]
  exact lpNorm_directional_le ν hM i j hj e he
    (memLp_one_iff_integrable.mpr (integrable_major ν l i)) (lpNorm_one_major ν l i).le

theorem lpNorm_two_directional_increment_le {M : ℝ} (hM : 0 < M)
    (i j : ℕ) (hj : j ≤ l) (e : E d) (he : ‖e‖ ≤ 1) :
    MemLp (directional (increment ν l M i) e j) 2 volume ∧
    lpNorm (directional (increment ν l M i) e j) 2 volume ≤
      normConst d l * (side i)⁻¹ ^ j * lpNorm (dyadicBands ν i) 2 volume :=
  lpNorm_directional_le ν hM i j hj e he (memLp_major ν l i) (lpNorm_two_major_le ν l i)

theorem integrable_increment {M : ℝ} (hM : 0 < M) (l i : ℕ) :
    Integrable (increment ν l M i) := by
  simpa using (lpNorm_one_directional_increment_le ν hM i 0 (Nat.zero_le l) 0 (by simp)).1

theorem memLp_increment {M : ℝ} (hM : 0 < M) (l i : ℕ) :
    MemLp (increment ν l M i) 2 volume := by
  simpa using (lpNorm_two_directional_increment_le ν hM i 0 (Nat.zero_le l) 0 (by simp)).1

/-! ### Spectral estimates for a single increment -/

open CapSpectrum

private theorem sq_lpNorm_two {f : E d → ℝ} (hf : MemLp f 2 volume) :
    lpNorm f 2 volume ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num [← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

theorem integral_sq_directional_increment_le {M : ℝ} (hM : 0 < M)
    (i j : ℕ) (hj : j ≤ l) (e : E d) (he : ‖e‖ ≤ 1) :
    (∫ x, ‖directional (increment ν l M i) e j x‖ ^ 2) ≤
      (normConst d l * (side i)⁻¹ ^ j) ^ 2 * ∫ x, ‖dyadicBands ν i x‖ ^ 2 := by
  obtain ⟨hm, hb⟩ := lpNorm_two_directional_increment_le ν hM i j hj e he
  rw [← sq_lpNorm_two hm, ← sq_lpNorm_two (memLp_band ν i), ← mul_pow]
  exact pow_le_pow_left₀ lpNorm_nonneg hb 2

theorem memLp_transform_increment {M : ℝ} (hM : 0 < M) (l i : ℕ) :
    MemLp (transform (increment ν l M i)) 2 volume :=
  memLp_transform (integrable_increment ν hM l i) (memLp_increment ν hM l i)

/-- The physical L² energy of the new band controls all Fourier moments through
order `l`. At order zero use Plancherel directly, including when `d = 0`. -/
theorem weighted_sq_rpow_increment {M : ℝ} (hM : 0 < M)
    (i j : ℕ) (hj : j ≤ l) :
    Integrable (fun ξ ↦ (‖ξ‖ ^ (j : ℝ) * ‖transform (increment ν l M i) ξ‖) ^ 2) ∧
    (∫ ξ, (‖ξ‖ ^ (j : ℝ) * ‖transform (increment ν l M i) ξ‖) ^ 2) ≤
      (d : ℝ) ^ j * (2 * Real.pi) ^ d *
        ((normConst d l * (side i)⁻¹ ^ j) ^ 2 * ∫ x, ‖dyadicBands ν i x‖ ^ 2) := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero, Real.rpow_zero, pow_zero, one_mul, mul_one]
    refine ⟨(memLp_transform_increment ν hM l i).norm.integrable_sq, ?_⟩
    rw [integral_norm_sq (integrable_increment ν hM l i) (memLp_increment ν hM l i)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using integral_sq_directional_increment_le ν hM i 0 hj 0 (by simp)
  | succ n =>
    have hu (k : Fin d) : ‖(EuclideanSpace.single k (1 : ℝ) : E d)‖ ≤ 1 := by
      simp [EuclideanSpace.single]
    obtain ⟨hi, hb⟩ := weighted_sq_rpow (g := increment ν l M i)
      (Or.inr (Nat.succ_pos n))
      (fun k x ↦ smooth_increment ν hM l i _ x (EuclideanSpace.single k 1))
      (fun k r hr ↦ (lpNorm_one_directional_increment_le ν hM i r (hr.trans hj) _ (hu k)).1)
      (fun k ↦ (lpNorm_two_directional_increment_le ν hM i _ hj _ (hu k)).1)
    refine ⟨hi, hb.trans ?_⟩
    let B := (normConst d l * (side i)⁻¹ ^ (n + 1)) ^ 2 * ∫ x, ‖dyadicBands ν i x‖ ^ 2
    calc
      _ ≤ (d : ℝ) ^ n * (2 * Real.pi) ^ d * ∑ _k : Fin d, B := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          integral_sq_directional_increment_le ν hM i _ hj _ (hu k)) (by positivity)
      _ = (d : ℝ) ^ (n + 1) * (2 * Real.pi) ^ d * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          pow_succ (d : ℝ)]
        ring

/-- One prefactor for all frequency weights, including the unweighted square. -/
def spectralConst (d l : ℕ) : ℝ :=
  Real.sqrt ((max 1 (d : ℝ)) ^ l * (2 * Real.pi) ^ d) * normConst d l

theorem spectralConst_pos (d l : ℕ) : 0 < spectralConst d l := by
  exact mul_pos (by positivity) (normConst_pos d l)

/-- The same amplitude works at every order with the real power of the side length. -/
theorem weighted_sq_le {M : ℝ} (hM : 0 < M) (i j : ℕ) (hj : j ≤ l) :
    (∫ ξ, (‖ξ‖ ^ (j : ℝ) * ‖transform (increment ν l M i) ξ‖) ^ 2) ≤
      (side i ^ (-(j : ℝ)) * (spectralConst d l * lpNorm (dyadicBands ν i) 2 volume)) ^ 2 := by
  have hd : (d : ℝ) ^ j ≤ (max 1 (d : ℝ)) ^ l :=
    (pow_le_pow_left₀ (Nat.cast_nonneg d) (le_max_right 1 (d : ℝ)) j).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)
  refine (weighted_sq_rpow_increment ν hM i j hj).2.trans ?_
  rw [← sq_lpNorm_two (memLp_band ν i), Real.rpow_neg (scale_pos i).le, Real.rpow_natCast,
    ← inv_pow, spectralConst, mul_pow _ (_ * lpNorm _ _ _), mul_pow _ (lpNorm _ _ _),
    mul_pow _ (normConst d l), Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
    (by positivity : 0 ≤ (2 * Real.pi) ^ d)) (by positivity)).trans_eq ?_
  ring

/-- Per-measure, per-band estimates in the form used to assemble `SpectralPieces`. -/
theorem spectral_bounds {M : ℝ} (hM : 0 < M) (l i : ℕ) :
    let F := transform (increment ν l M i)
    let a := spectralConst d l * lpNorm (dyadicBands ν i) 2 volume
    0 ≤ a ∧ MemLp F 2 volume ∧ Integrable (fun ξ ↦ (‖ξ‖ ^ (l : ℝ) * ‖F ξ‖) ^ 2) ∧
      (∫ ξ, ‖F ξ‖ ^ 2) ≤ a ^ 2 ∧
      (∫ ξ, (‖ξ‖ ^ (l : ℝ) * ‖F ξ‖) ^ 2) ≤ (side i ^ (-(l : ℝ)) * a) ^ 2 := by
  refine ⟨mul_nonneg (spectralConst_pos d l).le lpNorm_nonneg,
    memLp_transform_increment ν hM l i, (weighted_sq_rpow_increment ν hM i l le_rfl).1,
    ?_, weighted_sq_le ν hM i l le_rfl⟩
  simpa using weighted_sq_le ν hM i 0 (Nat.zero_le l)

end CapIncrement
end NullSections
