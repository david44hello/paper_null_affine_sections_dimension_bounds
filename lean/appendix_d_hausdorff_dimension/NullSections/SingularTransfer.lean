-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GraphBands
public import NullSections.LineSupport

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

-- Singular transfer of band suprema in a shear chart.
/-! ### Variation of output bands under a change of graph projection -/

open scoped RealInnerProductSpace FourierTransform Real

namespace FlagShear.Plan

variable {m q : ℕ} {R H : ℝ}

namespace SingularTransfer

/-! The low pass formula follows CutoffBand, keeping the real part as a Schwartz
map so its Fréchet derivative is integrable. -/

private lemma invIntegral_eq (f : E m → ℂ) (x : E m) :
    (∫ ξ, f ξ * Complex.exp (↑⟪x, ξ⟫ * Complex.I)) = 𝓕⁻ f ((2 * π)⁻¹ • x) := by
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  refine ae_of_all _ fun ξ ↦ ?_
  dsimp only
  rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * π ≠ 0),
    one_mul, real_inner_comm, smul_eq_mul, mul_comm]

/-- The smooth low-pass symbol as a complex Schwartz function. -/
def chiSchwartz : SchwartzMap (E m) ℂ :=
  (hasCompactSupport_cutoffChi.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp contDiff_cutoffChi)

/-- The real part of its inverse Fourier transform. -/
def chiKernel : SchwartzMap (E m) ℝ :=
  (𝓕⁻ (chiSchwartz (m := m))).postcompCLM Complex.reCLM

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
    change _ = (𝓕⁻ (chiSchwartz (m := m)) ((2 * π * r)⁻¹ • x)).re
    rw [SchwartzMap.fourierInv_coe, mul_inv, ← smul_smul, ← invIntegral_eq]
    rfl
  simp_rw [heq]
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg _ f r (hR := hr.le),
    finrank_euclideanSpace_fin, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
    hk]
  simp only [mul_pow, mul_inv, mul_assoc]

variable (ν : Measure (E m)) [IsFiniteMeasure ν]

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

/-! ### Differentiation along the shear segment -/

/-- The derivative, retained as a Schwartz map for its integrability. -/
def gradient (K : SchwartzMap (E m) ℝ) : SchwartzMap (E m) (E m →L[ℝ] ℝ) :=
  SchwartzMap.fderivCLM ℝ (E m) ℝ K

/-- At a single point the cost is speed times the integrated gradient norm. -/
private lemma segment_le (K : SchwartzMap (E m) ℝ) (z v : E m) :
    ‖K (z + v) - K z‖ ≤ (∫ s in Ioc (0 : ℝ) 1, ‖gradient K (z + s • v)‖) * ‖v‖ := by
  let d (s : ℝ) := gradient K (z + s • v)
  have hc : Continuous d := (gradient K).continuous.comp (by fun_prop)
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ ↦ K (z + t • v)) (d s v) s := by
    have hp : HasDerivAt (fun t : ℝ ↦ z + t • v) v s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add z
    exact (K.hasFDerivAt _).comp_hasDerivAt s hp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun s ↦ d s v) (a := 0) (b := 1) (fun s _ ↦ hd s)
    ((hc.clm_apply continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, one_smul, zero_smul, add_zero] at he
  rw [← he, ← integral_mul_const]
  exact norm_integral_le_of_norm_le
    (hc.norm.mul continuous_const).integrableOn_Ioc
    (ae_of_all _ fun s ↦ (d s).le_opNorm v)

variable {η : Measure (E m × E q)} [IsFiniteMeasure η]

/-- Integrate over the points first, so each intermediate projection can be
estimated using the same density bound. -/
private lemma segment_integral_le (K : SchwartzMap (E m) ℝ)
    {z v : E m × E q → E m} (hz : Continuous z) (hv : Continuous v)
    {D B : ℝ} (hD : 0 ≤ D) (hspeed : ∀ᵐ p ∂η, ‖v p‖ ≤ D)
    (hgrad : ∀ s : ℝ, (∫ p, ‖gradient K (z p + s • v p)‖ ∂η) ≤ B) :
    ‖(∫ p, K (z p + v p) ∂η) - ∫ p, K (z p) ∂η‖ ≤ B * D := by
  let G (p : E m × E q) (s : ℝ) := ‖gradient K (z p + s • v p)‖
  have hc : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G
    exact ((gradient K).continuous.comp ((hz.comp continuous_fst).add
      (continuous_snd.smul (hv.comp continuous_fst)))).norm
  have hi : Integrable (Function.uncurry G) (η.prod (volume.restrict (Ioc 0 1))) := by
    refine Integrable.of_bound hc.aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 (gradient K)) (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, G, norm_norm]
    exact (gradient K).norm_le_seminorm ℝ _
  have hK {f : E m × E q → E m} (hf : Continuous f) : Integrable (fun p ↦ K (f p)) η :=
    Integrable.of_bound (K.continuous.comp hf).aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 K) (ae_of_all _ fun p ↦ K.norm_le_seminorm ℝ _)
  rw [← integral_sub (hK (f := fun p ↦ z p + v p) (hz.add hv)) (hK hz)]
  calc
    _ ≤ ∫ p, (∫ s in Ioc (0 : ℝ) 1, G p s) * D ∂η := by
      refine norm_integral_le_of_norm_le (hi.integral_prod_left.mul_const _) ?_
      filter_upwards [hspeed] with p hp
      exact (segment_le K (z p) (v p)).trans
        (mul_le_mul_of_nonneg_left hp (integral_nonneg fun s ↦ norm_nonneg _))
    _ = (∫ s in Ioc (0 : ℝ) 1, ∫ p, G p s ∂η) * D := by
      rw [integral_mul_const, integral_integral_swap hi]
    _ ≤ B * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      refine (integral_mono hi.integral_prod_right (integrable_const B) hgrad).trans_eq ?_
      simp [Real.volume_real_Ioc]

/-! ### Uniform bound for the gradient integral -/

omit [IsFiniteMeasure η] in
private lemma projected_le (hη : η ≤ ENNReal.ofReal H • volume)
    (hS : ∀ᵐ p ∂η, ‖p.2‖ ≤ R) (W : Mat q m) :
    η.map (project W) ≤ (ENNReal.ofReal H * volume (Metric.closedBall (0 : E q) R)) • volume := by
  let S := Metric.closedBall (0 : E q) R
  have hs : ∀ᵐ p ∂η, p ∈ univ ×ˢ S := by
    filter_upwards [hS] with p hp
    exact ⟨mem_univ _, mem_closedBall_zero_iff.mpr hp⟩
  have hr : η ≤ ENNReal.ofReal H • volume.restrict (univ ×ˢ S) := by
    rw [← Measure.restrict_smul, ← Measure.restrict_eq_self_of_ae_mem hs]
    exact Measure.restrict_mono_measure hη _
  have hp := (continuous_project W).measurable
  refine (Measure.map_mono hr hp).trans_eq ?_
  rw [Measure.map_smul _ hp.aemeasurable, LineSupport.map_project_restrict, smul_smul]

omit [IsFiniteMeasure η] in
private lemma gradient_integral_le (hH : 0 ≤ H) (hη : η ≤ ENNReal.ofReal H • volume)
    (hS : ∀ᵐ p ∂η, ‖p.2‖ ≤ R) (K : SchwartzMap (E m) ℝ)
    {a : ℝ} (ha : 0 < a) (W : Mat q m) (x : E m) :
    (∫ p, ‖gradient K (a⁻¹ • (x - project W p))‖ ∂η) ≤
      H * volume.real (Metric.closedBall (0 : E q) R) * (a ^ m * ∫ y, ‖gradient K y‖) := by
  let g (y : E m) := ‖gradient K (a⁻¹ • y)‖
  have hc : Continuous g := ((gradient K).continuous.comp (by fun_prop)).norm
  have hi : Integrable g := ((gradient K).integrable.comp_smul (inv_ne_zero ha.ne')).norm
  have hf : ENNReal.ofReal H * volume (Metric.closedBall (0 : E q) R) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  calc
    _ = ∫ y, g (x - y) ∂(η.map (project W)) :=
      (integral_map (continuous_project W).measurable.aemeasurable
        (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).symm
    _ ≤ _ := by
      refine (integral_mono_measure (projected_le hη hS W)
        (ae_of_all _ fun y ↦ norm_nonneg _) ((hi.comp_sub_left x).smul_measure hf)).trans_eq ?_
      rw [integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_ofReal hH,
        smul_eq_mul, integral_sub_left_eq_self g, measureReal_def]
      unfold g
      rw [Measure.integral_comp_inv_smul_of_nonneg volume
        (fun y ↦ ‖gradient K y‖) ha.le, finrank_euclideanSpace_fin, smul_eq_mul]

/-- Conversion from the entrywise matrix norm to Euclidean speed. -/
private lemma speed_le {a : ℝ} (ha : 0 < a) (U V : Mat q m)
    {p : E m × E q} (hp : ‖p.2‖ ≤ R) :
    ‖a⁻¹ • Matrix.toEuclideanLin (U - V) p.2‖ ≤
      a⁻¹ * (Real.sqrt m * (q * ‖U - V‖ * R)) := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha.le)
  have hR := (norm_nonneg _).trans hp
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  calc
    _ ≤ ∑ _ : Fin m, (q * ‖U - V‖ * R) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      change ‖∑ j : Fin q, (U - V) i j * p.2 j‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin q, ‖U - V‖ * R := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (Matrix.norm_apply_le_norm _) ((PiLp.norm_apply_le p.2 j).trans hp)
            (norm_nonneg _) (norm_nonneg _)
        _ = _ := by simp [mul_assoc]
    _ = _ := by simp

private lemma along_segment (U V : Mat q m) (a s : ℝ) (x : E m) (p : E m × E q) :
    a⁻¹ • (x - project V p) + s • a⁻¹ • Matrix.toEuclideanLin (U - V) p.2 =
      a⁻¹ • (x - project (V + s • (U - V)) p) := by
  simp only [project, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

/-- Cost of changing the matrix in one low pass at unit scale. -/
def lowCost (m q : ℕ) (R : ℝ) : ℝ :=
  volume.real (Metric.closedBall (0 : E q) R) * (∫ y : E m, ‖gradient chiKernel y‖) *
    Real.sqrt m * q * R / (2 * π)

private lemma lowCost_nonneg (m q : ℕ) (hR : 0 ≤ R) : 0 ≤ lowCost m q R := by
  have hg : 0 ≤ ∫ y : E m, ‖gradient chiKernel y‖ := integral_nonneg fun _ ↦ norm_nonneg _
  unfold lowCost
  positivity

private lemma lowPass_eq (η : Measure (E m × E q)) [IsFiniteMeasure η]
    (W : Mat q m) (n : ℕ) (x : E m) :
    ∑ i ∈ Finset.range (n + 1), dyadicBands (η.map (project W)) i x =
      ((2 * π * side n) ^ m)⁻¹ * ∫ p, chiKernel ((2 * π * side n)⁻¹ • (x - project W p)) ∂η := by
  rw [sum_dyadicBands_kernel, integral_const_mul]
  congr 1
  exact integral_map (continuous_project W).measurable.aemeasurable
    ((chiKernel (m := m)).continuous.comp (by fun_prop)).aestronglyMeasurable

/-- The density bound contributes a factor a^m, cancelling the normalization
of the low pass. Only the inverse scale from the velocity remains. -/
private lemma lowPass_le (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hη : η ≤ ENNReal.ofReal H • volume) (hS : ∀ᵐ p ∂η, ‖p.2‖ ≤ R)
    (U V : Mat q m) (n : ℕ) (x : E m) :
    |(∑ i ∈ Finset.range (n + 1), dyadicBands (η.map (project U)) i x) -
      ∑ i ∈ Finset.range (n + 1), dyadicBands (η.map (project V)) i x| ≤
      lowCost m q R * H / side n * ‖U - V‖ := by
  let a := 2 * π * side n
  have hn := side_pos n
  have ha : 0 < a := by unfold a; positivity
  let z (p : E m × E q) := a⁻¹ • (x - project V p)
  let v (p : E m × E q) := a⁻¹ • Matrix.toEuclideanLin (U - V) p.2
  have hz : Continuous z := by
    have := continuous_project V
    unfold z
    fun_prop
  have hv : Continuous v := by
    have := (Matrix.toEuclideanLin (U - V)).continuous_of_finiteDimensional
    unfold v
    fun_prop
  have he (p : E m × E q) : a⁻¹ • (x - project U p) = z p + v p := by
    simpa only [one_smul, add_sub_cancel, z, v] using (along_segment U V a 1 x p).symm
  have hd : ∀ᵐ p ∂η, ‖v p‖ ≤ a⁻¹ * (Real.sqrt m * (q * ‖U - V‖ * R)) :=
    hS.mono fun _ hp ↦ speed_le ha U V hp
  have hg (s : ℝ) : (∫ p, ‖gradient chiKernel (z p + s • v p)‖ ∂η) ≤
      H * volume.real (Metric.closedBall (0 : E q) R) *
        (a ^ m * ∫ y : E m, ‖gradient chiKernel y‖) := by
    simp_rw [z, v, along_segment]
    exact gradient_integral_le hH hη hS _ ha _ x
  rw [lowPass_eq, lowPass_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos ha m))]
  change (a ^ m)⁻¹ * |(∫ p, chiKernel (a⁻¹ • (x - project U p)) ∂η) -
    ∫ p, chiKernel (z p) ∂η| ≤ _
  simp_rw [he]
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (segment_integral_le chiKernel hz hv
    (by positivity) hd hg) (by positivity : 0 ≤ (a ^ m)⁻¹)).trans_eq ?_
  unfold lowCost a
  field_simp

/-- Taking the difference of successive low passes costs at most twice the
estimate at the finer scale. The first band is already a low pass. -/
private lemma band_le (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hη : η ≤ ENNReal.ofReal H • volume) (hS : ∀ᵐ p ∂η, ‖p.2‖ ≤ R)
    (U V : Mat q m) (n : ℕ) (x : E m) :
    |dyadicBands (η.map (project U)) n x - dyadicBands (η.map (project V)) n x| ≤
      2 * lowCost m q R * H / side n * ‖U - V‖ := by
  have hc := lowCost_nonneg m q hR
  let L (n : ℕ) := lowCost m q R * H / side n * ‖U - V‖
  have hl (n : ℕ) : 0 ≤ L n := by
    have := side_pos n
    unfold L
    positivity
  let f (W : Mat q m) (n : ℕ) :=
    ∑ i ∈ Finset.range (n + 1), dyadicBands (η.map (project W)) i x
  have hb (n : ℕ) : |f U n - f V n| ≤ L n := lowPass_le hR hH hη hS U V n x
  rw [mul_assoc (2 : ℝ), mul_div_assoc, mul_assoc (2 : ℝ), two_mul]
  change _ ≤ L n + L n
  cases n with
  | zero =>
    have hz : |dyadicBands (η.map (project U)) 0 x -
        dyadicBands (η.map (project V)) 0 x| ≤ L 0 := by simpa [f] using hb 0
    exact hz.trans (le_add_of_nonneg_right (hl _))
  | succ n =>
    have hmono : L n ≤ L (n + 1) := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (mul_nonneg hc hH) (side_pos _)
          (side_antitone (Nat.le_succ n))) (norm_nonneg _)
    have he (W : Mat q m) :
        f W (n + 1) = f W n + dyadicBands (η.map (project W)) (n + 1) x :=
      Finset.sum_range_succ _ _
    calc
      _ = |(f U (n + 1) - f V (n + 1)) - (f U n - f V n)| := by
        rw [he, he]
        congr 1
        ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (hb _) ((hb n).trans hmono))

end SingularTransfer

open SingularTransfer

/-- A uniform positive constant for all the dyadic bands in this chart. -/
def singularBandConst (m q : ℕ) (R : ℝ) : ℝ :=
  max 1 (2 * lowCost m q R)

theorem singularBandConst_pos (m q : ℕ) (R : ℝ) : 0 < singularBandConst m q R :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

variable {η : Measure (E m × E q)} [IsFiniteMeasure η]

/-- Pointwise variation for the actual Fourier bands, uniform in the output
offset. A bound on the discarded coordinates suffices. -/
theorem abs_dyadicBands_project_sub_le (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hη : η ≤ ENNReal.ofReal H • volume) (hS : ∀ᵐ p ∂η, ‖p.2‖ ≤ R)
    (U V : Mat q m) (n : ℕ) (x : E m) :
    |dyadicBands (η.map (project U)) n x - dyadicBands (η.map (project V)) n x| ≤
      singularBandConst m q R * H / side n * ‖U - V‖ := by
  refine (band_le hR hH hη hS U V n x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hH)
      (side_pos n).le) (norm_nonneg _)

/-- A uniform pointwise error passes to the supremum used in GraphBands. -/
theorem abs_bandSize_sub_le_of_forall {μ ν : Measure (E m)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {n : ℕ} {D : ℝ}
    (h : ∀ x, |dyadicBands μ n x - dyadicBands ν n x| ≤ D) :
    |bandSize μ n - bandSize ν n| ≤ D := by
  have oneWay (μ ν : Measure (E m)) [IsFiniteMeasure ν]
      (hb : ∀ x, |dyadicBands μ n x - dyadicBands ν n x| ≤ D) :
      bandSize μ n ≤ D + bandSize ν n := by
    apply bandSize_le
    intro x
    calc
      _ = |dyadicBands μ n x - dyadicBands ν n x + dyadicBands ν n x| := by
        rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hb x) (abs_le_bandSize ν n x))
  have huv := oneWay μ ν h
  have hvu := oneWay ν μ (fun x ↦ (abs_sub_comm _ _).trans_le (h x))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Singular-band transfer requires bounded support only in the last block. -/
theorem abs_bandSize_project_sub_le_of_snd (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hη : η ≤ ENNReal.ofReal H • volume) (hS : ∀ᵐ p ∂η, ‖p.2‖ ≤ R)
    (U V : Mat q m) (n : ℕ) :
    |bandSize (η.map (project U)) n - bandSize (η.map (project V)) n| ≤
      singularBandConst m q R * H / side n * ‖U - V‖ :=
  abs_bandSize_sub_le_of_forall (abs_dyadicBands_project_sub_le hR hH hη hS U V n)

/-- Variation of the band supremum in the shear chart, for arbitrary matrices
and all levels, including the low band. -/
theorem abs_bandSize_project_sub_le (hR : 1 ≤ R) (hH : 0 ≤ H)
    (hη : η ≤ ENNReal.ofReal H • volume) (hS : ∀ᵐ p ∂η, ‖p‖ ≤ R)
    (U V : Mat q m) (n : ℕ) :
    |bandSize (η.map (project U)) n - bandSize (η.map (project V)) n| ≤
      singularBandConst m q R * H / side n * ‖U - V‖ :=
  abs_bandSize_project_sub_le_of_snd (zero_le_one.trans hR) hH hη
    (hS.mono fun p hp ↦ (norm_snd_le p).trans hp) U V n

/-- The corresponding global Lipschitz estimate in the matrix metric. -/
theorem lipschitzWith_bandSize_project (hR : 1 ≤ R) (hH : 0 ≤ H)
    (hη : η ≤ ENNReal.ofReal H • volume) (hS : ∀ᵐ p ∂η, ‖p‖ ≤ R) (n : ℕ) :
    LipschitzWith (singularBandConst m q R * H / side n).toNNReal
      (fun U ↦ bandSize (η.map (project U)) n) := by
  refine LipschitzWith.of_dist_le_mul fun U V ↦ ?_
  rw [Real.dist_eq, dist_eq_norm U V, Real.coe_toNNReal _
    (div_nonneg (mul_nonneg (singularBandConst_pos _ _ _).le hH) (side_pos n).le)]
  exact abs_bandSize_project_sub_le hR hH hη hS U V n

/-- The zeroth band has no inverse-scale loss. -/
theorem abs_bandSize_zero_project_sub_le (hR : 1 ≤ R) (hH : 0 ≤ H)
    (hη : η ≤ ENNReal.ofReal H • volume) (hS : ∀ᵐ p ∂η, ‖p‖ ≤ R)
    (U V : Mat q m) :
    |bandSize (η.map (project U)) 0 - bandSize (η.map (project V)) 0| ≤
      singularBandConst m q R * H * ‖U - V‖ := by
  simpa [side] using abs_bandSize_project_sub_le hR hH hη hS U V 0

end FlagShear.Plan

end NullSections
