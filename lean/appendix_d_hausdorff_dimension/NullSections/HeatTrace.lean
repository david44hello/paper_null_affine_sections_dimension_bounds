-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Annulus
public import NullSections.HeatReduction

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Spatial derivatives of the projected Gaussian on the test measure

Fourier inversion and the heat equation.
-/

variable {k m j : ℕ} {t : ℝ}

/-- The output derivative with coordinate list `L`, at heat time `t`.
The spatial Gaussian has width `√t` and the normalization of `KPlane.J`. -/
def Chart.heatTrace (Q : Chart k m) (L : List (Fin m)) (t : ℝ) (A : Mat k m) (u : E m) : ℝ :=
  (2 * Real.pi) ^ (-(m : ℝ) / 2) * ∫ ξ : E m,
    ((L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod *
      Complex.exp ((inner ℝ u ξ : ℂ) * Complex.I) *
      charFun (Q.avg.map (PA A)) (-ξ)).re *
    Real.exp (-(t * ‖ξ‖ ^ 2) / 2)

/-- An ordered choice of one summand of the Laplacian at each time step.
Each coordinate occurs twice, with repetitions allowed across steps. -/
def heatPairs (f : Fin j → Fin m) : List (Fin m) := List.ofFn f ++ List.ofFn f

@[simp] theorem length_heatPairs (f : Fin j → Fin m) : (heatPairs f).length = 2*j := by
  simp [heatPairs, two_mul]

private def symbol (L : List (Fin m)) (ξ : E m) : ℂ :=
  (L.map fun i ↦ Complex.I * (ξ i : ℂ)).prod

private def amplitude (Q : Chart k m) (L : List (Fin m)) (p : Tests k m) (ξ : E m) : ℂ :=
  symbol L ξ * Complex.exp ((inner ℝ p.2 ξ : ℂ) * Complex.I) *
    charFun (Q.avg.map (PA p.1)) (-ξ)

private def spatial (Q : Chart k m) (L : List (Fin m)) (t : ℝ) (p : Tests k m) (ξ : E m) : ℝ :=
  (amplitude Q L p ξ).re * Real.exp (-(t * ‖ξ‖ ^ 2) / 2)

private def major (Q : Chart k m) (n : ℕ) (t : ℝ) (ξ : E m) : ℝ :=
  (‖ξ‖ ^ n * Q.avg.real univ) * Real.exp (-(t * ‖ξ‖ ^ 2) / 2)

private theorem symbol_continuous (L : List (Fin m)) : Continuous (symbol L) := by
  induction L with
  | nil => exact continuous_const (y := (1 : ℂ))
  | cons i L ih =>
    have hc : Continuous (fun ξ : E m ↦ ξ i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hc)).mul ih

private theorem symbol_bound (L : List (Fin m)) (ξ : E m) : ‖symbol L ξ‖ ≤ ‖ξ‖ ^ L.length := by
  induction L with
  | nil => simp [symbol]
  | cons i L ih =>
    change ‖Complex.I * (ξ i : ℂ) * symbol L ξ‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, List.length_cons,
      pow_succ']
    exact mul_le_mul (PiLp.norm_apply_le ξ i) ih (norm_nonneg _) (norm_nonneg _)

private theorem amplitude_bound (Q : Chart k m) (L : List (Fin m)) (p : Tests k m) (ξ : E m) :
    ‖amplitude Q L p ξ‖ ≤ ‖ξ‖ ^ L.length * Q.avg.real univ := by
  have hA : Measurable (PA p.1) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have h := norm_charFun_le (μ := Q.avg.map (PA p.1)) (-ξ)
  rw [map_measureReal_apply hA MeasurableSet.univ, preimage_univ] at h
  rw [amplitude, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul (symbol_bound L ξ) h (norm_nonneg _) (by positivity)

open ProbabilityTheory in
private theorem amplitude_measurable (Q : Chart k m) (L : List (Fin m)) :
    Measurable (fun x : Tests k m × E m ↦ amplitude Q L x.1 x.2) := by
  have hphase : Continuous (fun p : (Mat k m × E m) × E m ↦
      Complex.exp ((inner ℝ p.2 p.1.2 : ℂ) * Complex.I)) := by fun_prop
  have hchar : Measurable (fun p : Mat k m × E m ↦ charFun (Q.avg.map (PA p.1)) p.2) :=
    (hphase.stronglyMeasurable.integral_kernel_prod_right'
      (κ := Kernel.prodMkRight (E m) (pushPAKernel (Kernel.const (Mat k m) Q.avg)))).measurable
  exact (((symbol_continuous L).measurable.comp measurable_snd).mul
    (show Measurable (fun x : Tests k m × E m ↦
      Complex.exp ((inner ℝ x.1.2 x.2 : ℂ) * Complex.I)) by fun_prop)).mul
    (hchar.comp ((measurable_fst.fst).prodMk measurable_snd.neg))

private theorem spatial_measurable (Q : Chart k m) (L : List (Fin m)) (t : ℝ) :
    Measurable (fun x : Tests k m × E m ↦ spatial Q L t x.1 x.2) :=
  (Complex.continuous_re.measurable.comp (amplitude_measurable Q L)).mul
    (show Measurable (fun x : Tests k m × E m ↦ Real.exp (-(t * ‖x.2‖ ^ 2) / 2)) by fun_prop)

private theorem spatial_bound (Q : Chart k m) (L : List (Fin m)) (t : ℝ)
    (p : Tests k m) (ξ : E m) : ‖spatial Q L t p ξ‖ ≤ major Q L.length t ξ := by
  rw [spatial, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (amplitude_bound Q L p ξ)) (Real.exp_pos _).le

private theorem integrable_freq_pow (m n : ℕ) (ht : 0 < t) :
    Integrable (fun ξ : E m ↦ ‖ξ‖ ^ n * Real.exp (-(t * ‖ξ‖ ^ 2) / 2)) := by
  rcases subsingleton_or_nontrivial (E m) with h | h
  · exact Integrable.of_finite
  · apply (integrable_fun_norm_addHaar (volume : Measure (E m))
      (f := fun r : ℝ ↦ r ^ n * Real.exp (-(t * r ^ 2) / 2))).2
    have hs : (-1 : ℝ) < ↑(Module.finrank ℝ (E m) - 1 + n) :=
      lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)
    simpa only [Real.rpow_natCast, pow_add, smul_eq_mul, mul_assoc, ← neg_div,
      div_mul_eq_mul_div, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_sq (half_pos ht) hs

private theorem integrable_major (Q : Chart k m) (n : ℕ) (ht : 0 < t) :
    Integrable (major Q n t) := by
  refine ((integrable_freq_pow m n ht).mul_const (Q.avg.real univ)).congr
    (ae_of_all _ fun ξ ↦ ?_)
  exact mul_right_comm _ _ _

private theorem integrable_spatial (Q : Chart k m) (L : List (Fin m)) (ht : 0 < t)
    (p : Tests k m) : Integrable (spatial Q L t p) :=
  (integrable_major Q L.length ht).mono'
    ((spatial_measurable Q L t).comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ (spatial_bound Q L t p))

theorem Chart.integrable_heatTrace_integrand (Q : Chart k m) (L : List (Fin m)) (ht : 0 < t)
    (A : Mat k m) (u : E m) :
    Integrable (fun ξ : E m ↦
      ((L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod *
        Complex.exp ((inner ℝ u ξ : ℂ) * Complex.I) *
        charFun (Q.avg.map (PA A)) (-ξ)).re * Real.exp (-(t * ‖ξ‖ ^ 2) / 2)) :=
  integrable_spatial Q L ht (A,u)

theorem Chart.measurable_heatTrace (Q : Chart k m) (L : List (Fin m)) (t : ℝ) :
    Measurable (fun p : Tests k m ↦ Q.heatTrace L t p.1 p.2) :=
  measurable_const.mul ((spatial_measurable Q L t).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem Chart.integrable_heatTrace (Q : Chart k m) (L : List (Fin m)) (ht : 0 < t) :
    Integrable (fun p : Tests k m ↦ Q.heatTrace L t p.1 p.2) Q.tests := by
  refine Integrable.const_mul ?_ ((2 * Real.pi) ^ (-(m : ℝ) / 2))
  refine Integrable.of_bound
    ((spatial_measurable Q L t).stronglyMeasurable.integral_prod_right'
      (ν := volume)).aestronglyMeasurable (∫ ξ, major Q L.length t ξ) ?_
  exact ae_of_all _ fun p ↦ norm_integral_le_of_norm_le (integrable_major Q L.length ht)
    (ae_of_all _ (spatial_bound Q L t p))

/-! ### Order zero and positivity -/

private theorem sqrt_heat_scale (m : ℕ) (ht : 0 < t) :
    Real.sqrt t ^ (-(m : ℝ)) = t ^ (-(m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
  congr 1
  ring

/-- Fourier inversion with a Dirac test recovers the projected heat density pointwise. -/
theorem Chart.heatTrace_nil (Q : Chart k m) (ht : 0 < t) (A : Mat k m) (u : E m) :
    Q.heatTrace [] t A u =
      ∫ y, t ^ (-(m : ℝ) / 2) * Real.exp (-(‖u - PA A y‖ ^ 2 / 2) / t) ∂Q.avg := by
  have hs := Real.sqrt_pos.2 ht
  let g := fun ξ : E m ↦ amplitude Q [] (A,u) ξ * (Real.exp (-(t * ‖ξ‖ ^ 2) / 2) : ℂ)
  have hg : Integrable g := by
    have hm : Measurable (amplitude Q [] (A,u)) := by
      unfold amplitude
      exact ((symbol_continuous []).measurable.mul
        (show Measurable (fun ξ : E m ↦ Complex.exp ((inner ℝ u ξ : ℂ) * Complex.I))
          by fun_prop)).mul (measurable_charFun.comp measurable_neg)
    have hmg : Measurable g := hm.mul (show Measurable
        (fun ξ : E m ↦ (Real.exp (-(t * ‖ξ‖ ^ 2) / 2) : ℂ)) by fun_prop)
    refine (integrable_major Q 0 ht).mono' hmg.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (amplitude_bound Q [] (A,u) ξ) (Real.exp_pos _).le
  have h := congrArg Complex.re
    (KPlane.J_eq_fourier (Measure.dirac u) (Q.avg.map (PA A)) hs)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Real.sq_sqrt ht.le] at h
  have hj : Q.heatTrace [] t A u =
      KPlane.J (Real.sqrt t) (Measure.dirac u) (Q.avg.map (PA A)) := by
    rw [h]
    have he : (∫ ξ, (g ξ).re) = (∫ ξ, g ξ).re := integral_re hg
    simp only [g, amplitude, symbol, List.map_nil, List.prod_nil, one_mul, charFun_neg,
      Complex.re_mul_ofReal] at he
    simpa only [heatTrace, List.map_nil, List.prod_nil, one_mul, charFun_neg, charFun_dirac]
      using congrArg (fun a : ℝ ↦ (2 * Real.pi) ^ (-(m : ℝ) / 2) * a) he
  have hA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  rw [hj, KPlane.J, KPlane.gE, integral_dirac, integral_map hA.aemeasurable (by fun_prop),
    sqrt_heat_scale m ht, Real.sq_sqrt ht.le, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  ring_nf

theorem Chart.heatTrace_nil_nonneg (Q : Chart k m) (ht : 0 < t) (A : Mat k m) (u : E m) :
    0 ≤ Q.heatTrace [] t A u := by
  rw [Q.heatTrace_nil ht]
  exact integral_nonneg fun y ↦ by positivity

theorem Chart.heat_eq_integral_heatTrace (Q : Chart k m) (ht : 0 < t) :
    Q.heat t = ∫ p, Q.heatTrace [] t p.1 p.2 ∂Q.tests := by
  let f : ℝ → ℝ := fun r ↦ t ^ (-(m : ℝ) / 2) * Real.exp (-r / t)
  have hf : Continuous f := by unfold f; fun_prop
  let e := fun p : Tests k m × Z k m ↦ ‖p.1.2 - PA p.1.1 p.2‖ ^ 2 / 2
  have hi : Integrable (fun p ↦ f (e p)) (Q.tests.prod Q.avg) := by
    refine Integrable.of_bound (hf.comp energy_continuous).aestronglyMeasurable
      (t ^ (-(m : ℝ) / 2)) (ae_of_all _ fun p ↦ ?_)
    change ‖f (e p)‖ ≤ _
    unfold f e
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht.le))
  change (∫ r, f r ∂(Q.tests.prod Q.avg).map e) = _
  rw [integral_map energy_continuous.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun p ↦ (Q.heatTrace_nil ht p.1 p.2).symm)

/-- Any test weight of absolute value at most one is controlled by
the positive zeroth-order pairing. -/
theorem Chart.abs_integral_weight_mul_heatTrace_nil_le (Q : Chart k m) (ht : 0 < t)
    {w : Tests k m → ℝ} (hb : ∀ᵐ p ∂Q.tests, |w p| ≤ 1) :
    |∫ p, w p * Q.heatTrace [] t p.1 p.2 ∂Q.tests| ≤ Q.heat t := by
  rw [Q.heat_eq_integral_heatTrace ht, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (Q.integrable_heatTrace [] ht) ?_
  filter_upwards [hb] with p hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Q.heatTrace_nil_nonneg ht _ _)]
  exact mul_le_of_le_one_left (Q.heatTrace_nil_nonneg ht _ _) hp

/-! ### Spatial differentiation -/

private theorem spatial_deriv (Q : Chart k m) (L : List (Fin m)) (t : ℝ) (A : Mat k m)
    (u ξ : E m) (i : Fin m) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ spatial Q L t (A, u + EuclideanSpace.single i x) ξ)
      (spatial Q (i :: L) t (A, u + EuclideanSpace.single i s) ξ) s := by
  have hx : HasDerivAt (fun x : ℝ ↦ inner ℝ (u + EuclideanSpace.single i x) ξ) (ξ i) s := by
    simpa only [inner_add_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul] using
      (((hasDerivAt_id' s).mul_const (ξ i)).const_add (inner ℝ u ξ))
  have he := (((hx.ofReal_comp.mul_const Complex.I).cexp.const_mul (symbol L ξ)).mul_const
    (charFun (Q.avg.map (PA A)) (-ξ)))
  have ha : HasDerivAt (fun x : ℝ ↦ amplitude Q L (A, u + EuclideanSpace.single i x) ξ)
      (amplitude Q (i :: L) (A, u + EuclideanSpace.single i s) ξ) s := by
    convert he using 1
    · rfl
    change Complex.I * (ξ i : ℂ) * symbol L ξ * _ * _ = _
    ring
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ha).mul_const _

/-- Differentiating the output in coordinate `i` prepends `i` to the list.
Together with `Chart.heatTrace_nil` this identifies every trace as an actual
iterated spatial derivative of the projected Gaussian. -/
theorem Chart.hasDerivAt_heatTrace (Q : Chart k m) (L : List (Fin m)) (ht : 0 < t)
    (A : Mat k m) (u : E m) (i : Fin m) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Q.heatTrace L t A (u + EuclideanSpace.single i x))
      (Q.heatTrace (i :: L) t A (u + EuclideanSpace.single i s)) s := by
  let p := fun x : ℝ ↦ (A, u + EuclideanSpace.single i x)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x ↦ spatial Q L t (p x)) (F' := fun x ↦ spatial Q (i :: L) t (p x))
    (bound := major Q (i :: L).length t) (univ_mem : (univ : Set ℝ) ∈ 𝓝 s)
    (Eventually.of_forall fun x ↦ (integrable_spatial Q L ht (p x)).aestronglyMeasurable)
    (integrable_spatial Q L ht (p s))
    (integrable_spatial Q (i :: L) ht (p s)).aestronglyMeasurable
    (ae_of_all _ fun ξ x _ ↦ spatial_bound Q (i :: L) t (p x) ξ)
    (integrable_major Q _ ht) (ae_of_all _ fun ξ x _ ↦ spatial_deriv Q L t A u ξ i x)
  exact h.2.const_mul _

theorem Chart.heatTrace_cons (Q : Chart k m) (L : List (Fin m)) (ht : 0 < t)
    (A : Mat k m) (u : E m) (i : Fin m) :
    Q.heatTrace (i :: L) t A u =
      deriv (fun x : ℝ ↦ Q.heatTrace L t A (u + EuclideanSpace.single i x)) 0 := by
  have hz : EuclideanSpace.single i (0 : ℝ) = (0 : E m) := by
    ext l
    simp [EuclideanSpace.single, PiLp.single_apply]
  simpa only [hz, add_zero] using (Q.hasDerivAt_heatTrace L ht A u i 0).deriv.symm

/-! ### Powers of the Laplacian in frequency -/

private theorem symbol_heatPairs (f : Fin j → Fin m) (ξ : E m) :
    symbol (heatPairs f) ξ = ((∏ i, -(ξ (f i)) ^ 2 : ℝ) : ℂ) := by
  simp only [symbol, heatPairs, List.map_append, List.prod_append, List.map_ofFn,
    List.prod_ofFn, Function.comp_apply, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← sq, mul_pow, Complex.I_sq, Complex.ofReal_neg, Complex.ofReal_pow, neg_one_mul]

private theorem spatial_heatPairs (Q : Chart k m) (f : Fin j → Fin m) (t : ℝ)
    (p : Tests k m) (ξ : E m) :
    spatial Q (heatPairs f) t p ξ = (∏ i, -(ξ (f i)) ^ 2) * spatial Q [] t p ξ := by
  unfold spatial amplitude
  rw [symbol_heatPairs, show symbol [] ξ = 1 by rfl, one_mul, mul_assoc,
    Complex.re_ofReal_mul, mul_assoc]

private def moment (Q : Chart k m) (j : ℕ) (t : ℝ) (p : Tests k m) (ξ : E m) : ℝ :=
  (-‖ξ‖ ^ 2 / 2) ^ j * spatial Q [] t p ξ

private theorem moment_eq_sum (Q : Chart k m) (j : ℕ) (t : ℝ) (p : Tests k m) (ξ : E m) :
    moment Q j t p ξ =
      (1/2 : ℝ) ^ j * ∑ f : Fin j → Fin m, spatial Q (heatPairs f) t p ξ := by
  have he : -‖ξ‖ ^ 2 / 2 = (1/2 : ℝ) * ∑ i, -(ξ i) ^ 2 := by
    rw [Finset.sum_neg_distrib, ← EuclideanSpace.real_norm_sq_eq]
    ring
  simp only [moment, he, mul_pow, Fintype.sum_pow, spatial_heatPairs, ← Finset.sum_mul,
    mul_assoc]

/-! ### Differentiation in frequency and then under the finite test measure -/

private theorem moment_measurable (Q : Chart k m) (j : ℕ) (t : ℝ) :
    Measurable (fun x : Tests k m × E m ↦ moment Q j t x.1 x.2) :=
  (show Measurable (fun x : Tests k m × E m ↦ (-‖x.2‖ ^ 2 / 2) ^ j) by fun_prop).mul
    (spatial_measurable Q [] t)

/-- Uniform in the tests and in times bounded below by `s`. -/
private theorem moment_bound (Q : Chart k m) (j : ℕ) {s : ℝ} (hst : s ≤ t)
    (p : Tests k m) (ξ : E m) : ‖moment Q j t p ξ‖ ≤ major Q (2*j) s ξ := by
  have hp : ‖(-‖ξ‖ ^ 2 / 2 : ℝ)‖ ≤ ‖ξ‖ ^ 2 := by
    rw [Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    exact half_le_self (sq_nonneg _)
  have he : Real.exp (-(t * ‖ξ‖ ^ 2) / 2) ≤ Real.exp (-(s * ‖ξ‖ ^ 2) / 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (neg_le_neg (mul_le_mul_of_nonneg_right hst (sq_nonneg _))) (by positivity))
  rw [moment, norm_mul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp j)
    (spatial_bound Q [] t p ξ) (norm_nonneg _) (by positivity)).trans ?_
  simp only [major, List.length_nil, pow_zero, one_mul, pow_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

private theorem moment_deriv (Q : Chart k m) (j : ℕ) (t : ℝ) (p : Tests k m) (ξ : E m) :
    HasDerivAt (fun s ↦ moment Q j s p ξ) (moment Q (j+1) t p ξ) t := by
  have he : HasDerivAt (fun s : ℝ ↦ -(s * ‖ξ‖ ^ 2) / 2) (-‖ξ‖ ^ 2 / 2) t := by
    simpa only [one_mul, Pi.neg_apply] using (((hasDerivAt_id' t).mul_const (‖ξ‖ ^ 2)).neg.div_const 2)
  convert (he.exp.const_mul (amplitude Q [] p ξ).re).const_mul ((-‖ξ‖ ^ 2 / 2) ^ j) using 1
  · rfl
  unfold moment spatial
  rw [pow_succ]
  ring

private def momentIntegral (Q : Chart k m) (j : ℕ) (t : ℝ) (p : Tests k m) : ℝ :=
  ∫ ξ, moment Q j t p ξ

private theorem momentIntegral_measurable (Q : Chart k m) (j : ℕ) (t : ℝ) :
    Measurable (momentIntegral Q j t) :=
  ((moment_measurable Q j t).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

private theorem momentIntegral_bound (Q : Chart k m) (j : ℕ) {s : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (p : Tests k m) : ‖momentIntegral Q j t p‖ ≤ ∫ ξ, major Q (2*j) s ξ :=
  norm_integral_le_of_norm_le (integrable_major Q (2*j) hs) (ae_of_all _ (moment_bound Q j hst p))

private theorem momentIntegral_deriv (Q : Chart k m) (j : ℕ) (ht : 0 < t) (p : Tests k m) :
    HasDerivAt (fun s ↦ momentIntegral Q j s p) (momentIntegral Q (j+1) t p) t := by
  have hm (n : ℕ) (s : ℝ) : AEStronglyMeasurable (moment Q n s p) volume :=
    ((moment_measurable Q n s).comp
      (show Measurable (fun ξ : E m ↦ (p,ξ)) from measurable_prodMk_left)).aestronglyMeasurable
  have hi : Integrable (moment Q j t p) := (integrable_major Q (2*j) ht).mono' (hm j t)
    (ae_of_all _ (moment_bound Q j le_rfl p))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s ↦ moment Q j s p) (F' := fun s ↦ moment Q (j+1) s p)
    (bound := major Q (2*(j+1)) (t/2)) (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall (hm j)) hi (hm (j+1) t)
    (ae_of_all _ fun ξ _ hs ↦ moment_bound Q (j+1) (le_of_lt hs) p ξ)
    (integrable_major Q _ (half_pos ht))
    (ae_of_all _ fun ξ s _ ↦ moment_deriv Q j s p ξ)).2

private theorem tests_moment_deriv (Q : Chart k m) (j : ℕ) (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ p, momentIntegral Q j s p ∂Q.tests)
      (∫ p, momentIntegral Q (j+1) t p ∂Q.tests) t := by
  have hi : Integrable (momentIntegral Q j t) Q.tests :=
    Integrable.of_bound (momentIntegral_measurable Q j t).aestronglyMeasurable _
      (ae_of_all _ (momentIntegral_bound Q j ht le_rfl))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := momentIntegral Q j) (F' := momentIntegral Q (j+1))
    (bound := fun _ ↦ ∫ ξ, major Q (2*(j+1)) (t/2) ξ) (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun s ↦ (momentIntegral_measurable Q j s).aestronglyMeasurable)
    hi (momentIntegral_measurable Q (j+1) t).aestronglyMeasurable
    (ae_of_all _ fun p _ hs ↦ momentIntegral_bound Q (j+1) (half_pos ht) (le_of_lt hs) p)
    (integrable_const _) (ae_of_all _ fun p _ hs ↦
      momentIntegral_deriv Q j ((half_pos ht).trans hs) p)).2

private theorem heat_deriv_moment (Q : Chart k m) (j : ℕ) (ht : 0 < t) :
    iteratedDeriv j Q.heat t =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * ∫ p, momentIntegral Q j t p ∂Q.tests := by
  induction j generalizing t with
  | zero =>
    rw [iteratedDeriv_zero, Q.heat_eq_integral_heatTrace ht, ← integral_const_mul]
    simp only [momentIntegral, moment, pow_zero, one_mul]
    rfl
  | succ j ih =>
    have he : iteratedDeriv j Q.heat =ᶠ[𝓝 t] fun s ↦
        (2 * Real.pi) ^ (-(m : ℝ) / 2) * ∫ p, momentIntegral Q j s p ∂Q.tests :=
      (eventually_gt_nhds ht).mono fun _ hs ↦ ih hs
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact ((tests_moment_deriv Q j ht).const_mul _).deriv

private theorem momentIntegral_eq_sum (Q : Chart k m) (j : ℕ) (ht : 0 < t) (p : Tests k m) :
    (2 * Real.pi) ^ (-(m : ℝ) / 2) * momentIntegral Q j t p =
      (1/2 : ℝ) ^ j * ∑ f : Fin j → Fin m, Q.heatTrace (heatPairs f) t p.1 p.2 := by
  unfold momentIntegral
  simp_rw [moment_eq_sum]
  rw [integral_const_mul, integral_finsetSum _ (fun f _ ↦ integrable_spatial Q (heatPairs f) ht p),
    mul_left_comm, Finset.mul_sum]
  rfl

/-- The heat equation iterated `j` times. The inner derivatives all have
order `2*j`, and all integrals are against the same joint output law. -/
theorem Chart.iteratedDeriv_heat_eq_sum_heatTrace (Q : Chart k m) (j : ℕ) (ht : 0 < t) :
    iteratedDeriv j Q.heat t =
      (1/2 : ℝ) ^ j * ∑ f : Fin j → Fin m,
        ∫ p, Q.heatTrace (heatPairs f) t p.1 p.2 ∂Q.tests := by
  rw [heat_deriv_moment Q j ht, ← integral_const_mul,
    ← integral_finsetSum _ (fun f _ ↦ Q.integrable_heatTrace (heatPairs f) ht),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (momentIntegral_eq_sum Q j ht))

/-! ### Absolute traces and the positive orders of the heat reduction -/

/-- The absolute value is taken separately at every test, after Fourier inversion. -/
def Chart.heatTraceL1 (Q : Chart k m) (L : List (Fin m)) (t : ℝ) : ℝ :=
  ∫ p, |Q.heatTrace L t p.1 p.2| ∂Q.tests

/-- The same absolute trace evaluated on the original spatial samples. -/
theorem Chart.heatTraceL1_eq_joint (Q : Chart k m) (L : List (Fin m)) (t : ℝ) :
    Q.heatTraceL1 L t = ∫ p, |Q.heatTrace L t p.1 (PA p.1 p.2)| ∂Q.joint := by
  have hm : Measurable (fun p : Sample k m ↦ (p.1, PA p.1 p.2)) :=
    measurable_fst.prodMk continuous_PA.measurable
  have he : Q.tests = Q.joint.map (fun p ↦ (p.1, PA p.1 p.2)) :=
    jointOutputMeasure_eq_map_jointSpatialMeasure Q.ξ Q.σ
  rw [heatTraceL1, he, integral_map hm.aemeasurable
    (Q.measurable_heatTrace L t).abs.aestronglyMeasurable]

theorem Chart.heatTraceL1_nil (Q : Chart k m) (ht : 0 < t) :
    Q.heatTraceL1 [] t = Q.heat t := by
  rw [heatTraceL1, Q.heat_eq_integral_heatTrace ht]
  exact integral_congr_ae (ae_of_all _ fun p ↦ abs_of_nonneg (Q.heatTrace_nil_nonneg ht p.1 p.2))

theorem Chart.abs_iteratedDeriv_heat_le_sum_heatTraceL1 (Q : Chart k m) (j : ℕ) (ht : 0 < t) :
    |iteratedDeriv j Q.heat t| ≤
      (1/2 : ℝ) ^ j * ∑ f : Fin j → Fin m, Q.heatTraceL1 (heatPairs f) t := by
  rw [Q.iteratedDeriv_heat_eq_sum_heatTrace j ht, abs_mul, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ (1/2 : ℝ) ^ j)]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ abs_integral_le_integral_abs)) (by positivity)

variable {R : ClassOf k m} {z α : ℝ}

/-- Only the paired lists are needed. The gain can depend on the entire list. -/
theorem positiveOrders_of_heatPairs
    (h : ∀ r : DeepChain R z, ∀ j : ℕ, 0 < j → j < k+m → 2*(j:ℝ) < α →
      ∀ f : Fin j → Fin m, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc (side (r.level i+j)^2) (side (r.level i)^2),
          (r.Q i).heatTraceL1 (heatPairs f) t ≤ side (r.level i)^c) :
    PositiveOrders R z α := by
  intro r j hj hj' hα
  choose d hd hb using h r j hj hj' hα
  let u := fun (f : Fin j → Fin m) (i : ℕ) ↦ side (r.level i) ^ d f
  have hu (f) : PowerSmall r.level (u f) := by
    refine ⟨d f, hd f, Eventually.of_forall fun i ↦ ?_⟩
    exact (abs_of_pos (Real.rpow_pos_of_pos (side_pos _) _)).le
  obtain ⟨c, hc, hall⟩ := finite_gain r.level u hu
  let C := (1/2 : ℝ) ^ j * (Fintype.card (Fin j → Fin m) : ℝ)
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [eventually_all.mpr hb, hall,
    r.tendsto_level.eventually (absorb_constant (C := C) (half_lt_self hc))] with i hi hi' hC
  intro t ht
  have ht' : 0 < t := lt_of_lt_of_le (pow_pos (side_pos _) _) ht.1
  refine ((r.Q i).abs_iteratedDeriv_heat_le_sum_heatTraceL1 j ht').trans (le_trans ?_ hC)
  unfold C
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ _f : Fin j → Fin m, side (r.level i) ^ c :=
      Finset.sum_le_sum fun f _ ↦ (hi f t ht).trans ((le_abs_self (u f i)).trans (hi' f))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Absolute spatial derivative estimates on the time windows of `PositiveOrders`. -/
def HeatTraceGains (R : ClassOf k m) (z α : ℝ) : Prop :=
  ∀ r : DeepChain R z, ∀ j : ℕ, 0 < j → j < k+m → 2*(j:ℝ) < α →
    ∀ L : List (Fin m), L.length = 2*j → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc (side (r.level i+j)^2) (side (r.level i)^2),
        (r.Q i).heatTraceL1 L t ≤ side (r.level i)^c

theorem HeatTraceGains.positiveOrders (h : HeatTraceGains R z α) : PositiveOrders R z α :=
  positiveOrders_of_heatPairs fun r j hj hj' hα f ↦
    h r j hj hj' hα (heatPairs f) (length_heatPairs f)

theorem HeatTraceGains.gain (h : HeatTraceGains R z α) (hzero : DeepZero R z) :
    DeepGain R z α :=
  gain_of_zero_and_orders hzero h.positiveOrders

/-! ### Bounded source weights at order zero -/

/-- Project a signed source weight and smooth it at heat time `t`. -/
def Chart.weightedHeatZero (Q : Chart k m) (w : Z k m → ℝ) (t : ℝ)
    (A : Mat k m) (u : E m) : ℝ :=
  ∫ y, w y * (t ^ (-(m : ℝ) / 2) * Real.exp (-(‖u - PA A y‖ ^ 2 / 2) / t)) ∂Q.avg

theorem Chart.weightedHeatZero_one (Q : Chart k m) (ht : 0 < t) (A : Mat k m) (u : E m) :
    Q.weightedHeatZero (fun _ ↦ 1) t A u = Q.heatTrace [] t A u := by
  simp only [weightedHeatZero, one_mul, Q.heatTrace_nil ht]

/-- Fourier form of the same weighted convolution. This holds for an arbitrary
integrable real source weight, which may be signed. -/
theorem Chart.weightedHeatZero_eq_fourier (Q : Chart k m) (ht : 0 < t)
    {w : Z k m → ℝ} (hm : Measurable w) (hw : Integrable w Q.avg)
    (A : Mat k m) (u : E m) :
    (Q.weightedHeatZero w t A u : ℂ) =
      ((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) * ∫ ξ : E m,
        Complex.exp ((inner ℝ u ξ : ℂ) * Complex.I) *
          (∫ y, (w y : ℂ) * Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I) ∂Q.avg) *
          (Real.exp (-(t * ‖ξ‖ ^ 2) / 2) : ℂ) := by
  let F (ξ : E m) (y : Z k m) := (w y : ℂ) *
    (Complex.exp ((inner ℝ u ξ : ℂ) * Complex.I) *
      Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I) *
      (Real.exp (-(t * ‖ξ‖ ^ 2) / 2) : ℂ))
  have hA : Continuous (PA A) := continuous_PA.comp (continuous_const.prodMk continuous_id)
  have hg : Integrable (fun ξ : E m ↦ Real.exp (-(t * ‖ξ‖ ^ 2) / 2)) := by
    simpa only [pow_zero, one_mul] using integrable_freq_pow m 0 ht
  have hF : Integrable (Function.uncurry F) (volume.prod Q.avg) := by
    refine (hg.mul_prod hw.norm).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry F
      fun_prop
    · simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_comm _ _).le
  have he (ξ : E m) : Complex.exp ((inner ℝ u ξ : ℂ) * Complex.I) *
      (∫ y, (w y : ℂ) * Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I) ∂Q.avg) *
      (Real.exp (-(t * ‖ξ‖ ^ 2) / 2) : ℂ) = ∫ y, F ξ y ∂Q.avg := by
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    unfold F
    ring
  simp_rw [he]
  rw [integral_integral_swap hF, ← integral_const_mul, weightedHeatZero, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hJ := KPlane.J_eq_fourier (Measure.dirac u) (Measure.dirac (PA A y)) (Real.sqrt_pos.2 ht)
  rw [KPlane.J, KPlane.gE, integral_dirac, integral_dirac, sqrt_heat_scale m ht,
    Real.sq_sqrt ht.le] at hJ
  simp_rw [← charFun_neg, charFun_dirac] at hJ
  dsimp only [F]
  rw [Complex.ofReal_mul, integral_const_mul, mul_left_comm]
  rw [show -(‖u - PA A y‖ ^ 2 / 2) / t = -‖u - PA A y‖ ^ 2 / (2 * t) by ring, hJ]

theorem Chart.abs_weightedHeatZero_le (Q : Chart k m) (ht : 0 < t)
    {w : Z k m → ℝ} (hw : ∀ᵐ y ∂Q.avg, |w y| ≤ 1) (A : Mat k m) (u : E m) :
    |Q.weightedHeatZero w t A u| ≤ Q.heatTrace [] t A u := by
  let g := fun y ↦ t ^ (-(m : ℝ) / 2) * Real.exp (-(‖u - PA A y‖ ^ 2 / 2) / t)
  have hA : Continuous (PA A) := continuous_PA.comp (continuous_const.prodMk continuous_id)
  have hg (y) : 0 ≤ g y := by unfold g; positivity
  have hi : Integrable g Q.avg := by
    refine Integrable.of_bound (show Continuous g by unfold g; fun_prop).aestronglyMeasurable
      (t ^ (-(m : ℝ) / 2)) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hg y)]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht.le))
  rw [weightedHeatZero, Q.heatTrace_nil ht, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [hw] with y hy
  change ‖w y * g y‖ ≤ g y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg y)]
  exact mul_le_of_le_one_left (hg y) hy

theorem Chart.integrable_weightedHeatZero (Q : Chart k m) (ht : 0 < t)
    {w : Z k m → ℝ} (hm : Measurable w) (hw : ∀ᵐ y ∂Q.avg, |w y| ≤ 1) :
    Integrable (fun p : Tests k m ↦ Q.weightedHeatZero w t p.1 p.2) Q.tests := by
  have he : Measurable (fun p : Tests k m × Z k m ↦
      p.1.2 - PA p.1.1 p.2) :=
    measurable_fst.snd.sub (continuous_PA.measurable.comp
      (measurable_fst.fst.prodMk measurable_snd))
  have hf : Measurable (fun p : Tests k m × Z k m ↦ w p.2 *
      (t ^ (-(m : ℝ) / 2) * Real.exp (-(‖p.1.2 - PA p.1.1 p.2‖ ^ 2 / 2) / t))) :=
    (hm.comp measurable_snd).mul (measurable_const.mul
      (Real.continuous_exp.measurable.comp (((he.norm.pow_const 2).div_const 2).neg.div_const t)))
  refine (Q.integrable_heatTrace [] ht).mono'
    (hf.stronglyMeasurable.integral_prod_right' (ν := Q.avg)).aestronglyMeasurable ?_
  exact ae_of_all _ fun p ↦ by
    rw [Real.norm_eq_abs]
    exact Q.abs_weightedHeatZero_le ht hw _ _

/-- Positivity transfers the heat estimate uniformly to every bounded source weight. -/
theorem Chart.integral_abs_weightedHeatZero_le (Q : Chart k m) (ht : 0 < t)
    {w : Z k m → ℝ} (hw : ∀ᵐ y ∂Q.avg, |w y| ≤ 1) :
    (∫ p, |Q.weightedHeatZero w t p.1 p.2| ∂Q.tests) ≤ Q.heat t := by
  rw [Q.heat_eq_integral_heatTrace ht]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
    (Q.integrable_heatTrace [] ht) (ae_of_all _ fun p ↦ Q.abs_weightedHeatZero_le ht hw p.1 p.2)

private theorem heat_window_le (Q : Chart k m) (n j : ℕ)
    (ht : t ∈ Icc (side (n+j)^2) (side n^2)) :
    Q.heat t ≤ (side j ^ 2) ^ (-(m : ℝ) / 2) * Q.gaussian n := by
  have hp : 0 < t := lt_of_lt_of_le (pow_pos (side_pos _) _) ht.1
  have hs : 0 < side n ^ 2 := pow_pos (side_pos _) _
  have hj : 0 < side j ^ 2 := pow_pos (side_pos _) _
  have he : side (n+j)^2 = side j^2 * side n^2 := by
    simp only [side, Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow]
    ring
  have hpow : t ^ (-(m : ℝ) / 2) ≤
      (side j ^ 2) ^ (-(m : ℝ) / 2) * (side n ^ 2) ^ (-(m : ℝ) / 2) := by
    rw [← Real.mul_rpow hj.le hs.le, ← he]
    exact Real.rpow_le_rpow_of_nonpos (pow_pos (side_pos _) _) ht.1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity))
  let f := fun r : ℝ ↦ (side n ^ 2) ^ (-(m : ℝ) / 2) * Real.exp (-r / side n ^ 2)
  have hi : Integrable f Q.energyLaw := by
    simpa only [iteratedDeriv_zero] using integrable_iteratedDeriv_heat Q.energyLaw_nonneg m 0 hs
  rw [← Q.heat_eq n, Chart.heat, Chart.heat, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (hi.const_mul _) ?_
  filter_upwards [Q.energyLaw_nonneg] with r hr
  rw [← mul_assoc]
  exact mul_le_mul hpow (Real.exp_le_exp.mpr (by
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left hr hp ht.2))) (by positivity) (by positivity)

/-- The single-scale zeroth-order gain persists on any fixed-length dyadic
window, uniformly in all source weights of modulus at most one. -/
theorem DeepZero.weightedHeatZero (h : DeepZero R z) (r : DeepChain R z) (j : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc (side (r.level i+j)^2) (side (r.level i)^2),
      ∀ w : Z k m → ℝ, (∀ᵐ y ∂(r.Q i).avg, |w y| ≤ 1) →
        (∫ p, |(r.Q i).weightedHeatZero w t p.1 p.2| ∂(r.Q i).tests) ≤ side (r.level i)^c := by
  obtain ⟨c,hc,hg⟩ := h r
  let C := (side j ^ 2) ^ (-(m : ℝ) / 2)
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hg, r.tendsto_level.eventually (absorb_constant (C := C) (half_lt_self hc))]
    with i hi hC t ht w hw
  have hp : 0 < t := lt_of_lt_of_le (pow_pos (side_pos _) _) ht.1
  exact ((r.Q i).integral_abs_weightedHeatZero_le hp hw).trans
    ((heat_window_le (r.Q i) (r.level i) j ht).trans
      ((mul_le_mul_of_nonneg_left hi (by unfold C; positivity : 0 ≤ C)).trans hC))

end NullSections
