-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Annulus
public import NullSections.Shells
public import NullSections.SpectralMoment
public import NullSections.Resolution

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-!
# Absolute testing of Fourier bands

`integral_abs_fourierBand_le` and `integral_abs_bandDifference_fourierBand_le`
use the real square integral of the amplitude. Their `_of_bound` variants
allow a different amplitude dominated on the same frequency ball.
The `lintegral_abs_` versions also cover infinite square integrals.

The characteristic function of each sign restriction is tested with a
Gaussian weight. The shell bound at scale `t` controls its weighted energy,
and the frequency cutoff bounds the cost of removing the weight.
-/

/-! ### Band integrals and finite positive tests -/

variable {m : ℕ} {a : E m → ℂ} {C t N : ℝ}

/-- The phase used by the characteristic function, with no factor of `2π`. -/
def bandWave (x ξ : E m) : ℂ := Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)

@[simp] theorem norm_bandWave (x ξ : E m) : ‖bandWave x ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Real band in the positive-exponent convention of `charFun`. -/
def fourierBand (a : E m → ℂ) (x : E m) : ℝ :=
  (∫ ξ, a ξ * bandWave x ξ).re

theorem integrable_mul_bandWave (ha : Integrable a) (x : E m) :
    Integrable (fun ξ ↦ a ξ * bandWave x ξ) :=
  ha.mul_bdd (c := 1) (by unfold bandWave; fun_prop) (ae_of_all _ fun ξ ↦ (norm_bandWave x ξ).le)

theorem continuous_fourierBand (ha : Integrable a) : Continuous (fourierBand a) := by
  have h : Continuous (fun x ↦ ∫ ξ, a ξ * bandWave x ξ) := by
    refine continuous_of_dominated (fun x ↦ (integrable_mul_bandWave ha x).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun ξ ↦ ?_) ha.norm (ae_of_all _ fun ξ ↦ ?_)
    · simp
    · unfold bandWave
      fun_prop
  exact Complex.continuous_re.comp h

theorem abs_fourierBand_le (a : E m → ℂ) (x : E m) :
    |fourierBand a x| ≤ ∫ ξ, ‖a ξ‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
  simp

theorem integrable_fourierBand (ha : Integrable a) (ν : Measure (E m)) [IsFiniteMeasure ν] :
    Integrable (fourierBand a) ν :=
  Integrable.of_bound (continuous_fourierBand ha).aestronglyMeasurable (∫ ξ, ‖a ξ‖)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_fourierBand_le a x)

/-- Testing against a finite measure gives a single spectral integral. -/
theorem integral_fourierBand_eq_re (ha : Integrable a) (ν : Measure (E m))
    [IsFiniteMeasure ν] :
    (∫ x, fourierBand a x ∂ν) = (∫ ξ, a ξ * charFun ν ξ).re := by
  have hi : Integrable (Function.uncurry fun x ξ ↦ a ξ * bandWave x ξ)
      (ν.prod volume) := by
    have hw : Continuous (fun p : E m × E m ↦ bandWave p.1 p.2) := by
      unfold bandWave
      fun_prop
    have h := (ha.comp_snd ν).mul_bdd (c := 1) hw.aestronglyMeasurable
      (ae_of_all _ fun p ↦ (norm_bandWave p.1 p.2).le)
    exact h
  have hi' : Integrable (fun x ↦ ∫ ξ, a ξ * bandWave x ξ) ν := hi.integral_prod_left
  have h : (∫ x, fourierBand a x ∂ν) =
      (∫ x, ∫ ξ, a ξ * bandWave x ξ ∂volume ∂ν).re := integral_re hi'
  rw [h, integral_integral_swap hi]
  simp only [integral_const_mul, bandWave, charFun_apply]

/-! ### The weighted characteristic function -/

/-- Mass of `gaussianWeight r` for any positive `r`. -/
def bandGaussianMass (m : ℕ) : ℝ := (2 * Real.pi) ^ ((m : ℝ) / 2)

theorem bandGaussianMass_pos (m : ℕ) : 0 < bandGaussianMass m := by
  unfold bandGaussianMass
  positivity

private theorem mass_cancel (m : ℕ) :
    bandGaussianMass m * (2 * Real.pi) ^ (-(m : ℝ) / 2) = 1 := by
  unfold bandGaussianMass
  rw [← Real.rpow_add (by positivity), show (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 by ring,
    Real.rpow_zero]

private def dampedChar (ν : Measure (E m)) (t : ℝ) (ξ : E m) : ℝ :=
  ‖charFun ν ξ‖ * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 4)

private theorem dampedChar_sq (ν : Measure (E m)) (t : ℝ) (ξ : E m) :
    dampedChar ν t ξ ^ 2 = ‖charFun ν ξ‖ ^ 2 * Real.exp (-(t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
  unfold dampedChar
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

private theorem memLp_dampedChar (ν : Measure (E m)) [IsFiniteMeasure ν] (ht : 0 < t) :
    MemLp (dampedChar ν t) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by unfold dampedChar; fun_prop)).2
  simp_rw [dampedChar_sq]
  simpa only [Nat.mul_zero, pow_zero, one_mul, neg_one_mul, neg_mul] using
    spectral_integrable 0 ν ht

private theorem integral_dampedChar_sq (ν : Measure (E m)) [IsFiniteMeasure ν] (ht : 0 < t) :
    (∫ ξ, dampedChar ν t ξ ^ 2) = bandGaussianMass m * KPlane.J t ν ν := by
  have he : KPlane.J t ν ν = (2 * Real.pi) ^ (-(m : ℝ) / 2) *
      ∫ ξ, dampedChar ν t ξ ^ 2 := by
    apply Complex.ofReal_injective
    rw [KPlane.J_eq_fourier ν ν ht, Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, dampedChar_sq, Complex.ofReal_mul]
  rw [he, ← mul_assoc, mass_cancel, one_mul]

/-- Gaussian mass times the fixed-scale shell estimate in dimension `m`. -/
def fourierBandShellFactor (m : ℕ) : ℝ :=
  bandGaussianMass m * KPlane.shellConst (1 / 2) m * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m

private theorem fourierBandShellFactor_nonneg (m : ℕ) : 0 ≤ fourierBandShellFactor m := by
  have h := KPlane.shellConst_nonneg (by norm_num : (0 : ℝ) < 1 / 2) m
  have h' := bandGaussianMass_pos m
  unfold fourierBandShellFactor
  positivity

private theorem integral_dampedChar_sq_le (ν μ : Measure (E m)) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hμ : μ ≤ ν) (ht : 0 < t)
    (hball : ∀ x, ν.real (Metric.closedBall x t) ≤ N) :
    (∫ ξ, dampedChar μ t ξ ^ 2) ≤ fourierBandShellFactor m * (t ^ (-(m : ℝ)) * N * ν.real univ) := by
  have hN : 0 ≤ N := measureReal_nonneg.trans (hball 0)
  have hW : μ univ ≤ ENNReal.ofReal (ν.real univ) := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν univ)]
    exact hμ univ
  have hB (x : E m) : μ (Metric.closedBall x t) ≤ ENNReal.ofReal N := by
    refine (hμ _).trans ?_
    have h := ENNReal.ofReal_le_ofReal (hball x)
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)] at h
  have h := KPlane.gE_le_of_ball ht measureReal_nonneg hN μ hW hB
  rw [integral_dampedChar_sq μ ht, KPlane.J, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h
    (mul_nonneg (bandGaussianMass_pos m).le (Real.rpow_nonneg ht.le _))).trans_eq ?_
  unfold fourierBandShellFactor
  ring

private theorem dampedChar_lower (μ : Measure (E m)) (ht : 0 < t)
    {ξ : E m} (hξ : ‖ξ‖ ≤ C / t) :
    ‖charFun μ ξ‖ ≤ Real.exp (C ^ 2 / 4) * dampedChar μ t ξ := by
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖ξ‖ * t)
    ((le_div_iff₀ ht).mp hξ) 2
  rw [mul_pow] at hsq
  unfold dampedChar
  rw [mul_left_comm, ← Real.exp_add]
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by nlinarith))

/-- The constant for testing one real band. The factor of two pays for the two signs. -/
def fourierBandConst (m : ℕ) (C : ℝ) : ℝ :=
  2 * Real.exp (C ^ 2 / 4) * √(fourierBandShellFactor m)

theorem fourierBandConst_pos (m : ℕ) (C : ℝ) : 0 < fourierBandConst m C := by
  have hp : 0 < 1 - Real.exp (-(1 / 2 / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hm := bandGaussianMass_pos m
  unfold fourierBandConst fourierBandShellFactor KPlane.shellConst
  positivity

theorem fourierBandConst_nonneg (m : ℕ) (C : ℝ) : 0 ≤ fourierBandConst m C :=
  (fourierBandConst_pos m C).le

/-! ### Testing under a pointwise spectral majorant -/

private theorem abs_integral_fourierBand_le_of_le {b : E m → ℂ} {D : ℝ}
    (ha : MemLp a 2 volume) (hb : Integrable b) (hD : 0 ≤ D)
    (hdom : ∀ᵐ ξ ∂volume, ‖b ξ‖ ≤ D * ‖a ξ‖)
    (hs : ∀ᵐ ξ ∂volume, a ξ ≠ 0 → ‖ξ‖ ≤ C / t)
    (ν μ : Measure (E m)) [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hμ : μ ≤ ν)
    (ht : 0 < t) (hball : ∀ x, ν.real (Metric.closedBall x t) ≤ N) :
    |∫ x, fourierBand b x ∂μ| ≤
      Real.exp (C ^ 2 / 4) * √(fourierBandShellFactor m) * D *
        √(∫ ξ, ‖a ξ‖ ^ 2) * √(t ^ (-(m : ℝ)) * N * ν.real univ) := by
  have hg := memLp_dampedChar μ ht
  have hcs : (∫ ξ, ‖a ξ‖ * dampedChar μ t ξ) ≤
      √(∫ ξ, ‖a ξ‖ ^ 2) * √(∫ ξ, dampedChar μ t ξ ^ 2) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (f := fun ξ ↦ ‖a ξ‖) (g := dampedChar μ t) (μ := volume)
      (ae_of_all _ fun ξ ↦ norm_nonneg _) (ae_of_all _ fun ξ ↦
        mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (by simpa using ha.norm) (by simpa using hg)
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h
  have htest : |∫ x, fourierBand b x ∂μ| ≤
      ∫ ξ, (D * Real.exp (C ^ 2 / 4)) * (‖a ξ‖ * dampedChar μ t ξ) := by
    rw [integral_fourierBand_eq_re hb]
    refine (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le
      ((ha.norm.integrable_mul hg).const_mul _) ?_)
    filter_upwards [hdom, hs] with ξ hξ hfreq
    rw [norm_mul]
    by_cases hz : a ξ = 0
    · simp [hz] at hξ
      simp [hξ, hz]
    calc
      _ ≤ D * ‖a ξ‖ * (Real.exp (C ^ 2 / 4) * dampedChar μ t ξ) :=
        mul_le_mul hξ (dampedChar_lower μ ht (hfreq hz)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [integral_const_mul] at htest
  have he := Real.sqrt_le_sqrt (integral_dampedChar_sq_le ν μ hμ ht hball)
  rw [Real.sqrt_mul (fourierBandShellFactor_nonneg m)] at he
  refine (htest.trans (mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))) (by positivity))).trans_eq ?_
  ring

private theorem integral_abs_le_of_restrict (ν : Measure (E m)) {f : E m → ℝ}
    (hf : Integrable f ν) (hm : Measurable f) {B : ℝ}
    (h : ∀ s : Set (E m), |∫ x in s, f x ∂ν| ≤ B) :
    (∫ x, |f x| ∂ν) ≤ 2 * B := by
  let s := {x | 0 ≤ f x}
  have hs : MeasurableSet s := measurableSet_le measurable_const hm
  have hp : (∫ x in s, |f x| ∂ν) = ∫ x in s, f x ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    exact abs_of_nonneg hx
  have hn : (∫ x in sᶜ, |f x| ∂ν) = -(∫ x in sᶜ, f x ∂ν) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    exact abs_of_neg (lt_of_not_ge hx)
  rw [← integral_add_compl hs hf.abs, hp, hn, two_mul]
  exact add_le_add ((le_abs_self _).trans (h s)) ((neg_le_abs _).trans (h sᶜ))

/-- Absolute testing with a spectral majorant. This also applies to derivatives
when the differentiated symbol is bounded by `D` on the support of the amplitude. -/
theorem integral_abs_fourierBand_le_of_bound {b : E m → ℂ} {D : ℝ}
    (ha : MemLp a 2 volume) (hb : Integrable b) (hD : 0 ≤ D)
    (hdom : ∀ᵐ ξ ∂volume, ‖b ξ‖ ≤ D * ‖a ξ‖)
    (hs : ∀ᵐ ξ ∂volume, a ξ ≠ 0 → ‖ξ‖ ≤ C / t)
    (ν : Measure (E m)) [IsFiniteMeasure ν] (ht : 0 < t)
    (hball : ∀ x, ν.real (Metric.closedBall x t) ≤ N) :
    (∫ x, |fourierBand b x| ∂ν) ≤ fourierBandConst m C * D *
      √(∫ ξ, ‖a ξ‖ ^ 2) * √(t ^ (-(m : ℝ)) * N * ν.real univ) := by
  have h := integral_abs_le_of_restrict ν (integrable_fourierBand hb ν)
    (continuous_fourierBand hb).measurable (fun s ↦
      abs_integral_fourierBand_le_of_le ha hb hD hdom hs ν (ν.restrict s)
        Measure.restrict_le_self ht hball)
  refine h.trans_eq ?_
  unfold fourierBandConst
  ring

/-- Middle-frequency absolute pairing at any positive scale. The cutoff is
only required almost everywhere, and the ball bound only at the scale `t`. -/
theorem integral_abs_fourierBand_le (ha : Integrable a)
    (ha₂ : Integrable (fun ξ ↦ ‖a ξ‖ ^ 2))
    (hs : ∀ᵐ ξ ∂volume, a ξ ≠ 0 → ‖ξ‖ ≤ C / t)
    (ν : Measure (E m)) [IsFiniteMeasure ν] (ht : 0 < t)
    (hball : ∀ x, ν.real (Metric.closedBall x t) ≤ N) :
    (∫ x, |fourierBand a x| ∂ν) ≤ fourierBandConst m C *
      √(∫ ξ, ‖a ξ‖ ^ 2) * √(t ^ (-(m : ℝ)) * N * ν.real univ) := by
  simpa only [mul_one] using integral_abs_fourierBand_le_of_bound
    ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).2 ha₂) ha zero_le_one
    (ae_of_all _ fun ξ ↦ by rw [one_mul]) hs ν ht hball

/-! ### The transform of the Gaussian used in `bandDifference` -/

/-- Gaussian multiplier with value one at the origin. -/
def bandHeat (r : ℝ) (ξ : E m) : ℝ := Real.exp (-(r ^ 2 * ‖ξ‖ ^ 2) / 2)

private theorem gaussianWeight_eq_bandHeat (r : ℝ) (u : E m) :
    gaussianWeight r u = r ^ (-(m : ℝ)) * bandHeat r⁻¹ u := by
  unfold gaussianWeight bandHeat
  rw [inv_pow]
  congr 2
  ring

theorem integrable_gaussianWeight {r : ℝ} (hr : 0 < r) :
    Integrable (gaussianWeight (m := m) r) := by
  have hi : Integrable (bandHeat (m := m) r⁻¹) := by
    unfold bandHeat
    simpa using spectral_integrable 0 (Measure.dirac (0 : E m)) (inv_pos.mpr hr)
  exact (hi.const_mul _).congr (ae_of_all _ fun u ↦ (gaussianWeight_eq_bandHeat r u).symm)

/-- Apply the pairing identity to two point masses to fix the Fourier normalization. -/
private theorem integral_bandWave_mul_heat {r : ℝ} (hr : 0 < r) (ξ : E m) :
    (∫ u, bandWave ξ u * (bandHeat r u : ℂ)) =
      ((bandGaussianMass m * gaussianWeight r ξ : ℝ) : ℂ) := by
  have h : (gaussianWeight r ξ : ℂ) = (((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
      ∫ u, bandWave ξ u * (bandHeat r u : ℂ) := by
    simpa [KPlane.J, KPlane.gE, gaussianWeight, bandWave, bandHeat] using
      KPlane.J_eq_fourier (Measure.dirac ξ) (Measure.dirac (0 : E m)) hr
  rw [Complex.ofReal_mul, h, ← mul_assoc, ← Complex.ofReal_mul, mass_cancel,
    Complex.ofReal_one, one_mul]

/-- Fourier transform with positive exponent. The unnormalized kernel has
mass `(2π)^(m/2)`, which also multiplies the constant term of the difference. -/
theorem fourier_gaussianWeight {r : ℝ} (hr : 0 < r) (ξ : E m) :
    (∫ u, (gaussianWeight r u : ℂ) * bandWave u ξ) =
      ((bandGaussianMass m * bandHeat r ξ : ℝ) : ℂ) := by
  calc
    _ = ((r ^ (-(m : ℝ)) : ℝ) : ℂ) * ∫ u, bandWave ξ u * (bandHeat r⁻¹ u : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [bandWave]
      rw [gaussianWeight_eq_bandHeat, Complex.ofReal_mul, real_inner_comm u ξ]
      ring
    _ = _ := by
      rw [integral_bandWave_mul_heat (inv_pos.mpr hr), ← Complex.ofReal_mul,
        gaussianWeight_eq_bandHeat, inv_inv, Real.inv_rpow hr.le, mul_left_comm,
        ← mul_assoc (r ^ (-(m : ℝ))), mul_inv_cancel₀ (by positivity), one_mul]

theorem integral_gaussianWeight {r : ℝ} (hr : 0 < r) :
    (∫ u : E m, gaussianWeight r u) = bandGaussianMass m := by
  apply Complex.ofReal_injective
  simpa [bandWave, bandHeat, integral_complex_ofReal] using fourier_gaussianWeight hr (0 : E m)

theorem bandWave_add (x y ξ : E m) : bandWave (x + y) ξ = bandWave x ξ * bandWave y ξ := by
  unfold bandWave
  rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem integral_shifted_gaussian_mul_bandWave {r : ℝ} (hr : 0 < r) (x ξ : E m) :
    (∫ u, (gaussianWeight r (x - u) : ℂ) * bandWave u ξ) =
      ((bandGaussianMass m * bandHeat r ξ : ℝ) : ℂ) * bandWave x ξ := by
  rw [← integral_add_left_eq_self (fun u ↦ (gaussianWeight r (x - u) : ℂ) * bandWave u ξ) x,
    ← fourier_gaussianWeight hr ξ, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [bandWave_add, show x - (x + u) = -u by abel]
  unfold gaussianWeight
  rw [norm_neg]
  ring

/-- The real multiplier for convolution minus evaluation. -/
def bandDiffSymbol (r : ℝ) (ξ : E m) : ℝ :=
  bandGaussianMass m * (bandHeat r ξ - 1)

private theorem integral_gaussian_mul_wave_sub {r : ℝ} (hr : 0 < r) (x ξ : E m) :
    (∫ u, (gaussianWeight r (x - u) : ℂ) * (bandWave u ξ - bandWave x ξ)) =
      (bandDiffSymbol r ξ : ℂ) * bandWave x ξ := by
  have hg : Integrable (fun u ↦ (gaussianWeight r (x - u) : ℂ)) :=
    ((integrable_gaussianWeight hr).comp_sub_left x).ofReal
  have hw : Integrable (fun u ↦ (gaussianWeight r (x - u) : ℂ) * bandWave u ξ) :=
    hg.mul_bdd (c := 1) (by unfold bandWave; fun_prop)
      (ae_of_all _ fun u ↦ (norm_bandWave u ξ).le)
  simp_rw [mul_sub]
  rw [integral_sub hw (hg.mul_const _), integral_shifted_gaussian_mul_bandWave hr,
    integral_mul_const, integral_complex_ofReal, integral_sub_left_eq_self,
    integral_gaussianWeight hr]
  unfold bandDiffSymbol
  push_cast
  ring

/-- The Gaussian difference is itself a real band, with an exact multiplier. -/
theorem bandDifference_fourierBand (ha : Integrable a) (J : ℕ) (x : E m) :
    bandDifference J x (fourierBand a) =
      fourierBand (fun ξ ↦ a ξ * (bandDiffSymbol (side J) ξ : ℂ)) x := by
  let g := fun u ↦ gaussianWeight (side J) (x - u)
  let F := fun u ξ ↦ (g u : ℂ) * a ξ * (bandWave u ξ - bandWave x ξ)
  have hg : Integrable (fun u ↦ (g u : ℂ)) :=
    ((integrable_gaussianWeight (side_pos J)).comp_sub_left x).ofReal
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hw : Continuous (fun p : E m × E m ↦ bandWave p.1 p.2 - bandWave x p.2) := by
      unfold bandWave
      fun_prop
    have hb (p : E m × E m) : ‖bandWave p.1 p.2 - bandWave x p.2‖ ≤ 2 := by
      exact (norm_sub_le _ _).trans (by simp [one_add_one_eq_two])
    have h := (hg.mul_prod ha).mul_bdd (c := 2) hw.aestronglyMeasurable (ae_of_all _ hb)
    exact h
  have hi' : Integrable (fun u ↦ ∫ ξ, F u ξ) := hi.integral_prod_left
  calc
    _ = ∫ u, (∫ ξ, F u ξ).re := by
      unfold bandDifference
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hs : (∫ ξ, F u ξ) =
          (g u : ℂ) * ((∫ ξ, a ξ * bandWave u ξ) - ∫ ξ, a ξ * bandWave x ξ) := by
        rw [← integral_sub (integrable_mul_bandWave ha u) (integrable_mul_bandWave ha x),
          ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp only [F]
        ring
      dsimp only
      rw [hs, Complex.re_ofReal_mul, Complex.sub_re]
      rfl
    _ = (∫ u, ∫ ξ, F u ξ).re := integral_re hi'
    _ = _ := by
      rw [integral_integral_swap hi]
      unfold fourierBand
      refine congrArg Complex.re (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
      calc
        _ = a ξ * ∫ u, (g u : ℂ) * (bandWave u ξ - bandWave x ξ) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only [F]
          ring
        _ = _ := by
          dsimp only [g]
          rw [integral_gaussian_mul_wave_sub (side_pos J), mul_assoc]

/-! ### Quadratic gain at low frequencies -/

theorem abs_bandDiffSymbol_le (r : ℝ) (ξ : E m) :
    |bandDiffSymbol r ξ| ≤ bandGaussianMass m * min 1 (r ^ 2 * ‖ξ‖ ^ 2 / 2) := by
  have h : bandHeat r ξ ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by norm_num))
  rw [bandDiffSymbol, abs_mul, abs_of_pos (bandGaussianMass_pos m),
    abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (bandGaussianMass_pos m).le
  · exact sub_le_self _ (Real.exp_pos _).le
  · unfold bandHeat
    linarith [Real.add_one_le_exp (-(r ^ 2 * ‖ξ‖ ^ 2) / 2)]

theorem abs_bandDiffSymbol_le_of_norm_le (r : ℝ) {ξ : E m} (hξ : ‖ξ‖ ≤ C / t) :
    |bandDiffSymbol r ξ| ≤
      bandGaussianMass m * max 1 (C ^ 2 / 2) * min 1 ((r / t) ^ 2) := by
  refine (abs_bandDiffSymbol_le r ξ).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (bandGaussianMass_pos m).le
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine min_le_min (le_max_left _ _) ?_
  calc
    _ ≤ r ^ 2 * (C / t) ^ 2 / 2 := by gcongr
    _ = C ^ 2 / 2 * (r / t) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem integrable_mul_bandDiffSymbol (ha : Integrable a) (r : ℝ) :
    Integrable (fun ξ ↦ a ξ * (bandDiffSymbol r ξ : ℂ)) := by
  refine ha.mul_bdd (c := bandGaussianMass m) ?_ (ae_of_all _ fun ξ ↦ ?_)
  · unfold bandDiffSymbol bandHeat
    fun_prop
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_bandDiffSymbol_le r ξ).trans (mul_le_of_le_one_right
    (bandGaussianMass_pos m).le (min_le_left _ _))

theorem integrable_bandDifference_fourierBand (ha : Integrable a) (J : ℕ)
    (ν : Measure (E m)) [IsFiniteMeasure ν] :
    Integrable (fun x ↦ bandDifference J x (fourierBand a)) ν := by
  simp_rw [bandDifference_fourierBand ha]
  exact integrable_fourierBand (integrable_mul_bandDiffSymbol ha (side J)) ν

/-- Dimension and frequency cutoff dependence for the Gaussian difference. -/
def fourierBandDiffConst (m : ℕ) (C : ℝ) : ℝ :=
  fourierBandConst m C * (bandGaussianMass m * max 1 (C ^ 2 / 2))

theorem fourierBandDiffConst_pos (m : ℕ) (C : ℝ) : 0 < fourierBandDiffConst m C :=
  mul_pos (fourierBandConst_pos m C) (mul_pos (bandGaussianMass_pos m) (by positivity))

theorem fourierBandDiffConst_nonneg (m : ℕ) (C : ℝ) : 0 ≤ fourierBandDiffConst m C :=
  (fourierBandDiffConst_pos m C).le

/-- The gain from the Gaussian difference persists under a spectral majorant. -/
theorem integral_abs_bandDifference_fourierBand_le_of_bound {b : E m → ℂ} {D : ℝ}
    (ha : MemLp a 2 volume) (hb : Integrable b) (hD : 0 ≤ D)
    (hdom : ∀ᵐ ξ ∂volume, ‖b ξ‖ ≤ D * ‖a ξ‖)
    (hs : ∀ᵐ ξ ∂volume, a ξ ≠ 0 → ‖ξ‖ ≤ C / t)
    (ν : Measure (E m)) [IsFiniteMeasure ν] (ht : 0 < t)
    (hball : ∀ x, ν.real (Metric.closedBall x t) ≤ N) (J : ℕ) :
    (∫ x, |bandDifference J x (fourierBand b)| ∂ν) ≤
      fourierBandDiffConst m C * min 1 ((side J / t) ^ 2) * D *
        √(∫ ξ, ‖a ξ‖ ^ 2) * √(t ^ (-(m : ℝ)) * N * ν.real univ) := by
  let L := bandGaussianMass m * max 1 (C ^ 2 / 2) * min 1 ((side J / t) ^ 2)
  have hL : 0 ≤ L := by
    have := bandGaussianMass_pos m
    unfold L
    positivity
  have hmul : ∀ᵐ ξ ∂volume, ‖b ξ * (bandDiffSymbol (side J) ξ : ℂ)‖ ≤ L * D * ‖a ξ‖ := by
    filter_upwards [hs, hdom] with ξ hξ hbound
    by_cases hz : a ξ = 0
    · simp [hz] at hbound
      simp [hz, hbound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm, mul_assoc L]
    exact mul_le_mul (abs_bandDiffSymbol_le_of_norm_le _ (hξ hz)) hbound (norm_nonneg _) hL
  simp_rw [bandDifference_fourierBand hb]
  refine (integral_abs_fourierBand_le_of_bound ha (integrable_mul_bandDiffSymbol hb (side J))
    (mul_nonneg hL hD) hmul hs ν ht hball).trans_eq ?_
  unfold L fourierBandDiffConst
  ring

/-- Absolute testing after subtracting the value at the test point inside
the Gaussian average. The estimate gains two powers of `side J / t` below one. -/
theorem integral_abs_bandDifference_fourierBand_le (ha : Integrable a)
    (ha₂ : Integrable (fun ξ ↦ ‖a ξ‖ ^ 2))
    (hs : ∀ᵐ ξ ∂volume, a ξ ≠ 0 → ‖ξ‖ ≤ C / t)
    (ν : Measure (E m)) [IsFiniteMeasure ν] (ht : 0 < t)
    (hball : ∀ x, ν.real (Metric.closedBall x t) ≤ N) (J : ℕ) :
    (∫ x, |bandDifference J x (fourierBand a)| ∂ν) ≤
      fourierBandDiffConst m C * min 1 ((side J / t) ^ 2) *
        √(∫ ξ, ‖a ξ‖ ^ 2) * √(t ^ (-(m : ℝ)) * N * ν.real univ) := by
  simpa only [mul_one] using integral_abs_bandDifference_fourierBand_le_of_bound
    ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).2 ha₂) ha zero_le_one
    (ae_of_all _ fun ξ ↦ by rw [one_mul]) hs ν ht hball J

/-! ### Extended bounds without a finite-energy hypothesis

For merely integrable amplitudes, the spectral square integral can be infinite.
Here `eLpNorm a 2 volume` keeps that value, including in the zero-measure case. -/

private theorem lintegral_abs_le_of_finite_energy (ha : Integrable a)
    {ν : Measure (E m)} [IsFiniteMeasure ν] {f : E m → ℝ} (hf : Integrable f ν)
    {K : ℝ} (hK : 0 < K) (ht : 0 < t)
    (hball : ∀ x, ν (Metric.closedBall x t) ≤ ENNReal.ofReal N)
    (h : Integrable (fun ξ ↦ ‖a ξ‖ ^ 2) → (∀ x, ν.real (Metric.closedBall x t) ≤ N) →
      (∫ x, |f x| ∂ν) ≤ K * √(∫ ξ, ‖a ξ‖ ^ 2) * √(t ^ (-(m : ℝ)) * N * ν.real univ)) :
    (∫⁻ x, ENNReal.ofReal |f x| ∂ν) ≤ ENNReal.ofReal K * eLpNorm a 2 volume *
      ENNReal.ofReal √(t ^ (-(m : ℝ)) * N * ν.real univ) := by
  by_cases hν : ν = 0
  · simp [hν]
  obtain ⟨x, hx⟩ := Measure.nonempty_support hν
  have hN : 0 < N := ENNReal.ofReal_pos.mp (lt_of_lt_of_le
    ((Measure.mem_support_iff_forall x).mp hx _ (Metric.closedBall_mem_nhds x ht)) (hball x))
  by_cases h₂ : MemLp a 2 volume
  · have hb (y) : ν.real (Metric.closedBall y t) ≤ N := by
      simpa [Measure.real, ENNReal.toReal_ofReal hN.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hball y)
    have he : eLpNorm a 2 volume = ENNReal.ofReal √(∫ ξ, ‖a ξ‖ ^ 2) := by
      rw [h₂.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      simp [Real.sqrt_eq_rpow, one_div]
    rw [← ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ fun y ↦ abs_nonneg _),
      he, ← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (h ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 h₂) hb)
  · have he : eLpNorm a 2 volume = ∞ :=
      top_unique (le_of_not_gt fun hlt ↦ h₂ ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hlt))
    have hmass : 0 < ν.real univ :=
      ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hν).ne' (measure_ne_top ν _)
    rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne',
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top

/-- Absolute testing in extended reals for every integrable amplitude. -/
theorem lintegral_abs_fourierBand_le (ha : Integrable a)
    (hs : ∀ᵐ ξ ∂volume, a ξ ≠ 0 → ‖ξ‖ ≤ C / t)
    (ν : Measure (E m)) [IsFiniteMeasure ν] (ht : 0 < t)
    (hball : ∀ x, ν (Metric.closedBall x t) ≤ ENNReal.ofReal N) :
    (∫⁻ x, ENNReal.ofReal |fourierBand a x| ∂ν) ≤
      ENNReal.ofReal (fourierBandConst m C) * eLpNorm a 2 volume *
        ENNReal.ofReal √(t ^ (-(m : ℝ)) * N * ν.real univ) :=
  lintegral_abs_le_of_finite_energy ha (integrable_fourierBand ha ν)
    (fourierBandConst_pos m C) ht hball (fun h₂ ↦ integral_abs_fourierBand_le ha h₂ hs ν ht)

/-- The same extended-real bound for the Gaussian difference. -/
theorem lintegral_abs_bandDifference_fourierBand_le (ha : Integrable a)
    (hs : ∀ᵐ ξ ∂volume, a ξ ≠ 0 → ‖ξ‖ ≤ C / t)
    (ν : Measure (E m)) [IsFiniteMeasure ν] (ht : 0 < t)
    (hball : ∀ x, ν (Metric.closedBall x t) ≤ ENNReal.ofReal N) (J : ℕ) :
    (∫⁻ x, ENNReal.ofReal |bandDifference J x (fourierBand a)| ∂ν) ≤
      ENNReal.ofReal (fourierBandDiffConst m C * min 1 ((side J / t) ^ 2)) *
        eLpNorm a 2 volume * ENNReal.ofReal √(t ^ (-(m : ℝ)) * N * ν.real univ) := by
  have hJ := side_pos J
  exact lintegral_abs_le_of_finite_energy ha (integrable_bandDifference_fourierBand ha J ν)
    (mul_pos (fourierBandDiffConst_pos m C) (by positivity)) ht hball
    (fun h₂ hb ↦ integral_abs_bandDifference_fourierBand_le ha h₂ hs ν ht hb J)

end NullSections
