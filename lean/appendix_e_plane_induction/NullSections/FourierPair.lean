-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Frequencies

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal FourierTransform
namespace NullSections

variable {m : ℕ}

private lemma dilate_regular {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (dilate m ψ (side n)) ∧ HasCompactSupport (dilate m ψ (side n)) := by
  constructor
  · exact contDiff_const.mul (hs.1.comp (by fun_prop))
  · exact (hs.2.1.comp_smul (inv_ne_zero (side_pos n).ne')).mul_left
      (f := fun _ => side n ^ (-(m : ℝ)))

private def smoothKernel {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) (n : ℕ) : SchwartzMap (E m) ℂ :=
  let h := dilate_regular hs n
  have hc : HasCompactSupport (fun u => (dilate m ψ (side n) u : ℂ)) :=
    h.2.comp_left Complex.ofReal_zero
  hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp h.1)

variable (μ ν : Measure (E m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ψ : E m → ℝ}

private lemma smoothPair_eq (hs : SmoothProbDensity m ψ) (n : ℕ) :
    smoothPair μ ν ψ n =
      ENNReal.ofReal (∫ z : E m × E m, dilate m ψ (side n) (z.1 - z.2) ∂ν.prod μ) := by
  obtain ⟨hd, hk⟩ := dilate_regular hs n
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuous hd.continuous
  have hc : Continuous (fun z : E m × E m => dilate m ψ (side n) (z.1 - z.2)) :=
    hd.continuous.comp (continuous_fst.sub continuous_snd)
  have hi := Integrable.of_bound (μ := ν.prod μ) hc.aestronglyMeasurable C
    (ae_of_all _ fun z => hC (z.1 - z.2))
  have hr := side_pos n
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => mul_nonneg (by positivity) (hs.2.2.1 _)),
    lintegral_prod _ hc.measurable.ennreal_ofReal.aemeasurable]
  rfl

private lemma integral_phase (ξ : E m) :
    (∫ z : E m × E m,
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ (z.1 - z.2)) * Complex.I) ∂ν.prod μ) =
    charFun ν ((2 * Real.pi) • ξ) * star (charFun μ ((2 * Real.pi) • ξ)) := by
  change _ = _ * (starRingEnd ℂ) (charFun μ _)
  rw [← charFun_neg, charFun_apply, charFun_apply, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← Complex.exp_add, real_inner_comm (z.1 - z.2) ξ, inner_sub_left, inner_neg_right,
    real_inner_smul_right, real_inner_smul_right]
  congr 1
  push_cast
  ring

/-- Integrating the inversion formula against a product of finite measures.
The modulus of the phase is one, so one Fubini estimate gives both conclusions. -/
private lemma schwartz_pair (f : SchwartzMap (E m) ℂ) :
    Integrable (fun ξ : E m => 𝓕 (f : E m → ℂ) ξ * charFun ν ((2 * Real.pi) • ξ) *
      star (charFun μ ((2 * Real.pi) • ξ))) ∧
    (∫ z : E m × E m, f (z.1 - z.2) ∂ν.prod μ) =
      ∫ ξ : E m, 𝓕 (f : E m → ℂ) ξ * charFun ν ((2 * Real.pi) • ξ) *
        star (charFun μ ((2 * Real.pi) • ξ)) := by
  let F : E m → ℂ := 𝓕 (f : E m → ℂ)
  let G (ξ : E m) (z : E m × E m) :=
    Complex.exp (↑(2 * Real.pi * inner ℝ ξ (z.1 - z.2)) * Complex.I) * F ξ
  have hF : Integrable F := (𝓕 f).integrable
  have hc : Continuous F := (𝓕 f).continuous
  have hG : Integrable (Function.uncurry G) (volume.prod (ν.prod μ)) := by
    refine (hF.norm.comp_fst (ν.prod μ)).mono' (Continuous.aestronglyMeasurable ?_)
      (ae_of_all _ ?_)
    · unfold Function.uncurry G
      fun_prop
    · rintro ⟨ξ, z⟩
      simp only [Function.uncurry, G, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        le_refl]
  have he (ξ : E m) : (∫ z, G ξ z ∂ν.prod μ) =
      F ξ * charFun ν ((2 * Real.pi) • ξ) * star (charFun μ ((2 * Real.pi) • ξ)) := by
    unfold G
    rw [integral_mul_const, integral_phase, mul_comm _ (F ξ), mul_assoc]
  refine ⟨hG.integral_prod_left.congr (ae_of_all _ he), ?_⟩
  have hinv := f.continuous.fourierInv_fourier_eq f.integrable hF
  calc
    _ = ∫ z : E m × E m, ∫ ξ, G ξ z ∂volume ∂ν.prod μ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have h := congrFun hinv (z.1 - z.2)
      rw [Real.fourierInv_eq'] at h
      exact h.symm
    _ = ∫ ξ, ∫ z, G ξ z ∂ν.prod μ := (integral_integral_swap hG).symm
    _ = _ := integral_congr_ae (ae_of_all _ he)

/-- Absolute integrability of the Fourier integrand for the smoothed pairing. -/
theorem integrable_smooth_fourier (hs : SmoothProbDensity m ψ) (n : ℕ) :
    Integrable (fun ξ : E m => 𝓕 (fun u : E m => (dilate m ψ (side n) u : ℂ)) ξ *
      charFun ν ((2 * Real.pi) • ξ) * star (charFun μ ((2 * Real.pi) • ξ))) :=
  (schwartz_pair μ ν (smoothKernel hs n)).1

/-- Fourier inversion for the smoothed pairing with the test measure in the first slot
of the product measure. -/
theorem smooth_fourier (hs : SmoothProbDensity m ψ) (n : ℕ) :
    ((smoothPair μ ν ψ n).toReal : ℂ) =
      ∫ ξ : E m, 𝓕 (fun u : E m => (dilate m ψ (side n) u : ℂ)) ξ *
        charFun ν ((2 * Real.pi) • ξ) * star (charFun μ ((2 * Real.pi) • ξ)) := by
  have hr := side_pos n
  have hnn (u : E m) : 0 ≤ dilate m ψ (side n) u :=
    mul_nonneg (by positivity) (hs.2.2.1 _)
  rw [smoothPair_eq μ ν hs n, ENNReal.toReal_ofReal (integral_nonneg fun _ => hnn _),
    ← integral_complex_ofReal]
  exact (schwartz_pair μ ν (smoothKernel hs n)).2

end NullSections
