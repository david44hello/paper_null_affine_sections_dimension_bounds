-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.DirectBand
public import NullSections.SingularZero

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

namespace FlagShear

open Plan
variable {k m q j l : ℕ} {B s θ z M R K : ℝ} {P : Chart k m}
attribute [local instance] matrixLaw_isFinite

/-- Cauchy–Schwarz on the plan law cancels the frequency volume factor
against the first m powers of the square estimate. -/
private theorem direct_band_lintegral {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {ν : X → Measure (E m)} {n : ℕ} {Z α : ℝ}
    (hν : ∀ x, IsFiniteMeasure (ν x)) (hZ : 0 ≤ Z)
    (ha : Measurable (fun x ↦ amplitudeSquare (ν x) n))
    (hsq : (∫⁻ x, ENNReal.ofReal (amplitudeSquare (ν x) n) ∂μ) ≤
      ENNReal.ofReal (Z * side n ^ ((m:ℝ)+2*α))) :
    (∫⁻ x, ENNReal.ofReal (bandSize (ν x) n) ∂μ) ≤
      ENNReal.ofReal (fourierBandConst m 2 * √(Z * μ.real univ) * side n ^ α) := by
  have ht := side_pos n
  have hg : (∫⁻ _ : X, ENNReal.ofReal (side n ^ (-(m:ℝ))) ∂μ) ≤
      ENNReal.ofReal (side n ^ (-(m:ℝ)) * μ.real univ) * 1 := by
    rw [lintegral_const, mul_one, ENNReal.ofReal_mul (by positivity), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h := dop_cauchy ha measurable_const (fun _ ↦ amplitudeSquare_nonneg _ _)
    (fun _ ↦ Real.rpow_nonneg ht.le (-(m:ℝ))) (fourierBandConst_nonneg m 2)
    (show 0 ≤ Z * side n ^ ((m:ℝ)+2*α) by positivity) (by positivity)
    (hsq.trans_eq (mul_one _).symm) hg
  have he : Z * side n ^ ((m:ℝ)+2*α) * (side n ^ (-(m:ℝ)) * μ.real univ) =
      Z * μ.real univ * (side n ^ α)^2 := by
    rw [mul_comm _ (μ.real univ), mul_mul_mul_comm, ← Real.rpow_add ht,
      show (m:ℝ)+2*α + -(m:ℝ) = α+α by ring, Real.rpow_add ht, sq]
  rw [he, mul_one, Real.sqrt_mul (mul_nonneg hZ measureReal_nonneg),
    Real.sqrt_sq (by positivity), ← mul_assoc] at h
  refine le_trans (lintegral_mono fun x ↦ ?_) h
  exact ENNReal.ofReal_le_ofReal (@amplitude_bounds m (ν x) (hν x) n).1

/-- In the range where the singular square gain pays for the full frequency
volume, the fine first moment follows directly from the cap estimate. -/
theorem direct_fine (c : Component P q B θ)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q) (hB : 0 < B) (hM : 0 < M)
    (p : DeepParams m q s z θ) (hl : (s-(m+(q:ℝ)))/2 < (l:ℝ)) (hR : 1 ≤ R) (hK : 0 ≤ K)
    (hgap : 2*p.kappa ≤ s - 2*m - θ) :
    FineOn c j s M R K l p.kappa := by
  have hD : 0 < B+(q:ℝ) := by positivity
  -- Choosing s for the remainder gives both terms the same exponent.
  obtain ⟨lam,hlam,hθ,N,hN,hs⟩ := c.parameters s
  obtain ⟨X,hX,hsing⟩ := singular_output_square_le k m q (B+q) c.E c.L M R hlam hθ hN hs
  let T := lineBudget k m q l s M (B+q) R K
  obtain ⟨ht,_,_,het⟩ := lineBudget_bounds k m q l s M hD.le hR K
  have hT : 0 ≤ T := zero_le_one.trans ht
  let Z := X * (T+1)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  let C := fourierBandConst m 2 * √(Z * c.plan.law.real univ)
  have hC : 0 ≤ C := mul_nonneg (fourierBandConst_nonneg _ _) (Real.sqrt_nonneg _)
  refine ⟨M*C, mul_nonneg hM.le hC, ?_⟩
  intro Q e H J n hv hsub hmass hH hn hprof
  let a := c.rebase e
  let f := fullEnv Q q l
  have hf := measurable_fullEnv Q q l
  have hf₀ := fullEnv_nonneg (q := q) Q l
  have hp := zero_lt_one.trans_le hH
  have hn' := side_pos n
  have hfin := center_fourier_ae hk (show 1 ≤ m+q by omega) hD hv hM.le p.dim_lt_s
  have he := hprof.cap_square p.dim_lt_s hfin hp l n (ShearFourier.radius m q)
  have hw := recordSquare_le Q q hK p.dim_lt_s l J n hl
  have hcap := he.trans (ENNReal.ofReal_le_ofReal
    (hw.trans (mul_le_mul_of_nonneg_right het (by positivity))))
  have hsquare := hsing c.ν c.balls (Q := Q) (a := a) c.law hv hsub hmass hn hp hf hf₀
    (show 0 ≤ T * side n ^ (s-(m+(q:ℝ))) by positivity) hcap
  have hsq : (∫⁻ t, ENNReal.ofReal (amplitudeSquare (output Q H f t) n) ∂a.law) ≤
      ENNReal.ofReal (Z * side n ^ ((m:ℝ)+2*p.kappa)) := by
    refine hsquare.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_left_comm (side n ^ ((q:ℝ)-θ)) T, ← Real.rpow_add hn',
      show (q:ℝ)-θ+(s-(m+(q:ℝ))) = s-θ-m by ring, ← add_one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hn' (side_le_one n) (by linarith)) hZ
  have hout (t : Params k m q) : IsFiniteMeasure (output Q H f t) := by
    rw [output_eq]
    have : IsFiniteMeasure (clippedCenter Q H f (center t)) := clippedCenter_finite Q hp hf₀ _
    infer_instance
  have hfirst := direct_band_lintegral a.law hout hZ (measurable_amplitudeSquare Q H hf n) hsq
  have hg := (measurable_bandSize (measurable_output_charFun Q H hf) n).ennreal_ofReal
  refine (a.sample_lintegral_le hv hg).trans ((mul_le_mul_right hfirst _).trans ?_)
  rw [← ENNReal.ofReal_mul hM.le]
  apply ENNReal.ofReal_le_ofReal
  change M * (C * side n ^ p.kappa) ≤ M*C * (H * side n ^ p.kappa)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hH) (mul_nonneg hM.le hC)

end FlagShear

end NullSections
