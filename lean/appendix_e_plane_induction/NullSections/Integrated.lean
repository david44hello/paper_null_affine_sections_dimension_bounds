-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.BandSum
public import NullSections.FlagFull

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- Integrate pointwise estimates on the absolute differences of two
nonnegative pairings, keeping the frequency sum outside the integral. -/
theorem integrate_differences {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : Ω → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hf' : (∫⁻ x, f x ∂μ) ≠ ∞) (hg' : (∫⁻ x, g x ∂μ) ≠ ∞)
    (w : ℕ → ℝ) (a : ℕ → Ω → ℝ≥0∞) (ha : ∀ i, Measurable (a i))
    (hd : ∀ x, ENNReal.ofReal |(f x).toReal - (g x).toReal| ≤
      ∑' i, ENNReal.ofReal (w i) * a i x) :
    ENNReal.ofReal |(∫⁻ x, f x ∂μ).toReal - (∫⁻ x, g x ∂μ).toReal| ≤
      ∑' i, ENNReal.ofReal (w i) * ∫⁻ x, a i x ∂μ := by
  have hi := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hf'
  have hj := integrable_toReal_of_lintegral_ne_top hg.aemeasurable hg'
  rw [← integral_toReal hf.aemeasurable (ae_lt_top hf hf'),
    ← integral_toReal hg.aemeasurable (ae_lt_top hg hg'), ← integral_sub hi hj]
  calc
    _ ≤ ENNReal.ofReal (∫ x, |(f x).toReal-(g x).toReal| ∂μ) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := μ) (fun x => (f x).toReal-(g x).toReal)
    _ = ∫⁻ x, ENNReal.ofReal |(f x).toReal-(g x).toReal| ∂μ :=
      ofReal_integral_eq_lintegral_ofReal (hi.sub hj).abs (ae_of_all _ fun _ => abs_nonneg _)
    _ ≤ ∫⁻ x, ∑' i, ENNReal.ofReal (w i) * a i x ∂μ := lintegral_mono hd
    _ = _ := by
      rw [lintegral_tsum (μ := μ) (f := fun i x => ENNReal.ofReal (w i) * a i x)
        (fun i => (measurable_const.mul (ha i)).aemeasurable)]
      exact tsum_congr fun i => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The flag pairing is finite at every truncation height and level. -/
theorem flag_pair_finite {k m q : ℕ} {P : Chart k m} {T : FlagLaws k m q}
    {hq : q ≤ k} (ht : Truncations P hq T) {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ)
    (M n : ℕ) : flagPair P T ψ M n ≠ ∞ := by
  refine ne_top_of_le_ne_top (pairing_domination P ψ hs n).1 ?_
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (flag_pair_full ht hs n)
  filter_upwards [eventually_ge_atTop M] with L hL
  refine lintegral_mono_ae ?_
  filter_upwards [ht.monotone] with ω hω
  exact lintegral_mono' (hω hL) le_rfl

/-- If the shell integrals decay like a power of the shell side, the integrated pairings at
consecutive levels differ by at most a power of the side, uniformly in M. -/
theorem integrated_modulus {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ → ℕ → Ω → ℝ≥0∞) (a : ℕ → ℕ → Ω → ℝ≥0∞)
    (hf : ∀ M n, Measurable (f M n)) (ha : ∀ M i, Measurable (a M i))
    (hf' : ∀ M n, (∫⁻ x, f M n x ∂μ) ≠ ∞)
    {g C D : ℝ} (hg : 0 < g) (hC : 0 < C) (hD : 0 < D)
    (henergy : ∀ M i, (∫⁻ x, a M i x ∂μ) ≤ ENNReal.ofReal (C * side i^g))
    (hd : ∀ M n x, ENNReal.ofReal |(f M (n+1) x).toReal - (f M n x).toReal| ≤
      ∑' i, ENNReal.ofReal (D*taper n i) * a M i x) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ M n : ℕ,
      |(∫⁻ x, f M (n+1) x ∂μ).toReal - (∫⁻ x, f M n x ∂μ).toReal| ≤ K * side n ^ c := by
  obtain ⟨c,K,hc,hK,hb⟩ := sum_taper hg (D*C) (by positivity)
  refine ⟨c,K,hc,hK,fun M n => ?_⟩
  have hn := side_pos n
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ K*side n^c)).mp
  refine (integrate_differences _ _ (hf M _) (hf M _) (hf' M _) (hf' M _)
    (fun i => D*taper n i) _ (ha M) (hd M n)).trans (le_trans ?_ (hb n))
  apply tsum_le_tsum
  intro i
  refine (mul_le_mul_of_nonneg_left (henergy M i) zero_le).trans_eq ?_
  have ht : 0 ≤ taper n i := by unfold taper; positivity
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end NullSections
