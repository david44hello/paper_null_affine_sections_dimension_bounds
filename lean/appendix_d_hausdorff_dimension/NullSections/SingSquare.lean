-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GraphMoment
public import NullSections.GraphSlice
public import NullSections.ShearFourier
public import NullSections.GraphEnergy

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory

namespace FlagShear.Plan

attribute [local instance] matrixLaw_isFinite

variable {k m q : ℕ}

private theorem lintegral_tripleLaw {μ : Measure (Centers k m q)} [IsFiniteMeasure μ]
    {κ : Kernel (Centers k m q) (Mat q m)} [IsFiniteKernel κ]
    {g : Params k m q → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t, g t ∂tripleLaw μ κ) = ∫⁻ p, ∫⁻ U, g (p.1, p.2, U) ∂κ p ∂μ := by
  have hr : Measurable (fun w : Centers k m q × Mat q m ↦ (w.1.1, w.1.2, w.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  rw [tripleLaw, lintegral_map hg hr]
  exact Measure.lintegral_compProd (hg.comp hr)

private theorem norm_le_flagCoords (y : E m × E q) : ‖y‖ ≤ ‖flagCoords y‖ := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), flagCoords_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), flagCoords_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- Integrate a fiber bound with a constant error over the finite center law. -/
private theorem integrate_square {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g e : X → ℝ≥0∞} {K L x y W : ℝ}
    (hK : 0 < K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hW : 0 ≤ W)
    (he : (∫⁻ p, e p ∂μ) ≤ ENNReal.ofReal W)
    (hg : ∀ᵐ p ∂μ, g p ≤ ENNReal.ofReal (K * x) * e p + ENNReal.ofReal (K * y)) :
    ENNReal.ofReal L * (∫⁻ p, g p ∂μ) ≤
      ENNReal.ofReal (max 1 L * K * max 1 (μ.real univ) * (x * W + y)) := by
  have hL : 0 < max 1 L := zero_lt_one.trans_le (le_max_left _ _)
  have hV : 1 ≤ max 1 (μ.real univ) := le_max_left _ _
  have hm : μ univ ≤ ENNReal.ofReal (max 1 (μ.real univ)) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right 1 L))
    (lintegral_mono_ae hg)).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const]
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right he _) (mul_le_mul_right hm _)) _).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hK.le hx), ← ENNReal.ofReal_mul (mul_nonneg hK.le hy),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hL.le]
  apply ENNReal.ofReal_le_ofReal
  have hmain := le_mul_of_one_le_right (show 0 ≤ K * x * W by positivity) hV
  refine (mul_le_mul_of_nonneg_left (add_le_add hmain le_rfl) hL.le).trans_eq ?_
  ring

/-- High output bands for a graph plan dominated by a singular conditional law.
The constant is uniform over kernels with bound F, charts, envelopes and scales.
Only the two exponent inequalities are needed for the losses. -/
theorem singular_output_square_le (k m q : ℕ) (D F L M R : ℝ) {z θ θ₀ lam : ℝ}
    (hlam : 0 < lam) (hθ : (1 + lam) * θ₀ ≤ θ) {N : ℕ} (hN : 1 ≤ N)
    (hz : z - θ ≤ 2 * (N : ℝ) * lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : Kernel (Centers k m q) (Mat q m)) [IsFiniteKernel κ],
      (∀ᵐ p ∂centerLaw k m q D, κ p univ ≤ ENNReal.ofReal F ∧
        AllScaleBallBound (κ p) ((m : ℝ) * q - θ₀) F ∧ ∀ᵐ U ∂κ p, U ∈ matBox q m 1) →
      ∀ {j : ℕ} {s B : ℝ} {Q : Chart k m} {a : Plan Q.ξ q},
        a.law ≤ ENNReal.ofReal L • tripleLaw (centerLaw k m q D) κ →
        Q.Valid j s B M → Q.K ⊆ Metric.closedBall 0 R → Q.mass ≤ ENNReal.ofReal (M * M) →
        ∀ {n : ℕ}, 0 < n → ∀ {H : ℝ}, 0 < H → ∀ {f : Envelope k m q},
        Measurable (Function.uncurry f) → (∀ p y, 0 ≤ f p y) → ∀ {W : ℝ}, 0 ≤ W →
        (∫⁻ p, energyOn (region (m+q) (ShearFourier.radius m q) (side n))
          ((clippedCenter Q H f p).map flagCoords) ∂centerLaw k m q D) ≤ ENNReal.ofReal W →
        (∫⁻ t, ENNReal.ofReal (amplitudeSquare (output Q H f t) n) ∂a.law) ≤
          ENNReal.ofReal (C * (side n ^ ((q : ℝ) - θ) * W + side n ^ (z - θ - m))) := by
  obtain ⟨K, hK, hsing⟩ := ShearFourier.singular_annulus_le m q
    (centerRadius k m q (max 0 D) R) (M * M) F θ₀ hlam N hN
  refine ⟨max 1 L * K * max 1 ((centerLaw k m q D).real univ), by positivity, ?_⟩
  intro κ _ hκ j s B Q a ha hv hball hmass n hn H hH f hf hf₀ W hW he
  have ht := side_pos n
  have ht₁ := side_le_one n
  have hdom : centerLaw k m q D ≤ centerLaw k m q (max 0 D) :=
    Measure.prod_mono (matrixLaw_mono (le_max_right _ _)) (matrixLaw_mono (le_max_right _ _))
  have hsupp := ae_mono hdom (ae_clippedCenter_norm_le hv hball (le_max_left 0 D) hH hf₀)
  have hb : outputBand m n = region m 2 (side n) := by
    ext ξ
    simp [outputBand, region, hn.ne']
  let g := fun t ↦ ENNReal.ofReal (amplitudeSquare (output Q H f t) n)
  have hg : Measurable g := (measurable_amplitudeSquare Q H hf n).ennreal_ofReal
  refine (lintegral_mono' ha (le_refl g)).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_tripleLaw hg]
  refine integrate_square hK (by positivity) (by positivity) hW he ?_
  filter_upwards [hκ, hsupp] with p hp hη
  have : IsFiniteMeasure (clippedCenter Q H f p) := clippedCenter_finite Q hH hf₀ p
  have hm : clippedCenter Q H f p univ ≤ ENNReal.ofReal (M * M) := by
    refine (clippedCenter_le_projectFlag Q hH hf₀ p univ).trans ?_
    rw [Measure.map_apply (continuous_projectFlag _ _).measurable MeasurableSet.univ,
      preimage_univ, ← Q.mass_eq]
    exact hmass
  have h := hsing (clippedCenter Q H f p)
    (hη.mono fun y hy ↦ (norm_le_flagCoords y).trans hy) hm (κ p)
    (ae_iff.mp hp.2.2) hp.1 hp.2.1 (side n) ht ht₁
  refine le_trans ?_ (h.trans (add_le_add (mul_le_mul_left ?_ _) ?_))
  · refine lintegral_mono fun U ↦ ?_
    simp only [g, output_eq, center, Prod.mk.eta]
    have hband := amplitudeSquare_le ((clippedCenter Q H f p).map (project U)) n
    rw [hb] at hband
    exact hband
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (sub_le_sub le_rfl hθ)) hK.le)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (sub_le_sub hz le_rfl)) hK.le)

end FlagShear.Plan

end NullSections
