-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Tube
public import NullSections.SingTransfer
public import NullSections.DeepParams

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.Tube

/-! ### From sampled line integrals to first moments on flags

The two projections of the same experiment have different roles. The law of
`q` permits the use of the tube estimate. The law of `π` identifies its output
moment with the invariant moment required for the closed-ball transfer.
-/

variable {A Ω Y : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : ℕ}

/-- The amplitude hypotheses in `WaveKakeya.output_power_moment`. The
reproduction constant `R` is independent of the constant in the ball bounds. -/
structure BandBounds (μ : Measure A) (N : ℕ) (B L R H t M s D : ℝ)
    (F : A → E p → ℝ≥0∞) : Prop where
  measurable : Measurable (Function.uncurry F)
  lsc : ∀ a, LowerSemicontinuous (F a)
  size : ∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal (B * M)
  energy : (∫⁻ a, ∫⁻ x, F a x ^ 2 ∂volume ∂μ) ≤ ENNReal.ofReal (L * t ^ (s - p))
  reproduced : ∀ᵐ a ∂μ, Reproduced t R (F a)
  tail : ∀ᵐ a ∂μ, ∀ x : E p, (N : ℝ) < ‖x‖ →
    F a x ≤ ENNReal.ofReal (H * t ^ D * (1 + ‖x‖ ^ 2)⁻¹)

/-- A finite bound on the sampled lower integral gives both integrability
and the real moment inequality on the output space. -/
theorem real_moment_of_sampled_bound {ν : Measure Ω} {ξ : Measure Y} {π : Ω → Y}
    (hπ : Measurable π) (hlaw : ν.map π = ξ) {S : Y → ℝ}
    (hS : Measurable S) (hS₀ : ∀ y, 0 ≤ S y) {U : ℝ} (hU : 0 ≤ U)
    (h : (∫⁻ z, ENNReal.ofReal (S (π z)) ^ p ∂ν) ≤ ENNReal.ofReal U) :
    Integrable (fun y ↦ S y ^ (p : ℝ)) ξ ∧ (∫ y, S y ^ (p : ℝ) ∂ξ) ≤ U := by
  have hpow : Measurable fun y ↦ S y ^ (p : ℝ) := hS.pow_const _
  have hnonneg : ∀ᵐ y ∂ξ, 0 ≤ S y ^ (p : ℝ) :=
    ae_of_all _ fun y ↦ Real.rpow_nonneg (hS₀ y) _
  have hbound : (∫⁻ y, ENNReal.ofReal (S y ^ (p : ℝ)) ∂ξ) ≤ ENNReal.ofReal U := by
    rw [← hlaw, lintegral_map hpow.ennreal_ofReal hπ]
    simp_rw [Real.rpow_natCast, ENNReal.ofReal_pow (hS₀ _)]
    exact h
  have hint := (lintegral_ofReal_ne_top_iff_integrable hpow.aestronglyMeasurable
    hnonneg).mp (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hU).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint hnonneg]

/-- The invariant power estimate, uniform in the scale, height, band and
sampling experiment. The exponent of `M` is now real as in the transfer. -/
theorem WaveKakeya.output_real_power_moment (wave : WaveKakeya p) (hp : 2 ≤ p)
    {ε B L R H : ℝ} (hε : 0 < ε) (hB : 0 < B) (hL : 0 < L)
    (hR : 0 < R) (hH : 0 ≤ H) (N : ℕ) (μ : Measure A) [IsProbabilityMeasure μ] :
    ∃ K : ℝ, 0 < K ∧ ∀ t M s D : ℝ, 0 < t → t ≤ 1 → 1 ≤ M → s - p - ε ≤ D * p →
      ∀ F : A → E p → ℝ≥0∞, BandBounds μ N B L R H t M s D F →
      ∀ (ν : Measure Ω) (q : Ω → A × Direction p), Measurable q →
        ν.map q = μ.prod (uniform p) →
      ∀ (ξ : Measure Y) (π : Ω → Y), Measurable π → ν.map π = ξ →
      ∀ S : Y → ℝ, Measurable S → (∀ y, 0 ≤ S y) →
        (∀ᵐ z ∂ν, ENNReal.ofReal (S (π z)) ≤ lineMaximal (F (q z).1) (q z).2) →
        Integrable (fun y ↦ S y ^ (p : ℝ)) ξ ∧
        (∫ y, S y ^ (p : ℝ) ∂ξ) ≤ K * M ^ ((p : ℝ) - 2) * t ^ (s - p - ε) := by
  obtain ⟨K, hK, h⟩ := wave.output_power_moment (Ω := Ω) hp hε hB hL hR hH N μ
  refine ⟨K, hK, fun t M s D ht ht₁ hM hD F hF ν q hq hqμ ξ π hπ hπξ S hS hS₀ hdom ↦ ?_⟩
  have hM₀ := zero_le_one.trans hM
  refine real_moment_of_sampled_bound hπ hπξ hS hS₀ (by positivity) ?_
  have hpow : M ^ ((p : ℝ) - 2) = M ^ (p - 2) := by
    rw [← Real.rpow_natCast M (p - 2), Nat.cast_sub hp, Nat.cast_ofNat]
  rw [hpow]
  exact h t M s D ht ht₁ hM hD F hF.measurable hF.lsc hF.size hF.energy hF.reproduced
    hF.tail ν q hq hqμ (fun z ↦ ENNReal.ofReal (S (π z))) hdom

/-- Direct Hölder estimate for the invariant law (zero directional loss).
The sampling identities force unit mass. No ball or rotation estimate is
needed, and the exponent has no cutoff at the averaging parameter. -/
theorem WaveKakeya.invariant_first_moment_decay (wave : WaveKakeya p) (hp : 2 ≤ p)
    {s ε B L R H : ℝ} (hε : 0 < ε) (hgap : 0 < s - p - ε)
    (hB : 0 < B) (hL : 0 < L) (hR : 0 < R) (hH : 0 ≤ H)
    (N : ℕ) (μ : Measure A) [IsProbabilityMeasure μ] :
    0 < (s - p - ε) / p ∧
    ∃ K : ℝ, 0 < K ∧ ∀ t M D : ℝ, 0 < t → t ≤ 1 → 1 ≤ M → s - p - ε ≤ D * p →
      ∀ F : A → E p → ℝ≥0∞, BandBounds μ N B L R H t M s D F →
      ∀ (ν : Measure Ω) (q : Ω → A × Direction p), Measurable q →
        ν.map q = μ.prod (uniform p) →
      ∀ (ξ : Measure Y) (π : Ω → Y), Measurable π → ν.map π = ξ →
      ∀ S : Y → ℝ, Measurable S → (∀ y, 0 ≤ S y) →
        (∀ᵐ z ∂ν, ENNReal.ofReal (S (π z)) ≤ lineMaximal (F (q z).1) (q z).2) →
        Integrable S ξ ∧ (∫ y, S y ∂ξ) ≤ K * M * t ^ ((s - p - ε) / p) := by
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hp₀ := zero_lt_one.trans_le hp₁
  obtain ⟨K, hK, h⟩ := wave.output_real_power_moment (Ω := Ω) (Y := Y)
    hp hε hB hL hR hH N μ
  refine ⟨div_pos hgap hp₀, K ^ (1 / (p : ℝ)), by positivity, ?_⟩
  intro t M D ht ht₁ hM hD F hF ν q hq hqμ ξ π hπ hπξ S hS hS₀ hdom
  have := uniform_isProbabilityMeasure (p := p) (by omega)
  have hξ : IsProbabilityMeasure ξ := by
    rw [← hπξ, Measure.isProbabilityMeasure_map_iff hπ.aemeasurable,
      ← Measure.isProbabilityMeasure_map_iff (μ := ν) hq.aemeasurable, hqμ]
    infer_instance
  obtain ⟨hint, hmoment⟩ := h t M s D ht ht₁ hM hD F hF ν q hq hqμ ξ π hπ hπξ S hS hS₀ hdom
  have hM₀ := zero_le_one.trans hM
  have hbound : (∫ y, S y ^ (p : ℝ) ∂ξ) ≤ K * (M * t ^ ((s - p - ε) / p)) ^ (p : ℝ) := by
    rw [Real.mul_rpow hM₀ (by positivity), ← Real.rpow_mul ht.le,
      div_mul_cancel₀ _ hp₀.ne', ← mul_assoc]
    have hpow : M ^ ((p : ℝ) - 2) ≤ M ^ (p : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    exact hmoment.trans (by gcongr)
  simpa only [measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one, mul_assoc] using
    integral_le_of_rpow_moment hp₁ hK.le (by positivity) hS hS₀ hint hbound

open ProbabilityTheory

variable {W X : Type*} [MeasurableSpace W] [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The first-moment coefficient in terms of the tube moment constant `K`
and the total mass `b` of the singular joint law. -/
def singularFirstConstant (p c C K b : ℝ) : ℝ :=
  (2 ^ p * (C / c * K + C ^ p * b)) ^ (1 / p) * b ^ (1 - 1 / p)

/-- Singular first moment from the wave estimate. The tube constant is
chosen before the kernels and the sampled family. The only dependence of
the displayed coefficient on the joint laws is through the singular mass. -/
theorem WaveKakeya.singular_first_moment_decay (wave : WaveKakeya p) (hp : 2 ≤ p)
    {s ε lam θ c C B L R H : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hgap : 0 < s - p - ε - (1 + lam) * θ) (hc : 0 < c) (hC : 0 ≤ C)
    (hB : 0 < B) (hL : 0 < L) (hR : 0 < R) (hH : 0 ≤ H)
    (N : ℕ) (μ : Measure A) [IsProbabilityMeasure μ] :
    0 < singularKappa s p ε lam θ ∧
    ∃ K : ℝ, 0 < K ∧
      ∀ (ω : Measure W) [IsFiniteMeasure ω] (α β : Kernel W X)
        [IsFiniteKernel α] [IsFiniteKernel β] (t M D d : ℝ),
        0 < t → t ≤ 1 → 1 ≤ M → s - p - ε ≤ D * p →
      ∀ F : A → E p → ℝ≥0∞, BandBounds μ N B L R H t M s D F →
      ∀ (ν : Measure Ω) (q : Ω → A × Direction p), Measurable q →
        ν.map q = μ.prod (uniform p) →
      ∀ π : Ω → W × X, Measurable π → ν.map π = ω ⊗ₘ α →
      ∀ S : W × X → ℝ, Measurable S → (∀ y, 0 ≤ S y) →
        (∀ᵐ z ∂ν, ENNReal.ofReal (S (π z)) ≤ lineMaximal (F (q z).1) (q z).2) →
        (∀ᵐ w ∂ω, ∀ x y, |S (w, x) - S (w, y)| ≤ C * M / t * dist x y) →
        (∀ᵐ w ∂ω, ∀ x, ENNReal.ofReal (c * (t ^ (1 + lam)) ^ d) ≤
          α w (Metric.closedBall x (t ^ (1 + lam)))) →
        (∀ᵐ w ∂ω, BallBoundAt (β w) (d - θ) C (t ^ (1 + lam))) →
        Integrable S (ω ⊗ₘ β) ∧
        (∫ y, S y ∂(ω ⊗ₘ β)) ≤ singularFirstConstant p c C K ((ω ⊗ₘ β) univ).toReal *
          M * t ^ singularKappa s p ε lam θ := by
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  obtain ⟨K, hK, h⟩ := wave.output_real_power_moment (Ω := Ω) (Y := W × X)
    hp hε hB hL hR hH N μ
  refine ⟨singularKappa_pos (zero_lt_one.trans_le hp₁) hlam hgap, K, hK, ?_⟩
  intro ω _ α β _ _ t M D d ht ht₁ hM hD F hF ν q hq hqμ π hπ hπα S hS hS₀ hdom hrot hα hβ
  obtain ⟨hint, hmoment⟩ :=
    h t M s D ht ht₁ hM hD F hF ν q hq hqμ (ω ⊗ₘ α) π hπ hπα S hS hS₀ hdom
  rw [mul_assoc (singularFirstConstant _ _ _ _ _)]
  exact (singular_first_moment_decay_kernel hp₁ hlam hgap ht ht₁ hc hC hK.le hM
    hS hS₀ hrot hα hβ hint hmoment).2

/-- For the parameters used in the deep-band sum, the decay exponent is
exactly `P.kappa`. Fixing the singular law gives one positive constant for
all scales, heights, invariant kernels, amplitudes and sampled outputs. -/
theorem WaveKakeya.deep_first_moment_decay {m k : ℕ} {s z θ : ℝ}
    (wave : WaveKakeya (m + 1)) (hm : 1 ≤ m) (P : DeepParams m k s z θ)
    {c C B L R H : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hB : 0 < B) (hL : 0 < L) (hR : 0 < R) (hH : 0 ≤ H)
    (N : ℕ) (μ : Measure A) [IsProbabilityMeasure μ]
    (ω : Measure W) [IsFiniteMeasure ω] (β : Kernel W X) [IsFiniteKernel β] :
    0 < P.kappa ∧
    ∃ K : ℝ, 0 < K ∧
      ∀ (α : Kernel W X) [IsFiniteKernel α] (t M D d : ℝ),
        0 < t → t ≤ 1 → 1 ≤ M → s - ((m : ℝ) + 1) - P.ε ≤ D * (m + 1 : ℝ) →
      ∀ F : A → E (m + 1) → ℝ≥0∞, BandBounds μ N B L R H t M s D F →
      ∀ (ν : Measure Ω) (q : Ω → A × Direction (m + 1)), Measurable q →
        ν.map q = μ.prod (uniform (m + 1)) →
      ∀ π : Ω → W × X, Measurable π → ν.map π = ω ⊗ₘ α →
      ∀ S : W × X → ℝ, Measurable S → (∀ y, 0 ≤ S y) →
        (∀ᵐ u ∂ν, ENNReal.ofReal (S (π u)) ≤ lineMaximal (F (q u).1) (q u).2) →
        (∀ᵐ w ∂ω, ∀ x y, |S (w, x) - S (w, y)| ≤ C * M / t * dist x y) →
        (∀ᵐ w ∂ω, ∀ x, ENNReal.ofReal (c * (t ^ (1 + P.lam)) ^ d) ≤
          α w (Metric.closedBall x (t ^ (1 + P.lam)))) →
        (∀ᵐ w ∂ω, BallBoundAt (β w) (d - θ) C (t ^ (1 + P.lam))) →
        Integrable S (ω ⊗ₘ β) ∧ (∫ y, S y ∂(ω ⊗ₘ β)) ≤ K * M * t ^ P.kappa := by
  have hgap : 0 < s - ((m + 1 : ℕ) : ℝ) - P.ε - (1 + P.lam) * θ := by
    simpa only [Nat.cast_add, Nat.cast_one] using P.gap
  obtain ⟨_, K, _, h⟩ := wave.singular_first_moment_decay (Ω := Ω) (W := W) (X := X)
    (by omega) P.eps_pos P.lam_pos hgap hc hC hB hL hR hH N μ
  let K' := singularFirstConstant (m + 1 : ℝ) c C K ((ω ⊗ₘ β) univ).toReal
  refine ⟨P.kappa_pos, max 1 K', zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro α _ t M D d ht ht₁ hM hD F hF ν q hq hqμ π hπ hπα S hS hS₀ hdom hrot hα hβ
  obtain ⟨hint, hfirst⟩ := h ω α β t M D d ht ht₁ hM
    (by simpa only [Nat.cast_add, Nat.cast_one] using hD)
    F hF ν q hq hqμ π hπ hπα S hS hS₀ hdom hrot hα hβ
  simp only [Nat.cast_add, Nat.cast_one] at hfirst
  refine ⟨hint, hfirst.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 K') (zero_le_one.trans hM)) (by positivity)

end NullSections.Tube
