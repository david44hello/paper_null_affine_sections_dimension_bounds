-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.BoxTransfer

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory
namespace BoxTransfer
variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private theorem real_moment_of_lintegral_transfer {Y : Type*} [MeasurableSpace Y]
    {μ ν : Measure Y} [IsFiniteMeasure ν] {F : Y → ℝ} {p V U E : ℝ}
    (hp : 0 ≤ p) (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hV : 0 < V) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hint : Integrable (fun x ↦ F x ^ p) μ)
    (h : (∫⁻ x, ENNReal.ofReal (F x) ^ p ∂ν) ≤ 2 ^ p *
      (ENNReal.ofReal U / ENNReal.ofReal V * (∫⁻ y, ENNReal.ofReal (F y) ^ p ∂μ) +
       ENNReal.ofReal E ^ p * ν univ)) :
    Integrable (fun x ↦ F x ^ p) ν ∧
    (∫ x, F x ^ p ∂ν) ≤
      2 ^ p * (U / V * (∫ y, F y ^ p ∂μ) + E ^ p * (ν univ).toReal) := by
  have hpow (x : Y) : 0 ≤ F x ^ p := Real.rpow_nonneg (hF0 x) _
  have hI : 0 ≤ ∫ y, F y ^ p ∂μ := integral_nonneg hpow
  have hbound : (∫⁻ x, ENNReal.ofReal (F x ^ p) ∂ν) ≤
      ENNReal.ofReal (2 ^ p * (U / V * (∫ y, F y ^ p ∂μ) + E ^ p * (ν univ).toReal)) := by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hV,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpow),
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hE hp,
      ENNReal.ofReal_toReal (measure_ne_top ν univ)]
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (hF0 _) hp]
    exact h
  have hνint : Integrable (fun x ↦ F x ^ p) ν :=
    (lintegral_ofReal_ne_top_iff_integrable (hF.pow_const p).aestronglyMeasurable
      (ae_of_all _ hpow)).mp (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hνint, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hνint (ae_of_all _ hpow)]

private lemma singular_scale_factors (p lam d θ c : ℝ) {t C M : ℝ}
    (ht : 0 < t) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    C * t ^ ((1 + lam) * (d - θ)) / (c * t ^ ((1 + lam) * d)) =
      C / c * t ^ (-((1 + lam) * θ)) ∧
    (C * M * t ^ lam) ^ p = (C * M) ^ p * t ^ (p * lam) := by
  constructor
  · rw [mul_div_mul_comm, ← Real.rpow_sub ht]
    ring_nf
  · rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le, mul_comm lam p]

theorem singular_moment_transfer_kernel {W : Type*} [MeasurableSpace W]
    {ω : Measure W} [IsFiniteMeasure ω] {α β : Kernel W X} [IsFiniteKernel α] [IsFiniteKernel β]
    {F : W × X → ℝ} {p t lam d θ c C M : ℝ}
    (hp : 0 ≤ p) (ht : 0 < t) (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hα : ∀ᵐ w ∂ω, ∀ᵐ x ∂β w, ENNReal.ofReal (c * t ^ ((1 + lam) * d)) ≤
      α w (Metric.closedBall x (t ^ (1 + lam))))
    (hβ : ∀ᵐ w ∂ω, ∀ y, β w (Metric.closedBall y (t ^ (1 + lam))) ≤
      ENNReal.ofReal (C * t ^ ((1 + lam) * (d - θ))))
    (hloc : ∀ᵐ w ∂ω, ∀ x, ∀ y ∈ Metric.closedBall x (t ^ (1 + lam)),
      F (w, x) ≤ F (w, y) + C * M * t ^ lam)
    (hint : Integrable (fun z ↦ F z ^ p) (ω ⊗ₘ α)) :
    Integrable (fun z ↦ F z ^ p) (ω ⊗ₘ β) ∧
    (∫ z, F z ^ p ∂(ω ⊗ₘ β)) ≤ 2 ^ p *
      (C / c * t ^ (-((1 + lam) * θ)) * (∫ z, F z ^ p ∂(ω ⊗ₘ α)) +
        (C * M) ^ p * t ^ (p * lam) * ((ω ⊗ₘ β) univ).toReal) := by
  obtain ⟨hratio, herr⟩ := singular_scale_factors p lam d θ c ht hC hM
  rw [← hratio, ← herr]
  refine real_moment_of_lintegral_transfer hp hF hF0 (by positivity) (by positivity)
    (by positivity) hint ?_
  refine lintegral_rpow_le_of_closedBall_ae_kernel hp hF.ennreal_ofReal (by positivity) hα hβ ?_
  filter_upwards [hloc] with w hw
  exact fun x y hy ↦ (ENNReal.ofReal_le_ofReal (hw x y hy)).trans ENNReal.ofReal_add_le

theorem singular_moment_exponents {s p ε lam θ t c C A M I J N : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hC : 0 ≤ C)
    (hI : I ≤ A * M ^ p * t ^ (s - p - ε))
    (hJ : J ≤ 2 ^ p * (C / c * t ^ (-((1 + lam) * θ)) * I +
      (C * M) ^ p * t ^ (p * lam) * N)) :
    J ≤ 2 ^ p * (C / c * A * M ^ p * t ^ (s - p - ε - (1 + lam) * θ) +
      (C * M) ^ p * t ^ (p * lam) * N) := by
  refine hJ.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity))
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg (s - p - ε), Real.rpow_add ht]
  ring

/-- Transfer with the full power of the height already charged. -/
theorem singular_moment_le_kappa {s p ε lam θ t c C A M I J N : ℝ}
    (hp : 0 < p) (ht : 0 < t) (ht1 : t ≤ 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : 1 ≤ M) (hN : 0 ≤ N)
    (hI : I ≤ A * M ^ p * t ^ (s - p - ε))
    (hJ : J ≤ 2 ^ p * (C / c * t ^ (-((1 + lam) * θ)) * I +
      (C * M) ^ p * t ^ (p * lam) * N)) :
    J ≤ 2 ^ p * (C / c * A + C ^ p * N) * (M * t ^ singularKappa s p ε lam θ) ^ p := by
  let κ := singularKappa s p ε lam θ
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hκ : κ * p ≤ s - p - ε - (1 + lam) * θ :=
    (le_div_iff₀ hp).mp (min_le_left _ _)
  have hκ' : κ * p ≤ p * lam := by
    rw [mul_comm p lam]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
  have htκ := Real.rpow_le_rpow_of_exponent_ge ht ht1 hκ
  have htκ' := Real.rpow_le_rpow_of_exponent_ge ht ht1 hκ'
  calc
    J ≤ _ := singular_moment_exponents ht hc hC hI hJ
    _ ≤ 2 ^ p * (C / c * A * M ^ p * t ^ (κ * p) +
        (C * M) ^ p * t ^ (κ * p) * N) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow hC hM0, Real.mul_rpow hM0 (by positivity), ← Real.rpow_mul ht.le]
      dsimp [κ]
      ring

theorem singular_first_moment_decay_kernel {W : Type*} [MeasurableSpace W]
    {ω : Measure W} [IsFiniteMeasure ω] {α β : Kernel W X} [IsFiniteKernel α] [IsFiniteKernel β]
    {F : W × X → ℝ} {s p ε lam θ t d c C A M : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) (hgap : 0 < s - p - ε - (1 + lam) * θ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : 1 ≤ M)
    (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hrot : ∀ᵐ w ∂ω, ∀ x y, |F (w, x) - F (w, y)| ≤ C * M / t * dist x y)
    (hα : ∀ᵐ w ∂ω, ∀ᵐ x ∂β w, ENNReal.ofReal (c * (t ^ (1 + lam)) ^ d) ≤
      α w (Metric.closedBall x (t ^ (1 + lam))))
    (hβ : ∀ᵐ w ∂ω, BallBoundAt (β w) (d - θ) C (t ^ (1 + lam)))
    (hint : Integrable (fun z ↦ F z ^ p) (ω ⊗ₘ α))
    (hmoment : (∫ z, F z ^ p ∂(ω ⊗ₘ α)) ≤ A * M ^ p * t ^ (s - p - ε)) :
    0 < singularKappa s p ε lam θ ∧ Integrable F (ω ⊗ₘ β) ∧
    (∫ z, F z ∂(ω ⊗ₘ β)) ≤
      (2 ^ p * (C / c * A + C ^ p * ((ω ⊗ₘ β) univ).toReal)) ^ (1 / p) *
      ((ω ⊗ₘ β) univ).toReal ^ (1 - 1 / p) * (M * t ^ singularKappa s p ε lam θ) := by
  have hp0 := zero_lt_one.trans_le hp
  have hM0 := zero_le_one.trans hM
  unfold BallBoundAt at hβ
  simp_rw [← Real.rpow_mul ht.le] at hα hβ
  have hloc : ∀ᵐ w ∂ω, ∀ x, ∀ y ∈ Metric.closedBall x (t ^ (1 + lam)),
      F (w, x) ≤ F (w, y) + C * M * t ^ lam := by
    filter_upwards [hrot] with w hw
    exact singular_local_bound_of_rotation (F := fun x ↦ F (w, x)) ht hC hM0 hw lam
  obtain ⟨hβint, htransfer⟩ :=
    singular_moment_transfer_kernel hp0.le ht hc hC hM0 hF hF0 hα hβ hloc hint
  have hdecay := singular_moment_le_kappa hp0 ht ht1 hc hC hA hM ENNReal.toReal_nonneg
    hmoment htransfer
  exact ⟨singularKappa_pos hp0 hlam hgap,
    integral_le_of_rpow_moment hp (by positivity) (by positivity) hF hF0 hβint hdecay⟩

end BoxTransfer

end NullSections
