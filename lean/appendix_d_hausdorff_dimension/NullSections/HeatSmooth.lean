-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Geometry
public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Smoothness and time derivatives of the heat pairing

Writing `x = r / u`, differentiation preserves the form `u ^ p * (P.eval x * exp (-x))`.
The polynomial times the exponential is bounded on the nonnegative half-line, so
each differentiation under the integral uses only finiteness of the measure.
-/

/-- Polynomial multiplying the rescaled exponential in the `j`-th time derivative. -/
def heatTimePoly (m : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | j + 1 =>
    (Polynomial.C (-(m : ℝ) / 2 - j) + Polynomial.X) * heatTimePoly m j -
      Polynomial.X * (heatTimePoly m j).derivative

private def timeKernel (m j : ℕ) (u r : ℝ) : ℝ :=
  u ^ (-(m : ℝ) / 2 - j) * ((heatTimePoly m j).eval (r / u) * Real.exp (-r / u))

private theorem timeKernel_zero (m : ℕ) (u r : ℝ) :
    timeKernel m 0 u r = u ^ (-(m : ℝ) / 2) * Real.exp (-r / u) := by
  simp [timeKernel, heatTimePoly]

private theorem hasDerivAt_timeKernel (m j : ℕ) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ timeKernel m j u r) (timeKernel m (j + 1) t r) t := by
  have hp := Real.hasDerivAt_rpow_const (p := -(m : ℝ) / 2 - j) (.inl ht.ne')
  have hx := (hasDerivAt_const t r).fun_div (hasDerivAt_id' t) ht.ne'
  have he := ((hasDerivAt_const t (-r)).fun_div (hasDerivAt_id' t) ht.ne').exp
  have hP := ((heatTimePoly m j).hasDerivAt (r / t)).comp t hx
  convert hp.mul (hP.mul he) using 1
  · rfl
  simp only [timeKernel, heatTimePoly, Nat.cast_succ, sub_add_eq_sub_sub,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Pi.mul_apply, Function.comp_apply, Real.rpow_sub_one ht.ne']
  ring

private theorem polynomial_exp_bound (P : Polynomial ℝ) :
    ∃ B : ℝ, ∀ x : ℝ, 0 ≤ x → ‖P.eval x * Real.exp (-x)‖ ≤ B := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨A, hA⟩ := hP
    obtain ⟨B, hB⟩ := hQ
    refine ⟨A + B, fun x hx ↦ ?_⟩
    rw [Polynomial.eval_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hA x hx) (hB x hx))
  | monomial k a =>
    refine ⟨‖a‖ * k.factorial, fun x hx ↦ ?_⟩
    rw [Polynomial.eval_monomial, mul_assoc, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos x), mul_comm]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
      (Real.pow_div_factorial_le_exp x hx k)

private theorem timeKernel_bound (m j : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, ∀ᶠ u in 𝓝 t, ∀ r : ℝ, 0 ≤ r → ‖timeKernel m j u r‖ ≤ B := by
  obtain ⟨A, hA⟩ := polynomial_exp_bound (heatTimePoly m j)
  let f := fun u : ℝ ↦ ‖u ^ (-(m : ℝ) / 2 - j)‖ * A
  have hf : ContinuousAt f t :=
    (Real.continuousAt_rpow_const t _ (.inl ht.ne')).norm.mul continuousAt_const
  refine ⟨f t + 1, ?_⟩
  filter_upwards [eventually_gt_nhds ht, hf.eventually (gt_mem_nhds (lt_add_one (f t)))]
    with u hu htu
  intro r hr
  rw [timeKernel, norm_mul, neg_div u r]
  exact (mul_le_mul_of_nonneg_left (hA _ (div_nonneg hr hu.le)) (norm_nonneg _)).trans htu.le

variable {μ : Measure ℝ}

private theorem timeKernel_measurable (m j : ℕ) (u : ℝ) :
    AEStronglyMeasurable (timeKernel m j u) μ := by
  apply Continuous.aestronglyMeasurable
  unfold timeKernel
  fun_prop

variable [IsFiniteMeasure μ]

private theorem integrable_timeKernel (hμ : ∀ᵐ r ∂μ, 0 ≤ r) (m j : ℕ)
    {t : ℝ} (ht : 0 < t) : Integrable (timeKernel m j t) μ := by
  obtain ⟨B, hB⟩ := timeKernel_bound m j ht
  exact (integrable_const B).mono' (timeKernel_measurable m j t)
    (hμ.mono fun r hr ↦ hB.self_of_nhds r hr)

private theorem hasDerivAt_integral_timeKernel (hμ : ∀ᵐ r ∂μ, 0 ≤ r) (m j : ℕ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ ∫ r, timeKernel m j u r ∂μ) (∫ r, timeKernel m (j + 1) t r ∂μ) t := by
  obtain ⟨B, hB⟩ := timeKernel_bound m (j + 1) ht
  have hs : {u : ℝ | 0 < u ∧ ∀ r : ℝ, 0 ≤ r → ‖timeKernel m (j + 1) u r‖ ≤ B} ∈ 𝓝 t :=
    (eventually_gt_nhds ht).and hB
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := timeKernel m j) (F' := timeKernel m (j + 1)) (bound := fun _ ↦ B) hs
    (Eventually.of_forall (timeKernel_measurable m j)) (integrable_timeKernel hμ m j ht)
    (timeKernel_measurable m (j + 1) t) (hμ.mono fun r hr _ hu ↦ hu.2 r hr)
    (integrable_const B) (Eventually.of_forall fun r _ hu ↦ hasDerivAt_timeKernel m j r hu.1)).2

private theorem iteratedDeriv_of_sequence (f : ℕ → ℝ → ℝ)
    (hf : ∀ n u, 0 < u → HasDerivAt (f n) (f (n + 1) u) u)
    (j : ℕ) {t : ℝ} (ht : 0 < t) : iteratedDeriv j (f 0) t = f j t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have h : iteratedDeriv j (f 0) =ᶠ[𝓝 t] f j :=
      (eventually_gt_nhds ht).mono fun _ hu ↦ ih hu
    rw [iteratedDeriv_succ, h.deriv_eq, (hf j t ht).deriv]

/-- The same polynomial gives the pointwise derivative for every real `r`. -/
theorem iteratedDeriv_heat_integrand (m j : ℕ) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv j (fun u : ℝ ↦ u ^ (-(m : ℝ) / 2) * Real.exp (-r / u)) t =
      t ^ (-(m : ℝ) / 2 - j) * ((heatTimePoly m j).eval (r / t) * Real.exp (-r / t)) := by
  simpa only [timeKernel_zero] using! iteratedDeriv_of_sequence
    (fun n u ↦ timeKernel m n u r) (fun n _ hu ↦ hasDerivAt_timeKernel m n r hu) j ht

/-- All time derivatives of the integrand are integrable, without moment assumptions. -/
theorem integrable_iteratedDeriv_heat (hμ : ∀ᵐ r ∂μ, 0 ≤ r) (m j : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun r ↦ iteratedDeriv j (fun u : ℝ ↦
      u ^ (-(m : ℝ) / 2) * Real.exp (-r / u)) t) μ := by
  simpa only [iteratedDeriv_heat_integrand m j _ ht] using! integrable_timeKernel hμ m j ht

/-- Explicit formula for the time derivatives of the heat pairing. -/
theorem iteratedDeriv_heat_eq (hμ : ∀ᵐ r ∂μ, 0 ≤ r) (m j : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv j (fun u : ℝ ↦ ∫ r, u ^ (-(m : ℝ) / 2) * Real.exp (-r / u) ∂μ) t =
      ∫ r, t ^ (-(m : ℝ) / 2 - j) * ((heatTimePoly m j).eval (r / t) * Real.exp (-r / t)) ∂μ := by
  simpa only [timeKernel_zero] using! iteratedDeriv_of_sequence
    (fun n u ↦ ∫ r, timeKernel m n u r ∂μ)
    (fun n _ hu ↦ hasDerivAt_integral_timeKernel hμ m n hu) j ht

/-- Every time derivative can be taken under the integral at positive time. -/
theorem iteratedDeriv_heat (hμ : ∀ᵐ r ∂μ, 0 ≤ r) (m j : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv j (fun u : ℝ ↦ ∫ r, u ^ (-(m : ℝ) / 2) * Real.exp (-r / u) ∂μ) t =
      ∫ r, iteratedDeriv j (fun u : ℝ ↦ u ^ (-(m : ℝ) / 2) * Real.exp (-r / u)) t ∂μ := by
  rw [iteratedDeriv_heat_eq hμ m j ht]
  exact integral_congr_ae (Eventually.of_forall fun r ↦ (iteratedDeriv_heat_integrand m j r ht).symm)

private theorem contDiffOn_integral_timeKernel (hμ : ∀ᵐ r ∂μ, 0 ≤ r) (m n j : ℕ) :
    ContDiffOn ℝ j (fun u ↦ ∫ r, timeKernel m n u r ∂μ) (Ioi 0) := by
  have hd (k : ℕ) : DifferentiableOn ℝ (fun u ↦ ∫ r, timeKernel m k u r ∂μ) (Ioi 0) :=
    fun _ hu ↦ (hasDerivAt_integral_timeKernel hμ m k hu).differentiableAt.differentiableWithinAt
  induction j generalizing n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (hd n).continuousOn
  | succ j ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hd n, by simp, (ih (n + 1)).congr fun _ hu ↦
      (hasDerivAt_integral_timeKernel hμ m n hu).deriv⟩

/-- The heat pairing of a finite measure supported on the nonnegative half-line
is smooth at every positive time. -/
theorem contDiffAt_heat (hμ : ∀ᵐ r ∂μ, 0 ≤ r) (m j : ℕ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ j (fun u : ℝ ↦ ∫ r, u ^ (-(m : ℝ) / 2) * Real.exp (-r / u) ∂μ) t := by
  simpa only [timeKernel_zero] using
    (contDiffOn_integral_timeKernel hμ m 0 j).contDiffAt (Ioi_mem_nhds ht)

end NullSections
