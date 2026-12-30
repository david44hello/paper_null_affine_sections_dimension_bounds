-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.BoxDecay
public import NullSections.GraphMoment
public import NullSections.GraphSlice

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory

namespace FlagShear.Plan

variable {k m q h : ℕ} {s θ z θ₀ D M L H R A : ℝ}
attribute [local instance] matrixLaw_isFinite
private local instance matBorel {k m : ℕ} :
    @BorelSpace (Mat k m) (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

theorem power_project_le (ν : Measure (E m × E (h+1))) [IsFiniteMeasure ν]
    (n : ℕ) :
    (∫⁻ U, ENNReal.ofReal (bandSize (ν.map (project U)) n) ^ (m+1) ∂matrixLaw (h+1) m 1) ≤
      ∫⁻ W, ∫⁻ v, ENNReal.ofReal
        (bandSize ((LineSupport.projected ν W).map (project v)) n) ^ (m+1)
        ∂matrixLaw 1 m 1 ∂matrixLaw h (m+1) 2 := by
  have hf := ((measurable_bandSize_map ν (P := project)
    continuous_project_joint.measurable n).ennreal_ofReal).pow_const (m+1)
  have hg := ((measurable_projected_bandSize ν n).ennreal_ofReal.pow_const (m+1)).lintegral_prod_right'
    (ν := matrixLaw 1 m 1)
  refine (SplitLines.lintegral_le hf).trans ?_
  refine le_trans ?_ (SplitLines.lintegral_stack_le hg)
  refine lintegral_mono fun V ↦ lintegral_mono fun c ↦ lintegral_mono fun v ↦ ?_
  rw [LineSupport.projected_stack, SplitLines.map_project]

theorem box_moment (p : DeepParams m q s z θ)
    {ρ : Measure (Centers k m q)} [IsFiniteMeasure ρ]
    (β : Kernel (Centers k m q) (Mat q m)) [IsFiniteKernel β] (hθ : θ₀ ≤ θ)
    (hD : 0 < D) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hb : ∀ᵐ w ∂ρ, AllScaleBallBound (β w) ((m:ℝ)*q-θ₀) D ∧
      ∀ᵐ U ∂β w, U ∈ matBox q m 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ}, 1 ≤ H → ∀ n : ℕ, ∀ g : Params k m q → ℝ,
      Measurable g → (∀ t, 0 ≤ g t) →
      (∀ᵐ w ∂ρ, ∀ U V, |g (w.1,w.2,U) - g (w.1,w.2,V)| ≤ R * H / side n * ‖U-V‖) →
      (∫⁻ w, ∫⁻ U, ENNReal.ofReal (g (w.1,w.2,U)) ^ (m+1) ∂matrixLaw q m 1 ∂ρ) ≤
        ENNReal.ofReal (A * H ^ (m+1) * side n ^ (s-((m:ℝ)+1)-p.ε)) →
      (∫⁻ t, ENNReal.ofReal (g t) ∂tripleLaw ρ β) ≤
        ENNReal.ofReal (C * (H * side n ^ p.kappa)) := by
  obtain ⟨c,hc,hvol⟩ := BoxTransfer.box_lower q m
  let α : Kernel (Centers k m q) (Mat q m) := Kernel.const _ (matrixLaw q m 1)
  have : IsFiniteKernel α := by unfold α; infer_instance
  let d := (m:ℝ)*q
  let b := (m:ℝ)+1
  let K := D+R
  let N := ((ρ ⊗ₘ β) univ).toReal
  have hK : 0 ≤ K := add_nonneg hD.le hR
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hp : 1 ≤ b := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨(2^b * (K/c * A + K^b * N))^(1/b) * N^(1-1/b),by positivity,?_⟩
  intro H hH n g hg hg0 hrot hm
  let t := side n
  have ht : 0 < t := side_pos n
  have ht1 : t ≤ 1 := side_le_one n
  have hH0 := zero_le_one.trans hH
  have hr := Real.rpow_pos_of_pos ht (1+p.lam)
  have hr' := Real.rpow_le_one ht.le ht1 (show 0 ≤ 1+p.lam by linarith [p.lam_pos])
  let G (w : Centers k m q × Mat q m) := g (w.1.1,w.1.2,w.2)
  have ha : Measurable (fun w : Centers k m q × Mat q m ↦ (w.1.1,w.1.2,w.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable G := hg.comp ha
  have hG0 (w) : 0 ≤ G w := hg0 _
  have hα : ∀ᵐ w ∂ρ, ∀ᵐ U ∂β w, ENNReal.ofReal (c*(t^(1+p.lam))^d) ≤
      α w (Metric.closedBall U (t^(1+p.lam))) := by
    filter_upwards [hb] with w hw
    filter_upwards [hw.2] with U hU
    rw [show α w = matrixLaw q m 1 from Kernel.const_apply _ _]
    exact hvol _ hr hr' U hU
  have hβ : ∀ᵐ w ∂ρ, BallBoundAt (β w) (d-θ) K (t^(1+p.lam)) := by
    filter_upwards [hb] with w hw U
    refine (hw.1 _ hr hr' U).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_add_of_nonneg_right hR)
      (Real.rpow_le_rpow_of_exponent_ge hr hr' (sub_le_sub_left hθ _))
      (by positivity) hK
  have hrot' : ∀ᵐ w ∂ρ, ∀ U V, |G (w,U)-G (w,V)| ≤ K * H / t * dist U V := by
    filter_upwards [hrot] with w hw U V
    rw [dist_eq_norm]
    exact (hw U V).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le)
        hH0) ht.le) (norm_nonneg _))
  have hbound : (∫⁻ w, ENNReal.ofReal (G w ^ b) ∂ρ ⊗ₘ α) ≤
      ENNReal.ofReal (A * H^b * t^(s-b-p.ε)) := by
    rw [Measure.lintegral_compProd (hG.pow_const b).ennreal_ofReal]
    have he : b = ((m+1:ℕ):ℝ) := by simp [b]
    simp only [he, Real.rpow_natCast, ENNReal.ofReal_pow (hG0 _), α, Kernel.const_apply]
    push_cast
    exact hm
  have hnone : ∀ᵐ w ∂ρ ⊗ₘ α, 0 ≤ G w ^ b := ae_of_all _ fun _ ↦ Real.rpow_nonneg (hG0 _) _
  have hi := (lintegral_ofReal_ne_top_iff_integrable (hG.pow_const b).aestronglyMeasurable
    hnone).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnone] at hbound
  obtain ⟨_,hint,hstep⟩ := BoxTransfer.singular_first_moment_decay_kernel
    hp p.lam_pos p.gap ht ht1 hc hK hA hH hG hG0 hrot' hα hβ hi
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound)
  rw [tripleLaw, lintegral_map hg.ennreal_ofReal ha]
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hG0)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hstep)

end FlagShear.Plan

end NullSections
