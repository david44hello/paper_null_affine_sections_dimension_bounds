-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.BoxMoment
public import NullSections.SingularTransfer
public import NullSections.GraphWave
public import NullSections.GraphLaws

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory

namespace FlagShear.Plan
variable {k m q j : ℕ} {s z B θ θ₀ D E L R M A K : ℝ}
attribute [local instance] matrixLaw_isFinite

/-- Exact sampling with the density-ratio factor for a selected slice. -/
theorem bandSize_sample_le {Q : Chart k m} (a : Plan Q.ξ q) (hv : Q.Valid j s B M)
    {κ : Kernel (Centers k m q) (Mat q m)} [IsFiniteKernel κ]
    (h : a.law ≤ ENNReal.ofReal L • tripleLaw (centerLaw k m q D) κ)
    (H : ℝ) (f : Envelope k m q) (hf : Measurable (Function.uncurry f)) (n : ℕ) :
    (∫⁻ w, ENNReal.ofReal (bandSize (output Q H f w.1) n) ∂samples Q a) ≤
      ENNReal.ofReal M * (ENNReal.ofReal L *
        ∫⁻ t, ENNReal.ofReal (bandSize (output Q H f t) n) ∂tripleLaw (centerLaw k m q D) κ) := by
  have hg := (measurable_bandSize (measurable_output_charFun Q H hf) n).ennreal_ofReal
  refine (a.sample_lintegral_le hv hg).trans (mul_le_mul_right ?_ _)
  refine (lintegral_mono' h le_rfl).trans_eq ?_
  rw [lintegral_smul_measure,smul_eq_mul]

/-- The invariant power input is integrated in both the center and the
slope. Only the final first moment is evaluated on the singular component. -/
theorem singular_first_of_power (k m q j l : ℕ) (p : DeepParams m q s z θ)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hθ : θ₀ ≤ θ) (hD : 1 ≤ D)
    (hM : 0 < M) (hR : 1 ≤ R) (hE : 0 < E) (hL : 0 < L)
    (κ : Kernel (Centers k m q) (Mat q m)) [IsFiniteKernel κ]
    (hκ : ∀ᵐ t ∂centerLaw k m q D, κ t univ ≤ ENNReal.ofReal E ∧
        AllScaleBallBound (κ t) ((m : ℝ) * q - θ₀) E ∧ ∀ᵐ U ∂κ t, U ∈ matBox q m 1)
    (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Chart k m) (a : Plan Q.ξ q) (H : ℝ) (J n : ℕ) (K : ℝ),
      a.law ≤ ENNReal.ofReal L • tripleLaw (centerLaw k m q D) κ →
      Q.Valid j s B M → Q.K ⊆ Metric.closedBall 0 R → 1 ≤ H → Profile Q q D s K J →
      (∫⁻ w, ∫⁻ U,
        ENNReal.ofReal (bandSize (output Q H (fullEnv Q q l) (w.1,w.2,U)) n) ^ (m+1)
        ∂matrixLaw q m 1 ∂centerLaw k m q D) ≤
        ENNReal.ofReal (A * H ^ (m+1) * side n ^ (s-((m:ℝ)+1)-p.ε)) →
      (∫⁻ w, ENNReal.ofReal (bandSize (output Q H (fullEnv Q q l) w.1) n) ∂samples Q a) ≤
        ENNReal.ofReal (C * (H * side n ^ p.kappa)) := by
  let R' := centerRadius k m q D R
  have hD' := zero_lt_one.trans_le hD
  have hr : 0 ≤ R' := (zero_le_one.trans hR).trans (le_centerRadius _ _ _ hD'.le (zero_le_one.trans hR))
  obtain ⟨C,hC,hstep⟩ := box_moment p κ hθ hE hA (singularBandConst_pos m q R').le
    (hκ.mono fun _ ht ↦ ht.2)
  refine ⟨M*(L*C),by positivity,?_⟩
  intro Q a H J n K ha hv hQ hH hprof hpower
  have hp := zero_lt_one.trans_le hH
  let f := fullEnv Q q l
  have hf := measurable_fullEnv Q q l
  have hn := fullEnv_nonneg (q := q) Q l
  let g (t : Params k m q) := bandSize (output Q H f t) n
  have hfin := center_fourier_ae hk (show 1 ≤ m+q by omega) hD' hv hM.le p.dim_lt_s
  have hsup := ae_clippedCenter_norm_le hv hQ hD'.le hp hn
  have hd := hprof.env_dominates p.dim_lt_s hfin l
  have hrot : ∀ᵐ w ∂centerLaw k m q D, ∀ U V,
      |g (w.1,w.2,U) - g (w.1,w.2,V)| ≤ singularBandConst m q R' * H / side n * ‖U-V‖ := by
    filter_upwards [hsup,hd] with w hw he U V
    have h₂ : ∀ᵐ x ∂clippedCenter Q H f w, ‖x.2‖ ≤ R' := by
      filter_upwards [hw] with x hx
      refine le_trans ?_ hx
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [flagCoords_norm_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have : IsFiniteMeasure (clippedCenter Q H f w) := clippedCenter_finite Q hp hn w
    have hh := abs_bandSize_project_sub_le_of_snd hr hp.le
      (clippedCenter_le_volume hp he) h₂ U V n
    simpa only [g, output_eq,center,Prod.mk.eta] using hh
  have hh := hstep hH n g (measurable_bandSize (measurable_output_charFun Q H hf) n)
    (fun _ ↦ bandSize_nonneg _ _) hrot hpower
  refine (bandSize_sample_le a hv ha H f hf n).trans ((mul_le_mul_right
    (mul_le_mul_right hh _) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_mul hM.le]
  congr 1
  ring

end FlagShear.Plan

end NullSections
