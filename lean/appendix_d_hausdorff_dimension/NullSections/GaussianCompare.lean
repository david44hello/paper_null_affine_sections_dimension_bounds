-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Pairing
public import NullSections.Gaussian

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Gaussian comparison and the total pair count -/

variable {k m : ℕ}

def gaussianWeight (r : ℝ) (v : E m) : ℝ :=
  r ^ (-(m : ℝ)) * Real.exp (-‖v‖ ^ 2 / (2 * r ^ 2))

private theorem gaussianWeight_le {r : ℝ} (hr : 0 < r) (v : E m) :
    gaussianWeight r v ≤ r ^ (-(m : ℝ)) := by
  refine mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Absorb the inverse Gaussian into the compactly supported density before dilation. -/
private theorem dilate_le_gaussian {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → ∀ v, dilate m ψ r v ≤ C * gaussianWeight r v := by
  have hs : HasCompactSupport (fun v ↦ ψ v * Real.exp (‖v‖ ^ 2 / 2)) :=
    hψ.2.1.mul_right (f' := fun v ↦ Real.exp (‖v‖ ^ 2 / 2))
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous (hψ.1.continuous.mul (by fun_prop))
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro r hr v
  have he : -‖v‖ ^ 2 / (2 * r ^ 2) = -(‖r⁻¹ • v‖ ^ 2 / 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, inv_pow]
    ring
  rw [dilate, gaussianWeight, mul_left_comm, he, Real.exp_neg, ← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
  rw [le_div_iff₀ (Real.exp_pos _)]
  exact (le_abs_self _).trans ((hM _).trans (le_max_left _ _))

private theorem measurable_mollify_ofReal {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    (r : ℝ) (μ : Measure (Z k m)) [IsFiniteMeasure μ] :
    Measurable (fun q : Mat k m × E m ↦ ENNReal.ofReal (mollifyProj ψ r μ q.1 q.2)) := by
  have hc : Continuous (fun p : (Mat k m × E m) × Z k m ↦
      dilate m ψ r (p.1.2 - PA p.1.1 p.2)) :=
    continuous_const.mul (hψ.1.continuous.comp
      (((continuous_snd.comp continuous_fst).sub
        (continuous_PA.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).const_smul
          r⁻¹))
  exact ENNReal.continuous_ofReal.measurable.comp
    hc.stronglyMeasurable.integral_prod_right.measurable

/-- Write the normalized energy with the output variable first, pulling the source
back through the projection. -/
theorem gaussian_eq_lintegral (Q : Chart k m) (A : Mat k m) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (KPlane.J r (Q.avg.map (PA A)) (Q.out A)) =
      ∫⁻ u, ∫⁻ y, ENNReal.ofReal (gaussianWeight r (u - PA A y)) ∂Q.avg ∂Q.out A := by
  have : IsFiniteMeasure (Q.out A) := by
    change IsFiniteMeasure ((Q.σ A).map (PA A))
    infer_instance
  let F := fun p : E m × E m ↦ gaussianWeight r (p.1 - p.2)
  have hc : Continuous F := by unfold F gaussianWeight; fun_prop
  have h0 (p) : 0 ≤ F p := by unfold F gaussianWeight; positivity
  have hi : Integrable F ((Q.avg.map (PA A)).prod (Q.out A)) := by
    refine Integrable.of_bound hc.aestronglyMeasurable (r ^ (-(m : ℝ))) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (h0 p)]
    exact gaussianWeight_le hr _
  have he : KPlane.J r (Q.avg.map (PA A)) (Q.out A) =
      ∫ p, F p ∂(Q.avg.map (PA A)).prod (Q.out A) := by
    rw [integral_prod _ hi]
    unfold F gaussianWeight
    simp_rw [integral_const_mul]
    rfl
  rw [he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0),
    lintegral_prod_symm' _ hc.measurable.ennreal_ofReal]
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  refine lintegral_congr fun u ↦ ?_
  have hFu : Measurable (fun x ↦ ENNReal.ofReal (F (x, u))) :=
    (hc.measurable.comp measurable_prodMk_right).ennreal_ofReal
  rw [lintegral_map hFu hPA]
  refine lintegral_congr fun y ↦ ?_
  simp only [F, gaussianWeight, norm_sub_rev (PA A y) u]

/-- One constant for the density works on every chart at every dyadic scale. -/
theorem pairing_le_gaussian {k m : ℕ} {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (l : ℕ), pairing Q ψ l ≤
      ENNReal.ofReal C *
        ∫⁻ A, ENNReal.ofReal (KPlane.J (side l) (Q.avg.map (PA A)) (Q.out A)) ∂Q.ξ := by
  obtain ⟨C, hC, hdom⟩ := dilate_le_gaussian hψ
  refine ⟨C, hC, fun Q l ↦ ?_⟩
  have hr := side_pos l
  have : ProbabilityTheory.IsSFiniteKernel Q.out := by unfold Chart.out; infer_instance
  rw [pairing, lintegral_jointOutputMeasure Q.ξ Q.out (measurable_mollify_ofReal hψ _ Q.avg),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun A ↦ ?_
  rw [gaussian_eq_lintegral Q A hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u ↦ ?_
  have h0 (y) : 0 ≤ dilate m ψ (side l) (u - PA A y) :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (hψ.2.2.1 _)
  have hi : Integrable (fun y ↦ dilate m ψ (side l) (u - PA A y)) Q.avg := by
    have hc : Continuous (fun y ↦ dilate m ψ (side l) (u - PA A y)) :=
      continuous_const.mul (hψ.1.continuous.comp ((continuous_const.sub
        (continuous_PA.comp (continuous_const.prodMk continuous_id))).const_smul (side l)⁻¹))
    refine Integrable.of_bound hc.aestronglyMeasurable (C * side l ^ (-(m : ℝ))) ?_
    refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_of_nonneg (h0 y)]
    exact (hdom hr _).trans (mul_le_mul_of_nonneg_left (gaussianWeight_le hr _) hC.le)
  rw [mollifyProj, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y ↦ ?_
  rw [← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal (hdom hr _)

/-- Counting all source-output pairs bounds the averaged Gaussian energy. -/
theorem gaussian_le_mass_mul_mass (Q : Chart k m) (l : ℕ) :
    (∫⁻ A, ENNReal.ofReal (KPlane.J (side l) (Q.avg.map (PA A)) (Q.out A)) ∂Q.ξ) ≤
      ENNReal.ofReal (side l ^ (-(m : ℝ))) * Q.mass * Q.mass := by
  have hout : (∫⁻ A, Q.out A univ ∂Q.ξ) = Q.mass := by
    rw [Q.mass_eq, Q.avg_apply MeasurableSet.univ]
    refine lintegral_congr fun A ↦ ?_
    change (Q.σ A).map (PA A) univ = Q.σ A univ
    exact Measure.map_apply
      (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable MeasurableSet.univ
  calc
    _ ≤ ∫⁻ A, ∫⁻ _u, ∫⁻ _y, ENNReal.ofReal (side l ^ (-(m : ℝ))) ∂Q.avg ∂Q.out A ∂Q.ξ := by
      refine lintegral_mono fun A ↦ ?_
      rw [gaussian_eq_lintegral Q A (side_pos l)]
      exact lintegral_mono fun u ↦ lintegral_mono fun y ↦
        ENNReal.ofReal_le_ofReal (gaussianWeight_le (side_pos l) _)
    _ = _ := by
      simp_rw [lintegral_const, ← Q.mass_eq]
      rw [lintegral_const_mul _ (Q.out.measurable_coe MeasurableSet.univ), hout]

end NullSections
