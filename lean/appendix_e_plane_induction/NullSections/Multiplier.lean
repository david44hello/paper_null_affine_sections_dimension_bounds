-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Frequencies

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal FourierTransform
namespace NullSections

/-- Scaling the spatial variable cancels the density normalization and scales the frequency. -/
private theorem fourier_dilate {m : ℕ} (ψ : E m → ℝ) {r : ℝ} (hr : 0 < r) (ξ : E m) :
    𝓕 (fun u : E m => (dilate m ψ r u : ℂ)) ξ =
      𝓕 (fun u : E m => (ψ u : ℂ)) (r • ξ) := by
  let f (u : E m) := 𝐞 (-inner ℝ u (r • ξ)) • (ψ u : ℂ)
  rw [Real.fourier_eq, Real.fourier_eq]
  calc
    _ = (r ^ m)⁻¹ • ∫ u : E m, f (r⁻¹ • u) := by
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      simp only [f, dilate, real_inner_smul_right, real_inner_smul_left,
        mul_inv_cancel_left₀ hr.ne', Real.rpow_neg hr.le, Real.rpow_natCast,
        Complex.ofReal_mul, Circle.smul_def, Complex.real_smul, smul_eq_mul]
      exact mul_left_comm _ _ _
    _ = ∫ u, f u := by
      rw [Measure.integral_comp_inv_smul_of_nonneg volume f hr.le,
        finrank_euclideanSpace_fin, inv_smul_smul₀ (pow_ne_zero _ hr.ne')]

/-- On each frequency shell, consecutive dyadic mollifiers differ by at most
a constant times the smaller of one and the scaled shell radius. -/
theorem multiplier {m : ℕ} {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n i : ℕ) (ξ : E m), ξ ∈ shell m i →
      ‖𝓕 (fun u : E m => (dilate m ψ (side (n+1)) u : ℂ)) ξ -
        𝓕 (fun u : E m => (dilate m ψ (side n) u : ℂ)) ξ‖ ≤ C * taper n i := by
  let f : SchwartzMap (E m) ℂ :=
    (hs.2.1.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hs.1)
  let g := 𝓕 f
  have hnorm (x : E m) : ‖g x‖ ≤ 1 := by
    refine (Real.norm_fourier_le_integral_norm (fun u : E m => (ψ u : ℂ)) x).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs.2.2.1 _),
      hs.2.2.2, le_refl]
  let C := max 2 (SchwartzMap.seminorm ℝ 0 1 g)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n i ξ hξ
  rw [fourier_dilate ψ (side_pos _), fourier_dilate ψ (side_pos _)]
  change ‖g (side (n+1) • ξ) - g (side n • ξ)‖ ≤ C * taper n i
  rw [taper, mul_min_of_nonneg _ _ hC.le, mul_one]
  refine le_min ?_ ?_
  · refine (norm_sub_le _ _).trans ((add_le_add (hnorm _) (hnorm _)).trans ?_)
    rw [one_add_one_eq_two]
    exact le_max_left _ _
  · refine (SchwartzMap.norm_sub_le_seminorm_mul_norm ℝ g).trans ?_
    refine mul_le_mul (le_max_right _ _) ?_ (norm_nonneg _) hC.le
    have hn : side (n+1) ≤ side n := by
      unfold side
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hn)]
    exact mul_le_mul (sub_le_self _ (side_pos _).le) hξ.1 (norm_nonneg _) (side_pos _).le

end NullSections
