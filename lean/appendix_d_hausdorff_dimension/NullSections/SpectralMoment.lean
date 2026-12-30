-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Gaussian
public import NullSections.Annulus
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Moments of the spectral weight -/

private theorem integrable_norm_pow_gaussian (m n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun ζ : E m ↦ ‖ζ‖ ^ n * Real.exp (-b * ‖ζ‖ ^ 2)) := by
  rcases subsingleton_or_nontrivial (E m) with h | h
  · exact Integrable.of_finite
  · apply (integrable_fun_norm_addHaar (volume : Measure (E m))
      (f := fun r : ℝ ↦ r ^ n * Real.exp (-b * r ^ 2))).2
    have hs : (-1 : ℝ) < ↑(Module.finrank ℝ (E m) - 1 + n) :=
      lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)
    simpa only [Real.rpow_natCast, pow_add, smul_eq_mul, mul_assoc] using
      integrableOn_rpow_mul_exp_neg_mul_sq hb hs

/-- The moment of order `2 * N` of the spectral weight scales as `t ^ (-(m + 2 * N))`. -/
theorem spectral_moment (m M N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
    let w := fun ζ : E m ↦ (t ^ 2 * ‖ζ‖ ^ 2) ^ (2 * M) *
      Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ζ‖ ^ 2) / 2)
    Integrable (fun ζ : E m ↦ ‖ζ‖ ^ (2 * N) * w ζ) ∧
    (∫ ζ : E m, ‖ζ‖ ^ (2 * N) * w ζ) ≤ C * t ^ (-((m : ℝ) + 2 * N)) := by
  let F := fun ζ : E m ↦ ‖ζ‖ ^ (2 * N + 2 * (2 * M)) *
    Real.exp (-((4 : ℝ)⁻¹ ^ M / 2) * ‖ζ‖ ^ 2)
  have hF : Integrable F := integrable_norm_pow_gaussian _ _ (by positivity)
  refine ⟨max 1 (∫ ζ, F ζ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t ht w
  have heq : (fun ζ : E m ↦ ‖ζ‖ ^ (2 * N) * w ζ) =
      fun ζ ↦ (t ^ (2 * N))⁻¹ * F (t • ζ) := by
    funext ζ
    dsimp only [F, w]
    rw [norm_smul, Real.norm_of_nonneg ht.le, pow_add, pow_mul _ 2 (2 * M),
      mul_pow t ‖ζ‖ 2, mul_pow t ‖ζ‖ (2 * N), ← neg_div, div_mul_eq_mul_div]
    simp only [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero (2 * N) ht.ne')]
  rw [heq]
  refine ⟨(hF.comp_smul ht.ne').const_mul _, ?_⟩
  calc
    _ = (∫ ζ, F ζ) * t ^ (-((m : ℝ) + 2 * N)) := by
      have hcast : (m : ℝ) + 2 * N = ↑(m + 2 * N : ℕ) := by push_cast; rfl
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume F t (hR := ht.le),
        finrank_euclideanSpace_fin, smul_eq_mul, hcast, Real.rpow_neg ht.le,
        Real.rpow_natCast, pow_add, mul_inv]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Multiplication by the squared norm of a finite measure's characteristic function
preserves integrability of the spectral weight. -/
theorem spectral_integrable {m : ℕ} (M : ℕ) (α : Measure (E m)) [IsFiniteMeasure α]
    {t : ℝ} (ht : 0 < t) :
    let w := fun ζ : E m ↦ (t ^ 2 * ‖ζ‖ ^ 2) ^ (2 * M) *
      Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ζ‖ ^ 2) / 2)
    Integrable (fun ζ : E m ↦ ‖charFun α ζ‖ ^ 2 * w ζ) := by
  intro w
  obtain ⟨_, _, h⟩ := spectral_moment m M 0
  have hw : Integrable w := by
    simpa only [Nat.mul_zero, pow_zero, one_mul] using (h t ht).1
  refine hw.bdd_mul (f := fun ζ ↦ ‖charFun α ζ‖ ^ 2) (c := (α.real univ) ^ 2)
    (by fun_prop) (ae_of_all _ fun ζ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ζ) _

end NullSections
