-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GaussianDop
public import NullSections.GaussianMeas
public import NullSections.GaussianForward

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-- Only the source energy carries the loss `θ`. -/
private theorem singular_sqrt_scale {t d θ S T X Y : ℝ}
    (ht : 0 < t) (hS : 0 ≤ S) (hT : 0 ≤ T) (hY : 0 ≤ Y) :
    √(T * t ^ d * Y) * √(S * t ^ (d - θ) * X) =
      √(S * T) * t ^ (d - θ / 2) * √(X * Y) := by
  have hpow : t ^ d * t ^ (d - θ) = (t ^ (d - θ / 2)) ^ 2 := by
    rw [sq, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  rw [← Real.sqrt_mul (by positivity : 0 ≤ T * t ^ d * Y),
    show T * t ^ d * Y * (S * t ^ (d - θ) * X) =
      S * T * (t ^ d * t ^ (d - θ)) * (X * Y) by ring, hpow,
    Real.sqrt_mul (by positivity : 0 ≤ S * T * (t ^ (d - θ / 2)) ^ 2),
    Real.sqrt_mul (mul_nonneg hS hT), Real.sqrt_sq (by positivity)]

/-- An averaged bound on the source energy suffices for the singular direction law.
The output ball estimate leaves the kernel mass as the second Cauchy–Schwarz factor. -/
theorem integrated_dop_singular (k m : ℕ) (θ S : ℝ) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (n : ℕ) (X Y : ℝ), 0 ≤ X → 0 ≤ Y →
      (∫⁻ A, ENNReal.ofReal (KPlane.SE (k+m) (side n) (Q.avg.map (PA A))) ∂Q.ξ) ≤
        ENNReal.ofReal (S * side n ^ (-(m:ℝ) - θ) * X) * Q.mass →
      (∀ A u, Q.out A (Metric.closedBall u (side n)) ≤ ENNReal.ofReal Y) →
      (∫⁻ A, ENNReal.ofReal |KPlane.dop (k+m) (gaussSeq Q A) n| ∂Q.ξ) ≤
        ENNReal.ofReal (C * side n ^ (-(m:ℝ) - θ/2) * Real.sqrt (X*Y)) * Q.mass := by
  obtain ⟨D, hD, hdop⟩ := KPlane.dop_J_le m (k+m)
  obtain ⟨T, hT, houtput⟩ := dop_output k m
  refine ⟨D * √(S * T) + 1, by positivity, ?_⟩
  intro Q n X Y hX hY hsource hball
  have ht := side_pos n
  let V := T * side n ^ (-(m : ℝ)) * Y
  have hV : 0 ≤ V := by unfold V; positivity
  let f (A : Mat k m) := KPlane.SE (k+m) (side n) (Q.avg.map (PA A))
  let g (A : Mat k m) := (Q.σ A univ).toReal
  have hg : Measurable g := (Q.σ.measurable_coe MeasurableSet.univ).ennreal_toReal
  have hmass : (∫⁻ A, ENNReal.ofReal (g A) ∂Q.ξ) ≤ ENNReal.ofReal 1 * Q.mass := by
    rw [ENNReal.ofReal_one, one_mul, Q.mass_eq, Q.avg_apply MeasurableSet.univ]
    exact lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
  calc
    _ ≤ ∫⁻ A, ENNReal.ofReal (D * √V * √(f A) * √(g A)) ∂Q.ξ := by
      refine lintegral_mono fun A ↦ ENNReal.ofReal_le_ofReal ?_
      have : IsFiniteMeasure (Q.out A) :=
        inferInstanceAs (IsFiniteMeasure ((Q.σ A).map (PA A)))
      have h := hdop (Q.avg.map (PA A)) (Q.out A) n
      have hside (l : ℕ) : (2 : ℝ)⁻¹ ^ l = side l := by
        rw [side, zpow_neg, zpow_natCast, inv_pow]
      simp only [hside] at h
      refine h.trans ?_
      rw [mul_right_comm D (√V), mul_assoc (D * √(f A)), ← Real.sqrt_mul hV]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (houtput Q _ Y ht hY hball A))
        (by positivity)
    _ ≤ ENNReal.ofReal (D * √V * √(S * side n ^ (-(m : ℝ) - θ) * X * 1)) * Q.mass :=
      dop_cauchy (measurable_SE_chart Q (k+m) n) hg (fun _ ↦ KPlane.SE_nonneg _ _ _)
        (fun _ ↦ ENNReal.toReal_nonneg) (by positivity) (by positivity) zero_le_one hsource hmass
    _ ≤ _ := by
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      unfold V
      rw [mul_one, mul_assoc D, singular_sqrt_scale ht hS hT hY, ← mul_assoc D, ← mul_assoc D]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
        (Real.sqrt_nonneg _)

end NullSections
