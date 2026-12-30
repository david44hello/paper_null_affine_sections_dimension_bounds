-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SliceBridge
public import NullSections.SliceGrowth
public import NullSections.SliceDamping
public import NullSections.SliceProject

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlatSlice

open FlagShear ProbabilityTheory
attribute [local instance] matrixLaw_isFinite

variable {k m q j : ℕ} {Q : Chart k m} {s B M θ a D : ℝ}

theorem fourier_cost_le (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (ha : 0 < a) (haq : a < q) (hD : 0 < D)
    (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] (hg : AllScaleBallBound ξ ((m:ℝ)*k-a) D) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, fourierCost ξ q (side n) ≤ ENNReal.ofReal (K * side n ^ (-a)) := by
  obtain ⟨C,hC,h⟩ := angular_damping hk hm hq
  let g := fun (n : ℕ) (x : E (m*k)) ↦ ∫⁻ A : Mat k q,
    ENNReal.ofReal (bandHeat (side n) (dual A x) ^ 2) ∂matrixLaw k q (1/2)
  have hg' : AllScaleBallBound (ξ.map flat) (((m*k:ℕ):ℝ)-a) D := by
    rw [Nat.cast_mul]
    exact growth_flat hg
  refine weighted_frequency_growth (Nat.mul_pos hm hk) ha haq hD (ξ.map flat) hg' g ?_
    (fun n x hx ↦ h (side n) (side_pos n) x hx)
  intro n x
  calc
    g n x ≤ ∫⁻ _A, (1:ℝ≥0∞) ∂matrixLaw k q (1/2) := by
      refine lintegral_mono fun A ↦ ?_
      rw [ENNReal.ofReal_le_one]
      exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)))
    _ = 1 := by rw [lintegral_const,matrixLaw_univ]; norm_num

theorem smooth_density (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hB : 1 ≤ B) (ha : 0 < a) (haq : a < q) (hD : 0 < D)
    (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] (hg : AllScaleBallBound ξ ((m:ℝ)*k-a) D) :
    ∃ K : ℝ, 0 < K ∧ ∀ n w, HasDensity
      ((joint ξ (bump w (side n))).fst.restrict (matBox k m B ×ˢ matBox k q B))
      (centerLaw k m q B) (ENNReal.ofReal (K * side n ^ (-a))) := by
  obtain ⟨C,hC,h⟩ := fourier_cost_le hk hm hq ha haq hD ξ hg
  let F := (flagDensityFactor (m*k)).toReal
  let G := bandGaussianMass (m*q) ^ 2
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := sq_nonneg _
  refine ⟨F * G * C + 1, by positivity, ?_⟩
  intro n w
  have := bump_finite w (side_pos n)
  have hv := avg_proj ξ w (side_pos n)
  have hv' := hv.le.trans (mul_le_mul_right (h n) _)
  refine (joint_hasDensity_of_fourier ξ (bump w (side n)) hB flat_measurePreserving
    flat_embedding continuous_flat hv' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top)).enlarge ?_
  have he : flagDensityFactor (m*k) = ENNReal.ofReal F :=
    (ENNReal.ofReal_toReal (flagDensityFactor_ne_top _)).symm
  rw [he,← ENNReal.ofReal_mul hG,← ENNReal.ofReal_mul hF]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le)
    (Real.rpow_nonneg (side_pos _).le _)

theorem choose_deficit (hθ : 0 < θ) (hg : DirectionGrowth Q θ) :
    ∃ a D : ℝ, 0 < a ∧ a < θ ∧ 0 < D ∧ AllScaleBallBound Q.ξ ((m:ℝ)*k-a) D := by
  obtain ⟨u,D,hu,hD,h⟩ := hg
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hθ (show (m:ℝ)*k-u < θ by linarith))
  obtain ⟨ha₀,ha₁⟩ := max_lt_iff.mp ha
  refine ⟨a,D,ha₀,ha',hD,?_⟩
  intro t ht ht₁ x
  exact (h t ht ht₁ x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)) hD.le))

end FlatSlice

end NullSections
