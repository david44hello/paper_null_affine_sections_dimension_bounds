-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Shading
public import NullSections.SliceEnergy
-- Use the slope column formula and the chart bound on the normalizing factor.
import all NullSections.SlopeSphere

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.Shading

/-! ### Separated directions from a net of slopes

The inverse chart on the unit slope box
controls the loss in passing from the matrix norm to chord distance.
-/

private theorem slopeDir_horizontal (v : Mat 1 2) (i : Fin 2) :
    (slopeDir v : E 3) (Fin.castAdd 1 i) = ‖slopeZ v‖⁻¹ * v i 0 := by
  change ‖slopeZ v‖⁻¹ * Fin.append (fun j ↦ slopeColumn v j)
    (fun j ↦ (EuclideanSpace.single 0 (1 : ℝ) : E 1) j) (Fin.castAdd 1 i) = _
  rw [Fin.append_left, slopeColumn_apply]

private theorem slopeDir_vertical (v : Mat 1 2) :
    (slopeDir v : E 3) (Fin.natAdd 2 (0 : Fin 1)) = ‖slopeZ v‖⁻¹ := by
  change ‖slopeZ v‖⁻¹ * Fin.append (fun j ↦ slopeColumn v j)
    (fun j ↦ (EuclideanSpace.single 0 (1 : ℝ) : E 1) j) (Fin.natAdd 2 (0 : Fin 1)) = _
  rw [Fin.append_right]
  simp

private theorem half_le_slope_scale {v : Mat 1 2} (hv : v ∈ matBox 1 2 1) :
    1 / 2 ≤ ‖slopeZ v‖⁻¹ := by
  rw [← one_div]
  apply one_div_le_one_div_of_le (norm_slopeZ_pos v)
  exact (norm_slopeZ_le hv).trans (by rw [Real.sqrt_le_iff]; norm_num)

private theorem coord_dist_le (x y : E 3) (i : Fin 3) :
    |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (x - y) i

-- Subtract the horizontal coordinates, then correct for the change in height.
private theorem recover_slope_coord {a b x y d : ℝ} (ha : 1 / 2 ≤ a) (hy : |y| ≤ 1)
    (hh : |a * x - b * y| ≤ d) (hz : |a - b| ≤ d) : |x - y| ≤ 4 * d := by
  have h : 1 / 2 * |x - y| ≤ d + d := calc
    _ ≤ a * |x - y| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    _ = |a * (x - y)| := by rw [abs_mul, abs_of_nonneg (by linarith only [ha] : 0 ≤ a)]
    _ = |(a * x - b * y) + (b - a) * y| := by congr 1; ring
    _ ≤ d + d := by
      refine (abs_add_le _ _).trans (add_le_add hh ?_)
      rw [abs_mul, abs_sub_comm b a]
      exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hz
  linarith only [h]

private theorem separated_of_slope_dist {v w : Mat 1 2} {t : ℝ}
    (hv : v ∈ matBox 1 2 1) (hw : w ∈ matBox 1 2 1)
    (ht : t ≤ 1) (hvw : 4 * t ≤ dist v w) : separated t v w := by
  constructor
  · suffices h : dist v w ≤ 4 * dist (slopeDir v : E 3) (slopeDir w : E 3) by
      linarith only [hvw, h]
    have hz := coord_dist_le (slopeDir v) (slopeDir w) (Fin.natAdd 2 (0 : Fin 1))
    rw [slopeDir_vertical, slopeDir_vertical] at hz
    rw [dist_eq_norm v w]
    refine (Matrix.norm_le_iff (by positivity)).mpr fun i j ↦ ?_
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hh := coord_dist_le (slopeDir v) (slopeDir w) (Fin.castAdd 1 i)
    rw [slopeDir_horizontal, slopeDir_horizontal] at hh
    exact recover_slope_coord (half_le_slope_scale hv) (hw i 0) hh hz
  · have hz := coord_dist_le (slopeDir v) (-(slopeDir w : E 3)) (Fin.natAdd 2 (0 : Fin 1))
    rw [PiLp.neg_apply, slopeDir_vertical, slopeDir_vertical, sub_neg_eq_add] at hz
    refine ht.trans (le_trans ?_ ((le_abs_self _).trans hz))
    linarith only [half_le_slope_scale hv, half_le_slope_scale hw]

private theorem slope_ball_bound (v : Mat 1 2) {r : ℝ} (hr : 0 < r) :
    matrixLaw 1 2 1 (Metric.closedBall v r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
  rcases le_total r 1 with hr1 | hr1
  · have h := SliceEnergy.matrixLaw_ball_bound 1 2 1 r hr hr1 v
    norm_num [Real.rpow_two] at h ⊢
    exact h
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [FlagShear.matrixLaw_univ, ← ENNReal.ofReal_pow (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    exact (show (2 * (1 : ℝ)) ^ (2 * 1 : ℕ) = 4 by norm_num).trans_le
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hr1))

/-- Select slopes in the chart whose unoriented directions are separated at
scale `t`. The covering controls the outer measure even for arbitrary `S`. -/
theorem slope_net : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ S : Set (Mat 1 2), ∃ V : Finset (Mat 1 2),
      (∀ v ∈ V, v ∈ matBox 1 2 1) ∧ (∀ v ∈ V, v ∈ S) ∧
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → separated t v w) ∧
      matrixLaw 1 2 1 S ≤ ENNReal.ofReal (C * V.card * t ^ 2) := by
  refine ⟨64, by norm_num, ?_⟩
  intro t ht ht1 S
  have hr : 0 < 4 * t := by positivity
  obtain ⟨V, hV, hsep, -, hcover⟩ :=
    exists_separated_net (A := S ∩ matBox 1 2 1) (B := 4) hr (by linarith)
      (fun x hx ↦ ((Matrix.norm_le_iff (A := x) zero_le_one).mpr hx.2).trans (by norm_num))
  refine ⟨V, fun v hv ↦ (hV v hv).2, fun v hv ↦ (hV v hv).1,
    fun v hv w hw hne ↦ separated_of_slope_dist (hV v hv).2 (hV w hw).2 ht1
      (hsep v hv w hw hne), ?_⟩
  calc
    matrixLaw 1 2 1 S = matrixLaw 1 2 1 (S ∩ matBox 1 2 1) :=
      (measure_inter_conull (matrixLaw_compl_matBox 1 2 1)).symm
    _ ≤ matrixLaw 1 2 1 (⋃ v ∈ V, Metric.closedBall v (4 * t)) := by
      apply measure_mono
      intro x hx
      obtain ⟨v, hv, hxv⟩ := hcover x hx
      exact mem_iUnion₂.mpr ⟨v, hv, Metric.mem_closedBall.mpr hxv.le⟩
    _ ≤ ∑ v ∈ V, matrixLaw 1 2 1 (Metric.closedBall v (4 * t)) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ V, ENNReal.ofReal (4 * (4 * t) ^ 2) :=
      Finset.sum_le_sum fun v _ ↦ slope_ball_bound v hr
    _ = ENNReal.ofReal (V.card * (4 * (4 * t) ^ 2)) := by
      rw [ENNReal.ofReal_mul (show 0 ≤ (V.card : ℝ) by positivity), ENNReal.ofReal_natCast]
      simp
    _ = ENNReal.ofReal (64 * V.card * t ^ 2) := by congr 1; ring

end NullSections.Shading
