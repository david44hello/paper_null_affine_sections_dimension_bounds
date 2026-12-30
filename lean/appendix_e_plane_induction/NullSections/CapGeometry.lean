-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Kernel

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- The spherical cap estimate for the retained coordinates of a fixed vector. Proved for 1 ≤ l in
SphereCap.lean, theorem sphere_cap. -/
def SphereCap (k l : ℕ) (hl : l ≤ k) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (y : E k) (t : ℝ), y ≠ 0 → 0 < t →
    frameLaw k {U | ‖coords hl U y‖ ≤ t} ≤ ENNReal.ofReal (K * (t / ‖y‖) ^ l)

variable {k m l : ℕ}

private def capOp (A : Mat k m) : E k →L[ℝ] E m :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

/-- Compactness of the frame space bounds all the free column operators at once. -/
private theorem cap_free_bound (hl : l ≤ k) (A : Mat k m) :
    ∃ B : ℝ, 0 < B ∧ ∀ U : Ortho k, ‖capOp (freeColumns hl A U)‖ ≤ B := by
  let T : Mat l m ≃ₗ[ℝ] (E l →L[ℝ] E m) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hop : Continuous (capOp (k := l) (m := m)) :=
    T.toLinearMap.continuous_of_finiteDimensional
  have hc : Continuous (fun U : Ortho k ↦ capOp (freeColumns hl A U)) :=
    hop.comp ((continuous_freeColumns_joint hl).comp (continuous_id.prodMk continuous_const))
  obtain ⟨B, hB, hsub⟩ := (isCompact_univ.image hc).isBounded.subset_closedBall_lt 0 0
  refine ⟨B, hB, fun U ↦ ?_⟩
  have hu := hsub ⟨U, mem_univ U, rfl⟩
  rwa [Metric.mem_closedBall, dist_zero_right] at hu

private theorem cap_output_dist (A : Mat k m) (y x : Z k m) :
    dist (PA A y) (PA A x) ≤ dist y.2 x.2 + ‖capOp A‖ * dist y.1 x.1 := by
  have he : PA A y - PA A x = (y.2 - x.2) - capOp A (y.1 - x.1) := by
    change _ = _ - Matrix.toEuclideanLin A (y.1 - x.1)
    simp only [PA, map_sub]
    abel
  rw [dist_eq_norm, he, dist_eq_norm, dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((capOp A).le_opNorm _))

private theorem cap_spatial_dist (A : Mat k m) (y x : Z k m) :
    dist y x ≤ dist (PA A y) (PA A x) + (1 + ‖capOp A‖) * ‖y.1 - x.1‖ := by
  have he : y.2 - x.2 = PA A y - PA A x + capOp A (y.1 - x.1) := by
    change _ = _ + Matrix.toEuclideanLin A (y.1 - x.1)
    simp only [PA, map_sub]
    abel
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, he, dist_eq_norm, add_mul, one_mul]
  refine max_le ?_ ((norm_add_le _ _).trans ?_)
  · exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_left (norm_nonneg _))
  · exact add_le_add le_rfl (((capOp A).le_opNorm _).trans (le_add_of_nonneg_left (norm_nonneg _)))

/-- In one projected cell, both the output and the retained horizontal
displacement are small, with constants independent of the frame. -/
private theorem cap_cell_bounds (hl : l ≤ k) (A : Mat k m) :
    ∃ W D : ℝ, 0 < W ∧ 0 < D ∧ ∀ (x y : Z k m) (n : ℕ) (U : Ortho k),
      y ∈ cellPre hl ((A,x),U) n →
      dist (PA A y) (PA A x) ≤ W * side n ∧
      ‖coords hl U (y.1 - x.1)‖ ≤ D * side n := by
  obtain ⟨B, hB, hfree⟩ := cap_free_bound hl A
  let D := Real.sqrt (max l m) + 1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(1 + B) * D, D, by positivity, hD, ?_⟩
  intro x y n U hy
  change proj hl A U y ∈ spatialCube n (spatialCell n (proj hl A U x)) at hy
  have hp : dist (proj hl A U y) (proj hl A U x) ≤ D * side n :=
    (spatialCube_dist_le hy rfl).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (side_pos n).le)
  rw [Prod.dist_eq, max_le_iff] at hp
  constructor
  · have hout := cap_output_dist (freeColumns hl A U) (proj hl A U y) (proj hl A U x)
    rw [output_proj, output_proj] at hout
    rw [mul_assoc, add_mul, one_mul]
    exact hout.trans (add_le_add hp.2 (mul_le_mul (hfree U) hp.1 dist_nonneg hB.le))
  · have hc : coords hl U (y.1 - x.1) = coords hl U y.1 - coords hl U x.1 := by
      ext j
      simp [coords]
    rw [hc, ← dist_eq_norm]
    exact hp.1

/-- With cap radius `t = D * side n`, the shell and output bounds give
`t / max t d ≤ C * side i`, even for zero horizontal displacement `d`. -/
private theorem cap_scale {n i : ℕ} {D W L d r : ℝ}
    (hD : 0 < D) (hW : 0 < W) (hL : 0 < L) (hr : 0 ≤ r)
    (hs : i = 0 ∨ side n * (2 : ℝ) ^ (i - 1) < r)
    (hb : r ≤ W * side n + L * d) :
    D * side n ≤ ((1 + 2 * W + 2 * D * L) * side i) * max (D * side n) d := by
  have hn := side_pos n
  have hs' : (2 : ℝ) ^ i * side n ≤ side n + 2 * r := by
    cases i with
    | zero =>
      rw [pow_zero, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    | succ j =>
      simp only [Nat.succ_ne_zero, false_or, Nat.add_sub_cancel] at hs
      rw [pow_succ]
      linarith
  rw [show side i = ((2 : ℝ) ^ i)⁻¹ by rw [side, zpow_neg, zpow_natCast],
    mul_right_comm _ _ (max _ _), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = D * ((2 : ℝ) ^ i * side n) := by ring
    _ ≤ D * (side n + 2 * (W * side n + L * d)) :=
      mul_le_mul_of_nonneg_left (hs'.trans (by gcongr)) hD.le
    _ = (1 + 2 * W) * (D * side n) + (2 * D * L) * d := by ring
    _ ≤ _ := by
      rw [add_mul (1 + 2 * W)]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

/-- At a fixed matrix, a common projected cell forces close outputs. On the i-th shell the
probability of sharing the cell is at most a constant times the l-th power of the dyadic ratio.
The constants can depend on the matrix. -/
theorem cap_geometry {k m l : ℕ} (hl : l < k) (h : SphereCap k l hl.le) (A : Mat k m) :
    ∃ W K : ℝ, 0 < W ∧ 0 < K ∧
      (∀ (x y : Z k m) (n : ℕ) (U : Ortho k), y ∈ cellPre hl.le ((A,x),U) n →
        dist (PA A y) (PA A x) ≤ W * side n) ∧
      (∀ (x y : Z k m) (n i : ℕ), (i = 0 ∨ side n * (2 : ℝ) ^ (i - 1) < dist y x) →
        frameLaw k {U | y ∈ cellPre hl.le ((A,x),U) n} ≤
          ENNReal.ofReal (K * side i ^ l)) := by
  obtain ⟨B, hB, hsphere⟩ := h
  obtain ⟨W, D, hW, hD, hcell⟩ := cap_cell_bounds hl.le A
  let L := 1 + ‖capOp A‖
  have hL : 0 < L := by unfold L; positivity
  let C := 1 + 2 * W + 2 * D * L
  have hC : 0 < C := by unfold C; positivity
  refine ⟨W, max 1 B * C ^ l, hW, by positivity,
    fun x y n U hy ↦ (hcell x y n U hy).1, ?_⟩
  intro x y n i hi
  let S := {U : Ortho k | y ∈ cellPre hl.le ((A,x),U) n}
  rcases S.eq_empty_or_nonempty with hS | ⟨U, hU⟩
  · change frameLaw k S ≤ _
    rw [hS, measure_empty]
    exact bot_le
  have hout := (hcell x y n U hU).1
  have hr : dist y x ≤ W * side n + L * ‖y.1 - x.1‖ :=
    (cap_spatial_dist A y x).trans (add_le_add hout le_rfl)
  have hscale : D * side n ≤ (C * side i) * max (D * side n) ‖y.1 - x.1‖ :=
    cap_scale hD hW hL dist_nonneg hi hr
  have ht := mul_pos hD (side_pos n)
  rw [mul_assoc, ← mul_pow]
  rcases le_total ‖y.1 - x.1‖ (D * side n) with hnear | hfar
  · -- Here the shell scale is small enough for the trivial probability bound.
    rw [max_eq_left hnear] at hscale
    have hone : 1 ≤ C * side i :=
      le_of_mul_le_mul_right ((one_mul _).le.trans hscale) ht
    refine (measure_mono (subset_univ _)).trans ?_
    rw [measure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le
      (le_max_left _ _) (one_le_pow₀ hone))
  · -- Otherwise the horizontal displacement is nonzero and controls the cap ratio.
    have hv := ht.trans_le hfar
    rw [max_eq_right hfar] at hscale
    have hratio := (div_le_iff₀ hv).mpr hscale
    have hsub : S ⊆ {V | ‖coords hl.le V (y.1 - x.1)‖ ≤ D * side n} :=
      fun V hV ↦ (hcell x y n V hV).2
    refine (measure_mono hsub).trans ((hsphere _ _ (norm_pos_iff.mp hv) ht).trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (div_nonneg ht.le hv.le) hratio l) (by positivity) (by positivity))

end NullSections
