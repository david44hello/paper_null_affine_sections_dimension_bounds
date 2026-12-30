-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- All possible horizontal indices after centering the grid at the base point. -/
private def horizontalGrid (k i : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-((2 : ℤ) ^ i)) ((2 : ℤ) ^ i)

private theorem horizontalGrid_card (k i : ℕ) :
    ((horizontalGrid k i).card : ℝ) ≤ (3 : ℝ) ^ k * (2 : ℝ) ^ (i * k) := by
  have h : (Finset.Icc (-((2 : ℤ) ^ i)) ((2 : ℤ) ^ i)).card ≤ 3 * (2 : ℕ) ^ i := by
    rw [Int.card_Icc]
    have hpow : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have he : ((2 : ℕ) ^ i : ℤ) = (2 : ℤ) ^ i := by push_cast; rfl
    omega
  rw [pow_mul, ← mul_pow]
  simp only [horizontalGrid, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) k

private theorem mem_horizontalGrid {k : ℕ} {n i : ℕ} {u : E k}
    (hu : ‖u‖ ≤ side n * (2 : ℝ) ^ i) : horizCell n u ∈ horizontalGrid k i := by
  simp only [horizontalGrid, Fintype.mem_piFinset, Finset.mem_Icc, horizCell]
  intro j
  have hpow : 0 < (2 : ℝ) ^ n := by positivity
  have h : |(2 : ℝ) ^ n * u j| ≤ (2 : ℝ) ^ i := by
    rw [abs_mul, abs_of_pos hpow, ← Real.norm_eq_abs]
    calc
      _ ≤ (2 : ℝ) ^ n * (side n * (2 : ℝ) ^ i) :=
        mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le u j).trans hu) hpow.le
      _ = _ := by rw [side, zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel₀ hpow.ne', one_mul]
  rw [abs_le] at h
  exact ⟨Int.le_floor.mpr (by push_cast; exact h.1),
    Int.floor_le_iff.mpr (by push_cast; linarith [h.2])⟩

/-- In one translated horizontal cell the output restriction bounds the vertical
distance as well, since the vertical coordinate is the output plus the linear part. -/
private theorem horizontal_diameter {k m : ℕ} (A : Mat k m) {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (x y z : Z k m),
      horizCell n (y.1 - x.1) = horizCell n (z.1 - x.1) →
      dist (PA A y) (PA A x) ≤ C * side n →
      dist (PA A z) (PA A x) ≤ C * side n →
      dist y z ≤ D * side n := by
  let L : E k →L[ℝ] E m := (Matrix.toEuclideanLin A).toContinuousLinearMap
  refine ⟨max (Real.sqrt k) (2 * C + ‖L‖ * Real.sqrt k),
    lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro n x y z hcell hy hz
  have ht := side_pos n
  have hh : dist y.1 z.1 ≤ Real.sqrt k * side n := by
    rw [← dist_sub_right _ _ x.1]
    exact outputCube_dist_le (j := n) (q := horizCell n (z.1 - x.1)) hcell rfl
  have hp : dist (PA A y) (PA A z) ≤ 2 * C * side n := by
    calc
      _ ≤ dist (PA A y) (PA A x) + dist (PA A z) (PA A x) := dist_triangle_right _ _ _
      _ ≤ C * side n + C * side n := add_le_add hy hz
      _ = _ := by ring
  have hl : dist (L y.1) (L z.1) ≤ ‖L‖ * (Real.sqrt k * side n) := by
    calc
      _ ≤ ‖L‖ * dist y.1 z.1 := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact L.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  rw [Prod.dist_eq, max_mul_of_nonneg _ _ ht.le]
  refine max_le_max hh ?_
  calc
    dist y.2 z.2 = dist (PA A y + L y.1) (PA A z + L z.1) := by simp [PA, L]
    _ ≤ dist (PA A y) (PA A z) + dist (L y.1) (L z.1) := dist_add_add_le _ _ _ _
    _ ≤ 2 * C * side n + ‖L‖ * (Real.sqrt k * side n) := add_le_add hp hl
    _ = _ := by ring

/-- A nonempty piece fits in the ball about any of its points. For radii
above one the total mass bound gives the same estimate. -/
private theorem horizontal_piece_mass {k m : ℕ} {μ : Measure (Z k m)} {s M : ℝ}
    (hs : 0 ≤ s) (hM : 0 < M) (hb : μ univ ≤ ENNReal.ofReal M)
    (hg : AllScaleBallBound μ s M) {r : ℝ} (hr : 0 < r) (T : Set (Z k m))
    (hd : ∀ y ∈ T, ∀ z ∈ T, dist y z ≤ r) :
    μ T ≤ ENNReal.ofReal (M * r ^ s) := by
  rcases le_total r 1 with h | h
  · rcases T.eq_empty_or_nonempty with he | ⟨z, hz⟩
    · simp [he]
    exact (measure_mono (show T ⊆ Metric.closedBall z r from
      fun y hy ↦ hd y hy z hz)).trans (hg r hr h z)
  exact (measure_mono (subset_univ T)).trans (hb.trans
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hM.le (Real.one_le_rpow h hs))))

/-- Individual mass inside a spatial ball with an additional output constraint.
The translated horizontal grid contributes at most `3^k * 2^(i*k)` pieces. -/
theorem horizontal_cover {k m : ℕ} (A : Mat k m) (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M) (hb : μ univ ≤ ENNReal.ofReal M)
    (hg : AllScaleBallBound μ s M) (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : Z k m) (n i : ℕ),
      μ {y | dist y x ≤ side n * (2 : ℝ) ^ i ∧ dist (PA A y) (PA A x) ≤ C * side n} ≤
        ENNReal.ofReal (K * side n ^ s * (2 : ℝ) ^ (i * k)) := by
  obtain ⟨D, hD, hd⟩ := horizontal_diameter A hC
  refine ⟨3 ^ k * M * D ^ s, by positivity, ?_⟩
  intro x n i
  have ht := side_pos n
  let S := {y : Z k m | dist y x ≤ side n * (2 : ℝ) ^ i ∧
    dist (PA A y) (PA A x) ≤ C * side n}
  let T (q : Fin k → ℤ) := {y ∈ S | horizCell n (y.1 - x.1) = q}
  have hcov : S ⊆ ⋃ q ∈ horizontalGrid k i, T q := by
    intro y hy
    have hxy : dist y.1 x.1 ≤ side n * (2 : ℝ) ^ i := by
      have h := hy.1
      rw [Prod.dist_eq] at h
      exact (max_le_iff.mp h).1
    rw [dist_eq_norm] at hxy
    exact mem_iUnion₂.mpr ⟨_, mem_horizontalGrid hxy, hy, rfl⟩
  have hpiece (q : Fin k → ℤ) : μ (T q) ≤ ENNReal.ofReal (M * (D * side n) ^ s) := by
    apply horizontal_piece_mass hs hM hb hg (mul_pos hD ht)
    intro y hy z hz
    exact hd n x y z (hy.2.trans hz.2.symm) hy.1.2 hz.1.2
  calc
    μ S ≤ μ (⋃ q ∈ horizontalGrid k i, T q) := measure_mono hcov
    _ ≤ ∑ q ∈ horizontalGrid k i, μ (T q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ horizontalGrid k i, ENNReal.ofReal (M * (D * side n) ^ s) :=
      Finset.sum_le_sum fun q _ ↦ hpiece q
    _ = ENNReal.ofReal (((horizontalGrid k i).card : ℝ) * (M * (D * side n) ^ s)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp
    _ ≤ ENNReal.ofReal ((3 ^ k * (2 : ℝ) ^ (i * k)) * (M * (D * side n) ^ s)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (horizontalGrid_card k i)
        (by positivity))
    _ = _ := by rw [Real.mul_rpow hD.le ht.le]; congr 1; ring

end NullSections
