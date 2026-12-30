-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Cross products on a measurable restriction -/

variable {k m : ℕ}

/-- Two occupied cubes give two samples in the cut. The output witness lies over
the prescribed matrix, even when that matrix is exceptional for the chart law. -/
theorem Chart.cut_cube_mul_le_of_cross_bound (P : Chart k m) {S : Set (Sample k m)}
    (hS : MeasurableSet S) (n : ℕ) {F : ℝ} (hF : 0 ≤ F)
    (h : ∀ x ∈ S, ∀ y ∈ S, P.q n x * P.pOut n y ≤ F)
    (A : Mat k m) (a : (Fin k → ℤ) × (Fin m → ℤ)) (b : Fin m → ℤ) :
    ((P.cut S hS).avg (spatialCube n a)).toReal *
      ((P.cut S hS).out A (outputCube n b)).toReal ≤ F := by
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have ha := measurableSet_spatialCube n a
  have hb := measurableSet_outputCube n b
  have havg : (P.cut S hS).avg (spatialCube n a) =
      P.joint (Prod.snd ⁻¹' spatialCube n a ∩ S) := by
    rw [← Chart.snd_map, Measure.map_apply measurable_snd ha]
    change jointSpatialMeasure P.ξ (restrictSpatialKernel P.σ S hS) _ = _
    rw [jointSpatialMeasure_restrictSpatialKernel, Measure.restrict_apply (measurable_snd ha)]
    rfl
  have hout : (P.cut S hS).out A (outputCube n b) =
      P.σ A (PA A ⁻¹' outputCube n b ∩ Prod.mk A ⁻¹' S) := by
    change ((P.σ A).restrict (Prod.mk A ⁻¹' S)).map (PA A) _ = _
    rw [Measure.map_apply hPA hb, Measure.restrict_apply (hPA hb)]
  rw [havg, hout]
  by_cases hx : P.joint (Prod.snd ⁻¹' spatialCube n a ∩ S) = 0
  · simpa [hx] using hF
  by_cases hy : P.σ A (PA A ⁻¹' outputCube n b ∩ Prod.mk A ⁻¹' S) = 0
  · simpa [hy] using hF
  obtain ⟨x, hxa, hxS⟩ := nonempty_of_measure_ne_zero hx
  obtain ⟨y, hyb, hyS⟩ := nonempty_of_measure_ne_zero hy
  have hp := h x hxS (A, y) hyS
  change spatialCell n x.2 = a at hxa
  change outputCell n (PA A y) = b at hyb
  change (P.avg (spatialCube n (spatialCell n x.2))).toReal *
    ((P.σ A).map (PA A) (outputCube n (outputCell n (PA A y)))).toReal ≤ F at hp
  rw [hxa, hyb, ← P.snd_map, Measure.map_apply measurable_snd ha, Measure.map_apply hPA hb] at hp
  exact (mul_le_mul
    (ENNReal.toReal_mono (measure_ne_top P.joint _) (measure_mono inter_subset_left))
    (ENNReal.toReal_mono (measure_ne_top (P.σ A) _) (measure_mono inter_subset_left))
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hp

/-- Apply a cube-to-ball estimate while keeping a nonnegative scalar on both
sides of the mass estimate. Division is needed only for a positive scalar. -/
private theorem mul_mass_le_of_cube_bound {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (cube : ι → Set X) (s : Set X)
    {b F C : ℝ} (hb : 0 ≤ b) (hF : 0 ≤ F) (hC : 0 ≤ C)
    (hball : ∀ M : ℝ, 0 ≤ M → (∀ i, μ (cube i) ≤ ENNReal.ofReal M) →
      μ s ≤ ENNReal.ofReal (C * M))
    (hcube : ∀ i, b * (μ (cube i)).toReal ≤ F) :
    b * (μ s).toReal ≤ C * F := by
  rcases hb.eq_or_lt with rfl | hb
  · rw [zero_mul]
    exact mul_nonneg hC hF
  have hM := div_nonneg hF hb.le
  have hs := hball (F / b) hM fun i ↦
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hM).mpr
      ((le_div_iff₀' hb).mpr (hcube i))
  have hle := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC hM) hs
  rw [← mul_div_assoc] at hle
  exact (le_div_iff₀' hb).mp hle

/-- A ball of radius at least the cell side fits in a box of indices. Count
each coordinate interval before taking the product over the output coordinates. -/
private theorem output_ball_cover (n : ℕ) (u : E m) {t : ℝ} (ht : side n ≤ t) :
    ∃ I : Finset (Fin m → ℤ), Metric.closedBall u t ⊆ ⋃ b ∈ I, outputCube n b ∧
      (I.card : ℝ) ≤ (4 : ℝ) ^ m * (t / side n) ^ m := by
  have ht₀ : 0 < t := (side_pos n).trans_le ht
  have hpow : 0 ≤ (2 : ℝ) ^ n := by positivity
  let lo := fun i : Fin m ↦ ⌊(2 : ℝ) ^ n * (u i - t)⌋
  let hi := fun i : Fin m ↦ ⌊(2 : ℝ) ^ n * (u i + t)⌋
  refine ⟨Fintype.piFinset (fun i ↦ Finset.Icc (lo i) (hi i)), ?_, ?_⟩
  · intro v hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    refine mem_iUnion₂.mpr ⟨outputCell n v, Fintype.mem_piFinset.mpr fun i ↦ ?_, rfl⟩
    have hcoord : |v i - u i| ≤ t := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (v - u) i).trans hv
    rw [abs_le] at hcoord
    exact Finset.mem_Icc.mpr
      ⟨Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith : u i - t ≤ v i) hpow),
       Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith : v i ≤ u i + t) hpow)⟩
  · have hratio : 1 ≤ t / side n := (one_le_div (side_pos n)).mpr ht
    have heq : t / side n = (2 : ℝ) ^ n * t := by
      rw [side, zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm]
    have hcard (i : Fin m) : ((Finset.Icc (lo i) (hi i)).card : ℝ) ≤ 4 * (t / side n) := by
      have hle : lo i ≤ hi i :=
        Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith : u i - t ≤ u i + t) hpow)
      have hlo : (2 : ℝ) ^ n * (u i - t) < (lo i : ℝ) + 1 := Int.lt_floor_add_one _
      have hhi : (hi i : ℝ) ≤ (2 : ℝ) ^ n * (u i + t) := Int.floor_le _
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      linarith
    rw [Fintype.card_piFinset, Nat.cast_prod, ← mul_pow]
    calc
      _ ≤ ∏ _i : Fin m, 4 * (t / side n) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hcard i)
      _ = _ := by simp

/-- Smaller output balls nest inside a ball of the cell side. Enlarging the
radius to `t` costs at most a dimensional constant times the volume ratio. -/
theorem ballBound_of_outputCube_bound_mixed {m : ℕ} :
    ∃ C > 0, ∀ (n : ℕ) (ν : Measure (E m)) (M : ℝ), 0 ≤ M →
      (∀ b, ν (outputCube n b) ≤ ENNReal.ofReal M) →
      ∀ (t : ℝ), 0 ≤ t → ∀ u : E m, ν (Metric.closedBall u t) ≤
        ENNReal.ofReal (C * max 1 ((t / side n) ^ m) * M) := by
  obtain ⟨C, hC, hball⟩ := ballBound_of_outputCube_bound (m := m)
  refine ⟨max C (4 ^ m), hC.trans_le (le_max_left _ _), fun n ν M hM hc t ht u ↦ ?_⟩
  rcases le_total t (side n) with hsmall | hlarge
  · refine (measure_mono (Metric.closedBall_subset_closedBall hsmall)).trans
      ((hball n ν M hM hc u).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      (le_mul_of_one_le_right (hC.le.trans (le_max_left _ _)) (le_max_left _ _))) hM
  obtain ⟨I, hcov, hcard⟩ := output_ball_cover n u hlarge
  have hratio : 0 ≤ (t / side n) ^ m := pow_nonneg (div_nonneg ht (side_pos n).le) _
  calc
    _ ≤ ν (⋃ b ∈ I, outputCube n b) := measure_mono hcov
    _ ≤ ∑ b ∈ I, ν (outputCube n b) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ I, ENNReal.ofReal M := Finset.sum_le_sum fun b _ ↦ hc b
    _ = ENNReal.ofReal ((I.card : ℝ) * M) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (hcard.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) hratio
        (hC.le.trans (le_max_left _ _)))) hM)

/-- Cross bounds at level `n` control the actual restricted ball masses for
every matrix. The output radius `t` can be smaller or larger than `side n`. -/
theorem cut_ball_mul_le_of_cross_bound_mixed {k m : ℕ} :
    ∃ C > 0, ∀ (P : Chart k m) {S : Set (Sample k m)} (hS : MeasurableSet S)
      (n : ℕ) (F : ℝ), 0 ≤ F →
      (∀ x ∈ S, ∀ y ∈ S, P.q n x * P.pOut n y ≤ F) →
      ∀ (t : ℝ), 0 ≤ t → ∀ (A : Mat k m) (x : Z k m) (u : E m),
        ((P.cut S hS).avg (Metric.closedBall x (side n))).toReal *
          ((P.cut S hS).out A (Metric.closedBall u t)).toReal ≤
            C * F * max 1 ((t / side n) ^ m) := by
  obtain ⟨Cs, hCs, hsp⟩ := ballBound_of_spatialCube_bound (k := k) (m := m)
  obtain ⟨Co, hCo, hout⟩ := ballBound_of_outputCube_bound_mixed (m := m)
  refine ⟨Cs * Co, mul_pos hCs hCo, ?_⟩
  intro P S hS n F hF h t ht A x u
  let R := P.cut S hS
  have : IsFiniteMeasure (R.out A) := by
    change IsFiniteMeasure ((R.σ A).map (PA A))
    infer_instance
  -- Hold the output cube fixed while bounding the spatial ball.
  have hcube (b : Fin m → ℤ) :
      (R.avg (Metric.closedBall x (side n))).toReal * (R.out A (outputCube n b)).toReal ≤
        Cs * F := by
    rw [mul_comm]
    refine mul_mass_le_of_cube_bound R.avg (spatialCube n) (Metric.closedBall x (side n))
      ENNReal.toReal_nonneg hF hCs.le (fun M hM hc ↦ hsp n R.avg M hM hc x) ?_
    intro a
    rw [mul_comm]
    exact P.cut_cube_mul_le_of_cross_bound hS n hF h A a b
  -- Now the spatial ball mass is the common scalar for all output cubes.
  have hfactor : 0 ≤ Co * max 1 ((t / side n) ^ m) :=
    mul_nonneg hCo.le (zero_le_one.trans (le_max_left _ _))
  have hprod := mul_mass_le_of_cube_bound (R.out A) (outputCube n) (Metric.closedBall u t)
    ENNReal.toReal_nonneg (mul_nonneg hCs.le hF) hfactor
    (fun M hM hc ↦ hout n (R.out A) M hM hc t ht u) hcube
  exact hprod.trans_eq (by ring)

/-- The same-scale product bound with a constant depending only on `k` and `m`. -/
theorem cut_ball_mul_le_of_cross_bound {k m : ℕ} :
    ∃ C > 0, ∀ (P : Chart k m) {S : Set (Sample k m)} (hS : MeasurableSet S)
      (n : ℕ) (F : ℝ), 0 ≤ F →
      (∀ x ∈ S, ∀ y ∈ S, P.q n x * P.pOut n y ≤ F) →
      ∀ (A : Mat k m) (x : Z k m) (u : E m),
        ((P.cut S hS).avg (Metric.closedBall x (side n))).toReal *
          ((P.cut S hS).out A (Metric.closedBall u (side n))).toReal ≤ C * F := by
  obtain ⟨C, hC, hmix⟩ := cut_ball_mul_le_of_cross_bound_mixed (k := k) (m := m)
  refine ⟨C, hC, ?_⟩
  intro P S hS n F hF h A x u
  simpa [div_self (side_pos n).ne'] using hmix P hS n F hF h (side n) (side_pos n).le A x u

end NullSections
