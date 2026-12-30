-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Mass distribution from dyadic cell estimates -/

private lemma hausdorffMeasure_pos_of_small_ball_bound {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : Set X}
    {z C δ : ℝ} (hmass : 0 < μ K) (hz : 0 ≤ z) (hC : 0 < C) (hδ : 0 < δ)
    (hball : ∀ r : ℝ, 0 < r → r ≤ δ → BallBoundAt μ z C r) :
    0 < Measure.hausdorffMeasure z K := by
  have hle : (ENNReal.ofReal C)⁻¹ • μ ≤ Measure.hausdorffMeasure z := by
    refine Measure.le_hausdorffMeasure z _ (ENNReal.ofReal (δ / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hδ)) ?_
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [measure_empty]
      exact zero_le
    have hfin : Metric.ediam s ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
    have hdiam : Metric.diam s < δ :=
      (ENNReal.toReal_le_of_le_ofReal (half_pos hδ).le hs).trans_lt (half_lt_self hδ)
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff
      (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
    calc
      μ s ≤ ENNReal.ofReal (C * Metric.diam s ^ z) := by
        -- Approach the diameter from above so this also covers sets of diameter zero.
        have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ z)) :=
          ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hz))
        have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ z)) (𝓝[>] (Metric.diam s))
            (𝓝 (ENNReal.ofReal (C * Metric.diam s ^ z))) := hcont.continuousWithinAt
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hdiam)]
          with r hr hrδ
        have hdr : Metric.diam s < r := hr
        have hsub : s ⊆ Metric.closedBall x r := fun y hy ↦
          Metric.mem_closedBall.mpr ((Metric.dist_le_diam_of_mem' hfin hy hx).trans hdr.le)
        exact (measure_mono hsub).trans
          (hball r (Metric.diam_nonneg.trans_lt hdr) (le_of_lt hrδ) x)
      _ = ENNReal.ofReal C * Metric.ediam s ^ z := by
        rw [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hz,
          Metric.diam, ENNReal.ofReal_toReal hfin]
  refine lt_of_lt_of_le ?_ (hle K)
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hmass.ne'

private lemma ballBoundAt_of_dyadic {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {z C : ℝ} {N : ℕ} (hz : 0 ≤ z) (hC : 0 ≤ C)
    (h : ∀ n ≥ N, BallBoundAt μ z C (side n)) {r : ℝ} (hr : 0 < r) (hrN : r ≤ side N) :
    BallBoundAt μ z (C * 2 ^ z) r := by
  have hside (n : ℕ) : side n = (1 / 2 : ℝ) ^ n := by
    simp [side, zpow_neg, one_div, inv_pow]
  rw [hside] at hrN
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hlt : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hr
    (hrN.trans (pow_le_one₀ hhalf.le hlt.le)) hhalf hlt
  have hn : N ≤ n := Nat.lt_succ_iff.mp
    ((pow_right_strictAnti₀ hhalf hlt).lt_iff_gt.mp (hlo.trans_le hrN))
  rw [← hside] at hhi
  have h2 : side n ≤ 2 * r := by
    rw [hside]
    rw [pow_succ] at hlo
    linarith
  intro x
  refine (measure_mono (Metric.closedBall_subset_closedBall hhi)).trans
    ((h n hn x).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hr.le.trans hhi) h2 hz) hC

private lemma exists_restrict_spatialCube_bound {k m : ℕ} (μ : Measure (Z k m))
    [IsFiniteMeasure μ] {K : Set (Z k m)} (hK : MeasurableSet K) (hmass : 0 < μ K)
    {z : ℝ} (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (μ (spatialCube n (spatialCell n x))).toReal ≤ side n ^ z) :
    ∃ (S : Set (Z k m)) (N : ℕ), 0 < μ.restrict S K ∧
      ∀ n ≥ N, ∀ q, μ.restrict S (spatialCube n q) ≤ ENNReal.ofReal (side n ^ z) := by
  let G (N : ℕ) := {x : Z k m | ∀ n ≥ N,
    (μ (spatialCube n (spatialCell n x))).toReal ≤ side n ^ z}
  have hcover : K ≤ᵐ[μ] ⋃ N, K ∩ G N := by
    filter_upwards [h] with x hx hxK
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx
    exact mem_iUnion.mpr ⟨N, hxK, hN⟩
  obtain ⟨N, hN⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (hmass.trans_le (measure_mono_ae hcover)).ne'
  -- Both K and the cubes are measurable, so we can evaluate the restriction on each.
  refine ⟨G N, N, by rwa [Measure.restrict_apply hK], ?_⟩
  intro n hn q
  rw [Measure.restrict_apply (measurableSet_spatialCube n q)]
  rcases (spatialCube n q ∩ G N).eq_empty_or_nonempty with hempty | ⟨x, hx, hxG⟩
  · rw [hempty, measure_empty]
    exact zero_le
  have hq : spatialCell n x = q := hx
  have hbound := hxG n hn
  rw [hq] at hbound
  exact (measure_mono inter_subset_left).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by unfold side; positivity)).mpr hbound)

/-- Almost everywhere dyadic cell decay below `a` forces every compact set of positive
mass to have Hausdorff dimension at least `a`. -/
theorem le_dimH_of_ae_spatialCube_bound {k m : ℕ} (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (K : Set (Z k m)) (hK : IsCompact K) (hmass : 0 < μ K) (a : ℝ)
    (h : ∀ᵐ x ∂μ, ∀ z : ℝ, z < a → ∀ᶠ n in atTop,
      (μ (spatialCube n (spatialCell n x))).toReal ≤ side n ^ z) :
    ENNReal.ofReal a ≤ dimH K := by
  by_contra! hlt
  obtain ⟨d, hd, hda⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  obtain ⟨S, N, hpos, hcube⟩ := exists_restrict_spatialCube_bound μ hK.measurableSet hmass
    (z := (d : ℝ)) (h.mono fun _ hx ↦ hx d (ENNReal.coe_lt_ofReal.mp hda))
  obtain ⟨C, hC, hball⟩ := ballBound_of_spatialCube_bound (k := k) (m := m)
  have hdyadic : ∀ n ≥ N, BallBoundAt (μ.restrict S) d C (side n) :=
    fun n hn ↦ hball n _ (side n ^ (d : ℝ)) (by unfold side; positivity) (hcube n hn)
  apply hd.not_ge
  apply le_dimH_of_hausdorffMeasure_ne_zero
  exact (hausdorffMeasure_pos_of_small_ball_bound hpos d.coe_nonneg
    (C := C * 2 ^ (d : ℝ)) (by positivity) (δ := side N) (by unfold side; positivity)
    (fun _ hr hrN ↦ ballBoundAt_of_dyadic d.coe_nonneg hC.le hdyadic hr hrN)).ne'

end NullSections
