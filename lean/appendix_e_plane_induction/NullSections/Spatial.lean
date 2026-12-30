-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m : ℕ}

-- Localize the bad points to B while measuring each entire cube under μ.
private lemma measure_small_spatialCubes_le (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (B : Set (Z k m)) (n : ℕ) (hf : (spatialCell n '' B).Finite) {t : ℝ} (ht : 0 ≤ t) :
    μ {x ∈ B | (μ (spatialCube n (spatialCell n x))).toReal < t} ≤
      ENNReal.ofReal (((spatialCell n '' B).ncard : ℝ) * t) := by
  classical
  let S := hf.toFinset.filter fun q ↦ (μ (spatialCube n q)).toReal < t
  have hcard : S.card ≤ (spatialCell n '' B).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hf]
    exact Finset.card_filter_le _ _
  calc
    μ {x ∈ B | (μ (spatialCube n (spatialCell n x))).toReal < t}
        ≤ μ (⋃ q ∈ S, spatialCube n q) := by
          apply measure_mono
          rintro x ⟨hx, hsmall⟩
          exact mem_iUnion₂.mpr ⟨spatialCell n x,
            Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr ⟨x, hx, rfl⟩, hsmall⟩, rfl⟩
    _ ≤ ∑ q ∈ S, μ (spatialCube n q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ S, ENNReal.ofReal t := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ht).2
            (Finset.mem_filter.mp hq).2.le
    _ = ENNReal.ofReal ((S.card : ℝ) * t) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ht)

private lemma ae_spatialCube_mass_lower_in_ball (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : Z k m) R → ∀ᶠ n in atTop,
      side n ^ ((m : ℝ) + k + δ) ≤ (μ (spatialCube n (spatialCell n x))).toReal := by
  obtain ⟨C, _, hcount⟩ := spatialCell_closedBall_card_le (k := k) (m := m) hR
  have hsum : Summable (fun n : ℕ ↦ C * side n ^ δ) := by
    have hgeo := summable_geometric_of_lt_one (r := ((2 : ℝ)⁻¹) ^ δ)
      (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) hδ)
    simpa only [side, zpow_neg, zpow_natCast,
      Real.rpow_pow_comm (show (0 : ℝ) ≤ 2⁻¹ by norm_num), inv_pow] using hgeo.mul_left C
  let B := Metric.closedBall (0 : Z k m) R
  let bad (n : ℕ) := {x ∈ B |
    (μ (spatialCube n (spatialCell n x))).toReal < side n ^ ((m : ℝ) + k + δ)}
  have hbad : (∑' n, μ (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum fun n ↦ ?_)
    have ht := Real.rpow_nonneg (side_pos n).le ((m : ℝ) + k + δ)
    refine (measure_small_spatialCubes_le μ B n (hcount n).1 ht).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C * side n ^ (-((k + m : ℕ) : ℝ)) * side n ^ ((m : ℝ) + k + δ) :=
        mul_le_mul_of_nonneg_right (hcount n).2 ht
      _ = C * side n ^ δ := by
        rw [mul_assoc, ← Real.rpow_add (side_pos n), Nat.cast_add,
          add_comm (k : ℝ) (m : ℝ), neg_add_cancel_left]
  filter_upwards [ae_eventually_notMem hbad] with x hx hB
  exact hx.mono fun _ hn ↦ le_of_not_gt fun hlt ↦ hn ⟨hB, hlt⟩

/-- For almost every joint sample, the spatial cell masses are positive at
every level and their upper dyadic exponent is at most `m + k`. -/
theorem spatial_counts {k m : ℕ} (P : Chart k m) :
    ∀ᵐ x ∂P.joint, (∀ n, 0 < P.q n x) ∧ Upper (fun n => rate n (P.q n x)) ((m : ℝ) + k) := by
  -- Take a single full-measure set before choosing a radius for each sample
  -- and a rational loss below each real ε.
  have hall : ∀ᵐ u ∂P.joint.map Prod.snd, ∀ R : ℕ, ∀ δ : {q : ℚ // 0 < (q : ℝ)},
      u ∈ Metric.closedBall (0 : Z k m) ((R : ℝ) + 1) → ∀ᶠ n in atTop,
        side n ^ ((m : ℝ) + k + (δ.val : ℝ)) ≤
          (P.avg (spatialCube n (spatialCell n u))).toReal := by
    rw [P.snd_map]
    exact ae_all_iff.mpr fun R ↦ ae_all_iff.mpr fun δ ↦
      ae_spatialCube_mass_lower_in_ball P.avg (by positivity) δ.property
  filter_upwards [P.q_pos_ae_all, ae_of_ae_map measurable_snd.aemeasurable hall] with x hpos hx
  refine ⟨hpos, ?_⟩
  intro ε hε
  obtain ⟨R, hR⟩ := exists_nat_gt (dist x.2 0)
  have hB : x.2 ∈ Metric.closedBall (0 : Z k m) ((R : ℝ) + 1) :=
    Metric.mem_closedBall.mpr (hR.le.trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨q, hq, hqε⟩ := exists_rat_btwn hε
  filter_upwards [eventually_gt_atTop (0 : ℕ), hx R ⟨q, hq⟩ hB] with n hn hmass
  have hr : rate n (P.q n x) ≤ (m : ℝ) + k + (q : ℝ) := (rate_le_iff hn (hpos n)).mpr hmass
  exact sub_le_iff_le_add.mpr (hr.trans (add_le_add le_rfl hqε.le))

end NullSections
