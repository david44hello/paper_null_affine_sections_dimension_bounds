-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ExampleDefs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.Example

private def thinScale (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

private theorem thinScale_pos (n : ℕ) : 0 < thinScale n := by
  unfold thinScale
  positivity

private theorem thinScale_tendsto :
    Tendsto (fun n ↦ (thinScale n : ℝ≥0∞)) atTop (𝓝 0) := by
  have h : Tendsto thinScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [ENNReal.coe_zero] using ENNReal.tendsto_coe.mpr h

/-- A finite cover by open balls with both diameter and total cost controlled. -/
private def thinCovers (s : ℝ) (ε : ℝ≥0∞) : Set CompactSets :=
  {K | ∃ (F : Finset Space) (r : ℝ≥0∞),
    (K : Set Space) ⊆ ⋃ x : F, Metric.eball (x : Space) r ∧
    2 * r ≤ ε ∧ (F.card : ℝ≥0∞) * (2 * r) ^ s < ε}

private theorem thinCovers_residual {s : ℝ} (hs : 0 < s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    thinCovers s ε ∈ residual CompactSets := by
  refine mem_of_superset (residual_of_dense_open isOpen_interior ?_) interior_subset
  refine TopologicalSpace.NonemptyCompacts.dense_setOfPred_finite.mono ?_
  intro K hK
  change (K : Set Space).Finite at hK
  let F := hK.toFinset
  have hd : Tendsto (fun j ↦ 2 * (thinScale j : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := 2) thinScale_tendsto (.inr (by norm_num))
  have hc := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
    (ENNReal.natCast_ne_top F.card) hs).comp hd
  obtain ⟨j, hj, hcost⟩ := ((hd.eventually (gt_mem_nhds hε)).and
    (hc.eventually (gt_mem_nhds hε))).exists
  let r : ℝ≥0∞ := thinScale j
  let U := ⋃ x : F, Metric.eball (x : Space) r
  have hU : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_eball
  have hKU : (K : Set Space) ⊆ U := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hK.mem_toFinset.mpr hx⟩,
      Metric.mem_eball_self (ENNReal.coe_pos.mpr (thinScale_pos j))⟩
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset
    ((TopologicalSpace.NonemptyCompacts.isOpen_subsets_of_isOpen hU).mem_nhds hKU)
    fun _ hL ↦ ⟨F, r, hL, hj.le, hcost⟩

private theorem thinCovers_measure_zero {K : CompactSets} {s : ℝ} (hs : 0 < s)
    (h : ∀ k, K ∈ thinCovers s (thinScale k)) :
    μH[s] (K : Set Space) = 0 := by
  simp only [thinCovers, mem_ofPred_eq] at h
  choose F r hsub hd hc using h
  let B (k : ℕ) (x : F k) := Metric.eball (x : Space) (r k)
  apply nonpos_iff_eq_zero.mp
  refine (Measure.hausdorffMeasure_le_liminf_sum (ι := fun k ↦ ↥(F k)) s (K : Set Space)
    _ thinScale_tendsto B (.of_forall fun k _ ↦ Metric.ediam_eball_le.trans (hd k))
    (.of_forall hsub)).trans ?_
  refine (liminf_le_liminf ?_).trans thinScale_tendsto.liminf_eq.le
  refine Eventually.of_forall fun k ↦ ?_
  calc
    ∑ x : F k, Metric.ediam (B k x) ^ s
        ≤ ∑ _x : F k, (2 * r k) ^ s :=
      Finset.sum_le_sum fun _ _ ↦ ENNReal.rpow_le_rpow Metric.ediam_eball_le hs.le
    _ = ((F k).card : ℝ≥0∞) * (2 * r k) ^ s := by simp [nsmul_eq_mul]
    _ ≤ thinScale k := (hc k).le

/-- A residual set of nonempty compact sets has Hausdorff dimension zero. -/
theorem thin_generic : ∀ᶠ (K : CompactSets) in residual CompactSets, dimH (K : Set Space) = 0 := by
  have h : ∀ᶠ K in residual CompactSets, ∀ n k, K ∈ thinCovers (thinScale n) (thinScale k) :=
    eventually_countable_forall.mpr fun n ↦ eventually_countable_forall.mpr fun k ↦
      thinCovers_residual (NNReal.coe_pos.mpr (thinScale_pos n))
        (ENNReal.coe_pos.mpr (thinScale_pos k))
  filter_upwards [h] with K hK
  apply nonpos_iff_eq_zero.mp
  refine ge_of_tendsto' thinScale_tendsto fun n ↦ ?_
  apply dimH_le_of_hausdorffMeasure_ne_top
  exact (thinCovers_measure_zero (NNReal.coe_pos.mpr (thinScale_pos n)) (hK n)).trans_ne
    ENNReal.zero_ne_top

end NullSections.Example
