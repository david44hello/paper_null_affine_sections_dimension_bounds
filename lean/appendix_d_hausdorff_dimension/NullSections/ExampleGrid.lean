-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ExampleDefs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.Example

/-- A maximal packing of a compact set covers it at the same radius. -/
private theorem exists_spaced_cover {K : Set Space} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (d : ℕ) (f : Fin d → Space), (∀ i, f i ∈ K) ∧ Spaced ρ f ∧
      K ⊆ ⋃ i, Metric.closedBall (f i) ρ := by
  let ε : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hε : 0 < ε := hρ
  obtain ⟨C, _, hC, hcover⟩ := Metric.exists_finite_isCover_of_isCompact (half_pos hε).ne' hK
  have hp : Metric.packingNumber ε K < ⊤ := calc
    Metric.packingNumber ε K = Metric.packingNumber (2 * (ε / 2)) K := by
      rw [mul_div_cancel₀ _ two_ne_zero]
    _ ≤ Metric.externalCoveringNumber (ε / 2) K :=
      Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
    _ ≤ C.encard := hcover.externalCoveringNumber_le_encard
    _ < ⊤ := hC.encard_lt_top
  let S := Metric.maximalSeparatedSet ε K
  have hS : S.Finite :=
    Set.encard_lt_top_iff.mp ((Metric.encard_maximalSeparatedSet hp.ne).trans_lt hp)
  let := hS.fintype
  let e := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun i ↦ (e i).val,
    fun i ↦ Metric.maximalSeparatedSet_subset (e i).property, ?_, ?_⟩
  · intro i j hij
    have hsep : Metric.IsSeparated ε S := Metric.isSeparated_maximalSeparatedSet
    have hlt : (ε : ℝ≥0∞) < edist (e i).val (e j).val :=
      hsep (e i).property (e j).property (fun h ↦ hij (e.injective (Subtype.ext h)))
    rw [eDist_nnDist, ENNReal.coe_lt_coe] at hlt
    exact hlt
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.isCover_maximalSeparatedSet hp.ne hx
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change dist x (e i).val ≤ ρ
    rw [hi]
    exact edist_le_coe.mp hxy

/-- Cancel the volume of the unit ball in the finite covering inequality. -/
private theorem pow_five_le_of_cover {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    {d : ℕ} (f : Fin d → Space)
    (hcover : Metric.closedBall (0 : Space) R ⊆ ⋃ i, Metric.closedBall (f i) ρ) :
    R ^ 5 ≤ (d : ℝ) * ρ ^ 5 := by
  have hc : IsCompact (⋃ i, Metric.closedBall (f i) ρ) :=
    isCompact_iUnion fun i ↦ isCompact_closedBall _ _
  have hv := (measureReal_mono (μ := volume) hcover hc.measure_lt_top.ne).trans
    (measureReal_iUnion_fintype_le fun i ↦ Metric.closedBall (f i) ρ)
  have hdim : Module.finrank ℝ Space = 5 := finrank_euclideanSpace_fin
  have hunit : 0 < volume.real (Metric.ball (0 : Space) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  simp only [Measure.addHaar_real_closedBall volume _ hR.le,
    Measure.addHaar_real_closedBall volume _ hρ.le, hdim, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at hv
  exact le_of_mul_le_mul_right hv hunit

/-- At sufficiently small scales, the packing bound from volume beats the exponent `power n`. -/
theorem grid_supply : GridSupply := by
  intro n δ hδ
  have hexp : power n - 5 < 0 := by
    have hpos : 0 < localRadius n := by unfold localRadius; positivity
    exact sub_neg.mpr (sub_lt_self _ hpos)
  have hlim : Tendsto (fun r : ℝ ↦ (δ / 6) ^ 5 * r ^ (power n - 5)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero hexp).const_mul_atTop (by positivity)
  obtain ⟨r, hlarge, hr, hr₁⟩ :=
    ((hlim.eventually (eventually_gt_atTop (n : ℝ))).and
      (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  have hρ : 0 < 3 * r := by positivity
  obtain ⟨d, f, hf, hsep, hcover⟩ :=
    exists_spaced_cover (isCompact_closedBall (0 : Space) (δ / 2)) hρ
  refine ⟨r, d, f, hr, hr₁, ?_, hsep, ?_⟩
  · intro i
    have hi := Metric.mem_closedBall.mp (hf i)
    rw [dist_zero_right] at hi
    exact hi.trans_lt (half_lt_self hδ)
  · have hcount : (δ / 6) ^ 5 ≤ (d : ℝ) * r ^ 5 := by
      apply le_of_mul_le_mul_right _ (show 0 < (3 : ℝ) ^ 5 by positivity)
      rw [← mul_pow, show δ / 6 * 3 = δ / 2 by ring, mul_assoc, ← mul_pow, mul_comm r]
      exact pow_five_le_of_cover (half_pos hδ) hρ f hcover
    calc
      (n : ℝ) < (δ / 6) ^ 5 * r ^ (power n - 5) := hlarge
      _ ≤ ((d : ℝ) * r ^ 5) * r ^ (power n - 5) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = (d : ℝ) * r ^ power n := by
        rw [mul_assoc, Real.rpow_sub hr, Real.rpow_ofNat, mul_div_cancel₀ _ (by positivity)]

end NullSections.Example
