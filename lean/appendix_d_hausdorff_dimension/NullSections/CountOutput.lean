-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Almost sure lower mass of the occupied output cube -/

private lemma measure_small_outputCubes_le {m : ℕ} (ν : Measure (E m)) [IsFiniteMeasure ν]
    {R : ℝ} (hν : ∀ᵐ u ∂ν, u ∈ Metric.closedBall (0 : E m) R)
    (n : ℕ) (hf : (outputCell n '' Metric.closedBall (0 : E m) R).Finite)
    {t : ℝ} (ht : 0 ≤ t) :
    ν {u | (ν (outputCube n (outputCell n u))).toReal < t} ≤
      ENNReal.ofReal (((outputCell n '' Metric.closedBall (0 : E m) R).ncard : ℝ) * t) := by
  classical
  let S := hf.toFinset.filter fun q ↦ (ν (outputCube n q)).toReal < t
  have hcard : S.card ≤ (outputCell n '' Metric.closedBall (0 : E m) R).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hf]
    exact Finset.card_filter_le _ _
  calc
    ν {u | (ν (outputCube n (outputCell n u))).toReal < t}
        ≤ ν (⋃ q ∈ S, outputCube n q) := by
          apply measure_mono_ae
          filter_upwards [hν] with u hu hsmall
          exact mem_iUnion₂.mpr ⟨outputCell n u,
            Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr ⟨u, hu, rfl⟩, hsmall⟩, rfl⟩
    _ ≤ ∑ q ∈ S, ν (outputCube n q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ S, ENNReal.ofReal t := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ht).2
            (Finset.mem_filter.mp hq).2.le
    _ = ENNReal.ofReal ((S.card : ℝ) * t) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ht)

private lemma ae_outputCube_mass_lower_of_support {m : ℕ} (ν : Measure (E m))
    [IsFiniteMeasure ν] {R : ℝ} (hR : 0 < R)
    (hν : ∀ᵐ u ∂ν, u ∈ Metric.closedBall (0 : E m) R) {z : ℝ} (hz : (m : ℝ) < z) :
    ∀ᵐ u ∂ν, ∀ᶠ n in atTop, side n ^ z ≤ (ν (outputCube n (outputCell n u))).toReal := by
  obtain ⟨C, _, hcount⟩ := outputCell_closedBall_card_le (m := m) hR
  -- The count costs a factor of side n ^ (-m), leaving a summable geometric bound.
  have hsum : Summable (fun n : ℕ ↦ C * side n ^ (z - m)) := by
    have hgeo := summable_geometric_of_lt_one (r := ((2 : ℝ)⁻¹) ^ (z - m))
      (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hz))
    simpa only [side, zpow_neg, zpow_natCast,
      Real.rpow_pow_comm (show (0 : ℝ) ≤ 2⁻¹ by norm_num), inv_pow] using hgeo.mul_left C
  let bad (n : ℕ) := {u | (ν (outputCube n (outputCell n u))).toReal < side n ^ z}
  have hbad : (∑' n, ν (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum fun n ↦ ?_)
    have hs : 0 < side n := by unfold side; positivity
    refine (measure_small_outputCubes_le ν hν n (hcount n).1
      (Real.rpow_nonneg hs.le z)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C * side n ^ (-(m : ℝ)) * side n ^ z :=
        mul_le_mul_of_nonneg_right (hcount n).2 (Real.rpow_nonneg hs.le z)
      _ = C * side n ^ (z - m) := by
        rw [mul_assoc, ← Real.rpow_add hs, neg_add_eq_sub]
  filter_upwards [ae_eventually_notMem hbad] with u hu
  exact hu.mono fun _ hn ↦ le_of_not_gt hn

private lemma ae_outputCube_mass_lower_fixed {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)) [ProbabilityTheory.IsFiniteKernel σ]
    {R : ℝ} (hR : 0 < R)
    (h : ∀ᵐ A ∂ξ, ∀ᵐ x ∂σ A, PA A x ∈ Metric.closedBall (0 : E m) R)
    {z : ℝ} (hz : (m : ℝ) < z) :
    ∀ᵐ p ∂jointSpatialMeasure ξ σ, ∀ᶠ n in atTop,
      side n ^ z ≤ (pushPAKernel σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal := by
  let G (n : ℕ) : Set (Mat k m × Z k m) :=
    {p | side n ^ z ≤ (pushPAKernel σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal}
  have hG : ∀ n, MeasurableSet (G n) := by
    intro n
    -- The cell index ranges over a countable space, so each fixed index suffices.
    have hmass : Measurable (fun a : Mat k m × (Fin m → ℤ) ↦
        pushPAKernel σ a.1 (outputCube n a.2)) :=
      measurable_from_prod_countable_left fun q ↦
        (pushPAKernel σ).measurable_coe (measurableSet_outputCube n q)
    exact measurableSet_le measurable_const (hmass.comp
      (measurable_fst.prodMk ((measurable_outputCell n).comp continuous_PA.measurable))).ennreal_toReal
  suffices hlim : ∀ᵐ p ∂jointSpatialMeasure ξ σ, p ∈ liminf G atTop from
    hlim.mono fun _ hp ↦ mem_liminf_iff_eventually_mem.mp hp
  change liminf G atTop ∈ ae (jointSpatialMeasure ξ σ)
  rw [mem_ae_iff, jointSpatialMeasure_apply ξ σ (MeasurableSet.measurableSet_liminf hG).compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [h] with A hA
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have hν : ∀ᵐ u ∂(σ A).map (PA A), u ∈ Metric.closedBall (0 : E m) R :=
    (ae_map_iff hPA.aemeasurable Metric.isClosed_closedBall.measurableSet).2 hA
  have hx := ae_of_ae_map hPA.aemeasurable
    (ae_outputCube_mass_lower_of_support ((σ A).map (PA A)) hR hν hz)
  have hmem : ∀ᵐ x ∂σ A, (A, x) ∈ liminf G atTop :=
    hx.mono fun _ hu ↦ mem_liminf_iff_eventually_mem.mpr hu
  exact ae_iff.mp hmem

/-- Almost every spatial pair has the eventual lower bound on the mass of its
occupied output cube simultaneously for all real exponents above `m`. -/
theorem ae_outputCube_mass_lower {k m : ℕ} (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ]
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)) [ProbabilityTheory.IsFiniteKernel σ]
    {R : ℝ} (hR : 0 < R)
    (h : ∀ᵐ A ∂ξ, ∀ᵐ x ∂σ A, PA A x ∈ Metric.closedBall (0 : E m) R) :
    ∀ᵐ p ∂jointSpatialMeasure ξ σ, ∀ z : ℝ, (m : ℝ) < z → ∀ᶠ n in atTop,
      side n ^ z ≤ (pushPAKernel σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal := by
  have hrat : ∀ᵐ p ∂jointSpatialMeasure ξ σ, ∀ q : {q : ℚ // (m : ℝ) < (q : ℝ)},
      ∀ᶠ n in atTop, side n ^ (q.val : ℝ) ≤
        (pushPAKernel σ p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal :=
    ae_all_iff.mpr fun q ↦ ae_outputCube_mass_lower_fixed ξ σ hR h q.property
  filter_upwards [hrat] with p hp z hz
  obtain ⟨q, hmq, hqz⟩ := exists_rat_btwn hz
  filter_upwards [hp ⟨q, hmq⟩] with n hn
  have hs : side n ≤ 1 := by
    rw [side, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  exact (Real.rpow_le_rpow_of_exponent_ge (by unfold side; positivity) hs hqz.le).trans hn

end NullSections
