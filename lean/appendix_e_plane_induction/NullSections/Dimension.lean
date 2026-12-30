-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Fixed
public import NullSections.CountOutput
public import NullSections.MassDim

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m j : ℕ} {s B M a : ℝ} {P : Chart k m}

/-- The outputs of a valid chart lie in one fixed ball almost surely. -/
theorem Chart.Valid.output_radius (h : P.Valid j s B M) (hB : 0 ≤ B) :
    ∃ R > 0, ∀ᵐ A ∂P.ξ, ∀ᵐ x ∂P.σ A, PA A x ∈ Metric.closedBall (0 : E m) R := by
  have hball : matBox k m B ⊆ Metric.closedBall (0 : Mat k m) B := by
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff hB]
    exact hA
  have hcmp := ((isCompact_closedBall (0 : Mat k m) B).prod h.compact).image continuous_PA
  obtain ⟨R,hR,hsub⟩ := hcmp.isBounded.subset_closedBall_lt 0 0
  refine ⟨R,hR,?_⟩
  have hξ : ∀ᵐ A ∂P.ξ, A ∈ matBox k m B := ae_iff.mpr h.chart
  filter_upwards [hξ, h.onK] with A hA hσ
  have hK : ∀ᵐ x ∂P.σ A, x ∈ P.K := ae_iff.mpr hσ
  filter_upwards [hK] with x hx using hsub ⟨(A,x), ⟨hball hA,hx⟩, rfl⟩

/-- If the product of the two cell masses has exponent a, the cells of the average have lower
exponent at least a - m. -/
theorem Chart.Valid.spatial_exponent (h : P.Valid j s B M) (hB : 0 ≤ B) (hprod : P.Exponent a) :
    ∀ᵐ x ∂P.avg, ∀ z : ℝ, z < a-m → ∀ᶠ n in atTop,
      (P.avg (spatialCube n (spatialCell n x))).toReal ≤ side n ^ z := by
  obtain ⟨R,hR,hout⟩ := h.output_radius hB
  have out := ae_outputCube_mass_lower P.ξ P.σ hR hout
  have each (z : ℝ) (hz : z < a-m) : ∀ᵐ x ∂P.avg, ∀ᶠ n in atTop,
      (P.avg (spatialCube n (spatialCell n x))).toReal ≤ side n ^ z := by
    obtain ⟨u,hmu,hu⟩ := exists_between (show (m : ℝ) < a-z by linarith)
    let G (n : ℕ) := {x : Z k m |
      (P.avg (spatialCube n (spatialCell n x))).toReal ≤ side n ^ z}
    have hG (n : ℕ) : MeasurableSet (G n) := by
      have hm : Measurable (fun q ↦ P.avg (spatialCube (k := k) (m := m) n q)) :=
        measurable_of_countable _
      exact measurableSet_le (hm.comp (measurable_spatialCell n)).ennreal_toReal measurable_const
    suffices hlim : ∀ᵐ x ∂P.avg, x ∈ liminf G atTop from
      hlim.mono fun _ hx ↦ mem_liminf_iff_eventually_mem.mp hx
    rw [← P.snd_map]
    refine (ae_map_iff (p := fun x ↦ x ∈ liminf G atTop) measurable_snd.aemeasurable
      (MeasurableSet.measurableSet_liminf hG)).mpr ?_
    filter_upwards [hprod, out] with p hp ho
    apply mem_liminf_iff_eventually_mem.mpr
    filter_upwards [hp (z+u) (by linarith), ho u hmu] with n hn hlow
    change P.q n p ≤ side n ^ z
    rw [Real.rpow_add (side_pos n)] at hn
    exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hlow (show 0 ≤ P.q n p from ENNReal.toReal_nonneg)).trans hn)
      (Real.rpow_pos_of_pos (side_pos n) u)
  filter_upwards [ae_all_iff.mpr (fun t : {r : ℚ // (r:ℝ) < a-m} ↦ each t t.property)] with x hx
  intro z hz
  obtain ⟨q,hzq,hq⟩ := exists_rat_btwn hz
  filter_upwards [hx ⟨q,hq⟩] with n hn
  exact hn.trans (Real.rpow_le_rpow_of_exponent_ge (side_pos n) (side_le_one n) hzq.le)

/-- A valid chart of positive mass with product exponent a has a compact set of Hausdorff
dimension at least a - m. -/
theorem Chart.Valid.dimension (h : P.Valid j s B M) (hB : 0 ≤ B) (hmass : 0 < P.mass)
    (hprod : P.Exponent a) : ENNReal.ofReal (a-m) ≤ dimH P.K := by
  have hK : 0 < P.avg P.K := by
    rw [P.mass_eq, ← measure_add_measure_compl h.compact.measurableSet,
      h.avg_on_K, add_zero] at hmass
    exact hmass
  exact le_dimH_of_ae_spatialCube_bound P.avg P.K h.compact hK _ (h.spatial_exponent hB hprod)

end NullSections
