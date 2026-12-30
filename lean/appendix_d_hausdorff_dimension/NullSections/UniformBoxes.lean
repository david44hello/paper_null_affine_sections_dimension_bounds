-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.TestSquares
public import NullSections.HeatProduct
public import NullSections.JetRows
public import NullSections.TraceRegion

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.TraceInduction

/-! ### Uniform bounds for trace bands on unsheared test boxes

The slowly growing support radius
controls both the width of the matrix box and the cost of its mass estimate.
-/

open MinorCount

variable {k m j : ℕ} {R : ClassOf k m} {s B M θ z : ℝ}

theorem boxSup_zero_eq (Q : Chart k m) (w : Z k m → ℝ) (Y : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) :
    boxSup Q w 0 Y L u n p =
      ⨆ q : LocalTrace.testBox Y n p, |Q.traceBand w L u n q.val.1 q.val.2| ^ 2 := by
  rw [boxSup, shear_zero, id_eq]
  simp only [Chart.localTraceBand, map_zero, sub_zero]

/-- The squared trace at any point of the closed box is bounded by its supremum. -/
theorem sq_le_boxSup_zero {Q : Chart k m} {w : Z k m → ℝ} (hw : Integrable w Q.avg)
    {Y : ℝ} (_hY : 0 < Y) (L : List (Fin m)) (u : ℝ) (n : ℕ) {p q : Tests k m}
    (hq : q ∈ LocalTrace.testBox Y n p) :
    |Q.traceBand w L u n q.1 q.2| ^ 2 ≤ boxSup Q w 0 Y L u n p := by
  rw [boxSup_zero_eq]
  refine le_ciSup (f := fun x : LocalTrace.testBox Y n p ↦
    |Q.traceBand w L u n x.val.1 x.val.2| ^ 2) ?_ ⟨q, hq⟩
  have hc := (Q.continuous_traceBand hw L u n).abs.pow 2
  exact ((LocalTrace.isCompact_testBox Y n p).image hc).bddAbove.mono
    (by rintro _ ⟨x, rfl⟩; exact ⟨x.val, x.property, rfl⟩)

/-- One slow loss bounds the squared box suprema for all weights and all bands. -/
theorem Setting.uniform_boxes (H : Setting R j s B M θ z) {r : DeepChain R z}
    {d : ℕ} {u : ℕ → ℝ} (hu : Window r d u) (L : List (Fin m)) {Y : ℕ → ℝ}
    (hY : Slow r.level Y) (hs : ∀ᶠ i in atTop, 1 ≤ Y i ∧
      (r.Q i).K ⊆ Metric.closedBall 0 (Y i)) :
    ∃ C : ℕ → ℝ, Slow r.level C ∧ ∀ᶠ i in atTop, ∀ (w : Weight k m) (n : ℕ),
      (∫⁻ p, ENNReal.ofReal (boxSup (r.Q i) w.val 0 (Y i) L (u i) n p) ∂(r.Q i).tests) ≤
        ENNReal.ofReal (C i * side n ^ (2 * ((z - θ) / 2 - m - L.length))) := by
  obtain ⟨K, -, htest⟩ := test_square H.hk H.hm H.hB H.common.pos θ z L
  obtain ⟨A, hA, hheat⟩ := H.heat_product hu
  obtain ⟨D, hD, hscale⟩ := H.scale r
  let F (i : ℕ) := outputCoverCost m * Y i ^ (m * k) * D
  have hF : Slow r.level F :=
    ((Slow.const r.tendsto_level (outputCoverCost m)).mul (hY.pow (m * k))).mul
      (Slow.const r.tendsto_level D)
  refine ⟨fun i ↦ K * F i * A i * (M * M),
    (((Slow.const r.tendsto_level K).mul hF).mul hA).mul (Slow.const r.tendsto_level (M * M)), ?_⟩
  filter_upwards [hs, hheat] with i hi ha w n
  have hv := r.valid H.common i
  have hy : 0 < Y i := zero_lt_one.trans_le hi.1
  have hf : 0 ≤ F i := mul_nonneg (mul_nonneg (outputCoverCost_pos m).le
    (pow_nonneg hy.le _)) hD.le
  have hmass : (r.Q i).avg univ ≤ ENNReal.ofReal (M * M) := by
    rw [← Chart.mass_eq]
    exact r.mass_le H.common i
  have hsupp (y : Z k m) (h : (clip w (Y i)).val y ≠ 0) : ‖y.1 - 0‖ ≤ Y i := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp (clip_support w (Y i) h)
  have hb := htest (r.Q i) n (u i) (A i) ((r.Q i).effectiveOutput M n) (F i)
    (hu.pos i).le ha.1 (hscale i n).output_nonneg (min_le_left _ _) hf hmass (ha.2 n)
    (region (r.Q i) B) univ (clip w (Y i)).val 0 (Y i) (region_measurable hv)
    (fun _ hp ↦ region_fst hp) MeasurableSet.univ (by simp) hy
    ((div_le_self (side_pos n).le hi.1).trans (side_le_one n))
    (clip w (Y i)).property.1 (clip w (Y i)).property.2 hsupp (fun q ↦ by
      rw [shear_zero, preimage_id]
      exact (measure_mono inter_subset_right).trans ((hscale i n).testBox_mass_large hi.1 q))
  have heq : boxSup (r.Q i) (clip w (Y i)).val 0 (Y i) L (u i) n =
      boxSup (r.Q i) w.val 0 (Y i) L (u i) n := by
    funext p
    simp only [boxSup_zero_eq, (r.Q i).traceBand_congr (clip_ae hv hi.2 w)]
  rw [heq, Measure.restrict_eq_self_of_ae_mem (region_ae hv)] at hb
  refine (hb.trans (mul_le_mul_right hmass _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul' (mul_self_nonneg M), mul_right_comm]

end NullSections.TraceInduction
