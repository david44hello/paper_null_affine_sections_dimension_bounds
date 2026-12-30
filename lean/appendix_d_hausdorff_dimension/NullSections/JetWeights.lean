-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.JetRows
public import NullSections.TraceRegion

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.JetRows

open LocalTrace TraceInduction

variable {k m d : ℕ} {Q : Chart k m} {s B M Y : ℝ}

/-- Normalize both kinds of shift by the same radius, including output columns.
Truncation keeps the weight bounded everywhere. For radii below one use zero. -/
def firstWeight (w : Weight k m) (Y : ℝ) (i : Axis k m) : Weight k m := by
  refine ⟨if 1 ≤ Y then
    (Metric.closedBall (0 : Z k m) Y).indicator (fun y ↦ shift i w.val y / Y)
    else fun _ ↦ 0, ?_, ?_⟩
  · split
    · exact ((measurable_shift w.property.1 i).div_const Y).indicator measurableSet_closedBall
    · exact measurable_const
  intro y
  split
  next hY =>
    have hpos := zero_lt_one.trans_le hY
    by_cases hy : y ∈ Metric.closedBall (0 : Z k m) Y
    · rw [indicator_of_mem hy, abs_div, abs_of_pos hpos, div_le_one₀ hpos]
      rcases i with ⟨a, l⟩ | a
      · rw [shift_inl, abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (w.property.2 y)).trans ?_
        exact (PiLp.norm_apply_le y.1 l).trans ((norm_fst_le y).trans (by simpa using hy))
      · rw [shift_inr]
        exact (w.property.2 y).trans hY
    · simp [indicator_of_notMem hy]
  next => simp

theorem shift_ae (hv : Q.Valid d s B M) (hY : 1 ≤ Y) (hK : Q.K ⊆ Metric.closedBall 0 Y)
    (w : Weight k m) (i : Axis k m) :
    shift i w.val =ᵐ[Q.avg] fun y ↦ Y * (firstWeight w Y i).val y := by
  have hpos := zero_lt_one.trans_le hY
  filter_upwards [show ∀ᵐ y ∂Q.avg, y ∈ Q.K from ae_iff.mpr hv.avg_on_K] with y hy
  simp only [firstWeight, ite_eq_left hY, indicator_of_mem (hK hy), mul_div_cancel₀ _ hpos.ne']

theorem first_recover (hv : Q.Valid d s B M) (hY : 1 ≤ Y) (hK : Q.K ⊆ Metric.closedBall 0 Y)
    (w : Weight k m) (i : Axis k m) (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) :
    Q.traceBand (shift i w.val) L u n p.1 p.2 =
      Y * Q.traceBand (firstWeight w Y i).val L u n p.1 p.2 := by
  rw [← Chart.traceBand_const_mul]
  exact Q.traceBand_congr (shift_ae hv hY hK w i) L u n p.1 p.2

theorem second_recover (hv : Q.Valid d s B M) (hY : 1 ≤ Y) (hK : Q.K ⊆ Metric.closedBall 0 Y)
    (w : Weight k m) (i j : Axis k m) (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) :
    Q.traceBand (shift j (shift i w.val)) L u n p.1 p.2 =
      Y ^ 2 * Q.traceBand (firstWeight (firstWeight w Y i) Y j).val L u n p.1 p.2 := by
  rw [sq, mul_assoc, ← first_recover hv hY hK (firstWeight w Y i) j L u n p,
    ← Chart.traceBand_const_mul]
  apply Chart.traceBand_congr
  filter_upwards [shift_ae hv hY hK w i] with y hy
  unfold shift at hy ⊢
  rw [hy, mul_left_comm]

end NullSections.JetRows
