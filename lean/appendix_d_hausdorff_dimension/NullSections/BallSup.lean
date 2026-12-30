-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Pairing
public import NullSections.CrossBound
public import NullSections.Tails

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Supremal ball masses on a chart -/

namespace Chart

variable {k m : ℕ} (P : Chart k m)

/-- Supremal spatial ball mass over all centers at level `n`. -/
def avgBallSup (n : ℕ) : ℝ :=
  (⨆ x : Z k m, P.avg (Metric.closedBall x (side n))).toReal

/-- Supremal output ball mass over all matrices and centers, including matrices
outside the support of the chart law. -/
def outBallSup (n : ℕ) : ℝ :=
  (⨆ (A : Mat k m) (u : E m), P.out A (Metric.closedBall u (side n))).toReal

theorem avgBallSup_nonneg (n : ℕ) : 0 ≤ P.avgBallSup n := ENNReal.toReal_nonneg

theorem outBallSup_nonneg (n : ℕ) : 0 ≤ P.outBallSup n := ENNReal.toReal_nonneg

theorem out_le_kernel_bound (A : Mat k m) (s : Set (E m)) :
    P.out A s ≤ P.σ.bound := by
  refine (measure_mono (subset_univ s)).trans ?_
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  change (P.σ A).map (PA A) univ ≤ P.σ.bound
  rw [Measure.map_apply hPA MeasurableSet.univ]
  exact P.σ.measure_le_bound A _

theorem ofReal_avgBallSup (n : ℕ) :
    ENNReal.ofReal (P.avgBallSup n) = ⨆ x : Z k m, P.avg (Metric.closedBall x (side n)) := by
  apply ENNReal.ofReal_toReal
  exact ne_top_of_le_ne_top (measure_ne_top P.avg univ)
    (iSup_le fun _ ↦ measure_mono (subset_univ _))

theorem ofReal_outBallSup (n : ℕ) :
    ENNReal.ofReal (P.outBallSup n) =
      ⨆ (A : Mat k m) (u : E m), P.out A (Metric.closedBall u (side n)) := by
  apply ENNReal.ofReal_toReal
  exact ne_top_of_le_ne_top P.σ.bound_ne_top
    (iSup₂_le fun A _ ↦ P.out_le_kernel_bound A _)

theorem avg_ball_le_avgBallSup (n : ℕ) (x : Z k m) :
    P.avg (Metric.closedBall x (side n)) ≤ ENNReal.ofReal (P.avgBallSup n) := by
  rw [P.ofReal_avgBallSup]
  exact le_iSup (fun y ↦ P.avg (Metric.closedBall y (side n))) x

theorem out_ball_le_outBallSup (n : ℕ) (A : Mat k m) (u : E m) :
    P.out A (Metric.closedBall u (side n)) ≤ ENNReal.ofReal (P.outBallSup n) := by
  rw [P.ofReal_outBallSup]
  refine le_iSup_of_le A ?_
  exact le_iSup (fun v ↦ P.out A (Metric.closedBall v (side n))) u

/-- A common bound for all pairs of balls passes to the product of the two suprema. -/
theorem avgBallSup_mul_outBallSup_le (i n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (A : Mat k m) (x : Z k m) (u : E m),
      (P.avg (Metric.closedBall x (side i))).toReal *
        (P.out A (Metric.closedBall u (side n))).toReal ≤ B) :
    P.avgBallSup i * P.outBallSup n ≤ B := by
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_mul (P.avgBallSup_nonneg i),
    P.ofReal_avgBallSup, P.ofReal_outBallSup, ENNReal.iSup_mul]
  simp only [ENNReal.mul_iSup, iSup_le_iff]
  intro x A u
  have hout := ne_top_of_le_ne_top P.σ.bound_ne_top
    (P.out_le_kernel_bound A (Metric.closedBall u (side n)))
  rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.mul_ne_top (measure_ne_top P.avg _) hout) hB,
    ENNReal.toReal_mul]
  exact h A x u

end Chart

/-- A cross bound through level `J` supplies simultaneous spatial and output ball
bounds. The output level `n` is unrestricted. -/
theorem record_balls (k m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (P : Chart k m)
    (S : Set (Sample k m)) (hS : MeasurableSet S) (J : ℕ) (L z : ℝ),
    0 < L → Cross P S J L z →
    ∃ X Y : ℕ → ℝ, (∀ n, 0 ≤ X n ∧ 0 ≤ Y n) ∧
      (∀ n x, (P.cut S hS).avg (Metric.closedBall x (side n)) ≤ ENNReal.ofReal (X n)) ∧
      (∀ n A u, (P.cut S hS).out A (Metric.closedBall u (side n)) ≤ ENNReal.ofReal (Y n)) ∧
      ∀ i ≤ J, ∀ n, X i * Y n ≤ C * L * side i ^ z * max 1 ((side n / side i) ^ m) := by
  obtain ⟨C, hC, hmix⟩ := cut_ball_mul_le_of_cross_bound_mixed (k := k) (m := m)
  refine ⟨C, hC, ?_⟩
  intro P S hS J L z hL hcross
  let Q := P.cut S hS
  refine ⟨Q.avgBallSup, Q.outBallSup, fun n ↦ ⟨Q.avgBallSup_nonneg n, Q.outBallSup_nonneg n⟩,
    Q.avg_ball_le_avgBallSup, Q.out_ball_le_outBallSup, ?_⟩
  intro i hi n
  have hF : 0 ≤ L * side i ^ z := mul_nonneg hL.le (Real.rpow_nonneg (side_pos i).le _)
  rw [mul_assoc C L]
  exact Q.avgBallSup_mul_outBallSup_le i n
    (mul_nonneg (mul_nonneg hC.le hF) (zero_le_one.trans (le_max_left _ _)))
    (hmix P hS i _ hF (fun x hx y hy ↦ hcross x hx y hy i hi) (side n) (side_pos n).le)

end NullSections
