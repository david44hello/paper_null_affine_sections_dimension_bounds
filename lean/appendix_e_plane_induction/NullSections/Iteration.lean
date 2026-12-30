-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Defs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-- Dyadic sides are positive. -/
theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

/-- Dyadic sides are at most one. -/
theorem side_le_one (n : ℕ) : side n ≤ 1 := by
  unfold side
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- Dyadic sides tend to zero. -/
theorem tendsto_side : Tendsto side atTop (𝓝 0) := by
  change Tendsto (fun n ↦ side n) atTop (𝓝 0)
  simpa [side, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))

/-- Positive powers of the dyadic sides tend to zero. -/
theorem side_power_small {a : ℝ} (ha : 0 < a) : Tendsto (fun n ↦ side n ^ a) atTop (𝓝 0) := by
  simpa [Real.zero_rpow ha.ne'] using tendsto_side.rpow_const (p := a) (Or.inr ha.le)

variable {k m : ℕ}

end NullSections
