-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Tails

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-- If the measures of the events E n are at most a constant times a positive power of the side,
then almost every point lies in only finitely many of them. -/
theorem ae_avoid_power_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} {c : ℝ} {C : ℝ≥0∞} (hc : 0 < c) (hC : C ≠ ∞)
    (h : ∀ᶠ n in atTop, μ (E n) ≤ ENNReal.ofReal (side n ^ c) * C) :
    ∀ᵐ p ∂μ, ∀ᶠ n in atTop, p ∉ E n := by
  have hsum : Summable (fun n : ℕ ↦ side n ^ c) := by
    have hgeo := summable_geometric_of_lt_one (r := ((2 : ℝ)⁻¹) ^ c)
      (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) hc)
    simpa only [side, zpow_neg, zpow_natCast,
      Real.rpow_pow_comm (show (0 : ℝ) ≤ 2⁻¹ by norm_num), inv_pow] using hgeo
  classical
  let A (n : ℕ) := if μ (E n) ≤ ENNReal.ofReal (side n ^ c) * C then E n else ∅
  have ha : (∑' n, μ (A n)) ≠ ∞ := by
    have hb : (∑' n, ENNReal.ofReal (side n ^ c) * C) ≠ ∞ := by
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top hsum.tsum_ofReal_ne_top hC
    refine ne_top_of_le_ne_top hb (tsum_le_tsum fun n ↦ ?_)
    unfold A
    split
    · assumption
    simp
  filter_upwards [ae_eventually_notMem ha] with p hp
  filter_upwards [h,hp] with n hn hn' using by simpa [A,hn] using hn'

end NullSections
