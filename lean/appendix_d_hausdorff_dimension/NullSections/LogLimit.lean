-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Restoration
public import NullSections.Iteration
public import NullSections.Targets

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m : ℕ}

namespace Chart

/-- Real thresholds suffice even when the lower limit or the bound is infinite. -/
private theorem le_liminf_iff_real {u : ℕ → EReal} {a : EReal} :
    a ≤ liminf u atTop ↔ ∀ z : ℝ, (z : EReal) < a → ∀ᶠ n in atTop, (z : EReal) ≤ u n := by
  constructor
  · intro h z hz
    exact (eventually_lt_of_lt_liminf (hz.trans_le h)).mono fun _ hn ↦ hn.le
  · intro h
    refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨z, hz, hza⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    exact hz.not_ge (le_liminf_of_le (by isBoundedDefault) (h z hza))

/-- On one conull set the power tests characterize J for every bound.
Eventually the side is below one, so its logarithm reverses the inequality
and the initial side of length one plays no role. -/
theorem ae_power_iff_le_lowerLogExponent (P : Chart k m) :
    ∀ᵐ p ∂P.joint, ∀ a : EReal,
      (∀ z : ℝ, (z : EReal) < a → ∀ᶠ n in atTop, P.product n p ≤ side n ^ z) ↔
        a ≤ P.lowerLogExponent p := by
  filter_upwards [P.cell_masses_pos_ae] with p hp
  intro a
  rw [lowerLogExponent, le_liminf_iff_real]
  refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ eventually_congr ?_
  filter_upwards [tendsto_side.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hpos : 0 < P.product n p := mul_pos (hp n).2.1 (hp n).2.2
  rw [EReal.coe_le_coe_iff, le_div_iff_of_neg (Real.log_neg (side_pos n) hn),
    ← Real.log_rpow (side_pos n), Real.log_le_log_iff hpos (Real.rpow_pos_of_pos (side_pos n) z)]

/-- The power formulation is equivalent to the almost sure lower log bound. -/
theorem exponent_iff_le_lowerLogExponent (P : Chart k m) (a : ℝ) :
    P.Exponent a ↔ ∀ᵐ p ∂P.joint, (a : EReal) ≤ P.lowerLogExponent p := by
  apply eventually_congr
  filter_upwards [P.ae_power_iff_le_lowerLogExponent] with p hp
  simpa only [EReal.coe_lt_coe_iff] using hp a

end Chart

/-- Proposition 2.1 in logarithmic form, recomputing the product and sampling
measure after each measurable joint restriction. -/
theorem productEstimate_iff_lowerLogExponent (P : Chart k m) (s : ℝ) :
    ProductEstimate P s ↔
      (∀ᵐ p ∂P.joint, ((2 * s : ℝ) : EReal) ≤ P.lowerLogExponent p) ∧
      ∀ (S : Set (Sample k m)) (hS : MeasurableSet S),
        ∀ᵐ p ∂(P.cut S hS).joint, ((2 * s : ℝ) : EReal) ≤ (P.cut S hS).lowerLogExponent p := by
  simp only [ProductEstimate, Chart.exponent_iff_le_lowerLogExponent]

end NullSections
