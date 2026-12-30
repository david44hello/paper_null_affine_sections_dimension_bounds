-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Bootstrap

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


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

/-- A fixed problem appearing at every sufficiently small scale inherits the
a.e. product exponent by summation along dyadic sides. -/
theorem ProductTail.exponent {k m : ℕ} {R : ClassOf k m} {a : ℝ}
    (h : ProductTail R a) {P : Chart k m} (hp : ∀ᶠ n in atTop, R n P) :
    P.Exponent a := by
  apply P.exponent_limit
  intro b hb
  obtain ⟨c,hc,hbad⟩ := h 1 (a-b) le_rfl (sub_pos.mpr hb)
  have hu : ∀ᶠ n in atTop,
      P.joint (P.badProd n 1 (a-b) a) ≤ ENNReal.ofReal (side n ^ c) * P.mass := by
    filter_upwards [hp,hbad] with n hn hn' using hn' P hn
  have hm : P.mass ≠ ∞ := measure_ne_top P.joint univ
  filter_upwards [ae_avoid_power_tail hc hm hu] with p hgood
  intro z hz
  filter_upwards [hgood] with n hn
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_ge (side_pos n) (side_le_one n) hz.le)
  by_contra! hno
  apply hn
  refine ⟨n,by simp,?_⟩
  rw [← Real.rpow_add (side_pos n), show -(a-b)+a=b by ring]
  exact hno

end NullSections
