-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Frequencies

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- Spend part of the frequency decay on the scale of the mollifier.
A strictly smaller exponent handles all possible endpoint logarithms. -/
private theorem taper_le {a : ℝ} (ha : 0 < a) (n i : ℕ) :
    let c := min (a/2) 1
    taper n i * side i ^ a ≤ side n ^ c * side i ^ (a-c) := by
  intro c
  have hc : 0 ≤ c := le_min (by positivity) zero_le_one
  have hc1 : c ≤ 1 := min_le_right _ _
  have hi := side_pos i
  have hn := side_pos n
  have ht : taper n i ≤ (side n / side i)^c := by
    have hr : side n * (2:ℝ)^i = side n / side i := by
      simp only [side,zpow_neg,zpow_natCast,div_inv_eq_mul]
    unfold taper
    rw [hr]
    rcases le_total (side n / side i) 1 with h|h
    · refine (min_le_right _ _).trans ?_
      simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hn hi) h hc1
    · exact (min_le_left _ _).trans (Real.one_le_rpow h hc)
  refine (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hi.le a)).trans_eq ?_
  rw [Real.div_rpow hn.le hi.le, Real.rpow_sub hi]
  ring

/-- The sum over all shells of the taper times a positive power of the shell side is at most a
constant times a positive power of the mollifier side. -/
theorem sum_taper {a : ℝ} (ha : 0 < a) (D : ℝ) (hD : 0 < D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      (∑' i : ℕ, ENNReal.ofReal (D * taper n i) * ENNReal.ofReal (side i ^ a)) ≤
        ENNReal.ofReal (C * side n ^ c) := by
  let c := min (a/2) 1
  have hc : 0 < c := lt_min (by positivity) zero_lt_one
  have hg : 0 < a-c := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self ha))
  let f := fun i => side i ^ (a-c)
  have hs : Summable f := by
    have hgeo := summable_geometric_of_lt_one (r := ((2:ℝ)⁻¹) ^ (a-c))
      (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) hg)
    simpa only [f, side, zpow_neg, zpow_natCast,
      Real.rpow_pow_comm (show (0:ℝ) ≤ 2⁻¹ by norm_num), inv_pow] using hgeo
  have hpos (i : ℕ) : 0 < f i := Real.rpow_pos_of_pos (side_pos i) _
  refine ⟨c,D*(∑' i, f i),hc,mul_pos hD (hs.tsum_pos (fun i => (hpos i).le) 0 (hpos 0)),?_⟩
  intro n
  have hn := side_pos n
  calc
    _ ≤ ∑' i : ℕ, ENNReal.ofReal ((D*side n^c)*f i) := by
      refine tsum_le_tsum fun i => ?_
      have hi := side_pos i
      have ht : 0 ≤ taper n i := by unfold taper; positivity
      rw [← ENNReal.ofReal_mul (mul_nonneg hD.le ht),mul_assoc,mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (taper_le ha n i) hD.le)
    _ = ENNReal.ofReal (D * (∑' i, f i) * side n^c) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (by positivity) (hpos i).le)
        (hs.mul_left _),tsum_mul_left]
      congr 1
      ring

end NullSections
