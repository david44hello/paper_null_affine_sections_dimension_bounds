-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Tails

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Scalar estimates for the low pairing bound -/

/-- Truncate the exponent at zero before passing from scale `i` to scale `l`. -/
theorem low_dop_power {m i l n : ℕ} {z η X Y U : ℝ}
    (hi : i ≤ l) (hu : 0 ≤ U) (h : X * Y ≤ U * side n ^ (-η) * side i ^ z) :
    side i ^ (-(m : ℝ)) * Real.sqrt (X * Y) ≤
      Real.sqrt U * side n ^ (-(η / 2)) * side l ^ (min (m : ℝ) (z / 2) - m) := by
  have hi₀ := side_pos i
  have hn₀ := side_pos n
  have hli : side l ≤ side i := by
    unfold side
    exact zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (by exact_mod_cast hi))
  have hsqrt (k : ℕ) (t : ℝ) : Real.sqrt (side k ^ t) = side k ^ (t / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (side_pos k).le, mul_one_div]
  calc
    _ ≤ side i ^ (-(m : ℝ)) * Real.sqrt (U * side n ^ (-η) * side i ^ z) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity)
    _ = Real.sqrt U * side n ^ (-(η / 2)) * side i ^ (z / 2 - m) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ U * side n ^ (-η)), Real.sqrt_mul hu,
        hsqrt, hsqrt, neg_div, sub_eq_add_neg, Real.rpow_add hi₀]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        _ ≤ side i ^ (min (m : ℝ) (z / 2) - m) :=
          Real.rpow_le_rpow_of_exponent_ge hi₀ (side_le_one i)
            (sub_le_sub (min_le_right _ _) le_rfl)
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (side_pos l) hli
          (sub_nonpos.mpr (min_le_left _ _))

/-- Any fixed polynomial loss in the depth is absorbed uniformly for `l ≤ D*n`. -/
theorem absorb_polynomial (D M : ℕ) (C : ℝ) {a b : ℝ} (h : b < a) :
    ∀ᶠ n in atTop, ∀ l ≤ D*n, C * ((l : ℝ) + 2)^M * side n ^ a ≤ side n ^ b := by
  let r := (2⁻¹ : ℝ) ^ (b - a)
  have hr : 1 < r := Real.one_lt_rpow_of_pos_of_lt_one_of_neg
    (by norm_num) (by norm_num) (sub_neg.mpr h)
  have hp := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) M hr).const_mul_left
    (|C| * ((D : ℝ) + 2)^M)
  filter_upwards [hp.eventuallyLE, eventually_ge_atTop 1] with n hn hn₁ l hl
  have hln : (l : ℝ) + 2 ≤ ((D : ℝ) + 2) * n := by
    have : l + 2 ≤ (D + 2) * n := by rw [add_mul]; omega
    exact_mod_cast this
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (side_pos n) a)).mp
  calc
    _ ≤ |C| * (((D : ℝ) + 2) * n)^M :=
      mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) hln M)
        (by positivity) (abs_nonneg C)
    _ = |C| * ((D : ℝ) + 2)^M * (n : ℝ)^M := by rw [mul_pow, mul_assoc]
    _ ≤ r ^ n := by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
        (pow_nonneg (zero_le_one.trans hr.le) n)] at hn
      exact hn
    _ = side n ^ b / side n ^ a := by
      rw [← Real.rpow_sub (side_pos n), side, zpow_neg, zpow_natCast, ← inv_pow,
        ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2⁻¹)]

end NullSections
