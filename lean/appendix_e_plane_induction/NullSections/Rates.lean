-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Quotient

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m : ℕ}
/-- The real logarithmic exponent at dyadic level n. All asymptotic uses
are at strictly positive masses, with n tending to infinity. -/
def rate (n : ℕ) (x : ℝ) : ℝ := Real.log x / Real.log (side n)

/-- x is at least y up to a loss tending to zero. -/
def Above (x y : ℕ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, y n - ε ≤ x n
/-- The lower limit of the sequence x is at least z. -/
def Lower (x : ℕ → ℝ) (z : ℝ) : Prop := Above x (fun _ => z)
/-- The upper limit of the sequence x is at most z. -/
def Upper (x : ℕ → ℝ) (z : ℝ) : Prop := Above (fun _ => z) x

/-- Logarithmic exponent of the averaged mass with l free columns at level n. -/
def qRate (P : Chart k m) (ω : Draw k m) (l n : ℕ) := rate n (Qcell P ω l n)
/-- Logarithmic exponent of the individual mass with l free columns at level n. -/
def fRate (P : Chart k m) (ω : Draw k m) (l n : ℕ) := rate n (Fcell P ω l n)

/-- Dyadic sides at positive levels are below one. -/
theorem side_lt {n : ℕ} (hn : 0 < n) : side n < 1 := by
  rw [side, zpow_neg, zpow_natCast]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hn.ne')

/-- A positive mass has exponent at least z exactly when it is at most side n ^ z. -/
theorem le_rate_iff {x z : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x) :
    z ≤ rate n x ↔ x ≤ side n ^ z := by
  rw [rate, le_div_iff_of_neg (Real.log_neg (side_pos n) (side_lt hn)),
    ← Real.log_le_log_iff hx (Real.rpow_pos_of_pos (side_pos n) z), Real.log_rpow (side_pos n)]

/-- A positive mass has exponent at most z exactly when it is at least side n ^ z. -/
theorem rate_le_iff {x z : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x) :
    rate n x ≤ z ↔ side n ^ z ≤ x := by
  rw [rate, div_le_iff_of_neg (Real.log_neg (side_pos n) (side_lt hn)),
    ← Real.log_le_log_iff (Real.rpow_pos_of_pos (side_pos n) z) hx, Real.log_rpow (side_pos n)]

/-- A lower exponent can be lowered. -/
theorem Lower.mono {x : ℕ → ℝ} {a b : ℝ} (ha : Lower x a) (h : b ≤ a) : Lower x b := by
  intro ε hε
  filter_upwards [ha ε hε] with n hn using (sub_le_sub h le_rfl).trans hn

end NullSections
