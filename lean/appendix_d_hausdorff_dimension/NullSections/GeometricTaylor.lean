-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Gaussian
public import NullSections.Iteration

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Geometric differences on the squared dyadic scales -/

/-- Apply the factors `T - q^(i+r)` for `0 ≤ i < j`, where `T F x = F (q*x)`. -/
private def geomDiff (q : ℝ) (r : ℕ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, F => F
  | j + 1, F => fun x ↦ geomDiff q r j F (q * x) - q ^ (j + r) * geomDiff q r j F x

/-- Move the factor `T - 1` to the outside so that we can use the mean value theorem. -/
private theorem geomDiff_step (q : ℝ) (j : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    geomDiff q 0 (j+1) F x = geomDiff q 1 j F (q * x) - geomDiff q 1 j F x := by
  induction j generalizing x with
  | zero => simp [geomDiff]
  | succ j ih =>
    rw [geomDiff]
    simp only [Nat.add_zero, ih]
    simp only [geomDiff]
    ring

/-- Differentiating the shifted factors lowers all exponents by one. Only continuity
is needed at the left endpoint, which can be the smallest point sampled by the difference. -/
private theorem geomDiff_regular {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (j : ℕ)
    {F : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hF : ContDiffOn ℝ 1 F (Ici (q ^ j * a))) :
    ContinuousOn (geomDiff q 1 j F) (Ici a) ∧
      ∀ x, a < x → HasDerivAt (geomDiff q 1 j F) (q ^ j * geomDiff q 0 j (deriv F) x) x := by
  induction j generalizing a with
  | zero =>
    simp only [geomDiff, pow_zero, one_mul] at hF ⊢
    exact ⟨hF.continuousOn, fun x hx ↦
      ((hF.differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds hx)).hasDerivAt⟩
  | succ j ih =>
    rw [pow_succ, mul_assoc] at hF
    obtain ⟨hc, hd⟩ := ih (mul_pos hq ha) hF
    have hqa : q * a < a := mul_lt_of_lt_one_left ha hq1
    rw [geomDiff]
    constructor
    · have hmaps : MapsTo (fun x ↦ q * x) (Ici a) (Ici (q * a)) :=
        fun _ hx ↦ mul_le_mul_of_nonneg_left hx hq.le
      exact (hc.comp' (continuousOn_const.mul continuousOn_id) hmaps).sub
        ((hc.mono (Ici_subset_Ici.mpr hqa.le)).const_mul _)
    · intro x hx
      have hleft := (hd _ (mul_lt_mul_of_pos_left hx hq)).comp x
        (hasDerivAt_const_mul (x := x) q)
      have hright := (hd x (hqa.trans hx)).const_mul (q ^ (j+1))
      simp only [geomDiff, Nat.add_zero]
      convert hleft.sub hright using 1
      · rfl
      · ring

private theorem geomDiff_bound {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (j : ℕ)
    (F : ℝ → ℝ) (x M : ℝ) (hx : 0 < x) (hM : 0 ≤ M)
    (hF : ContDiffOn ℝ j F (Ici (q ^ j * x)))
    (hD : ∀ u ∈ Icc (q ^ j * x) x, |iteratedDeriv j F u| ≤ M) :
    |geomDiff q 0 j F x| ≤ M * x ^ j := by
  induction j generalizing F x with
  | zero => simpa [geomDiff] using hD x (by simp)
  | succ j ih =>
    rw [Nat.cast_succ, pow_succ, mul_assoc] at hF
    rw [pow_succ, mul_assoc] at hD
    have hqx : q * x < x := mul_lt_of_lt_one_left hx hq1
    obtain ⟨hc, hd⟩ := geomDiff_regular hq hq1 j (mul_pos hq hx) (hF.of_le (by simp))
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (geomDiff q 1 j F)
      (fun y ↦ q ^ j * geomDiff q 0 j (deriv F) y) hqx (hc.mono Icc_subset_Ici_self)
      (fun y hy ↦ hd y hy.1)
    -- The new interval [q^j * y, y] lies strictly inside the old one.
    -- Thus the induction hypothesis applies to the ordinary derivative.
    have hy0 := (mul_pos hq hx).trans hy.1
    have hlo := mul_lt_mul_of_pos_left hy.1 (pow_pos hq j)
    have hdF : ContDiffOn ℝ j (deriv F) (Ici (q ^ j * y)) :=
      ((hF.mono Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi le_rfl).mono
        (Ici_subset_Ioi.mpr hlo)
    have hbound := ih (deriv F) y hy0 hdF (fun u hu ↦ by
      rw [← iteratedDeriv_succ']
      exact hD u ⟨hlo.le.trans hu.1, hu.2.trans hy.2.le⟩)
    rw [geomDiff_step, abs_sub_comm, ← (eq_div_iff (sub_ne_zero.mpr hqx.ne')).mp he,
      abs_mul, abs_mul, abs_of_pos (pow_pos hq j), abs_of_pos (sub_pos.mpr hqx),
      pow_succ x, ← mul_assoc M]
    refine mul_le_mul ?_ (sub_le_self _ (mul_pos hq hx).le) (sub_pos.mpr hqx).le (by positivity)
    apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq.le hq1.le)).trans
    exact hbound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le hy.2.le j) hM)

private theorem side_sq_add (J j : ℕ) :
    side (J+j) ^ 2 = (4 : ℝ)⁻¹ ^ j * side J ^ 2 := by
  have hs (i : ℕ) : side i ^ 2 = (4 : ℝ)⁻¹ ^ i := by
    rw [side, zpow_neg, zpow_natCast, ← inv_pow, pow_right_comm]
    norm_num
  rw [hs, hs, pow_add, mul_comm]

private theorem dop_eq_geomDiff (j : ℕ) (F : ℝ → ℝ) (J : ℕ) :
    KPlane.dop j (fun i ↦ F (side i ^ 2)) J = geomDiff (4 : ℝ)⁻¹ 0 j F (side J ^ 2) := by
  induction j generalizing J with
  | zero => rfl
  | succ j ih =>
    simp only [KPlane.dop, ih, side_sq_add J 1, pow_one, geomDiff, Nat.add_zero]

/-- A bound on the ordinary iterated derivative controls the geometric difference
at the squared dyadic scales, with constant one at every order. -/
theorem geometric_taylor (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℝ) (J : ℕ) (M : ℝ), 0 ≤ M →
      ContDiffOn ℝ j F (Set.Ici (side (J+j)^2)) →
      (∀ u ∈ Set.Icc (side (J+j)^2) (side J ^ 2), |iteratedDeriv j F u| ≤ M) →
      |KPlane.dop j (fun i ↦ F (side i ^ 2)) J| ≤ C * M * side J ^ (2*j) := by
  refine ⟨1, one_pos, ?_⟩
  intro F J M hM hF hD
  rw [side_sq_add] at hF hD
  rw [dop_eq_geomDiff, one_mul, pow_mul]
  exact geomDiff_bound (by norm_num) (by norm_num) j F _ M (pow_pos (side_pos J) 2) hM hF hD

end NullSections
