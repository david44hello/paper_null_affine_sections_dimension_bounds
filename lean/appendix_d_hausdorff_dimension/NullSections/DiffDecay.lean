-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Gaussian
public import NullSections.Iteration

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Finite decay estimates for the Gaussian dyadic differences

At order `j` the recurrence has multiplier `4⁻ʲ`, while the desired bound has
ratio `2⁻ᵝ`. Propagate from the initial scale when the multiplier is smaller
and from the terminal scale when it is larger. -/

private theorem diff_side_step (i : ℕ) (β : ℝ) :
    side (i + 1) ^ β = (2⁻¹ : ℝ) ^ β * side i ^ β := by
  have h : side (i + 1) = (2⁻¹ : ℝ) * side i := by
    simp only [side, zpow_neg, zpow_natCast, ← inv_pow]
    rw [pow_succ']
  rw [h, Real.mul_rpow (by norm_num) (side_pos i).le]

private theorem diff_initial {M : ℕ} {W : ℝ} {f : ℕ → ℝ}
    (h0 : ∀ i ≤ M, |f i| ≤ W) (j i : ℕ) (hij : i + j ≤ M) :
    |KPlane.dop j f i| ≤ 2 ^ j * W := by
  induction j generalizing i with
  | zero => simpa [KPlane.dop] using h0 i (by omega)
  | succ j ih =>
    rw [KPlane.dop]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (4 : ℝ)⁻¹ ^ j by positivity)]
    have hq : (4 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (add_le_add (ih (i + 1) (by omega))
      ((mul_le_of_le_one_left (abs_nonneg _) hq).trans (ih i (by omega)))).trans_eq (by ring)

private theorem diff_forward {β r C D W : ℝ} {J : ℕ} {g : ℕ → ℝ}
    (hr : 0 < r) (hW : 0 ≤ W) (hD : C ≤ D * ((2⁻¹ : ℝ) ^ β - r))
    (hinit : |g 0| ≤ D * W)
    (hstep : ∀ i < J, |g (i + 1) - r * g i| ≤ C * W * side i ^ β) :
    ∀ l ≤ J, |g l| ≤ D * W * side l ^ β := by
  intro l hl
  induction l with
  | zero => simpa [side] using hinit
  | succ i ih =>
    have hi : i < J := hl
    calc
      |g (i + 1)| = |g (i + 1) - r * g i + r * g i| := by rw [sub_add_cancel]
      _ ≤ |g (i + 1) - r * g i| + |r * g i| := abs_add_le _ _
      _ ≤ D * ((2⁻¹ : ℝ) ^ β - r) * W * side i ^ β + r * (D * W * side i ^ β) := by
        rw [abs_mul, abs_of_pos hr]
        exact add_le_add ((hstep i hi).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hD hW) (Real.rpow_nonneg (side_pos i).le _)))
          (mul_le_mul_of_nonneg_left (ih hi.le) hr.le)
      _ = D * W * side (i + 1) ^ β := by rw [diff_side_step]; ring

private theorem diff_backward {β r C D W : ℝ} {J : ℕ} {g : ℕ → ℝ}
    (hr : 0 < r) (hW : 0 ≤ W) (hD : C ≤ D * (r - (2⁻¹ : ℝ) ^ β))
    (hend : |g J| ≤ D * W * side J ^ β)
    (hstep : ∀ i < J, |g (i + 1) - r * g i| ≤ C * W * side i ^ β) :
    ∀ l ≤ J, |g l| ≤ D * W * side l ^ β := by
  intro l hl
  induction hl using Nat.decreasingInduction with
  | self => exact hend
  | of_succ i hi ih =>
    apply le_of_mul_le_mul_left _ hr
    calc
      r * |g i| = |g (i + 1) - (g (i + 1) - r * g i)| := by
        rw [sub_sub_cancel, abs_mul, abs_of_pos hr]
      _ ≤ |g (i + 1)| + |g (i + 1) - r * g i| := abs_sub _ _
      _ ≤ D * W * side (i + 1) ^ β + D * (r - (2⁻¹ : ℝ) ^ β) * W * side i ^ β :=
        add_le_add ih ((hstep i hi).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hD hW) (Real.rpow_nonneg (side_pos i).le _)))
      _ = r * (D * W * side i ^ β) := by rw [diff_side_step]; ring

/-- Descend from order `M` to order `a`. Each step uses either the initial
values or the terminal bound at that order, according to the sign of `β - 2j`. -/
private theorem diff_decay_order {M a : ℕ} {β : ℝ} (ha : a ≤ M)
    (hne : ∀ j : ℕ, β ≠ 2 * (j : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℝ) (W : ℝ) (J : ℕ), 0 ≤ W →
      (∀ i ≤ M, |f i| ≤ W) →
      (∀ i ≤ J, |KPlane.dop M f i| ≤ W * side i ^ β) →
      (∀ j : ℕ, a ≤ j → 2 * (j : ℝ) < β → |KPlane.dop j f J| ≤ W * side J ^ β) →
      ∀ l ≤ J, |KPlane.dop a f l| ≤ C * W * side l ^ β := by
  induction ha using Nat.decreasingInduction with
  | self =>
    refine ⟨1, one_pos, fun f W J _ _ hd _ l hl ↦ ?_⟩
    simpa only [one_mul] using hd l hl
  | of_succ j hj ih =>
    obtain ⟨C, _, hnext⟩ := ih
    let r := (4 : ℝ)⁻¹ ^ j
    let q := (2⁻¹ : ℝ) ^ β
    have hr : 0 < r := by unfold r; positivity
    have heq : (2⁻¹ : ℝ) ^ (2 * (j : ℝ)) = r := by
      rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_two]
      unfold r
      norm_num
    rcases lt_or_gt_of_ne (hne j) with hβ | hβ
    · have hgap : 0 < q - r := by
        rw [← heq]
        exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hβ)
      let D := max ((2 : ℝ) ^ j) (C / (q - r))
      have hD : C ≤ D * (q - r) := (div_le_iff₀ hgap).mp (le_max_right _ _)
      refine ⟨D, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
      intro f W J hW h0 hd hend
      apply diff_forward hr hW hD
      · exact (diff_initial h0 j 0 (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)
      · exact fun i hi ↦ hnext f W J hW h0 hd
          (fun k hk ↦ hend k (by omega)) i hi.le
    · have hgap : 0 < r - q := by
        rw [← heq]
        exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hβ)
      let D := max 1 (C / (r - q))
      have hD : C ≤ D * (r - q) := (div_le_iff₀ hgap).mp (le_max_right _ _)
      refine ⟨D, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
      intro f W J hW h0 hd hend
      apply diff_backward hr hW hD
      · exact (hend j le_rfl hβ).trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hW (le_max_left _ _)) (Real.rpow_nonneg (side_pos J).le _))
      · exact fun i hi ↦ hnext f W J hW h0 hd
          (fun k hk ↦ hend k (by omega)) i hi.le

/-- Nonresonant terminal estimate. In particular, for `0 < β < 2M` the
terminal data are exactly the differences of orders `j` with `2j < β`.
The constant is uniform in the terminal level and in the sequence. -/
theorem dop_decay_nonresonant {M : ℕ} {β : ℝ} (hne : ∀ j : ℕ, β ≠ 2 * (j : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℝ) (W : ℝ) (J : ℕ), 0 ≤ W →
      (∀ i ≤ M, |f i| ≤ W) →
      (∀ i ≤ J, |KPlane.dop M f i| ≤ W * side i ^ β) →
      (∀ j : ℕ, 2 * (j : ℝ) < β → |KPlane.dop j f J| ≤ W * side J ^ β) →
      ∀ l ≤ J, |f l| ≤ C * W * side l ^ β := by
  obtain ⟨C, hC, h⟩ := diff_decay_order (Nat.zero_le M) hne
  exact ⟨C, hC, fun f W J hW h0 hd hend ↦ h f W J hW h0 hd (fun j _ ↦ hend j)⟩

private theorem diff_small_beta {β : ℝ} (hβ₂ : β < 2) {j : ℕ} (hj : 1 ≤ j) :
    β < 2 * (j : ℝ) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

/-- Below exponent two the first differences are controlled from the
initial scales. Subtracting `f J` then gives zero terminal data at order zero. -/
theorem dop_decay_sub_terminal {M : ℕ} {β : ℝ} (hM : 1 ≤ M) (hβ : 0 < β) (hβ₂ : β < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℝ) (W : ℝ) (J : ℕ), 0 ≤ W →
      (∀ i ≤ M, |f i| ≤ W) →
      (∀ i ≤ J, |KPlane.dop M f i| ≤ W * side i ^ β) →
      ∀ l ≤ J, |f l - f J| ≤ C * W * side l ^ β := by
  have hne (j : ℕ) : β ≠ 2 * (j : ℝ) := by
    cases j with
    | zero => simpa using hβ.ne'
    | succ j => exact (diff_small_beta hβ₂ (Nat.succ_pos j)).ne
  obtain ⟨C, hC, hfirst⟩ := diff_decay_order hM hne
  have hgap : 0 < 1 - (2⁻¹ : ℝ) ^ β :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
  let D := C / (1 - (2⁻¹ : ℝ) ^ β)
  have hD : 0 < D := div_pos hC hgap
  refine ⟨D, hD, ?_⟩
  intro f W J hW h0 hd
  have h1 := hfirst f W J hW h0 hd
    (fun j hj hjβ ↦ False.elim ((diff_small_beta hβ₂ hj).not_ge hjβ.le))
  apply diff_backward one_pos hW ((div_le_iff₀ hgap).mp (le_refl D))
  · rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hD.le hW) (Real.rpow_nonneg (side_pos J).le _)
  · intro i hi
    rw [one_mul, sub_sub_sub_cancel_right]
    simpa only [KPlane.dop, pow_zero, one_mul] using h1 i hi.le

/-- Finite estimate retaining the terminal value, with no hypothesis at `J`
on the sequence itself. -/
theorem dop_decay_add_terminal {M : ℕ} {β : ℝ} (hM : 1 ≤ M) (hβ : 0 < β) (hβ₂ : β < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℝ) (W : ℝ) (J : ℕ), 0 ≤ W →
      (∀ i ≤ M, |f i| ≤ W) →
      (∀ i ≤ J, |KPlane.dop M f i| ≤ W * side i ^ β) →
      ∀ l ≤ J, |f l| ≤ |f J| + C * W * side l ^ β := by
  obtain ⟨C, hC, h⟩ := dop_decay_sub_terminal hM hβ hβ₂
  refine ⟨C, hC, ?_⟩
  intro f W J hW h0 hd l hl
  calc
    |f l| = |f J + (f l - f J)| := by rw [add_sub_cancel]
    _ ≤ |f J| + |f l - f J| := abs_add_le _ _
    _ ≤ _ := add_le_add le_rfl (h f W J hW h0 hd l hl)

/-- For `0 < β < 2`, just the order-zero terminal bound suffices.
The same constant works simultaneously for every `J` and every `l ≤ J`. -/
theorem dop_decay {M : ℕ} {β : ℝ} (hM : 1 ≤ M) (hβ : 0 < β) (hβ₂ : β < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℝ) (W : ℝ) (J : ℕ), 0 ≤ W →
      (∀ i ≤ M, |f i| ≤ W) →
      (∀ i ≤ J, |KPlane.dop M f i| ≤ W * side i ^ β) →
      |f J| ≤ W * side J ^ β →
      ∀ l ≤ J, |f l| ≤ C * W * side l ^ β := by
  obtain ⟨C, hC, h⟩ := dop_decay_add_terminal hM hβ hβ₂
  refine ⟨1 + C, by positivity, ?_⟩
  intro f W J hW h0 hd hend l hl
  have hside : side J ≤ side l := by
    simp only [side, zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  have hlast := hend.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (side_pos J).le hside hβ.le) hW)
  exact (h f W J hW h0 hd l hl).trans ((add_le_add hlast le_rfl).trans_eq (by ring))

end NullSections
