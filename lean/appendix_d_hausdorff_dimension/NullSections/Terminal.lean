-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.DiffDecay

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Dyadic differences with terminal errors

At order `j` the terminal error scales like `side i ^ (2*j)`. In the backward
recurrence the error from order `j+1` therefore costs only `side i ^ 2` after
normalization. A bounded weight accounts for all these costs. -/

private theorem terminal_side_succ (i : ℕ) :
    side (i + 1) = (2⁻¹ : ℝ) * side i := by
  simp only [side, zpow_neg, zpow_natCast, ← inv_pow]
  rw [pow_succ']

private theorem terminal_rpow_succ (i : ℕ) (β : ℝ) :
    side (i + 1) ^ β = (2⁻¹ : ℝ) ^ β * side i ^ β := by
  rw [terminal_side_succ, Real.mul_rpow (by norm_num) (side_pos i).le]

private theorem terminal_initial {M : ℕ} {W : ℝ} {f : ℕ → ℝ}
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

private theorem terminal_forward {β r C D W : ℝ} {J : ℕ} {g : ℕ → ℝ}
    (hr : 0 < r) (hW : 0 ≤ W) (hD : C ≤ D * ((2⁻¹ : ℝ) ^ β - r))
    (hinit : |g 0| ≤ D * W)
    (hstep : ∀ i < J, |g (i + 1) - r * g i| ≤ C * (W * side i ^ β)) :
    ∀ l ≤ J, |g l| ≤ D * (W * side l ^ β) := by
  intro l hl
  induction l with
  | zero => simpa [side] using hinit
  | succ i ih =>
    have hi : i < J := hl
    calc
      |g (i + 1)| = |g (i + 1) - r * g i + r * g i| := by rw [sub_add_cancel]
      _ ≤ |g (i + 1) - r * g i| + |r * g i| := abs_add_le _ _
      _ ≤ D * ((2⁻¹ : ℝ) ^ β - r) * (W * side i ^ β) + r * (D * (W * side i ^ β)) := by
        rw [abs_mul, abs_of_pos hr]
        exact add_le_add ((hstep i hi).trans (mul_le_mul_of_nonneg_right hD
          (mul_nonneg hW (Real.rpow_nonneg (side_pos i).le _))))
          (mul_le_mul_of_nonneg_left (ih hi.le) hr.le)
      _ = D * (W * side (i + 1) ^ β) := by rw [terminal_rpow_succ]; ring

private def terminalWeight (i : ℕ) : ℝ := (3 + 4 * side i ^ 2) / 3

private theorem terminalWeight_succ (i : ℕ) :
    terminalWeight (i + 1) = terminalWeight i - side i ^ 2 := by
  unfold terminalWeight
  rw [terminal_side_succ]
  ring

private theorem terminal_backward {β r C D W E : ℝ} {j J : ℕ} {g : ℕ → ℝ}
    (hr : 0 < r) (hscale : (2⁻¹ : ℝ) ^ (2 * j) = r)
    (hW : 0 ≤ W) (hE : 0 ≤ E) (hD : 1 ≤ D) (hgap : C ≤ D * (r - (2⁻¹ : ℝ) ^ β))
    (hend : |g J| ≤ E * side J ^ (2 * j))
    (hstep : ∀ i < J, |g (i + 1) - r * g i| ≤
      C * (W * side i ^ β + E * side i ^ (2 * (j + 1)))) :
    ∀ l ≤ J, |g l| ≤ (7 / 3 * D) * (W * side l ^ β + E * side l ^ (2 * j)) := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hC : C ≤ D * r := hgap.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hD₀)
  have bound (l : ℕ) (hl : l ≤ J) :
      |g l| ≤ D * (W * side l ^ β + terminalWeight l * (E * side l ^ (2 * j))) := by
    induction hl using Nat.decreasingInduction with
    | self =>
      have hB : 1 ≤ terminalWeight J := by
        unfold terminalWeight
        linarith [sq_nonneg (side J)]
      have he := mul_nonneg hE (pow_nonneg (side_pos J).le (2 * j))
      have hw := mul_nonneg hW (Real.rpow_nonneg (side_pos J).le β)
      exact hend.trans ((le_mul_of_one_le_left he hB).trans
        ((le_add_of_nonneg_left hw).trans (le_mul_of_one_le_left
          (add_nonneg hw (mul_nonneg (zero_le_one.trans hB) he)) hD)))
    | of_succ i hi ih =>
      have hs : |g (i + 1) - r * g i| ≤
          D * (r - (2⁻¹ : ℝ) ^ β) * (W * side i ^ β) +
          D * r * (E * side i ^ (2 * (j + 1))) := by
        refine (hstep i hi).trans ?_
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hgap
          (mul_nonneg hW (Real.rpow_nonneg (side_pos i).le _)))
          (mul_le_mul_of_nonneg_right hC (mul_nonneg hE (pow_nonneg (side_pos i).le _)))
      apply le_of_mul_le_mul_left _ hr
      calc
        r * |g i| = |g (i + 1) - (g (i + 1) - r * g i)| := by
          rw [sub_sub_cancel, abs_mul, abs_of_pos hr]
        _ ≤ |g (i + 1)| + |g (i + 1) - r * g i| := abs_sub _ _
        _ ≤ _ := (add_le_add ih hs).trans_eq (by
          rw [terminal_rpow_succ, terminalWeight_succ, terminal_side_succ, mul_pow,
            hscale, Nat.mul_succ, pow_add]
          ring)
  intro l hl
  have hB : terminalWeight l ≤ 7 / 3 := by
    unfold terminalWeight
    linarith [pow_le_one₀ (side_pos l).le (side_le_one l) (n := 2)]
  refine (bound l hl).trans ?_
  rw [mul_comm (7 / 3 : ℝ) D, mul_assoc, mul_add (7 / 3 : ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left (mul_nonneg hW (Real.rpow_nonneg (side_pos l).le _)) (by norm_num))
    (mul_le_mul_of_nonneg_right hB (mul_nonneg hE (pow_nonneg (side_pos l).le _)))) hD₀

/-- Above the threshold the estimate is independent of the terminal data.
Below it we keep the natural power of the side length in the error. -/
private theorem terminal_decay_order {M a : ℕ} {β : ℝ} (ha : a ≤ M)
    (hne : ∀ j : ℕ, β ≠ 2 * (j : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℝ) (W E : ℝ) (J : ℕ), 0 ≤ W → 0 ≤ E →
      (∀ i ≤ M, |f i| ≤ W) →
      (∀ i ≤ J, |KPlane.dop M f i| ≤ W * side i ^ β) →
      (∀ j : ℕ, j < M → 2 * (j : ℝ) < β → |KPlane.dop j f J| ≤ E * side J ^ (2 * j)) →
      ∀ l ≤ J, |KPlane.dop a f l| ≤
        C * (W * side l ^ β + (if 2 * (a : ℝ) < β then E else 0) * side l ^ (2 * a)) := by
  induction ha using Nat.decreasingInduction with
  | self =>
    refine ⟨1, one_pos, fun f W E J _ hE _ hd _ l hl ↦ ?_⟩
    rw [one_mul]
    refine (hd l hl).trans (le_add_of_nonneg_right (mul_nonneg ?_ (pow_nonneg (side_pos l).le _)))
    split
    · exact hE
    · exact le_rfl
  | of_succ j hj ih =>
    obtain ⟨C, hC, hnext⟩ := ih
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
      intro f W E J hW hE h0 hd hend
      simp only [ite_eq_right hβ.not_gt, zero_mul, add_zero]
      apply terminal_forward hr hW hD
      · exact (terminal_initial h0 j 0 (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)
      · intro i hi
        have hβ' : ¬ 2 * ((j + 1 : ℕ) : ℝ) < β := by push_cast; linarith
        simpa only [ite_eq_right hβ', zero_mul, add_zero, KPlane.dop, r] using
          hnext f W E J hW hE h0 hd hend i hi.le
    · have hgap : 0 < r - q := by
        rw [← heq]
        exact sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hβ)
      let D := max 1 (C / (r - q))
      have hD : C ≤ D * (r - q) := (div_le_iff₀ hgap).mp (le_max_right _ _)
      have hD₁ : 1 ≤ D := le_max_left _ _
      refine ⟨7 / 3 * D, mul_pos (by norm_num) (zero_lt_one.trans_le hD₁), ?_⟩
      intro f W E J hW hE h0 hd hend
      simp only [ite_eq_left hβ]
      have hscale : (2⁻¹ : ℝ) ^ (2 * j) = r := by
        rw [pow_mul, show (2⁻¹ : ℝ) ^ 2 = 4⁻¹ by norm_num]
      apply terminal_backward hr hscale hW hE hD₁ hD (hend j hj hβ)
      intro i hi
      refine (hnext f W E J hW hE h0 hd hend i hi.le).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (side_pos i).le _))) hC.le)
      split
      · exact le_rfl
      · exact hE

/-- Nonresonant decay with a uniform additive error. Only orders below both
`M` and `β / 2` require terminal bounds. -/
theorem dop_decay_with_error {M : ℕ} {β : ℝ} (hβ : 0 < β)
    (hne : ∀ j : ℕ, β ≠ 2 * (j : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℕ → ℝ) (W E : ℝ) (J : ℕ), 0 ≤ W → 0 ≤ E →
      (∀ i ≤ M, |f i| ≤ W) →
      (∀ i ≤ J, |KPlane.dop M f i| ≤ W * side i ^ β) →
      (∀ j : ℕ, j < M → 2 * (j : ℝ) < β → |KPlane.dop j f J| ≤ E * side J ^ (2 * j)) →
      ∀ l ≤ J, |f l| ≤ C * (W * side l ^ β + E) := by
  simpa only [KPlane.dop, Nat.cast_zero, mul_zero, ite_eq_left hβ, pow_zero, mul_one] using
    terminal_decay_order (Nat.zero_le M) hne

end NullSections
