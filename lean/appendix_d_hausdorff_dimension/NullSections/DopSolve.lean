-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Gaussian

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Solving the dyadic difference recurrence forward -/

private lemma forward_growth (a : ℝ≥0∞) (d : ℕ) :
    a ^ (d + 2) + 2 * a ^ (d + 1) ≤ (a + 1) ^ (d + 2) := by
  calc
    _ = (a * a + 2 * a) * a ^ d := by ring
    _ ≤ (a * a + 2 * a + 1) * (a + 1) ^ d :=
      mul_le_mul' le_self_add (pow_le_pow_left₀ zero_le le_self_add _)
    _ = _ := by ring

/-- The order-`j` bound has degree `M - j` in time. At order `M - 1` use the
top-order estimate directly, so the increment costs only `W`. -/
private lemma forward_recurrence (M l : ℕ) (W : ℝ≥0∞) (D : ℕ → ℕ → ℝ≥0∞)
    (hinit : ∀ j ≤ M, D j 0 ≤ 2 ^ j * W)
    (htop : ∀ i ≤ l, D M i ≤ W)
    (hstep : ∀ j i, D j (i + 1) ≤ D (j + 1) i + D j i) :
    D 0 l ≤ ((l : ℝ≥0∞) + 2) ^ M * W := by
  have bound : ∀ i ≤ l, ∀ j d : ℕ, j + d + 1 = M →
      D j i ≤ ((i : ℝ≥0∞) + 2) ^ (d + 1) * 2 ^ j * W := by
    intro i
    induction i with
    | zero =>
      intro _ j d hj
      refine (hinit j (by omega)).trans ?_
      exact mul_le_mul' (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))) le_rfl
    | succ i ih =>
      intro hi j d hj
      have hil : i ≤ l := by omega
      have hprev := ih hil j d hj
      refine (hstep j i).trans ?_
      rw [Nat.cast_succ, add_right_comm (i : ℝ≥0∞) 1 2]
      cases d with
      | zero =>
        have hnext : D (j + 1) i ≤ 2 ^ j * W := by
          rw [show j + 1 = M by omega]
          exact (htop i hil).trans (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num)))
        exact (add_le_add hnext hprev).trans_eq (by ring)
      | succ d =>
        have hnext := ih hil (j + 1) d (by omega)
        refine (add_le_add hnext hprev).trans ?_
        calc
          _ = (((i : ℝ≥0∞) + 2) ^ (d + 2) + 2 * (i + 2 : ℝ≥0∞) ^ (d + 1)) *
              2 ^ j * W := by ring
          _ ≤ _ := mul_le_mul' (mul_le_mul' (forward_growth _ d) le_rfl) le_rfl
  cases M with
  | zero => simpa using htop l le_rfl
  | succ M => simpa using bound l le_rfl 0 M (by omega)

/-- Forward control of a sequence from its first values and its order-`M`
dyadic differences. All estimates are lower integrals, allowing infinite `W`. -/
theorem forward_solve (M : ℕ) {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℕ → ℝ) (l : ℕ) (W : ℝ≥0∞)
    (h0 : ∀ i ≤ M, (∫⁻ x, ENNReal.ofReal |f x i| ∂μ) ≤ W)
    (hd : ∀ i ≤ l, (∫⁻ x, ENNReal.ofReal |KPlane.dop M (f x) i| ∂μ) ≤ W)
    (hm : ∀ i, Measurable (fun x ↦ f x i)) :
    (∫⁻ x, ENNReal.ofReal |f x l| ∂μ) ≤ ((l : ℝ≥0∞) + 2) ^ M * W := by
  let D (j i : ℕ) := ∫⁻ x, ENNReal.ofReal |KPlane.dop j (f x) i| ∂μ
  have meas (j i : ℕ) : Measurable (fun x ↦ KPlane.dop j (f x) i) := by
    induction j generalizing i with
    | zero => exact hm i
    | succ j ih => exact (ih (i + 1)).sub (measurable_const.mul (ih i))
  have tri (j i : ℕ) : D (j + 1) i ≤ D j (i + 1) + D j i ∧
      D j (i + 1) ≤ D (j + 1) i + D j i := by
    have hq (b : ℝ) : |(4 : ℝ)⁻¹ ^ j * b| ≤ |b| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (4 : ℝ)⁻¹ ^ j by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    have habs : Measurable (fun x ↦ ENNReal.ofReal |KPlane.dop j (f x) i|) :=
      (meas j i).norm.ennreal_ofReal
    dsimp only [D]
    constructor
    · rw [← lintegral_add_right _ habs]
      refine lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      rw [KPlane.dop]
      exact (abs_sub _ _).trans (add_le_add le_rfl (hq _))
    · rw [← lintegral_add_right _ habs]
      refine lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      have h := abs_add_le (KPlane.dop (j + 1) (f x) i)
        ((4 : ℝ)⁻¹ ^ j * KPlane.dop j (f x) i)
      rw [KPlane.dop, sub_add_cancel] at h
      exact h.trans (add_le_add le_rfl (hq _))
  have init (j i : ℕ) (hij : i + j ≤ M) : D j i ≤ 2 ^ j * W := by
    induction j generalizing i with
    | zero => simpa [D, KPlane.dop] using h0 i (by omega)
    | succ j ih =>
      refine (tri j i).1.trans ?_
      exact (add_le_add (ih (i + 1) (by omega)) (ih i (by omega))).trans_eq (by ring)
  exact forward_recurrence M l W D (fun j hj ↦ init j 0 (by omega)) hd
    (fun j i ↦ (tri j i).2)

end NullSections
