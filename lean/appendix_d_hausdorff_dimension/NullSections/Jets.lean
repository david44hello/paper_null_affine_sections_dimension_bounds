-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Geometry

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

theorem backward_moments {D : ℕ} (a : ℕ → ℝ) {R d e : ℝ}
    (hR : 0 < R) (hd : R < d) (he : 0 ≤ e)
    (h : ∀ l < D, |R * a (l+1) + d * a l| ≤ e) :
    |a 0| ≤ (R/d)^D * |a D| + D * e / R := by
  have hd0 : 0 < d := lt_trans hR hd
  have hRd_nonneg : 0 ≤ R / d := div_nonneg (le_of_lt hR) (le_of_lt hd0)
  have hRd_le_one : R / d ≤ 1 := (div_le_one₀ hd0).mpr (le_of_lt hd)
  have hstep : ∀ x y : ℝ, |R * y + d * x| ≤ e → |x| ≤ (R / d) * |y| + e / R := by
    intro x y hxy
    have heq : d * x = (R * y + d * x) + -(R * y) := by
      rw [add_comm (R * y) (d * x), add_neg_cancel_right]
    have hdx : d * |x| ≤ R * |y| + e := by
      calc
        d * |x| = |d| * |x| := by rw [abs_of_pos hd0]
        _ = |d * x| := (abs_mul d x).symm
        _ = |(R * y + d * x) + -(R * y)| := congrArg abs heq
        _ ≤ |R * y + d * x| + |-(R * y)| := abs_add_le (R * y + d * x) (-(R * y))
        _ = |R * y + d * x| + |R * y| := by rw [abs_neg]
        _ = |R * y + d * x| + R * |y| := by rw [abs_mul, abs_of_pos hR]
        _ ≤ e + R * |y| := add_le_add hxy le_rfl
        _ = R * |y| + e := add_comm e (R * |y|)
    have hxd : |x| ≤ (R / d) * |y| + e / d := by
      calc
        |x| ≤ (R * |y| + e) / d := (le_div_iff₀' hd0).mpr hdx
        _ = (R * |y|) / d + e / d := add_div (R * |y|) e d
        _ = (R / d) * |y| + e / d := by rw [div_mul_eq_mul_div₀ R |y| d]
    have hed : e / d ≤ e / R := div_le_div_of_nonneg_left he hR (le_of_lt hd)
    exact le_trans hxd (add_le_add le_rfl hed)
  have hmain :
      ∀ (n : ℕ) (b : ℕ → ℝ),
        (∀ l < n, |R * b (l + 1) + d * b l| ≤ e) →
        |b 0| ≤ (R / d) ^ n * |b n| + n * e / R := by
    intro n
    induction n with
    | zero =>
      intro b _
      have hz : |b 0| = (R / d) ^ (0 : ℕ) * |b 0| + ((0 : ℕ) : ℝ) * e / R := by
        rw [pow_zero, one_mul, Nat.cast_zero, zero_mul, zero_div, add_zero]
      exact le_of_eq hz
    | succ n ih =>
      intro b hb
      have h0 : |b 0| ≤ (R / d) * |b 1| + e / R :=
        hstep (b 0) (b 1) (hb 0 (Nat.zero_lt_succ n))
      have hshift : ∀ l < n, |R * b ((l + 1) + 1) + d * b (l + 1)| ≤ e :=
        fun l hl ↦ hb (l + 1) (Nat.succ_lt_succ hl)
      have h1 : |b 1| ≤ (R / d) ^ n * |b (n + 1)| + (n : ℝ) * e / R :=
        ih (fun l ↦ b (l + 1)) hshift
      have hne_nonneg : 0 ≤ (n : ℝ) * e / R :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg n) he) (le_of_lt hR)
      have herr : (R / d) * ((n : ℝ) * e / R) ≤ (n : ℝ) * e / R := by
        calc
          (R / d) * ((n : ℝ) * e / R) ≤ 1 * ((n : ℝ) * e / R) :=
            mul_le_mul_of_nonneg_right hRd_le_one hne_nonneg
          _ = (n : ℝ) * e / R := one_mul ((n : ℝ) * e / R)
      calc
        |b 0| ≤ (R / d) * |b 1| + e / R := h0
        _ ≤ (R / d) * ((R / d) ^ n * |b (n + 1)| + (n : ℝ) * e / R) + e / R :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hRd_nonneg) le_rfl
        _ = (R / d) * ((R / d) ^ n * |b (n + 1)|) + (R / d) * ((n : ℝ) * e / R) + e / R := by
          rw [mul_add]
        _ ≤ (R / d) * ((R / d) ^ n * |b (n + 1)|) + (n : ℝ) * e / R + e / R :=
          add_le_add (add_le_add le_rfl herr) le_rfl
        _ = (R / d) ^ (n + 1) * |b (n + 1)| + ((n + 1 : ℕ) : ℝ) * e / R := by
          rw [pow_succ', Nat.cast_add_one, add_mul, one_mul, add_div, mul_assoc, ← add_assoc]
  exact hmain D a h

theorem weighted_moments {ι : Type} (S : Finset ι) (w v : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1) (A B : ℝ)
    (hA : ∑ i ∈ S, w i ≤ A) (hB : ∑ i ∈ S, v i ^ 2 ≤ B) :
    (∑ i ∈ S, w i * |v i|) ^ 2 ≤ A * B := by
  have hw_sq : ∀ i ∈ S, w i ^ 2 ≤ w i := fun i hi ↦ by
    calc
      w i ^ 2 = w i * w i := sq (w i)
      _ ≤ w i * 1 := mul_le_mul_of_nonneg_left (hw i hi).2 (hw i hi).1
      _ = w i := mul_one (w i)
  have hw_sum : ∑ i ∈ S, w i ^ 2 ≤ ∑ i ∈ S, w i := Finset.sum_le_sum hw_sq
  have hw2 : ∑ i ∈ S, w i ^ 2 ≤ A := le_trans hw_sum hA
  have hv_eq : ∑ i ∈ S, |v i| ^ 2 = ∑ i ∈ S, v i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ sq_abs (v i)
  have hv2 : ∑ i ∈ S, |v i| ^ 2 ≤ B := le_trans (le_of_eq hv_eq) hB
  have hw0 : 0 ≤ ∑ i ∈ S, w i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)
  have hA0 : 0 ≤ A := le_trans hw0 hw2
  have hv0 : 0 ≤ ∑ i ∈ S, |v i| ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg |v i|
  exact le_trans (Finset.sum_mul_sq_le_sq_mul_sq S w (fun i ↦ |v i|))
    (mul_le_mul hw2 hv2 hv0 hA0)

end NullSections
