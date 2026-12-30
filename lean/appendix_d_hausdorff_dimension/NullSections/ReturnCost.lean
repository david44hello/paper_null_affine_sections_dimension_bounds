-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Bootstrap

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-- Choose the return exponent before the constant C. Up to depth D*n,
half the loss suffices for the exponent change and the fine-scale term. -/
theorem return_cost (D : ℕ) (K V : ℝ) {α ε : ℝ} (hK : 0 < K) (hV : 0 < V)
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ β < α ∧ (∀ j : ℕ, β ≠ 2*(j:ℝ)) ∧
      ∀ C : ℝ, 0 < C → ∀ᶠ n in atTop, ∀ l ≤ D*n, ∀ w : ℝ, 0 ≤ w →
        K * (C * ((V * side n ^ (-(ε/4)) * w) * side l ^ β + side n ^ ((D:ℝ)*α) * w)) ≤
          side n ^ (-ε) * side l ^ α * w := by
  have hden : 0 < 4 * ((D:ℝ) + 1) := by positivity
  obtain ⟨β, hirr, hlo, hβα⟩ := exists_irrational_btwn
    (max_lt hα (sub_lt_self α (div_pos hε hden)))
  obtain ⟨hβ, hclose⟩ := max_lt_iff.mp hlo
  refine ⟨β, hβ, hβα, fun j ↦ ?_, ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using hirr.ne_nat (2*j)
  have hgap : (D:ℝ) * (α - β) ≤ ε/2 - ε/4 := by
    have h : α - β < ε / (4 * ((D:ℝ) + 1)) := by linarith
    linarith [(lt_div_iff₀ hden).mp h]
  intro C hC
  filter_upwards [absorb_constant (C := K * C * (V + 1))
    (show -ε < -(ε/2) by linarith)] with n hn l hl w hw
  have hr := side_pos n
  have ht := side_pos l
  have hdepth : side n ^ (D:ℝ) ≤ side l := by
    simp only [Real.rpow_natCast, side, zpow_neg, zpow_natCast, ← inv_pow]
    rw [← pow_mul, Nat.mul_comm n D]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  have hreturn := compare_depth hr (side_le_one n) hdepth hβα.le hgap
  have hfine : side n ^ ((D:ℝ)*α) ≤ side n ^ (-(ε/2)) * side l ^ α := by
    rw [Real.rpow_mul hr.le]
    refine (Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) hdepth hα.le).trans ?_
    exact le_mul_of_one_le_left (Real.rpow_nonneg ht.le _)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr (side_le_one n) (by linarith))
  calc
    _ = K * (C * (V * (side n ^ (-(ε/4)) * side l ^ β) + side n ^ ((D:ℝ)*α))) * w := by
      ring
    _ ≤ K * (C * (V * (side n ^ (-(ε/2)) * side l ^ α) +
        side n ^ (-(ε/2)) * side l ^ α)) * w := by
      gcongr K * (C * (V * ?_ + ?_)) * w
    _ = K * C * (V + 1) * side n ^ (-(ε/2)) * side l ^ α * w := by ring
    _ ≤ _ := by gcongr

end NullSections
