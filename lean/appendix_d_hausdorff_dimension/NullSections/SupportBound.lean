-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Fixed
public import NullSections.Shells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


theorem support_mass_bound (k m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ],
      μ (Metric.closedBall 0 R)ᶜ = 0 →
      ∀ t X : ℝ, 0 < t → t ≤ 1 → 0 ≤ X →
      (∀ x, μ (Metric.closedBall x t) ≤ ENNReal.ofReal X) →
      (μ univ).toReal ≤ c * t ^ (-((k+m:ℕ):ℝ)) * X := by
  let M := (((2*(k+1)+1 : ℕ):ℝ)^k * ((2*(m+1)+1 : ℕ):ℝ)^m)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M * (R+1)^(k+m), by positivity, ?_⟩
  intro μ _ hs t X ht ht1 hX hball
  let L := ⌈R/t⌉₊
  have hl : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
  have hlt : (L:ℝ) ≤ (R+1)/t := by
    have hc : (L:ℝ) < R/t + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [add_div]
    exact hc.le.trans (by gcongr; exact (one_le_div ht).mpr ht1)
  have hlr : R ≤ (L:ℝ)*t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  obtain ⟨S,hc,hs'⟩ := KPlane.cover_Z k m 0 ht L hl
  have hsum : μ univ ≤ ENNReal.ofReal (S.card * X) := by
    calc
      _ = μ (Metric.closedBall 0 R) := by
        rw [← measure_add_measure_compl measurableSet_closedBall, hs, add_zero]
      _ ≤ μ (⋃ x ∈ S, Metric.closedBall x t) :=
        measure_mono ((Metric.closedBall_subset_closedBall hlr).trans hs')
      _ ≤ ∑ x ∈ S, μ (Metric.closedBall x t) := measure_biUnion_finset_le S _
      _ ≤ ∑ _x ∈ S, ENNReal.ofReal X := Finset.sum_le_sum fun x _ ↦ hball x
      _ = _ := by simp [ENNReal.ofReal_mul (show 0 ≤ (S.card:ℝ) by positivity)]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hsum).trans
    (mul_le_mul_of_nonneg_right ?_ hX)
  refine hc.trans ?_
  change M * (L:ℝ)^(k+m) ≤ _
  rw [Real.rpow_neg ht.le, Real.rpow_natCast, mul_assoc M ((R+1)^(k+m)), ← div_eq_mul_inv, ← div_pow]
  gcongr

end NullSections
