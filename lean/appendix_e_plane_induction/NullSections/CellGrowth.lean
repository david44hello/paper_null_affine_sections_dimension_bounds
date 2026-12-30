-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Fixed

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- If every point of S in the cell T shows that μ(T) is at most c, then the restriction of μ to S
gives T mass at most c. -/
theorem restrict_cell_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {T S : Set X} (hT : MeasurableSet T) {c : ℝ}
    (h : ∀ x ∈ T, x ∈ S → (μ T).toReal ≤ c) :
    μ.restrict S T ≤ ENNReal.ofReal c := by
  rw [Measure.restrict_apply hT]
  rcases (T ∩ S).eq_empty_or_nonempty with he | ⟨x, hx, hs⟩
  · rw [he, measure_empty]
    exact zero_le
  refine (measure_mono inter_subset_left).trans ?_
  simpa only [ENNReal.ofReal_toReal (measure_ne_top μ T)] using ENNReal.ofReal_le_ofReal (h x hx hs)

/-- Bounds on dyadic cells below a starting side give ball bounds with one constant, for
exponents of either sign. Above the starting side the total mass suffices. -/
theorem ball_bound_of_cells {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (cube : ℕ → ι → Set X) {D : ℝ} (hD : 0 < D)
    (hball : ∀ (j : ℕ) (μ : Measure X) (M : ℝ), 0 ≤ M → (∀ q, μ (cube j q) ≤ ENNReal.ofReal M) →
      ∀ x, μ (Metric.closedBall x (side j)) ≤ ENNReal.ofReal (D*M))
    (N : ℕ) (s L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, ∀ C ≥ K, ∀ μ : Measure X, μ univ ≤ ENNReal.ofReal L →
      (∀ n ≥ N, ∀ q, μ (cube n q) ≤ ENNReal.ofReal (side n ^ s)) → AllScaleBallBound μ s C := by
  rcases le_or_gt 0 s with hs | hs
  · refine ⟨max (D * 2 ^ s) (L / side N ^ s), ?_⟩
    intro C hC μ hmass hcube r hr hr1 x
    obtain ⟨hsmall, hlarge⟩ := max_le_iff.mp hC
    rcases le_total r (side N) with hrN | hrN
    · have hside (n : ℕ) : side n = (1 / 2 : ℝ) ^ n := by
        simp [side, zpow_neg, one_div, inv_pow]
      have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
      have hlt : (1 / 2 : ℝ) < 1 := by norm_num
      obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hr hr1 hhalf hlt
      rw [hside] at hrN
      have hn : N ≤ n := Nat.lt_succ_iff.mp
        ((pow_right_strictAnti₀ hhalf hlt).lt_iff_gt.mp (hlo.trans_le hrN))
      rw [← hside] at hhi
      have h2 : side n ≤ 2 * r := by
        rw [hside]
        rw [pow_succ] at hlo
        linarith
      refine (measure_mono (Metric.closedBall_subset_closedBall hhi)).trans
        ((hball n μ _ (Real.rpow_nonneg (side_pos n).le _) (hcube n hn) x).trans
          (ENNReal.ofReal_le_ofReal ?_))
      calc
        D * side n ^ s ≤ D * (2 * r) ^ s :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (side_pos n).le h2 hs) hD.le
        _ = D * 2 ^ s * r ^ s := by rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc]
        _ ≤ C * r ^ s := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hr.le s)
    · have hC0 : 0 ≤ C := le_trans (by positivity) hsmall
      refine (measure_mono (subset_univ _)).trans (hmass.trans (ENNReal.ofReal_le_ofReal ?_))
      exact ((div_le_iff₀ (Real.rpow_pos_of_pos (side_pos N) s)).mp hlarge).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (side_pos N).le hrN hs) hC0)
  · refine ⟨L, fun C hC μ hmass _ r hr hr1 x => ?_⟩
    refine (measure_mono (subset_univ _)).trans (hmass.trans (ENNReal.ofReal_le_ofReal ?_))
    exact hC.le.trans (le_mul_of_one_le_right (hL.trans hC)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 hs.le))

end NullSections
