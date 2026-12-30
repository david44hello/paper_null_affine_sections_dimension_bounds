-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MixedSquare
public import NullSections.BoxToTest
public import NullSections.TraceSetting
public import NullSections.BoxCover

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Uniform square estimate on sheared test boxes -/

open MinorCount

variable {k m : ℕ} {B M : ℝ}

/-- Supremum of the squared localized band over the box centered at the sheared test. -/
def boxSup (Q : Chart k m) (w : Z k m → ℝ) (c : E k) (R : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) : ℝ :=
  ⨆ q : LocalTrace.testBox R n (shear c p), |Q.localTraceBand w c L u n q| ^ 2

private theorem scaled_volume_le {a b d : ℝ} {x y : ℝ≥0∞} (ha : 0 ≤ a)
    (hx : x ≤ ENNReal.ofReal b * y) (h : a * b ≤ d) :
    ENNReal.ofReal a * x ≤ ENNReal.ofReal d * y := by
  refine (mul_le_mul_right hx _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul ha]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

/-- A uniform test bound for all bands. At level zero the chart mass and `N ≤ M`
replace the positive-frequency estimate with heat decay. -/
theorem test_square (hk : 1 ≤ k) (hm : 1 ≤ m) (hB : 0 < B) (hM : 0 < M)
    (θ z : ℝ) (L : List (Fin m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (n : ℕ) (u A N D : ℝ),
      0 ≤ u → 1 ≤ A → 0 ≤ N → N ≤ M → 0 ≤ D → Q.avg univ ≤ ENNReal.ofReal (M * M) →
      Real.exp (-u / (8 * side n ^ 2)) ^ 2 * Q.avgBallSup n * N ≤ A * side n ^ z →
      ∀ (S : Set (Tests k m)) (T : Set (Z k m)) (w : Z k m → ℝ) (c : E k) (R : ℝ),
      MeasurableSet S → (∀ p ∈ S, p.1 ∈ matBox k m B) → MeasurableSet T →
      (∀ y ∉ T, w y = 0) → 0 < R → side n / R ≤ 1 → Measurable w →
      (∀ y, |w y| ≤ 1) → (∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R) →
      (∀ q, Q.tests (S ∩ shear c ⁻¹' LocalTrace.testBox R n q) ≤
        ENNReal.ofReal (D * side n ^ (-(m : ℝ) - θ) * N *
          ((2 * (side n / R)) ^ (m * k) * (2 * side n) ^ m))) →
      (∫⁻ p in S, ENNReal.ofReal (boxSup Q w c R L u n p) ∂Q.tests) ≤
        ENNReal.ofReal (C * D * A * side n ^ (2 * ((z - θ) / 2 - m - L.length))) * Q.avg T := by
  obtain ⟨C, hC, hpos⟩ := mixedSquare_volume hk hm (show 0 < B + 1 by positivity) L
  obtain ⟨C₀, hC₀, hzero⟩ := mixedSquare_volume_zero k (B + 1) L
  let K := max C (C₀ * (M * M) * M)
  have hK : 0 < K := hC.trans_le (le_max_left _ _)
  refine ⟨3 ^ (m * k + m) * K, by positivity, ?_⟩
  intro Q n u A N D hu hA hN hNM hD hQ hheat S T w c R hS hmat hT hsupp hR hH hw hb hs hmass
  have ht := side_pos n
  have hden : 0 ≤ D * side n ^ (-(m : ℝ) - θ) * N := by positivity
  have hfac : 0 ≤ 3 ^ (m * k + m) * (D * side n ^ (-(m : ℝ) - θ) * N) := by positivity
  refine (Q.lintegral_localTraceBand_sup_sq_le hR hw hb hs L u n hH hS hmat hden hmass).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine scaled_volume_le hfac (hzero Q T w c R hT hsupp hR hw hb hs u hu) ?_
    have hreal : Q.avg.real univ ≤ M * M :=
      ENNReal.toReal_le_of_le_ofReal (mul_self_nonneg M) hQ
    have hlow : C₀ * Q.avg.real univ * N ≤ K :=
      (show C₀ * Q.avg.real univ * N ≤ C₀ * (M * M) * M by gcongr).trans (le_max_right _ _)
    simp only [show side 0 = 1 by simp [side], Real.one_rpow, mul_one]
    calc
      _ = 3 ^ (m * k + m) * (C₀ * Q.avg.real univ * N) * D := by ac_rfl
      _ ≤ 3 ^ (m * k + m) * K * D := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hA
  · have hball (x : Z k m) : Q.avg (Metric.ball x (side n)) ≤ ENNReal.ofReal (Q.avgBallSup n) :=
      (measure_mono Metric.ball_subset_closedBall).trans (Q.avg_ball_le_avgBallSup n x)
    refine scaled_volume_le hfac
      (hpos Q n (Q.avgBallSup n) hn hball T w c R hT hsupp hR hw hb hs u hu) ?_
    have hpow : side n ^ z * side n ^ (-(m : ℝ) - θ) *
        side n ^ (-(m : ℝ) - 2 * L.length) = side n ^ (2 * ((z - θ) / 2 - m - L.length)) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1
      ring
    calc
      _ = 3 ^ (m * k + m) * C * D *
          (Real.exp (-u / (8 * side n ^ 2)) ^ 2 * Q.avgBallSup n * N) *
          side n ^ (-(m : ℝ) - θ) * side n ^ (-(m : ℝ) - 2 * L.length) := by ac_rfl
      _ ≤ 3 ^ (m * k + m) * K * D * (A * side n ^ z) *
          side n ^ (-(m : ℝ) - θ) * side n ^ (-(m : ℝ) - 2 * L.length) := by
        have hCK : C ≤ K := le_max_left _ _
        have hX := Q.avgBallSup_nonneg n
        gcongr
      _ = _ := by rw [← hpow]; ac_rfl

end NullSections
