-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SimpleCap
public import NullSections.CapTranslate
public import NullSections.DirectZero

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear.Plan

variable {k m q j : ℕ} {s B D M H δ : ℝ} {Q : Chart k m}
attribute [local instance] matrixLaw_isFinite

/-- Averaged frequency control for the elementary cap without derivatives. -/
theorem simple_annular (hk : 1 ≤ k) (hd : 1 ≤ m+q) (hD : 0 < D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : ((m+q : ℕ) : ℝ)+2*δ < s)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (Q : Chart k m),
      Q.avg univ ≤ ENNReal.ofReal M → AllScaleBallBound Q.avg s M →
      ∀ {H : ℝ}, 0 < H → ∀ n,
      annularSquare Q H D (src Q q) n ≤ K * ENNReal.ofReal (side n ^ δ) := by
  obtain ⟨A,hA,htail⟩ := uniform_tail hk hd hD hδ hδ' hs M hM
  let L := flagAnnulusRadius q m
  let C := (64 : ℝ) * (m+q : ℕ) * L ^ 2
  have hL : 1 ≤ L := le_trans (by norm_num) (flagAnnulusRadius_ge_two _ _)
  refine ⟨ENNReal.ofReal C * A,by finiteness,?_⟩
  intro Q hm hg H hH n
  obtain ⟨hfin,hh⟩ := htail Q.avg hm hg
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (hh (side_pos n) (side_le_one _)) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hfin] with p hp
  obtain ⟨he,hi,h₂⟩ := densityFin_good Q.avg p hp
  have hz := CapTranslate.charFun_gain (g := flagDensityFin (flagLaw Q.avg p)) hL (side_pos n) hH (fun _ ↦ ENNReal.toReal_nonneg)
    (measurable_flagDensityFin (flagLaw Q.avg p)) hi h₂
  rw [← he] at hz
  rw [simpleCap_map]
  exact hz

theorem simple_positive_square (hk : 1 ≤ k) (hm : 1 ≤ m) (hmq : m ≤ q) (hD : 1 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : ((m+q : ℕ) : ℝ)+2*δ < s)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (Q : Chart k m) (a : Plan Q.ξ q),
      a.law ≤ boxLaw k m q D → Q.Valid j s B M →
      Q.avg univ ≤ ENNReal.ofReal (M*M) → AllScaleBallBound Q.avg s (M*M) →
      ∀ {H : ℝ}, 0 < H → ∀ n, 0 < n →
      (∫⁻ t, ENNReal.ofReal (amplitudeSquare (output Q H (src Q q) t) n) ∂a.law) ≤
        K * ENNReal.ofReal (side n ^ ((m:ℝ)+δ)) := by
  obtain ⟨A,hA,ha⟩ := simple_annular hk (show 1 ≤ m+q by omega) (zero_lt_one.trans_le hD)
    hδ hδ' hs (M*M) (mul_self_nonneg _)
  refine ⟨flagAnnulusConst q m * A, ENNReal.mul_ne_top (flagAnnulusConst_ne_top _ _) hA,?_⟩
  intro Q a hbox hv hm' hg H hH n hn
  have hs' : (m : ℝ) + q < s := by push_cast at hs; linarith
  have hF := center_finite (f := src Q q) hv hM hs' hH (src_nonneg Q) D
  have ht := side_pos n
  refine (output_square_le hbox hD hF (measurable_src Q q) hn).trans ?_
  refine (mul_le_mul_right (ha Q hm' hg hH n) _).trans ?_
  rw [mul_mul_mul_comm]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_mul (by positivity),← Real.rpow_natCast,← Real.rpow_add ht]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ht (side_le_one _)
    (add_le_add (Nat.cast_le.mpr hmq) le_rfl))

theorem simple_sample_square (hk : 1 ≤ k) (hm : 1 ≤ m) (hmq : m ≤ q) (hD : 1 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : ((m+q : ℕ) : ℝ)+2*δ < s)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Q : Chart k m) (a : Plan Q.ξ q),
      a.law ≤ boxLaw k m q D → Q.Valid j s B M → Q.ξ univ ≤ ENNReal.ofReal M →
      Q.avg univ ≤ ENNReal.ofReal (M*M) → AllScaleBallBound Q.avg s (M*M) →
      ∀ {H : ℝ}, 0 < H → (∀ᵐ t ∂a.law, output Q H (src Q q) t univ ≤ Q.avg univ) →
        SampleSquares Q a H (src Q q) K (δ/2) := by
  obtain ⟨A,hA,ha⟩ := simple_positive_square (j := j) (B := B)
    hk hm hmq hD hδ hδ' hs M hM
  let V := volume (Metric.closedBall (0 : E m) 2) * ENNReal.ofReal (M*M)^2 * ENNReal.ofReal M
  have hV : V ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top measure_closedBall_lt_top.ne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    ENNReal.ofReal_ne_top
  let T := ENNReal.ofReal M * (V+A)
  have hT : T ≠ ∞ := by unfold T; finiteness
  refine ⟨T.toReal, ENNReal.toReal_nonneg,?_⟩
  intro Q a hbox hv hξ hm' hg H hH ho n
  have hmeas := measurable_amplitudeSquare Q H (measurable_src Q q) n
  refine (a.sample_lintegral_le hv hmeas.ennreal_ofReal).trans ?_
  rw [show 2 * (δ/2) = δ by ring,ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hT]
  unfold T
  rw [mul_assoc]
  apply mul_le_mul_right
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [show side 0 = 1 by simp [side],Real.one_rpow,ENNReal.ofReal_one,mul_one]
    exact (output_square_zero_le ho).trans
      (le_add_right (mul_le_mul' (mul_le_mul_right (pow_le_pow_left hm' 2) _) hξ))
  exact (ha Q a hbox hv hm' hg hH n hn).trans (mul_le_mul_left le_add_self _)

end FlagShear.Plan

end NullSections
