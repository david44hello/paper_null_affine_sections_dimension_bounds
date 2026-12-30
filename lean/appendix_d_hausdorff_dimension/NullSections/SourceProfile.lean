-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SourceBand
public import NullSections.SquareSeries
public import NullSections.CapIncrement

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear.Plan
variable {k m q j : ℕ} {s D M R K : ℝ} {Q : Chart k m} {J : ℕ}
open CapIncrement

def bandNorm (Q : Chart k m) (i : ℕ) (p : Centers k m q) :=
  lpNorm (dyadicBands (flagLaw Q.avg p) i) 2 volume

theorem bandNorm_nonneg (Q : Chart k m) (i : ℕ) (p : Centers k m q) :
    0 ≤ bandNorm Q i p := lpNorm_nonneg

theorem bandNorm_square (Q : Chart k m) (i : ℕ) (p : Centers k m q) :
    ENNReal.ofReal ((bandNorm Q i p)^2) =
      ∫⁻ x, ENNReal.ofReal (‖dyadicBands (flagLaw Q.avg p) i x‖^2) := by
  have h := memLp_band (flagLaw Q.avg p) i
  rw [← ofReal_integral_eq_lintegral_ofReal h.norm.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have he : bandNorm Q i p = Real.sqrt (∫ x, (dyadicBands (flagLaw Q.avg p) i x)^2) := by
    rw [bandNorm, ← toReal_eLpNorm, CapQuotient.eLpNorm_two_eq h,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  simp only [he,Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),Real.norm_eq_abs,sq_abs]

theorem measurable_bandNorm (Q : Chart k m) (i : ℕ) :
    Measurable (bandNorm Q i (q := q)) := by
  have hm : Measurable (fun p : Centers k m q ↦ ENNReal.ofReal ((bandNorm Q i p)^2)) := by
    simp_rw [bandNorm_square]
    exact ((measurable_flagLaw_dyadicBands Q.avg i).norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  convert hm.ennreal_toReal.sqrt using 1
  funext p
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (bandNorm_nonneg _ _ _)]

theorem measurable_major (Q : Chart k m) (l i : ℕ) :
    Measurable (fun z : Centers k m q × E (m+q) ↦ major (flagLaw Q.avg z.1) l i z.2) := by
  have hh : Measurable (fun u : (Centers k m q × E (m+q)) × E (m+q) ↦
      capKernelAt (side i) (u.1.2 - u.2) * ‖dyadicBands (flagLaw Q.avg u.1.1) i u.2‖) :=
    ((contDiff_capKernelAt _).continuous.measurable.comp
      ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
      ((measurable_flagLaw_dyadicBands Q.avg i).comp
       ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).norm
  exact measurable_const.mul (hh.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

def recordTerm (Q : Chart k m) (s : ℝ) (J i : ℕ) :=
  if i ≤ J then min (side i ^ s) (Q.avgBallSup i) else side i ^ s

theorem recordTerm_nonneg (Q : Chart k m) (s : ℝ) (J i : ℕ) : 0 ≤ recordTerm Q s J i := by
  have h := Q.avgBallSup_nonneg i
  have h' := side_pos i
  unfold recordTerm
  split <;> positivity

theorem recordTerm_bound (hg : AllScaleBallBound Q.avg s M) (hM : 1 ≤ M) (J i : ℕ) :
    ∀ x, Q.avg (Metric.closedBall x (side i)) ≤ ENNReal.ofReal (M * recordTerm Q s J i) := by
  intro x
  have h := hg _ (side_pos i) (side_le_one _) x
  unfold recordTerm
  split
  · rw [mul_min_of_nonneg _ _ (zero_le_one.trans hM), ENNReal.ofReal_min]
    exact le_min h ((Q.avg_ball_le_avgBallSup i x).trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (Q.avgBallSup_nonneg _) hM)))
  exact h

/-- One square-root bound for every frequency, including the low ball. -/
def Profile (Q : Chart k m) (q : ℕ) (D s K : ℝ) (J : ℕ) : Prop :=
  0 ≤ K ∧ ∀ i, (∫⁻ p, ENNReal.ofReal ((bandNorm Q i p)^2) ∂centerLaw k m q D) ≤
    ENNReal.ofReal ((K * capTerm s (m+(q:ℝ)) 0 J Q.avgBallSup 0 i)^2)

theorem profile_bound (hk : 1 ≤ k) (hd : 1 ≤ m+q) (hD : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : Chart k m) (M R s : ℝ) (J : ℕ), 1 ≤ M → 1 ≤ R →
      Q.avg univ ≤ ENNReal.ofReal M → AllScaleBallBound Q.avg s M →
      Q.avg (Metric.closedBall 0 R)ᶜ = 0 →
      Profile Q q D s (C * R ^ (k+m) * M) J := by
  obtain ⟨A,hA,ha⟩ := projectFlag_dyadicBands hk hd hD
  obtain ⟨B,hB,hb⟩ := projectFlag_dyadicBands_zero_of_ball k m q D
  let C := 1 + A + B
  have hC : 1 ≤ C := by unfold C; linarith
  refine ⟨C,hC,?_⟩
  intro Q M R s J hM hR hm hg hr
  have hR' := one_le_pow₀ hR (n := k+m)
  have hC' := one_le_mul_of_one_le_of_one_le hC hR'
  have h0 := zero_le_one.trans hC'
  have hM' := zero_le_one.trans hM
  refine ⟨by positivity,fun i ↦ ?_⟩
  simp_rw [bandNorm_square]
  let X := M * recordTerm Q s J i
  have hX : 0 ≤ X := mul_nonneg hM' (recordTerm_nonneg _ _ _ _)
  have ht := side_pos i
  have hbound : (∫⁻ p, ∫⁻ x, ENNReal.ofReal (‖dyadicBands (flagLaw Q.avg p) i x‖^2)
      ∂volume ∂centerLaw k m q D) ≤
      ENNReal.ofReal (C * R ^ (k+m) * side i ^ (-(m+(q:ℝ))) * X) * Q.avg univ := by
    have hh := recordTerm_bound hg hM J i
    rcases i.eq_zero_or_pos with rfl | hpos
    · rw [show side 0 = 1 by simp [side],Real.one_rpow,mul_one]
      refine (hb Q.avg R X hR hr (by simpa only [show side 0 = 1 by simp [side]] using hh)).trans ?_
      have hBC : B ≤ C := by unfold C; linarith
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (by positivity)) hX)) _
    refine (ha Q.avg i X hpos hh).trans ?_
    push_cast
    have hAC : A ≤ C := by unfold C; linarith
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hAC.trans (le_mul_of_one_le_right (zero_le_one.trans hC) hR'))
        (by positivity)) hX)) _
  refine (hbound.trans (mul_le_mul_right hm _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hrt := recordTerm_nonneg Q s J i
  have he : capTerm s (m+(q:ℝ)) 0 J Q.avgBallSup 0 i =
      side i ^ (-(m+(q:ℝ))/2) * Real.sqrt (recordTerm Q s J i) := by
    simp only [capTerm,recordTerm,Real.rpow_zero,min_self,one_mul]
  rw [he,mul_pow,mul_pow,mul_pow _ (Real.sqrt (recordTerm Q s J i)),Real.sq_sqrt hrt,← Real.rpow_mul_natCast ht.le,
    show -(m+(q:ℝ))/2 * ((2:ℕ):ℝ) = -(m+(q:ℝ)) by norm_num]
  have hle : C * R ^ (k+m) ≤ (C * R ^ (k+m))^2 := by rw [sq]; exact le_mul_of_one_le_right h0 hC'
  have hpos : 0 ≤ M ^ 2 * side i ^ (-(m+(q:ℝ))) * recordTerm Q s J i := by positivity
  unfold X
  linarith only [mul_le_mul_of_nonneg_right hle hpos]

end FlagShear.Plan

end NullSections
