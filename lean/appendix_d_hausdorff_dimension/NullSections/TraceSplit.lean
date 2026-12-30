-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MomentGain
public import NullSections.TraceCoarse
-- Reuse the private annulus scaling and uniform Fourier bound in the tail proof.
import all NullSections.TraceCoarse

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Finite band reduction for the localized weighted trace

Coarse and heat tails.
-/

open scoped Real ContDiff
open TraceCoarse

variable {k m : ℕ}

namespace TraceSplit

private theorem coarse (k : ℕ) (L : List (Fin m)) (hL : L ≠ []) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (R X : ℝ),
      0 < R → 0 ≤ X → (∀ p, Q.avg (Metric.closedBall p R) ≤ ENNReal.ofReal X) →
      ∀ (c : E k) (w : Z k m → ℝ), Measurable w → (∀ y, |w y| ≤ 1) →
      (∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R) →
      ∀ u : ℝ, 0 ≤ u → u ≤ R ^ 2 → ∀ A ∈ matBox k m B, ∀ v : E m,
      ∀ s : Finset ℕ, (∀ n ∈ s, R ≤ side n) →
      ∑ n ∈ s, |Q.traceBand w L u n A v| ≤ C * X * R ^ (-(m : ℝ) - L.length) := by
  obtain ⟨K, hK, hk⟩ := traceBand_coarse k L B
  have hi : 0 < (L.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hL
  refine ⟨K * momentGeom L.length, mul_pos hK (momentGeom_pos hi), ?_⟩
  intro Q R X hR hX hball c w hw hb hs u hu hur A hA v s hside
  calc
    _ ≤ ∑ n ∈ s, K * X * R ^ (-(m : ℝ)) * side n ^ (-(L.length : ℝ)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      exact hk Q n R X hR (hside n hn) hX hball c w hw hb hs u hu
        (hur.trans (pow_le_pow_left₀ hR.le (hside n hn) 2)) A hA v
    _ ≤ K * X * R ^ (-(m : ℝ)) * (momentGeom L.length * R ^ (-(L.length : ℝ))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (moment_coarse_sum_le hi hR hside) (by positivity)
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hR]; ring

/-! On a positive band put `t = side n` and `a = t² / u`. After rescaling to the
unit annulus, extract the scalar `exp (-1 / (64 a))`. The remaining multiplier
is a smooth family up to `a = 0`. This gives spatial decay uniform even for
arbitrarily large normalized heat times. -/

-- The extra cutoff makes the denominator positive and vanishes on the annulus.
private def denom (ξ : E m) : ℝ :=
  ‖ξ‖ ^ 2 / 2 - 1 / 64 + cutoffChi ((4 : ℝ) • ξ)

private theorem denom_pos (ξ : E m) : 0 < denom ξ := by
  unfold denom
  rcases le_total ‖ξ‖ (1 / 4) with h | h
  · rw [cutoffChi_one (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)]
    nlinarith [sq_nonneg ‖ξ‖]
  · nlinarith [(cutoffChi_mem_Icc ((4 : ℝ) • ξ)).1]

private theorem denom_eq {ξ : E m} (h : annular ξ ≠ 0) :
    denom ξ = ‖ξ‖ ^ 2 / 2 - 1 / 64 := by
  have hh : 1 / 2 ≤ ‖ξ‖ := by
    by_contra! hn
    have h₂ : ‖(2 : ℝ) • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith
    exact h (by rw [annular, cutoffChi_one (by linarith), cutoffChi_one h₂, sub_self])
  rw [denom, cutoffChi_zero (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
    add_zero]

private def profile (L : List (Fin m)) (a : ℝ) (ξ : E m) : ℂ :=
  (L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod * (annular ξ : ℂ) *
    (expNegInvGlue (a / denom ξ) : ℂ)

private theorem profile_smooth (L : List (Fin m)) :
    ContDiff ℝ ∞ (Function.uncurry (profile L)) := by
  have hd : ContDiff ℝ ∞ (denom (m := m)) :=
    (((contDiff_norm_sq ℝ).div_const _).sub contDiff_const).add
      (contDiff_cutoffChi.comp (f := fun ξ : E m ↦ (4 : ℝ) • ξ) (by fun_prop))
  have ha : ContDiff ℝ ∞ (annular (m := m)) :=
    contDiff_cutoffChi.sub (contDiff_cutoffChi.comp
      (f := fun ξ : E m ↦ (2 : ℝ) • ξ) (by fun_prop))
  have hp : ContDiff ℝ ∞ (fun ξ : E m ↦ (L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod) := by
    induction L with
    | nil => exact contDiff_const (c := (1 : ℂ))
    | cons i L ih =>
      have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ∞)
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hi)).mul ih
  have hg : ContDiff ℝ ∞ (fun p : ℝ × E m ↦ expNegInvGlue (p.1 / denom p.2)) :=
    expNegInvGlue.contDiff.comp (contDiff_fst.div (hd.comp contDiff_snd)
      (fun p ↦ (denom_pos p.2).ne'))
  exact ((hp.mul (Complex.ofRealCLM.contDiff.comp ha)).comp contDiff_snd).mul
    (Complex.ofRealCLM.contDiff.comp hg)

private theorem profile_decay (L : List (Fin m)) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ x : E m,
      (1 + ‖x‖) ^ D * ‖angular (profile L a) x‖ ≤ C := by
  have hs : HasCompactSupport (annular (m := m)) :=
    hasCompactSupport_cutoffChi.sub (hasCompactSupport_cutoffChi.comp_smul
      (by norm_num : (2 : ℝ) ≠ 0))
  apply angular_bound (profile_smooth L) (show IsCompact (tsupport annular) from hs)
  intro a
  apply closure_mono
  intro ξ hξ
  exact fun h ↦ hξ (by simp [profile, h])

private theorem angular_profile (L : List (Fin m)) {a : ℝ} (ha : 0 < a) (x : E m) :
    angular (amplitude L annular a⁻¹) x =
      Real.exp (-(64 * a)⁻¹) • angular (profile L a) x := by
  have he (ξ : E m) : amplitude L annular a⁻¹ ξ =
      Real.exp (-(64 * a)⁻¹) • profile L a ξ := by
    by_cases h : annular ξ = 0
    · simp [amplitude, profile, h]
    have hg : Real.exp (-(a⁻¹ * ‖ξ‖ ^ 2) / 2) =
        Real.exp (-(64 * a)⁻¹) * expNegInvGlue (a / denom ξ) := by
      rw [expNegInvGlue, ite_eq_right (div_pos ha (denom_pos ξ)).not_ge, ← Real.exp_add,
        inv_div, denom_eq h]
      congr 1
      field_simp
      ring
    rw [amplitude, hg, Complex.ofReal_mul, Complex.real_smul, profile]
    ring
  unfold angular
  simp_rw [he, smul_mul_assoc]
  rw [integral_smul]

private theorem exp_gain (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a t : ℝ, 0 < a → a ^ 2 ≤ t →
      Real.exp (-(64 * a)⁻¹) ≤ K * t ^ d := by
  refine ⟨((2*d).factorial : ℝ) * 64 ^ (2*d), by positivity, ?_⟩
  intro a t ha hat
  calc
    _ ≤ (((64 * a)⁻¹) ^ (2*d) / ((2*d).factorial : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp _ (by positivity) _)
    _ = ((2*d).factorial : ℝ) * 64 ^ (2*d) * (a ^ 2) ^ d := by
      rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_inv, mul_pow, ← pow_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hat d) (by positivity)

/-- For `t³ ≤ u²`, the extracted exponential pays for the derivative, the
Jacobian and one further factor `t`. We retain spatial decay at unit scale. -/
private theorem kernel_tail (L : List (Fin m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : ℝ), 0 < n → 0 < u → side n ^ 3 ≤ u ^ 2 →
      ∀ x : E m, (1 + ‖x‖) ^ (m + 1) * ‖angular (traceBandMultiplier L n u) x‖ ≤
        C * side n := by
  obtain ⟨C, hC, hc⟩ := profile_decay L (m + 1)
  obtain ⟨K, hK, hk⟩ := exp_gain (L.length + m + 1)
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro n u hn hu ht x
  have hs := side_pos n
  let a := side n ^ 2 / u
  have ha : 0 < a := by unfold a; positivity
  have hasq : a ^ 2 ≤ side n := by
    unfold a
    rw [div_pow, div_le_iff₀ (by positivity), ← pow_mul, show 2 * 2 = 3 + 1 by rfl,
      pow_succ', mul_le_mul_iff_right₀ hs]
    exact ht
  have ha1 : a ≤ 1 := by nlinarith [hasq.trans (side_le_one n)]
  have he : a⁻¹ = u / side n ^ 2 := inv_div _ _
  have hx : ‖x‖ ≤ ‖(side n)⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hs).mpr (side_le_one n))
  have hd : (1 + ‖x‖) ^ (m + 1) * ‖angular (profile L a) ((side n)⁻¹ • x)‖ ≤ C := by
    refine le_trans ?_ (hc a ⟨ha.le, ha1⟩ ((side n)⁻¹ • x))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (add_le_add_right hx 1) _) (norm_nonneg _)
  rw [kernel_scale, ite_eq_right hn.ne', ← he, angular_profile L ha, smul_smul,
    norm_smul, Real.norm_of_nonneg (by positivity), mul_left_comm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hk a (side n) ha hasq) (by positivity))
    hd (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ, pow_add]
  field_simp

private theorem band_tail (k : ℕ) (L : List (Fin m)) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (R X : ℝ),
      0 < R → R ≤ 1 → 0 ≤ X → (∀ p, Q.avg (Metric.closedBall p R) ≤ ENNReal.ofReal X) →
      ∀ (c : E k) (w : Z k m → ℝ), Measurable w → (∀ y, |w y| ≤ 1) →
      (∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R) →
      ∀ (n : ℕ) (u : ℝ), 0 < n → 0 < u → side n ^ 3 ≤ u ^ 2 →
      ∀ A ∈ matBox k m B, ∀ v : E m,
      |Q.traceBand w L u n A v| ≤ C * X * R ^ (-(m : ℝ)) * side n := by
  obtain ⟨K, hK, hk⟩ := kernel_tail L
  obtain ⟨S, hS, hs⟩ := spatial_decay k m B
  refine ⟨(2 * π) ^ (-(m : ℝ) / 2) * S * K, by positivity, ?_⟩
  intro Q R X hR hR1 hX hball c w hw hb hw₀ n u hn hu ht A hA v
  have hpos := side_pos n
  have h := hs Q.avg R X 1 hR hR1 hX hball c w hb hw₀ (K * side n)
    (angular (traceBandMultiplier L n u)) (by positivity)
    (fun x ↦ by simpa using hk n u hn hu ht x) A hA v
  rw [← Real.norm_eq_abs, ← Complex.norm_real, convolution Q hw hb, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.rpow_neg hR.le,
    Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

/-- Truncate the reconstruction by bounding every finite tail before passing
to the limit. -/
private theorem truncate {f : ℕ → ℝ} {y M : ℝ} {N : ℕ} (hy : HasSum f y)
    (hM : 0 ≤ M) (hf : ∀ n ≥ N, |f n| ≤ M * side n) :
    |y| ≤ (∑ n ∈ Finset.range N, |f n|) + M * momentGeom 1 := by
  apply le_of_tendsto hy.tendsto_sum_nat.abs
  filter_upwards [eventually_ge_atTop N] with l hl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_range_add_sum_Ico (fun n ↦ |f n|) hl]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ n ∈ Finset.Ico N l, M * side n :=
      Finset.sum_le_sum fun n hn ↦ hf n (Finset.mem_Ico.mp hn).1
    _ ≤ M * momentGeom 1 := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hM
      simpa using moment_dyadic_sum_le (s := Finset.Ico N l) (a := 1) (T := 1)
        zero_lt_one zero_le_one (fun n _ ↦ side_le_one n)

private theorem split_range (f : ℕ → ℝ) (R H : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, f n) =
      (∑ n ∈ Finset.range N with H ≤ side n ∧ side n ≤ R, f n) +
      (∑ n ∈ Finset.range N with side n < H ∧ side n ≤ R, f n) +
      ∑ n ∈ Finset.range N with R < side n, f n := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n ↦ side n ≤ R),
    ← Finset.sum_filter_add_sum_filter_not
      ((Finset.range N).filter (fun n ↦ side n ≤ R)) (fun n ↦ H ≤ side n)]
  simp only [Finset.filter_filter, not_le, and_comm]

/-- The pointwise part of the finite band estimate, with both cutoffs inclusive
on the middle levels. -/
def Bound (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m)) (B u R X C : ℝ)
    (N : ℕ) : Prop :=
  ∀ H : ℝ, ∀ A ∈ matBox k m B, ∀ v : E m,
    |Q.weightedTrace w L u A v| ≤
      (∑ n ∈ Finset.range N with H ≤ side n ∧ side n ≤ R, |Q.traceBand w L u n A v|) +
      (∑ n ∈ Finset.range N with side n < H ∧ side n ≤ R, |Q.traceBand w L u n A v|) +
      C * X * R ^ (-(m : ℝ) - L.length)

end TraceSplit

/-- A sufficient cutoff depends only on the heat time. In particular this
constant and cutoff work simultaneously for every admissible weight and chart. -/
theorem weightedTrace_split_of_side (k : ℕ) (L : List (Fin m)) (hL : L ≠ []) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℝ), 0 < u → ∀ N : ℕ, 0 < N → side N ^ 3 ≤ u ^ 2 →
      ∀ (Q : Chart k m) (R X : ℝ), 0 < R → R ≤ 1 → u ≤ R ^ 2 → 0 ≤ X →
      (∀ p, Q.avg (Metric.closedBall p R) ≤ ENNReal.ofReal X) →
      ∀ (c : E k) (w : Z k m → ℝ), Measurable w → (∀ y, |w y| ≤ 1) →
      (∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R) → TraceSplit.Bound Q w L B u R X C N := by
  obtain ⟨K, hK, hk⟩ := TraceSplit.coarse k L hL B
  obtain ⟨T, hT, ht⟩ := TraceSplit.band_tail k L B
  have hg := momentGeom_pos (show (0 : ℝ) < 1 from zero_lt_one)
  refine ⟨K + T * momentGeom 1, by positivity, ?_⟩
  intro u hu N hN hNu Q R X hR hR1 hur hX hball c w hw hb hs H A hA v
  have hf (n : ℕ) (hn : N ≤ n) :
      |Q.traceBand w L u n A v| ≤ T * X * R ^ (-(m : ℝ)) * side n :=
    ht Q R X hR hR1 hX hball c w hw hb hs n u (hN.trans_le hn) hu
      ((pow_le_pow_left₀ (side_pos n).le (side_antitone hn) 3).trans hNu) A hA v
  have hy := TraceSplit.truncate (Q.hasSum_traceBand_of_bounded hw hb L hu A v)
    (by positivity) hf
  rw [TraceSplit.split_range _ R H] at hy
  have hlo := hk Q R X hR hX hball c w hw hb hs u hu.le hur A hA v
    ((Finset.range N).filter (fun n ↦ R < side n))
    (fun _ hn ↦ (Finset.mem_filter.mp hn).2.le)
  have hpow : R ^ (-(m : ℝ)) ≤ R ^ (-(m : ℝ) - L.length) :=
    Real.rpow_le_rpow_of_exponent_ge hR hR1 (sub_le_self _ (Nat.cast_nonneg _))
  have hhi := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ T * X * momentGeom 1 by positivity)
  linarith only [hy, hlo, hhi]

/-- Finite reduction for arbitrary positive heat time, uniformly in the
splitting point, matrix, output, center and bounded localized weight. -/
theorem weightedTrace_split (k : ℕ) (L : List (Fin m)) (hL : L ≠ []) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℝ), 0 < u → ∀ᶠ N : ℕ in atTop,
      ∀ (Q : Chart k m) (R X : ℝ), 0 < R → R ≤ 1 → u ≤ R ^ 2 → 0 ≤ X →
      (∀ p, Q.avg (Metric.closedBall p R) ≤ ENNReal.ofReal X) →
      ∀ (c : E k) (w : Z k m → ℝ), Measurable w → (∀ y, |w y| ≤ 1) →
      (∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R) →
      ∀ H : ℝ, ∀ A ∈ matBox k m B, ∀ v : E m,
      |Q.weightedTrace w L u A v| ≤
        (∑ n ∈ Finset.range N with H ≤ side n ∧ side n ≤ R, |Q.traceBand w L u n A v|) +
        (∑ n ∈ Finset.range N with side n < H ∧ side n ≤ R, |Q.traceBand w L u n A v|) +
        C * X * R ^ (-(m : ℝ) - L.length) := by
  obtain ⟨C, hC, h⟩ := weightedTrace_split_of_side k L hL B
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have hlim : Tendsto (fun N ↦ side N ^ 3) atTop (𝓝 0) := by
    simpa using tendsto_side.pow 3
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds (pow_pos hu 2))]
    with N hN hNu using h u hu N hN hNu.le

/-- In the heat window the first `2 * J` levels suffice for every positive
`J ≥ 2 * j`, uniformly even when the chart and concentration bound vary. -/
theorem weightedTrace_split_two_mul (k : ℕ) (L : List (Fin m)) (hL : L ≠ []) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J j : ℕ, 0 < J → 2 * j ≤ J →
      ∀ (u : ℝ), side (J + j) ^ 2 ≤ u →
      ∀ (Q : Chart k m) (R X : ℝ), 0 < R → R ≤ 1 → u ≤ R ^ 2 → 0 ≤ X →
      (∀ p, Q.avg (Metric.closedBall p R) ≤ ENNReal.ofReal X) →
      ∀ (c : E k) (w : Z k m → ℝ), Measurable w → (∀ y, |w y| ≤ 1) →
      (∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R) → TraceSplit.Bound Q w L B u R X C (2 * J) := by
  obtain ⟨C, hC, h⟩ := weightedTrace_split_of_side k L hL B
  refine ⟨C, hC, fun J j hJ hj u hu ↦ ?_⟩
  have he (n d : ℕ) : side n ^ d = side (n * d) := by
    simp only [side, zpow_neg, zpow_natCast, inv_pow, pow_mul]
  have ht : side (2 * J) ^ 3 ≤ u ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (sq_nonneg _) hu 2)
    rw [he, he (J + j), he]
    exact side_antitone (by omega)
  exact h u ((pow_pos (side_pos _) 2).trans_le hu) (2 * J) (by omega) ht

end NullSections
