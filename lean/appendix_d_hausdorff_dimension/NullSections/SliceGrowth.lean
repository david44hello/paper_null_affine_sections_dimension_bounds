-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.SliceCore

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.FlatSlice

variable {d q : ℕ} {a D : ℝ}

/-! ### Growth on frequency balls -/

/-- Remove the Gaussian on the ball of radius `1/t`. The shell estimate only needs
the spatial ball bound at the single scale `t`. -/
theorem frequency_ball_le (μ : Measure (E d)) [IsFiniteMeasure μ] {t B : ℝ}
    (ht : 0 < t) (hB : 0 ≤ B)
    (hball : ∀ x, μ (Metric.closedBall x t) ≤ ENNReal.ofReal B) :
    (∫⁻ x in Metric.closedBall (0 : E d) t⁻¹, ENNReal.ofReal (‖charFun μ x‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (1/2) * fourierBandShellFactor d * μ.real univ *
        (t ^ (-(d : ℝ)) * B)) := by
  let F : E d → ℝ := fun x ↦ ‖charFun μ x‖ ^ 2 * Real.exp (-(t ^ 2 * ‖x‖ ^ 2) / 2)
  have hF : Integrable F := by
    simpa only [F, Nat.mul_zero, pow_zero, one_mul, neg_one_mul, neg_mul] using
      spectral_integrable 0 μ ht
  have hJ : KPlane.J t μ μ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x, F x := by
    apply Complex.ofReal_injective
    rw [KPlane.J_eq_fourier μ μ ht, Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [F, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hrep : (∫ x, F x) = bandGaussianMass d * KPlane.J t μ μ := by
    rw [hJ, ← mul_assoc, bandGaussianMass, ← Real.rpow_add (by positivity),
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hmass : μ univ ≤ ENNReal.ofReal (μ.real univ) := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hE := KPlane.gE_le_of_ball ht measureReal_nonneg hB μ hmass hball
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (1/2) * F x) := by
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ Metric.closedBall (0 : E d) t⁻¹
      · rw [indicator_of_mem hx]
        rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ ht] at hx
        have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖x‖ * t) hx 2
        rw [mul_pow, one_pow] at hsq
        apply ENNReal.ofReal_le_ofReal
        unfold F
        rw [mul_left_comm, ← Real.exp_add]
        exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr (by nlinarith))
      · rw [indicator_of_notMem hx]
        exact bot_le
    _ = ENNReal.ofReal (Real.exp (1/2) * (∫ x, F x)) := by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hF.const_mul _)
        (ae_of_all _ fun x ↦ by unfold F; positivity)]
    _ ≤ _ := by
      rw [hrep, KPlane.J]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE
          (Real.rpow_nonneg ht.le _)) (bandGaussianMass_pos d).le) (Real.exp_pos _).le).trans_eq ?_)
      unfold fourierBandShellFactor
      ring

/-- A spatial ball exponent `d - a` gives frequency growth of exponent `a`. -/
theorem frequency_growth (_hd : 1 ≤ d) (_ha : 0 < a) (hD : 0 < D)
    (μ : Measure (E d)) [IsFiniteMeasure μ] (hμ : AllScaleBallBound μ ((d : ℝ) - a) D) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫⁻ x in Metric.closedBall (0 : E d) (side n)⁻¹, ENNReal.ofReal (‖charFun μ x‖ ^ 2)) ≤
        ENNReal.ofReal (C * side n ^ (-a)) := by
  let C := Real.exp (1/2) * fourierBandShellFactor d * μ.real univ * D
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦ ?_⟩
  have ht := side_pos n
  refine (frequency_ball_le μ ht (B := D * side n ^ ((d : ℝ) - a))
    (by positivity) (hμ _ ht (side_le_one n))).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C 1)
    (Real.rpow_nonneg ht.le (-a)))
  rw [show -a = -(d : ℝ) + ((d : ℝ) - a) by ring, Real.rpow_add ht]
  unfold C
  exact le_of_eq (by ac_rfl)

/-! ### Summing the decay outside the frequency ball -/

private def frequencyShell (n j : ℕ) : Set (E d) :=
  {x | (2 : ℝ) ^ j ≤ side n * ‖x‖} ∩
    Metric.closedBall 0 (side (n + (j + 1)))⁻¹

private theorem frequencyShell_cover (n : ℕ) :
    (Metric.closedBall (0 : E d) (side n)⁻¹)ᶜ ⊆ ⋃ j, frequencyShell n j := by
  intro x hx
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, ← one_div,
    le_div_iff₀ (side_pos n), not_le, mul_comm] at hx
  obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near hx.le (by norm_num : (1 : ℝ) < 2)
  refine mem_iUnion.mpr ⟨j, hlo, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, side, zpow_neg, zpow_natCast, inv_inv,
    pow_add, mul_comm]
  rw [side, zpow_neg, zpow_natCast, inv_mul_eq_div, div_lt_iff₀ (by positivity)] at hhi
  exact hhi.le

private theorem frequencyShell_decay {K : ℝ} {n j : ℕ} {x : E d}
    (hx : x ∈ frequencyShell n j) {v : ℝ≥0∞}
    (hdec : 0 < ‖x‖ → v ≤ ENNReal.ofReal (K * (side n * ‖x‖) ^ (-(q : ℝ)))) :
    v ≤ ENNReal.ofReal (|K| * side j ^ (q : ℝ)) := by
  have hlo : (2 : ℝ) ^ j ≤ side n * ‖x‖ := hx.1
  have hxpos : 0 < ‖x‖ := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hlo) (side_pos n).le
  refine (hdec hxpos).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul (le_abs_self _) ?_ (by have := side_pos n; positivity) (abs_nonneg _)))
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlo (neg_nonpos.mpr
    (Nat.cast_nonneg q))).trans_eq ?_
  rw [Real.rpow_neg_eq_inv_rpow, side, zpow_neg, zpow_natCast]

private theorem frequencyShell_weight (n j : ℕ) (a b C K : ℝ) :
    C * side (n + (j + 1)) ^ (-a) * (K * side j ^ b) =
      side j ^ (b - a) * (C * (2⁻¹ : ℝ) ^ (-a) * K * side n ^ (-a)) := by
  have hs : side (n + (j + 1)) = side n * (side j * (2⁻¹ : ℝ)) := by
    simp only [side, zpow_neg, zpow_natCast, pow_add, pow_one, mul_inv]
  rw [hs, Real.mul_rpow (side_pos n).le (mul_nonneg (side_pos j).le (by norm_num)),
    Real.mul_rpow (side_pos j).le (by norm_num), sub_eq_add_neg, Real.rpow_add (side_pos j)]
  ac_rfl

/-- If the integral of `f` grows with exponent `a` on dyadic frequency balls,
decay of order `q > a` controls the full weighted integral at the same rate.
Only the shells need to be measurable. -/
theorem geometric_summation (_ha : 0 < a) (haq : a < (q : ℝ)) {C K : ℝ} (hC : 0 < C)
    (f : E d → ℝ≥0∞) (g : ℕ → E d → ℝ≥0∞)
    (hf : ∀ n : ℕ, (∫⁻ x in Metric.closedBall (0 : E d) (side n)⁻¹, f x) ≤
      ENNReal.ofReal (C * side n ^ (-a)))
    (hg : ∀ n x, g n x ≤ 1)
    (hdec : ∀ n x, 0 < ‖x‖ →
      g n x ≤ ENNReal.ofReal (K * (side n * ‖x‖) ^ (-(q : ℝ)))) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, (∫⁻ x, f x * g n x) ≤ ENNReal.ofReal (U * side n ^ (-a)) := by
  let δ := (q : ℝ) - a
  have hδ : 0 < δ := sub_pos.mpr haq
  let L := C * (2⁻¹ : ℝ) ^ (-a) * |K|
  have hL : 0 ≤ L := by unfold L; positivity
  have hsum := dyadicPowerConst_pos hδ
  refine ⟨C + dyadicPowerConst δ * L, by positivity, fun n ↦ ?_⟩
  have hn := side_pos n
  rw [← lintegral_add_compl _ (measurableSet_closedBall (x := (0 : E d)) (ε := (side n)⁻¹)),
    add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · exact (lintegral_mono fun x ↦ mul_le_of_le_one_right bot_le (hg n x)).trans (hf n)
  refine (lintegral_mono_set (frequencyShell_cover n)).trans ((lintegral_iUnion_le _ _).trans ?_)
  calc
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (side j ^ δ) * ENNReal.ofReal (L * side n ^ (-a)) := by
      refine tsum_le_tsum fun j ↦ ?_
      have hj := side_pos j
      have hs : MeasurableSet (frequencyShell (d := d) n j) :=
        (measurableSet_le measurable_const (by fun_prop)).inter measurableSet_closedBall
      calc
        _ ≤ ∫⁻ x in frequencyShell n j, f x * ENNReal.ofReal (|K| * side j ^ (q : ℝ)) :=
          setLIntegral_mono' hs fun x hx ↦
            mul_le_mul_right (frequencyShell_decay hx (hdec n x)) _
        _ ≤ ENNReal.ofReal (C * side (n + (j + 1)) ^ (-a)) *
            ENNReal.ofReal (|K| * side j ^ (q : ℝ)) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_left ((lintegral_mono_set inter_subset_right).trans
            (hf (n + (j + 1)))) _
        _ = _ := by
          have ht := side_pos (n + (j + 1))
          rw [← ENNReal.ofReal_mul (by positivity), frequencyShell_weight,
            ENNReal.ofReal_mul (Real.rpow_nonneg hj.le _)]
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ Real.rpow_nonneg (side_pos j).le δ) (hasSum_side_rpow hδ).summable,
        (hasSum_side_rpow hδ).tsum_eq, ← ENNReal.ofReal_mul hsum.le,
        ← mul_assoc (dyadicPowerConst δ)]

/-- The characteristic function estimate with a decaying frequency weight. -/
theorem weighted_frequency_growth (hd : 1 ≤ d) (ha : 0 < a) (haq : a < (q : ℝ)) (hD : 0 < D)
    (μ : Measure (E d)) [IsFiniteMeasure μ] (hμ : AllScaleBallBound μ ((d : ℝ) - a) D)
    {K : ℝ} (g : ℕ → E d → ℝ≥0∞) (hg : ∀ n x, g n x ≤ 1)
    (hdec : ∀ n x, 0 < ‖x‖ →
      g n x ≤ ENNReal.ofReal (K * (side n * ‖x‖) ^ (-(q : ℝ)))) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ,
      (∫⁻ x, ENNReal.ofReal (‖charFun μ x‖ ^ 2) * g n x) ≤ ENNReal.ofReal (U * side n ^ (-a)) := by
  obtain ⟨C, hC, hf⟩ := frequency_growth hd ha hD μ hμ
  exact geometric_summation ha haq hC (fun x ↦ ENNReal.ofReal (‖charFun μ x‖ ^ 2)) g hf hg hdec

end NullSections.FlatSlice
