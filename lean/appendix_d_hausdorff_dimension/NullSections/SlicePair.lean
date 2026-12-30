-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.SliceCore
-- Reuse the pointwise ball expansion, including the diagonal.
import all NullSections.FlagEnergy

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.FlatSlice

open ProbabilityTheory

/-! ### Slice energy from averaged squared ball masses -/

variable {m q : ℕ}

private theorem matrix_net (n : ℕ) :
    ∃ T : Finset (Mat q m), (T.card : ℝ) ≤ (3 / side n) ^ (m * q) ∧
      ∀ U ∈ matBox q m (1/2), ∃ w ∈ T, dist U w < side n := by
  have hbound (U : Mat q m) (hU : U ∈ matBox q m (1/2)) : ‖U‖ ≤ 1 :=
    ((Matrix.norm_le_iff (A := U) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr hU).trans (by norm_num)
  obtain ⟨T, -, -, hcard, hcover⟩ := exists_separated_net (side_pos n) (side_le_one n) hbound
  have hdim : Module.finrank ℝ (Mat q m) = m * q := by rw [Module.finrank_matrix]; simp
  exact ⟨T, by simpa only [mul_one, hdim] using hcard, hcover⟩

private def pairWeight (d : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (-d) * side n ^ (-d))

/-- For each center U, charge the mass within t to a doubled net ball containing U.
Integrating the indicator of that ball against the same measure gives its mass again. -/
private theorem energy_le_net_series {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (μ : Measure Y) {d : ℝ} (hd : 0 < d) (T : ℕ → Finset Y)
    (hcover : ∀ᵐ U ∂μ, ∀ n, ∃ w ∈ T n, dist U w < side n) :
    (∫⁻ U, ∫⁻ V, edist U V ^ (-d) ∂μ ∂μ) ≤
      ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (-d)) * μ univ ^ 2 +
        ∑' n, pairWeight d n * ∑ w ∈ T n, μ (Metric.closedBall w (2 * side n)) ^ 2 := by
  let K := ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (-d))
  let B (n : ℕ) (w : Y) := Metric.closedBall w (2 * side n)
  let F (n : ℕ) (w : Y) := (B n w).indicator (fun _ ↦ μ (B n w))
  have hF (n : ℕ) (w : Y) : Measurable (F n w) :=
    measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hsum (n : ℕ) : Measurable (fun U ↦ ∑ w ∈ T n, F n w U) :=
    Finset.measurable_fun_sum _ fun w _ ↦ hF n w
  have hmass (U : Y) (n : ℕ) (hU : ∃ w ∈ T n, dist U w < side n) :
      μ (Metric.closedBall U (side n)) ≤ ∑ w ∈ T n, F n w U := by
    obtain ⟨w, hw, hUw⟩ := hU
    refine le_trans ?_ (Finset.single_le_sum (f := fun w ↦ F n w U)
      (fun _ _ ↦ bot_le) hw)
    have hu : U ∈ B n w := Metric.mem_closedBall.mpr (by linarith [side_pos n])
    dsimp only [F]
    rw [indicator_of_mem hu]
    apply measure_mono
    intro V hV
    exact Metric.mem_closedBall.mpr ((dist_triangle V U w).trans
      (by linarith [Metric.mem_closedBall.mp hV]))
  calc
    _ ≤ ∫⁻ U, K * μ univ + ∑' n, pairWeight d n * ∑ w ∈ T n, F n w U ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hcover] with U hU
      let f (n : ℕ) := (Metric.closedBall U (side n)).indicator (fun _ ↦ pairWeight d n)
      have hf (n : ℕ) : Measurable (f n) :=
        measurable_const.indicator Metric.isClosed_closedBall.measurableSet
      calc
        _ ≤ ∫⁻ V, K + ∑' n, f n V ∂μ := by
          refine lintegral_mono fun V ↦ ?_
          simpa only [one_mul, f, K, pairWeight, side, zpow_neg, zpow_natCast, inv_pow] using
            edist_rpow_le_ball_series U V hd (show (0 : ℝ) < 1 by norm_num)
              (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
        _ ≤ _ := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_tsum (fun n ↦ (hf n).aemeasurable)]
          refine add_le_add le_rfl (tsum_le_tsum fun n ↦ ?_)
          dsimp only [f]
          rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
          exact mul_le_mul' le_rfl (hmass U n (hU n))
    _ = _ := by
      have hG (n : ℕ) : Measurable (fun U ↦ pairWeight d n * ∑ w ∈ T n, F n w U) :=
        measurable_const.fun_mul (hsum n)
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_tsum (fun n ↦ (hG n).aemeasurable)]
      congr 1
      · rw [mul_assoc, sq]
      · apply tsum_congr
        intro n
        rw [lintegral_const_mul _ (hsum n),
          lintegral_finsetSum _ (f := F n) (fun w _ ↦ hF n w)]
        simp only [F, B, lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, sq]

/-- Summing over the net costs a factor of (3/t)^N, leaving the exponent N - a - d. -/
private theorem pair_level_bound {n N c : ℕ} {D : ℝ} (d a : ℝ) (hD : 0 < D)
    (hcard : (c : ℝ) ≤ (3 / side n) ^ N) :
    pairWeight d n * (c * ENNReal.ofReal (D * side n ^ (2 * (N : ℝ) - a))) ≤
      ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ (-d) * 3 ^ N * D) * side n ^ ((N : ℝ) - a - d)) := by
  have ht := side_pos n
  rw [pairWeight, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg c),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 : ℝ)⁻¹) ^ (-d) * side n ^ (-d))]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
    (by positivity)).trans_eq ?_
  rw [div_pow, ← Real.rpow_natCast (side n) N, div_eq_mul_inv, ← Real.rpow_neg ht.le,
    show (N : ℝ) - a - d = -d + (-(N : ℝ) + (2 * N - a)) by ring,
    Real.rpow_add ht, Real.rpow_add ht]
  ring

/-- Dyadic decay of averaged squared ball masses gives almost sure finite slice energy.
The integrable majorant uses only kernel evaluations on fixed Borel sets. -/
theorem ae_energy_lt_top_of_ball_sq {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (κ : Kernel X (Mat q m)) [IsSFiniteKernel κ]
    (hmass : (∫⁻ x, (κ x univ) ^ 2 ∂σ) ≠ ∞)
    (hbox : ∀ᵐ x ∂σ, ∀ᵐ U ∂κ x, U ∈ matBox q m (1/2))
    {d a D : ℝ} (hd : 0 < d) (_ha : 0 < a) (hgap : d < ((m * q : ℕ) : ℝ) - a)
    (hD : 0 < D)
    (hball : ∀ n : ℕ, ∀ w : Mat q m,
      (∫⁻ x, (κ x (Metric.closedBall w (2 * side n))) ^ 2 ∂σ) ≤
        ENNReal.ofReal (D * side n ^ (2 * ((m * q : ℕ) : ℝ) - a))) :
    ∀ᵐ x ∂σ, (∫⁻ U, ∫⁻ V, edist U V ^ (-d) ∂κ x ∂κ x) < ∞ := by
  have : @BorelSpace (Mat q m)
      (inferInstance : EMetricSpace (Mat q m)).toUniformSpace.toTopologicalSpace inferInstance :=
    inferInstanceAs (BorelSpace (Fin m → Fin q → ℝ))
  choose T hcard hcover using fun n ↦ matrix_net (q := q) (m := m) n
  let G (n : ℕ) (w : Mat q m) (x : X) := (κ x (Metric.closedBall w (2 * side n))) ^ 2
  let F (n : ℕ) (x : X) := pairWeight d n * ∑ w ∈ T n, G n w x
  have hG (n : ℕ) (w : Mat q m) : Measurable (G n w) :=
    (κ.measurable_coe Metric.isClosed_closedBall.measurableSet).pow_const 2
  have hsum (n : ℕ) : Measurable (fun x ↦ ∑ w ∈ T n, G n w x) :=
    Finset.measurable_fun_sum _ fun w _ ↦ hG n w
  have hF (n : ℕ) : Measurable (F n) := measurable_const.fun_mul (hsum n)
  let C := ((2 : ℝ)⁻¹) ^ (-d) * 3 ^ (m * q) * D
  let δ := ((m * q : ℕ) : ℝ) - a - d
  have hlevel (n : ℕ) : (∫⁻ x, F n x ∂σ) ≤ ENNReal.ofReal (C * side n ^ δ) := by
    dsimp only [F]
    rw [lintegral_const_mul _ (hsum n), lintegral_finsetSum _ (f := G n) (fun w _ ↦ hG n w)]
    refine le_trans (mul_le_mul' le_rfl ?_) (pair_level_bound d a hD (hcard n))
    calc
      _ ≤ ∑ _w ∈ T n, ENNReal.ofReal (D * side n ^ (2 * ((m * q : ℕ) : ℝ) - a)) :=
        Finset.sum_le_sum fun w _ ↦ hball n w
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hs : Summable (fun n ↦ C * side n ^ δ) := by
    have hgeo := summable_geometric_of_lt_one (r := ((2 : ℝ)⁻¹) ^ δ)
      (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hgap))
    simpa only [side, zpow_neg, zpow_natCast,
      Real.rpow_pow_comm (show (0 : ℝ) ≤ 2⁻¹ by norm_num), inv_pow] using hgeo.mul_left C
  have hfinite : (∫⁻ x, ∑' n, F n x ∂σ) ≠ ∞ := by
    rw [lintegral_tsum (fun n ↦ (hF n).aemeasurable)]
    exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hlevel)
  filter_upwards [hbox, ae_lt_top ((κ.measurable_coe MeasurableSet.univ).pow_const 2) hmass,
    ae_lt_top (Measurable.tsum hF) hfinite] with x hx hμ hfin
  refine lt_of_le_of_lt (energy_le_net_series (κ x) hd T ?_) (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ, hfin⟩)
  exact hx.mono fun U hU n ↦ hcover n U hU

end NullSections.FlatSlice
