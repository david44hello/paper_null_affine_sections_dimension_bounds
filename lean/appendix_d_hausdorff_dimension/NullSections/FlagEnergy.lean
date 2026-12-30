-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.SingularAtlas
public import NullSections.Reductions

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Finite energy of the graph measure -/

/-- The term for the smallest ball containing `y` bounds the kernel inside radius `t`.
On the diagonal the series diverges, so the bound holds there as well. -/
private theorem edist_rpow_le_ball_series {X : Type*} [MetricSpace X] (x y : X)
    {d t q : ℝ} (hd : 0 < d) (ht : 0 < t) (hq : 0 < q) (hq1 : q < 1) :
    edist x y ^ (-d) ≤ ENNReal.ofReal ((t * q) ^ (-d)) +
      ∑' n : ℕ, (Metric.closedBall x (t * q ^ n)).indicator
        (fun _ ↦ ENNReal.ofReal ((t * q) ^ (-d) * (q ^ n) ^ (-d))) y := by
  let K := (t * q) ^ (-d)
  let f (n : ℕ) := (Metric.closedBall x (t * q ^ n)).indicator
    (fun _ ↦ ENNReal.ofReal (K * (q ^ n) ^ (-d))) y
  change edist x y ^ (-d) ≤ ENNReal.ofReal K + ∑' n, f n
  by_cases hxy : x = y
  · have hK : 0 < K := Real.rpow_pos_of_pos (mul_pos ht hq) _
    have htop : (∑' n, f n) = ⊤ := by
      apply top_unique
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (ENNReal.ofReal_pos.mpr hK).ne']
      apply tsum_le_tsum
      intro n
      have hy : y ∈ Metric.closedBall x (t * q ^ n) := by
        rw [Metric.mem_closedBall, hxy, dist_self]
        positivity
      dsimp only [f]
      rw [indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hK.le
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (pow_pos hq n)
          (pow_le_one₀ hq.le hq1.le) (neg_nonpos.mpr hd.le)))
    rw [htop, add_top]
    exact le_top
  have hpos := dist_pos.mpr hxy
  rw [edist_dist, ENNReal.ofReal_rpow_of_pos hpos]
  by_cases hnear : dist x y ≤ t
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hpos ht)
      ((div_le_one ht).mpr hnear) hq hq1
    have hy : y ∈ Metric.closedBall x (t * q ^ n) := by
      rw [Metric.mem_closedBall, dist_comm, mul_comm t]
      exact (div_le_iff₀ ht).mp hn'
    have hlow : t * q * q ^ n ≤ dist x y := by
      rw [mul_assoc, ← pow_succ', mul_comm t]
      exact ((lt_div_iff₀ ht).mp hn).le
    refine le_trans ?_ (le_trans (le_tsum f n) le_add_self)
    dsimp only [f, K]
    rw [indicator_of_mem hy, ← Real.mul_rpow (mul_pos ht hq).le (pow_pos hq n).le]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (neg_nonpos.mpr hd.le))
  · have hlow : t * q ≤ dist x y :=
      (mul_le_of_le_one_right ht.le hq1.le).trans (le_of_not_ge hnear)
    exact (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (mul_pos ht hq) hlow (neg_nonpos.mpr hd.le))).trans
        le_self_add

/-- A ball bound with a fixed rescaling of the radii gives finite energy at every
strictly smaller positive exponent. Only almost every center needs the bound. -/
private theorem energy_lt_top_of_scaled_ball_bound {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {d u D t : ℝ} (hd : 0 < d) (hu : d < u) (hD : 0 < D) (ht : 0 < t)
    (hball : ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ (Metric.closedBall x (t * r)) ≤ ENNReal.ofReal (D * r ^ u)) :
    (∫⁻ x, ∫⁻ y, edist x y ^ (-d) ∂μ ∂μ) < ⊤ := by
  let q : ℝ := 1 / 2
  have hq : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  let K := (t * q) ^ (-d)
  have hK : 0 < K := Real.rpow_pos_of_pos (mul_pos ht hq) _
  let w (n : ℕ) := ENNReal.ofReal (K * (q ^ n) ^ (-d))
  let M := ∑' n : ℕ, w n * ENNReal.ofReal (D * (q ^ n) ^ u)
  have hM : M < ⊤ := by
    calc M = ∑' n : ℕ, ENNReal.ofReal (K * D) * ENNReal.ofReal (q ^ (u - d)) ^ n := by
          apply tsum_congr
          intro n
          dsimp only [w]
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ K * (q ^ n) ^ (-d)),
            ← ENNReal.ofReal_pow (by positivity : 0 ≤ q ^ (u - d)),
            ← ENNReal.ofReal_mul (mul_pos hK hD).le, ← Real.rpow_mul_natCast hq.le,
            mul_comm (u - d), Real.rpow_natCast_mul hq.le, Real.rpow_sub (pow_pos hq n),
            Real.rpow_neg (pow_pos hq n).le]
          congr 1
          ring
      _ < ⊤ := by
          rw [ENNReal.tsum_mul_left]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.mpr
            (ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one hq.le hq1 (sub_pos.mpr hu))))
  calc
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal K * μ univ + M ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hball] with x hx
      let f (n : ℕ) := (Metric.closedBall x (t * q ^ n)).indicator (fun _ ↦ w n)
      calc
        _ ≤ ∫⁻ y, ENNReal.ofReal K + ∑' n, f n y ∂μ :=
          lintegral_mono fun y ↦ edist_rpow_le_ball_series x y hd ht hq hq1
        _ = ENNReal.ofReal K * μ univ + ∑' n, ∫⁻ y, f n y ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, lintegral_tsum]
          exact fun n ↦
            (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable
        _ ≤ ENNReal.ofReal K * μ univ + M := by
          refine add_le_add le_rfl (tsum_le_tsum fun n ↦ ?_)
          dsimp only [f]
          rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
          exact mul_le_mul' le_rfl (hx _ (pow_pos hq n) (pow_le_one₀ hq.le hq1.le))
    _ < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _), hM⟩) (measure_lt_top μ _)

/-- The graph pushforward of a compactly supported measure with exponent `u`
has finite `d`-energy whenever `0 < d < u`. -/
theorem graph_energy {m k : ℕ} (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] {d u D : ℝ}
    (hd : 0 < d) (hu : d < u) (hD : 0 < D) (hg : AllScaleBallBound ξ u D)
    (S : Set (Mat k m)) (hS : IsCompact S) (hξ : ξ Sᶜ = 0) :
    let μ := ξ.map graphSubspace
    (∫⁻ V, ∫⁻ W, edist V W ^ (-d) ∂μ ∂μ) < ⊤ := by
  obtain ⟨C, hC⟩ := exists_dist_le_mul_dist_graphSubspace hS
  have hcont : Continuous (graphSubspace : Mat k m → Gr (m + k) k) :=
    (lipschitzWith_graphSubspace m k).continuous
  have hSae : ∀ᵐ A ∂ξ, A ∈ S := ae_iff.mpr hξ
  have himage : ∀ᵐ V ∂ξ.map graphSubspace, V ∈ graphSubspace '' S := by
    apply (ae_map_iff hcont.measurable.aemeasurable (hS.image hcont).measurableSet).mpr
    exact hSae.mono fun A hA ↦ mem_image_of_mem _ hA
  have hpos : 0 < (C : ℝ) + 1 := by positivity
  refine energy_lt_top_of_scaled_ball_bound (ξ.map graphSubspace) hd hu hD
    (inv_pos.mpr hpos) ?_
  filter_upwards [himage] with V hV
  obtain ⟨A, hA, rfl⟩ := hV
  intro r hr hr1
  rw [Measure.map_apply hcont.measurable Metric.isClosed_closedBall.measurableSet]
  refine (measure_mono_ae ?_).trans (hg r hr hr1 A)
  filter_upwards [hSae] with B hB
  intro hmem
  rw [mem_preimage, Metric.mem_closedBall] at hmem
  rw [Metric.mem_closedBall]
  calc
    dist B A ≤ (C : ℝ) * dist (graphSubspace B) (graphSubspace A) := hC B hB A hA
    _ ≤ ((C : ℝ) + 1) * (((C : ℝ) + 1)⁻¹ * r) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) hmem dist_nonneg hpos.le
    _ = r := mul_inv_cancel_left₀ hpos.ne' r

end NullSections
