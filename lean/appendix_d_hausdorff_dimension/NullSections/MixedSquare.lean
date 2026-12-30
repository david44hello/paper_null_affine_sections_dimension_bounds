-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LocalTrace

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Volume energy of the normalized mixed derivatives of a localized band -/

open LocalTrace

variable {k m : ℕ} {w : Z k m → ℝ} {c : E k} {R B u : ℝ} {S : Set (Z k m)}

/-- The square function appearing under the box integral in `Chart.localTraceBand_sq`. -/
def mixedSquare (Q : Chart k m) (w : Z k m → ℝ) (c : E k) (R : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ D ∈ (Finset.univ : Finset (Axis k m)).powerset,
    (side n ^ D.card) ^ 2 * |Q.localTraceBand (weight w c R D) c (orders L D) u n p| ^ 2)

theorem mixedSquare_eq_sum (Q : Chart k m) (w : Z k m → ℝ) (c : E k) (R : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) :
    mixedSquare Q w c R L u n p =
      ∑ D ∈ (Finset.univ : Finset (Axis k m)).powerset,
        ENNReal.ofReal (Q.localTraceMixed w c R L u n D p ^ 2) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [mixedSquare, Chart.localTraceMixed, mul_pow, sq_abs]

theorem measurable_mixedSquare_joint (Q : Chart k m) (hw : Measurable w) (c : E k)
    (R : ℝ) (L : List (Fin m)) :
    Measurable (fun p : ℕ × ℝ × Tests k m ↦ mixedSquare Q w c R L p.2.1 p.1 p.2.2) := by
  simp_rw [mixedSquare_eq_sum]
  exact Finset.measurable_sum _ fun D _ ↦
    ((Q.measurable_localTraceMixed_joint hw c R L D).pow_const 2).ennreal_ofReal

theorem measurable_mixedSquare (Q : Chart k m) (hw : Measurable w) (c : E k) (R : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) : Measurable (mixedSquare Q w c R L u n) := by
  simpa only [Function.comp_def] using (measurable_mixedSquare_joint Q hw c R L).comp
    (show Measurable (fun p : Tests k m ↦ (n, u, p)) from
      measurable_const.prodMk (measurable_const.prodMk measurable_id))

private theorem lintegral_volume_sum (η : Measure (Mat k m)) {ι : Type*} (I : Finset ι)
    (f : ι → Tests k m → ℝ≥0∞) (hf : ∀ i ∈ I, Measurable (f i)) :
    (∫⁻ A, ∫⁻ v, ∑ i ∈ I, f i (A, v) ∂volume ∂η) =
      ∑ i ∈ I, ∫⁻ A, ∫⁻ v, f i (A, v) ∂volume ∂η := by
  rw [← lintegral_finsetSum I (f := fun i A ↦ ∫⁻ v, f i (A, v))
    (fun i hi ↦ (hf i hi).lintegral_prod_right')]
  exact lintegral_congr fun A ↦ lintegral_finsetSum I (f := fun i v ↦ f i (A, v))
    (fun i hi ↦ (hf i hi).comp measurable_prodMk_left)

/-- For fixed `A` the shear translates the output variable and preserves its volume. -/
theorem lintegral_mixedSquare (Q : Chart k m) (hw : Measurable w) (c : E k) (R : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (η : Measure (Mat k m)) :
    (∫⁻ A, ∫⁻ v, mixedSquare Q w c R L u n (A, v) ∂volume ∂η) =
      ∑ D ∈ (Finset.univ : Finset (Axis k m)).powerset,
        ENNReal.ofReal ((side n ^ D.card) ^ 2) *
          ∫⁻ A, ∫⁻ v, ENNReal.ofReal (‖Q.traceBand (weight w c R D) (orders L D) u n A v‖ ^ 2)
            ∂volume ∂η := by
  simp_rw [mixedSquare_eq_sum]
  have hm (D : Finset (Axis k m)) : Measurable (Q.localTraceMixed w c R L u n D) := by
    simpa only [Function.comp_def] using (Q.measurable_localTraceMixed_joint hw c R L D).comp
      (show Measurable (fun p : Tests k m ↦ (n, u, p)) from
        measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [lintegral_volume_sum η _ (fun D p ↦ ENNReal.ofReal (Q.localTraceMixed w c R L u n D p ^ 2))
    (fun D _ ↦ ((hm D).pow_const 2).ennreal_ofReal)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun A ↦ ?_
  simp only [Chart.localTraceMixed, Chart.localTraceBand, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    Real.norm_eq_abs, sq_abs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (_ * ·) (lintegral_sub_right_eq_self
    (fun v ↦ ENNReal.ofReal (Q.traceBand (weight w c R D) (orders L D) u n A v ^ 2))
    (Matrix.toEuclideanLin A c))

private def mixedCost (k : ℕ) (L : List (Fin m)) : ℝ :=
  ∑ D ∈ (Finset.univ : Finset (Axis k m)).powerset, ((2 : ℝ) ^ (D.card + L.length)) ^ 2

private theorem mixedCost_pos (k : ℕ) (L : List (Fin m)) : 0 < mixedCost k L :=
  Finset.sum_pos (fun _ _ ↦ by positivity) (Finset.powerset_nonempty _)

private theorem cancel_mixed_scale {t : ℝ} (ht : 0 < t) (d l m : ℕ) (T X : ℝ) :
    (t ^ d) ^ 2 * (((2 / t) ^ (d + l) * T) ^ 2 * t ^ (-(m : ℝ)) * X) =
      ((2 : ℝ) ^ (d + l)) ^ 2 * (T ^ 2 * t ^ (-(m : ℝ) - 2 * l) * X) := by
  have he : t ^ ((2 : ℝ) * l) = (t ^ l) ^ 2 := by
    rw [mul_comm, ← Real.rpow_natCast t l, ← Real.rpow_mul_natCast ht.le, Nat.cast_ofNat]
  rw [Real.rpow_sub ht, he, div_pow, pow_add t]
  field_simp

/-- Each normalized derivative cancels one factor of the inverse scale.
The remaining finite sum depends only on the dimensions and the original order. -/
private theorem mixedSquare_of_traceBand (Q : Chart k m)
    (hR : 0 < R) (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1)
    (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R) (hS : ∀ y ∉ S, w y = 0)
    (L : List (Fin m)) (n : ℕ) {C T X : ℝ} (hC : 0 < C)
    (h : ∀ (g : Z k m → ℝ), Measurable g → (∀ y, |g y| ≤ 1) → (∀ y ∉ S, g y = 0) →
      ∀ J : List (Fin m),
      (∫⁻ A, ∫⁻ v, ENNReal.ofReal (‖Q.traceBand g J u n A v‖ ^ 2) ∂volume ∂matrixLaw k m B) ≤
        ENNReal.ofReal C * ENNReal.ofReal
          (((2 / side n) ^ J.length * T) ^ 2 * side n ^ (-(m : ℝ)) * X) * Q.avg S) :
    (∫⁻ A, ∫⁻ v, mixedSquare Q w c R L u n (A, v) ∂volume ∂matrixLaw k m B) ≤
      ENNReal.ofReal (C * mixedCost k L * T ^ 2 * side n ^ (-(m : ℝ) - 2 * L.length) * X) *
        Q.avg S := by
  have hcost := mixedCost_pos k L
  rw [lintegral_mixedSquare Q hw, mul_assoc (C * mixedCost k L),
    mul_assoc (C * mixedCost k L), ENNReal.ofReal_mul (mul_pos hC hcost).le,
    ENNReal.ofReal_mul hC.le, mixedCost, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun D _ ↦ ?_
  have hg := h (weight w c R D) (measurable_weight hw c R D)
    (fun y ↦ (abs_weight_le hR hs D y).trans (hb y))
    (fun y hy ↦ by simp [weight, hS y hy]) (orders L D)
  refine (mul_le_mul_right hg _).trans_eq ?_
  rw [← mul_assoc, mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg _), orders_length,
    cancel_mixed_scale (side_pos n), ENNReal.ofReal_mul (sq_nonneg _)]
  ac_rfl

/-- Positive levels retain the heat decay with only the original output derivative cost. -/
theorem mixedSquare_volume (hk : 1 ≤ k) (hm : 1 ≤ m) (hB : 0 < B) (L : List (Fin m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (n : ℕ) (X : ℝ), 0 < n →
      (∀ x, Q.avg (Metric.ball x (side n)) ≤ ENNReal.ofReal X) →
      ∀ (S : Set (Z k m)) (w : Z k m → ℝ) (c : E k) (R : ℝ),
      MeasurableSet S → (∀ y ∉ S, w y = 0) → 0 < R → Measurable w →
      (∀ y, |w y| ≤ 1) → (∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R) → ∀ u : ℝ, 0 ≤ u →
      (∫⁻ A, ∫⁻ v, mixedSquare Q w c R L u n (A, v) ∂volume ∂matrixLaw k m B) ≤
        ENNReal.ofReal (C * Real.exp (-u / (8 * side n ^ 2)) ^ 2 *
          side n ^ (-(m : ℝ) - 2 * L.length) * X) * Q.avg S := by
  obtain ⟨C, hC, h⟩ := traceBand_square hk hm hB
  refine ⟨C * mixedCost k L, mul_pos hC (mixedCost_pos k L), ?_⟩
  intro Q n X hn hball S w c R hS hsupp hR hw hb hs u hu
  exact mixedSquare_of_traceBand Q hR hw hb hs hsupp L n hC fun g hg hgb hgs J ↦
    h Q n X hn hball S g hS hg hgb hgs J u hu

/-! ### The lowest band -/

private theorem norm_multiplier_zero_le (L : List (Fin m)) (hu : 0 ≤ u)
    {ξ : E m} (hξ : ‖ξ‖ ≤ 2) :
    ‖traceBandMultiplier L 0 u ξ‖ ≤ 2 ^ L.length := by
  induction L with
  | nil =>
    obtain ⟨hc₀, hc₁⟩ := dyadicCutoff_mem_Icc 0 ξ
    simp only [traceBandMultiplier, List.map_nil, List.prod_nil, one_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hc₀, Real.norm_of_nonneg (Real.exp_pos _).le,
      List.length_nil, pow_zero]
    refine (mul_le_of_le_one_right hc₀ (Real.exp_le_one_iff.mpr ?_)).trans hc₁
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  | cons i L ih =>
    have he : traceBandMultiplier (i :: L) 0 u ξ =
        Complex.I * (ξ i : ℂ) * traceBandMultiplier L 0 u ξ := by
      simp [traceBandMultiplier, mul_assoc]
    rw [he, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, List.length_cons,
      pow_succ']
    exact mul_le_mul ((PiLp.norm_apply_le ξ i).trans hξ) ih (norm_nonneg _) (by norm_num)

private theorem weightedChar_le_support (Q : Chart k m) (hi : Integrable w Q.avg)
    (hb : ∀ y, |w y| ≤ 1) (hS : MeasurableSet S) (hsupp : ∀ y ∉ S, w y = 0)
    (A : Mat k m) (ξ : E m) : ‖weightedChar Q.avg w A ξ‖ ≤ Q.avg.real S := by
  refine (norm_weightedChar_le hi A ξ).trans ?_
  rw [← integral_indicator_one hS]
  refine integral_mono hi.norm ((integrable_const (1 : ℝ)).indicator hS) fun y ↦ ?_
  by_cases hy : y ∈ S
  · simpa [hy] using hb y
  · simp [hy, hsupp y hy]

/-- Plancherel on the frequency ball. One support mass is kept for disjoint summation. -/
private theorem traceBand_square_zero (Q : Chart k m) (B : ℝ)
    (hS : MeasurableSet S) (hsupp : ∀ y ∉ S, w y = 0)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (L : List (Fin m)) (hu : 0 ≤ u) :
    (∫⁻ A, ∫⁻ v, ENNReal.ofReal (‖Q.traceBand w L u 0 A v‖ ^ 2) ∂volume ∂matrixLaw k m B) ≤
      (volume (Metric.ball (0 : E m) 2) * matrixLaw k m B univ) *
        ENNReal.ofReal (((2 : ℝ) ^ L.length) ^ 2 * Q.avg.real univ) * Q.avg S := by
  have hi : Integrable w Q.avg := Integrable.of_bound hw.aestronglyMeasurable 1 (ae_of_all _ hb)
  simp_rw [Q.traceBand_plancherel hi]
  let U := Metric.ball (0 : E m) 2
  let K := ((2 : ℝ) ^ L.length) ^ 2 * Q.avg.real univ
  have hK : 0 ≤ K := by unfold K; positivity
  have hA (A : Mat k m) :
      (∫⁻ ξ, ENNReal.ofReal (‖traceBandMultiplier L 0 u ξ * weightedChar Q.avg w A ξ‖ ^ 2)) ≤
        ENNReal.ofReal (K * Q.avg.real S) * volume U := by
    rw [← setLIntegral_const, ← lintegral_indicator (show MeasurableSet U from measurableSet_ball)]
    refine lintegral_mono fun ξ ↦ ?_
    by_cases hξ : ξ ∈ U
    · rw [indicator_of_mem hξ, norm_mul, mul_pow]
      have hnorm : ‖ξ‖ ≤ 2 := (show ‖ξ‖ < 2 by simpa [U, Metric.mem_ball] using hξ).le
      have hchar := weightedChar_le_support Q hi hb hS hsupp A ξ
      apply ENNReal.ofReal_le_ofReal
      unfold K
      rw [mul_assoc, sq (‖weightedChar Q.avg w A ξ‖)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_multiplier_zero_le L hu hnorm) 2)
        (mul_le_mul (hchar.trans (measureReal_mono (subset_univ S))) hchar
          (norm_nonneg _) measureReal_nonneg) (by positivity) (by positivity)
    · have hz : dyadicCutoff 0 ξ = 0 := by
        refine Function.notMem_support.mp fun h ↦ hξ ?_
        simpa [U] using support_dyadicCutoff 0 h
      simp [traceBandMultiplier, hz]
  refine (lintegral_mono hA).trans_eq ?_
  rw [lintegral_const, ENNReal.ofReal_mul hK, ofReal_measureReal]
  unfold K U
  ac_rfl

/-- At level zero the mass of the whole chart replaces the ball bound.
The estimate is uniform for all nonnegative heat times. -/
theorem mixedSquare_volume_zero (k : ℕ) (B : ℝ) (L : List (Fin m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (S : Set (Z k m)) (w : Z k m → ℝ) (c : E k) (R : ℝ),
      MeasurableSet S → (∀ y ∉ S, w y = 0) → 0 < R → Measurable w →
      (∀ y, |w y| ≤ 1) → (∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R) → ∀ u : ℝ, 0 ≤ u →
      (∫⁻ A, ∫⁻ v, mixedSquare Q w c R L u 0 (A, v) ∂volume ∂matrixLaw k m B) ≤
        ENNReal.ofReal (C * Q.avg.real univ) * Q.avg S := by
  have := matrixLaw_isFinite k m B
  let M := volume (Metric.ball (0 : E m) 2) * matrixLaw k m B univ
  have hM : M ≠ ∞ := ENNReal.mul_ne_top measure_ball_lt_top.ne (measure_ne_top _ _)
  have hC : 0 < M.toReal + 1 := by positivity
  have hle : M ≤ ENNReal.ofReal (M.toReal + 1) :=
    (ENNReal.ofReal_toReal hM).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨(M.toReal + 1) * mixedCost k L, mul_pos hC (mixedCost_pos k L), ?_⟩
  intro Q S w c R hS hsupp hR hw hb hs u hu
  have ht : side 0 = 1 := by simp [side]
  have h := mixedSquare_of_traceBand (B := B) (u := u) (T := 1) (X := Q.avg.real univ)
    Q hR hw hb hs hsupp L 0 hC (by
      intro g hg hgb hgs J
      rw [ht, div_one, mul_one, Real.one_rpow, mul_one]
      exact (traceBand_square_zero Q B hS hgs hg hgb J hu).trans
        (mul_le_mul_left (mul_le_mul_left hle _) _))
  simpa only [ht, one_pow, Real.one_rpow, mul_one] using h

/-! ### Finite families of disjoint source pieces -/

/-- The sum of mixed squares can be taken inside both integrals. -/
theorem lintegral_sum_mixedSquare (Q : Chart k m) (L : List (Fin m)) (u : ℝ) (n : ℕ)
    (η : Measure (Mat k m)) {ι : Type*} (I : Finset ι) (w : ι → Z k m → ℝ)
    (c : ι → E k) (R : ι → ℝ) (hw : ∀ i ∈ I, Measurable (w i)) :
    (∫⁻ A, ∫⁻ v, ∑ i ∈ I, mixedSquare Q (w i) (c i) (R i) L u n (A, v) ∂volume ∂η) =
      ∑ i ∈ I, ∫⁻ A, ∫⁻ v, mixedSquare Q (w i) (c i) (R i) L u n (A, v) ∂volume ∂η :=
  lintegral_volume_sum η I (fun i ↦ mixedSquare Q (w i) (c i) (R i) L u n)
    (fun i hi ↦ measurable_mixedSquare Q (hw i hi) (c i) (R i) L u n)

/-- The supports, centers and radii may all vary with the summation index. -/
theorem mixedSquare_volume_sum (hk : 1 ≤ k) (hm : 1 ≤ m) (hB : 0 < B) (L : List (Fin m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) (n : ℕ) (X : ℝ), 0 < n →
      (∀ x, Q.avg (Metric.ball x (side n)) ≤ ENNReal.ofReal X) →
      ∀ {ι : Type*} (I : Finset ι) (S : ι → Set (Z k m)) (w : ι → Z k m → ℝ)
        (c : ι → E k) (R : ι → ℝ),
      (∀ i ∈ I, MeasurableSet (S i)) → Set.PairwiseDisjoint (↑I) S →
      (∀ i ∈ I, ∀ y ∉ S i, w i y = 0) → (∀ i ∈ I, 0 < R i) →
      (∀ i ∈ I, Measurable (w i)) → (∀ i ∈ I, ∀ y, |w i y| ≤ 1) →
      (∀ i ∈ I, ∀ y, w i y ≠ 0 → ‖y.1 - c i‖ ≤ R i) → ∀ u : ℝ, 0 ≤ u →
      (∫⁻ A, ∫⁻ v, ∑ i ∈ I, mixedSquare Q (w i) (c i) (R i) L u n (A, v)
        ∂volume ∂matrixLaw k m B) ≤
        ENNReal.ofReal (C * Real.exp (-u / (8 * side n ^ 2)) ^ 2 *
          side n ^ (-(m : ℝ) - 2 * L.length) * X) * Q.avg (⋃ i ∈ I, S i) := by
  obtain ⟨C, hC, h⟩ := mixedSquare_volume hk hm hB L
  refine ⟨C, hC, ?_⟩
  intro Q n X hn hball ι I S w c R hS hd hsupp hR hw hb hs u hu
  rw [lintegral_sum_mixedSquare Q L u n _ I w c R hw, measure_biUnion_finset hd hS,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ h Q n X hn hball (S i) (w i) (c i) (R i)
    (hS i hi) (hsupp i hi) (hR i hi) (hw i hi) (hb i hi) (hs i hi) u hu

/-- The lowest band also sums with the mass of the union. -/
theorem mixedSquare_volume_zero_sum (k : ℕ) (B : ℝ) (L : List (Fin m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Chart k m) {ι : Type*} (I : Finset ι)
        (S : ι → Set (Z k m)) (w : ι → Z k m → ℝ) (c : ι → E k) (R : ι → ℝ),
      (∀ i ∈ I, MeasurableSet (S i)) → Set.PairwiseDisjoint (↑I) S →
      (∀ i ∈ I, ∀ y ∉ S i, w i y = 0) → (∀ i ∈ I, 0 < R i) →
      (∀ i ∈ I, Measurable (w i)) → (∀ i ∈ I, ∀ y, |w i y| ≤ 1) →
      (∀ i ∈ I, ∀ y, w i y ≠ 0 → ‖y.1 - c i‖ ≤ R i) → ∀ u : ℝ, 0 ≤ u →
      (∫⁻ A, ∫⁻ v, ∑ i ∈ I, mixedSquare Q (w i) (c i) (R i) L u 0 (A, v)
        ∂volume ∂matrixLaw k m B) ≤
        ENNReal.ofReal (C * Q.avg.real univ) * Q.avg (⋃ i ∈ I, S i) := by
  obtain ⟨C, hC, h⟩ := mixedSquare_volume_zero k B L
  refine ⟨C, hC, ?_⟩
  intro Q ι I S w c R hS hd hsupp hR hw hb hs u hu
  rw [lintegral_sum_mixedSquare Q L u 0 _ I w c R hw, measure_biUnion_finset hd hS,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ h Q (S i) (w i) (c i) (R i)
    (hS i hi) (hsupp i hi) (hR i hi) (hw i hi) (hb i hi) (hs i hi) u hu

end NullSections
