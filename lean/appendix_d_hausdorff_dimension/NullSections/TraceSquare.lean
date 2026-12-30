-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GaussianDop
public import NullSections.SpectralMoment
public import NullSections.CutoffBand

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Fourier squares of signed source weights on a dyadic band -/

variable {k m : ℕ}

/-- The source factor in the Fourier representation of the weighted heat trace. -/
def weightedChar (μ : Measure (Z k m)) (w : Z k m → ℝ) (A : Mat k m) (ξ : E m) : ℂ :=
  ∫ y, (w y : ℂ) * Complex.exp ((inner ℝ (PA A y) (-ξ) : ℂ) * Complex.I) ∂μ

theorem measurable_weightedChar (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    {w : Z k m → ℝ} (hw : Measurable w) :
    Measurable (fun p : Mat k m × E m ↦ weightedChar μ w p.1 p.2) := by
  have hA : Continuous (fun p : (Mat k m × E m) × Z k m ↦ PA p.1.1 p.2) :=
    continuous_PA.comp (continuous_fst.fst.prodMk continuous_snd)
  have he : Continuous (fun p : (Mat k m × E m) × Z k m ↦
      Complex.exp ((inner ℝ (PA p.1.1 p.2) (-p.1.2) : ℂ) * Complex.I)) := by fun_prop
  have h := (Complex.continuous_ofReal.measurable.comp (hw.comp measurable_snd)).mul he.measurable
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Closed frequency annulus at scale `t`. -/
def traceBand (m : ℕ) (t : ℝ) : Set (E m) :=
  {ξ | 1 / 2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ 2}

theorem measurableSet_traceBand (m : ℕ) (t : ℝ) : MeasurableSet (traceBand m t) :=
  (measurableSet_le measurable_const (measurable_const.mul measurable_id.norm)).inter
    (measurableSet_le (measurable_const.mul measurable_id.norm) measurable_const)

namespace TraceSquare

/-- Clipping the density at zero produces the positive part of the signed source. -/
private def part (μ : Measure (Z k m)) (w : Z k m → ℝ) :=
  μ.withDensity (fun y ↦ ENNReal.ofReal (w y))

private theorem part_add_le (μ : Measure (Z k m)) {S : Set (Z k m)} (hS : MeasurableSet S)
    {w : Z k m → ℝ} (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1)
    (hs : ∀ y ∉ S, w y = 0) :
    part μ w + part μ (-w) ≤ μ.restrict S := by
  unfold part
  rw [← withDensity_add_left hw.ennreal_ofReal, ← withDensity_indicator_one hS]
  refine withDensity_mono (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.add_apply, Pi.neg_apply]
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy, Pi.one_apply]
    rcases le_total 0 (w y) with h | h
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
      exact (ENNReal.ofReal_le_ofReal (abs_le.mp (hb y)).2).trans_eq ENNReal.ofReal_one
    · rw [ENNReal.ofReal_of_nonpos h, zero_add]
      exact (ENNReal.ofReal_le_ofReal (neg_le.mp (abs_le.mp (hb y)).1)).trans_eq ENNReal.ofReal_one
  · simp [indicator_of_notMem hy, hs y hy]

private theorem signed_char (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    {w : Z k m → ℝ} (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1)
    (A : Mat k m) (ξ : E m) :
    weightedChar μ w A ξ =
      charFun ((part μ w).map (PA A)) (-ξ) - charFun ((part μ (-w)).map (PA A)) (-ξ) := by
  let e (x : E m) := Complex.exp ((inner ℝ x (-ξ) : ℂ) * Complex.I)
  let f (v : Z k m → ℝ) (y : Z k m) := (max (v y) 0 : ℝ) • e (PA A y)
  have hc : Continuous e := by unfold e; fun_prop
  have hA : Continuous (PA A) := continuous_PA.comp (continuous_const.prodMk continuous_id)
  have hi (v : Z k m → ℝ) (hv : Measurable v) (hv' : ∀ y, |v y| ≤ 1) :
      Integrable (f v) μ := by
    refine Integrable.of_bound ((hv.max measurable_const).smul
      (hc.comp hA).measurable).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    change ‖f v y‖ ≤ 1
    dsimp only [f, e]
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (abs_le.mp (hv' y)).2 zero_le_one
  have he (v : Z k m → ℝ) (hv : Measurable v) :
      charFun ((part μ v).map (PA A)) (-ξ) = ∫ y, f v y ∂μ := by
    rw [charFun_apply]
    change (∫ x, e x ∂(part μ v).map (PA A)) = _
    rw [integral_map hA.measurable.aemeasurable hc.aestronglyMeasurable, part,
      integral_withDensity_eq_integral_toReal_smul hv.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    rfl
  rw [he w hw, he (-w) hw.neg, ← integral_sub (hi w hw hb)
    (hi (-w) hw.neg (fun y ↦ by simpa using hb y))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change (w y : ℂ) * e (PA A y) = f w y - f (-w) y
  have h : max (w y) 0 - max (-w y) 0 = w y := by
    rcases le_total 0 (w y) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  dsimp only [f, Pi.neg_apply]
  rw [← sub_smul, h, Complex.real_smul]

/-- The constant kernel over a point realizes any finite source as a chart average. -/
private theorem source_chart (μ : Measure (Z k m)) [IsFiniteMeasure μ] :
    ∃ Q : Chart k m, Q.avg = μ := by
  let Q : Chart k m :=
    { K := univ
      ξ := Measure.dirac 0
      σ := ProbabilityTheory.Kernel.const _ μ
      finiteLaw := inferInstance
      finiteKernel := inferInstance }
  refine ⟨Q, ?_⟩
  ext s hs
  rw [Q.avg_apply hs]
  simp [Q]

/-- At half scale the argument of the Gaussian weight lies in [1/16, 1].
This leaves room to use an open ball in the mass hypothesis. -/
private def damping (M : ℕ) : ℝ :=
  (1 / 16 : ℝ) ^ (2 * M) * Real.exp (-(4 : ℝ)⁻¹ ^ M / 2)

private theorem damping_pos (M : ℕ) : 0 < damping M := by
  unfold damping
  positivity

private theorem damping_le (M : ℕ) {t r : ℝ} (hlo : 1 / 2 ≤ t * r) (hhi : t * r ≤ 2) :
    damping M ≤ ((t / 2) ^ 2 * r ^ 2) ^ (2 * M) *
      Real.exp (-(4 : ℝ)⁻¹ ^ M * ((t / 2) ^ 2 * r ^ 2) / 2) := by
  have hl : 1 / 4 ≤ t / 2 * r := by linarith
  have hu : t / 2 * r ≤ 1 := by linarith
  rw [← mul_pow]
  refine mul_le_mul (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by nlinarith : (1 : ℝ) / 16 ≤ (t / 2 * r) ^ 2) _) ?_ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  have hd : 0 < (4 : ℝ)⁻¹ ^ M := by positivity
  have hx : (t / 2 * r) ^ 2 ≤ 1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hx hd.le]

private theorem band_le_SE (M : ℕ) {t : ℝ} (ht : 0 < t) (ν : Measure (E m))
    [IsFiniteMeasure ν] :
    (∫⁻ ξ in traceBand m t, ENNReal.ofReal (‖charFun ν ξ‖ ^ 2)) ≤
      ENNReal.ofReal ((damping M)⁻¹) * ENNReal.ofReal (KPlane.SE M (t/2) ν) := by
  let g (ξ : E m) := ((t / 2) ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
    Real.exp (-(4 : ℝ)⁻¹ ^ M * ((t / 2) ^ 2 * ‖ξ‖ ^ 2) / 2)
  have hSE : ENNReal.ofReal (KPlane.SE M (t/2) ν) =
      ∫⁻ ξ, ENNReal.ofReal (‖charFun ν ξ‖ ^ 2 * g ξ) := by
    unfold KPlane.SE
    simp only [mul_assoc]
    exact ofReal_integral_eq_lintegral_ofReal (spectral_integrable M ν (half_pos ht))
      (ae_of_all _ fun ξ ↦ by positivity)
  have hd := damping_pos M
  rw [hSE, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (traceBand m t) _)
  refine setLIntegral_mono' (measurableSet_traceBand m t) fun ξ hξ ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_inv_mul_iff₀ hd, mul_comm (damping M)]
  exact mul_le_mul_of_nonneg_left (damping_le M hξ.1 hξ.2) (sq_nonneg _)

private theorem sub_sq (a b : ℂ) :
    ENNReal.ofReal (‖a - b‖ ^ 2) ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal (‖a‖ ^ 2) + ENNReal.ofReal (‖b‖ ^ 2)) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans
    (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]))

private theorem sub_band (M : ℕ) {t : ℝ} (ht : 0 < t) (ν ρ : Measure (E m))
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    (∫⁻ ξ in traceBand m t, ENNReal.ofReal (‖charFun ν (-ξ) - charFun ρ (-ξ)‖ ^ 2)) ≤
      ENNReal.ofReal (2 * (damping M)⁻¹) *
        (ENNReal.ofReal (KPlane.SE M (t/2) ν) + ENNReal.ofReal (KPlane.SE M (t/2) ρ)) := by
  have hm : Measurable (fun ξ ↦ ENNReal.ofReal (‖charFun ν ξ‖ ^ 2)) :=
    (measurable_charFun.norm.pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ξ in traceBand m t, ENNReal.ofReal 2 *
        (ENNReal.ofReal (‖charFun ν ξ‖ ^ 2) + ENNReal.ofReal (‖charFun ρ ξ‖ ^ 2)) := by
      refine lintegral_mono fun ξ ↦ ?_
      simpa only [charFun_neg, RCLike.norm_conj] using sub_sq (charFun ν (-ξ)) (charFun ρ (-ξ))
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
        mul_add (ENNReal.ofReal ((damping M)⁻¹))]
      exact mul_le_mul_right (add_le_add (band_le_SE M ht ν) (band_le_SE M ht ρ)) _

private theorem mean_SE (hk : 1 ≤ k) (hm : 1 ≤ m) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (Z k m)) [IsFiniteMeasure ν] (t X : ℝ), 0 < t →
      (∀ x, ν (Metric.ball x t) ≤ ENNReal.ofReal X) →
      (∫⁻ A, ENNReal.ofReal (KPlane.SE (k+m) (t/2) (ν.map (PA A))) ∂matrixLaw k m B) ≤
        ENNReal.ofReal (C * t ^ (-(m : ℝ)) * X) * ν univ := by
  obtain ⟨C, hC, h⟩ := volume_source hk hm hB
  refine ⟨C / (2 : ℝ) ^ (-(m : ℝ)) + 1, by positivity, ?_⟩
  intro ν _ t X ht hball
  obtain ⟨Q, hQ⟩ := source_chart ν
  have hX : ENNReal.ofReal (max X 0) = ENNReal.ofReal X := by simp
  have hbound := h Q (t/2) (max X 0) (half_pos ht) (le_max_right _ _) (by
    intro x
    rw [hQ, hX]
    exact (measure_mono (Metric.closedBall_subset_ball (half_lt_self ht))).trans (hball x))
  rw [Q.mass_eq, hQ] at hbound
  refine hbound.trans (mul_le_mul_left ?_ _)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * (t/2) ^ (-(m : ℝ))), hX,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (C / (2 : ℝ) ^ (-(m : ℝ)) + 1) * t ^ (-(m : ℝ)))]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  rw [Real.div_rpow ht.le (by norm_num), ← mul_div_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end TraceSquare

open TraceSquare

/-- The dyadic square estimate for any signed weight bounded by one on a measurable set.
The constant is independent of the measure, the weight and the scale. The estimate
holds for every positive scale, in particular for `0 < t ≤ 1`. -/
theorem weightedChar_square (hk : 1 ≤ k) (hm : 1 ≤ m) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (t X : ℝ), 0 < t →
      (∀ x, μ (Metric.ball x t) ≤ ENNReal.ofReal X) →
      ∀ (S : Set (Z k m)) (w : Z k m → ℝ), MeasurableSet S → Measurable w →
      (∀ y, |w y| ≤ 1) → (∀ y ∉ S, w y = 0) →
      (∫⁻ A, ∫⁻ ξ in traceBand m t, ENNReal.ofReal (‖weightedChar μ w A ξ‖ ^ 2)
        ∂volume ∂matrixLaw k m B) ≤ ENNReal.ofReal (C * t ^ (-(m : ℝ)) * X) * μ S := by
  obtain ⟨C, hC, h⟩ := mean_SE hk hm hB
  let D := 2 * (damping (k+m))⁻¹
  have hD : 0 < D := mul_pos (by norm_num) (inv_pos.mpr (damping_pos _))
  refine ⟨D * C, mul_pos hD hC, ?_⟩
  intro μ _ t X ht hball S w hS hw hb hs
  let ν := part μ w
  let ρ := part μ (-w)
  have hsum : ν + ρ ≤ μ.restrict S := part_add_le μ hS hw hb hs
  have hle : ν + ρ ≤ μ := hsum.trans Measure.restrict_le_self
  have hν : ν ≤ μ := fun U ↦ (show ν U ≤ ν U + ρ U from le_self_add).trans (hle U)
  have hρ : ρ ≤ μ := fun U ↦ (show ρ U ≤ ν U + ρ U from le_add_self).trans (hle U)
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ hρ
  have hmass : ν univ + ρ univ ≤ μ S := by
    simpa only [add_apply, Measure.restrict_apply_univ] using hsum univ
  let F (τ : Measure (Z k m)) (A : Mat k m) :=
    ENNReal.ofReal (KPlane.SE (k+m) (t/2) (τ.map (PA A)))
  have hν' := h ν t X ht (fun x ↦ (hν _).trans (hball x))
  have hρ' := h ρ t X ht (fun x ↦ (hρ _).trans (hball x))
  calc
    _ ≤ ∫⁻ A, ENNReal.ofReal D * (F ν A + F ρ A) ∂matrixLaw k m B := by
      refine lintegral_mono fun A ↦ ?_
      simp_rw [signed_char μ hw hb]
      exact sub_band (k+m) ht (ν.map (PA A)) (ρ.map (PA A))
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (C * t ^ (-(m : ℝ)) * X) * (ν univ + ρ univ)) := by
      have hmν : Measurable (F ν) := (dop_measurable_SE ν _ _).ennreal_ofReal
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmν,
        mul_add _ (ν univ)]
      exact mul_le_mul_right (add_le_add hν' hρ') _
    _ ≤ _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hD.le, ← mul_assoc D, ← mul_assoc D]
      exact mul_le_mul_right hmass _

/-- The weights can be chosen separately on disjoint measurable pieces. The total
cost is controlled by the measure of their union, even for an arbitrary index type. -/
theorem weightedChar_square_tsum (hk : 1 ≤ k) (hm : 1 ≤ m) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (t X : ℝ), 0 < t →
      (∀ x, μ (Metric.ball x t) ≤ ENNReal.ofReal X) →
      ∀ {ι : Type*} (S : ι → Set (Z k m)) (w : ι → Z k m → ℝ),
      (∀ i, MeasurableSet (S i)) → Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
      (∀ i, Measurable (w i)) → (∀ i y, |w i y| ≤ 1) → (∀ i y, y ∉ S i → w i y = 0) →
      (∑' i, ∫⁻ A, ∫⁻ ξ in traceBand m t, ENNReal.ofReal (‖weightedChar μ (w i) A ξ‖ ^ 2)
        ∂volume ∂matrixLaw k m B) ≤
      ENNReal.ofReal (C * t ^ (-(m : ℝ)) * X) * μ (⋃ i, S i) := by
  obtain ⟨C, hC, h⟩ := weightedChar_square hk hm hB
  refine ⟨C, hC, ?_⟩
  intro μ _ t X ht hball ι S w hS hd hw hb hs
  refine (tsum_le_tsum fun i ↦ h μ t X ht hball (S i) (w i) (hS i) (hw i) (hb i) (hs i)).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (tsum_meas_le_meas_iUnion_of_disjoint μ hS hd) _

/-- For countable families the source squares may also be summed inside both integrals. -/
theorem lintegral_tsum_weightedChar_square (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (η : Measure (Mat k m)) (t : ℝ) {ι : Type*} [Countable ι] {w : ι → Z k m → ℝ}
    (hw : ∀ i, Measurable (w i)) :
    (∫⁻ A, ∫⁻ ξ in traceBand m t, ∑' i, ENNReal.ofReal (‖weightedChar μ (w i) A ξ‖ ^ 2)
      ∂volume ∂η) =
    ∑' i, ∫⁻ A, ∫⁻ ξ in traceBand m t, ENNReal.ofReal (‖weightedChar μ (w i) A ξ‖ ^ 2)
      ∂volume ∂η := by
  have hf (i : ι) := ((measurable_weightedChar μ (hw i)).norm.pow_const 2).ennreal_ofReal
  rw [← lintegral_tsum (fun i ↦
    ((hf i).lintegral_prod_right' (ν := volume.restrict (traceBand m t))).aemeasurable)]
  refine lintegral_congr fun A ↦ ?_
  exact lintegral_tsum fun i ↦ ((hf i).comp measurable_prodMk_left).aemeasurable

/-- Finite version with disjointness and weight assumptions only on the summation set. -/
theorem weightedChar_square_sum (hk : 1 ≤ k) (hm : 1 ≤ m) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ] (t X : ℝ), 0 < t →
      (∀ x, μ (Metric.ball x t) ≤ ENNReal.ofReal X) →
      ∀ {ι : Type*} (I : Finset ι) (S : ι → Set (Z k m)) (w : ι → Z k m → ℝ),
      (∀ i ∈ I, MeasurableSet (S i)) → Set.PairwiseDisjoint (↑I) S →
      (∀ i ∈ I, Measurable (w i)) → (∀ i ∈ I, ∀ y, |w i y| ≤ 1) →
      (∀ i ∈ I, ∀ y ∉ S i, w i y = 0) →
      (∑ i ∈ I, ∫⁻ A, ∫⁻ ξ in traceBand m t, ENNReal.ofReal (‖weightedChar μ (w i) A ξ‖ ^ 2)
        ∂volume ∂matrixLaw k m B) ≤
      ENNReal.ofReal (C * t ^ (-(m : ℝ)) * X) * μ (⋃ i ∈ I, S i) := by
  obtain ⟨C, hC, h⟩ := weightedChar_square hk hm hB
  refine ⟨C, hC, ?_⟩
  intro μ _ t X ht hball ι I S w hS hd hw hb hs
  rw [measure_biUnion_finset hd hS, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦
    h μ t X ht hball (S i) (w i) (hS i hi) (hw i hi) (hb i hi) (hs i hi)

/-! ### Derivative and heat multipliers on positive dyadic bands -/

/-- The Fourier multiplier for the output derivatives `L` at heat time `u`,
localized with the project's smooth dyadic cutoff. -/
def traceBandMultiplier (L : List (Fin m)) (n : ℕ) (u : ℝ) (ξ : E m) : ℂ :=
  (L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod * (dyadicCutoff n ξ : ℂ) *
    (Real.exp (-(u * ‖ξ‖ ^ 2) / 2) : ℂ)

theorem support_dyadicCutoff_subset_traceBand {n : ℕ} (hn : 0 < n) :
    Function.support (dyadicCutoff (m := m) n) ⊆ traceBand m (side n) := by
  obtain _ | n := n
  · omega
  intro ξ hξ
  obtain ⟨hl, hu⟩ := support_dyadicCutoff_succ n hξ
  rw [pow_succ, pow_succ] at hu
  change 1 / 2 ≤ side (n+1) * ‖ξ‖ ∧ side (n+1) * ‖ξ‖ ≤ 2
  rw [side, zpow_neg, zpow_natCast, inv_mul_eq_div, pow_succ,
    le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith

private theorem coord_prod_le (L : List (Fin m)) (ξ : E m) :
    ‖(L.map (fun i ↦ Complex.I * (ξ i : ℂ))).prod‖ ≤ ‖ξ‖ ^ L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, List.length_cons, pow_succ']
    exact mul_le_mul (PiLp.norm_apply_le ξ i) ih (norm_nonneg _) (norm_nonneg _)

theorem norm_traceBandMultiplier_le (L : List (Fin m)) (n : ℕ) {u : ℝ} (hu : 0 ≤ u)
    {ξ : E m} (hξ : ξ ∈ traceBand m (side n)) :
    ‖traceBandMultiplier L n u ξ‖ ≤
      (2 / side n) ^ L.length * Real.exp (-u / (8 * side n ^ 2)) := by
  have ht := side_pos n
  have hlo : 1 / 2 / side n ≤ ‖ξ‖ := (div_le_iff₀' ht).mpr hξ.1
  have hhi : ‖ξ‖ ≤ 2 / side n := (le_div_iff₀' ht).mpr hξ.2
  obtain ⟨hc₀, hc₁⟩ := dyadicCutoff_mem_Icc n ξ
  rw [traceBandMultiplier, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hc₀, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  · exact (mul_le_of_le_one_right (norm_nonneg _) hc₁).trans
      ((coord_prod_le L ξ).trans (pow_le_pow_left₀ (norm_nonneg _) hhi _))
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) hu
    calc
      _ ≤ -(u * (1 / 2 / side n) ^ 2) / 2 := by linarith
      _ = _ := by field_simp; ring

/-- Remove the multiplier before summing the source squares. The zero band is a ball,
so the lower frequency bound used for heat decay requires `0 < n`. -/
theorem weightedChar_multiplier_le (μ : Measure (Z k m)) (w : Z k m → ℝ) (B : ℝ)
    (L : List (Fin m)) {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    (∫⁻ A, ∫⁻ ξ, ENNReal.ofReal (‖traceBandMultiplier L n u ξ * weightedChar μ w A ξ‖ ^ 2)
      ∂volume ∂matrixLaw k m B) ≤
    ENNReal.ofReal (((2 / side n) ^ L.length * Real.exp (-u / (8 * side n ^ 2))) ^ 2) *
      ∫⁻ A, ∫⁻ ξ in traceBand m (side n), ENNReal.ofReal (‖weightedChar μ w A ξ‖ ^ 2)
        ∂volume ∂matrixLaw k m B := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun A ↦ ?_
  rw [← lintegral_indicator (measurableSet_traceBand m _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ ↦ ?_
  by_cases hξ : ξ ∈ traceBand m (side n)
  · rw [indicator_of_mem hξ, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (norm_traceBandMultiplier_le L n hu hξ) 2)) _
  · have hz : dyadicCutoff n ξ = 0 :=
      Function.notMem_support.mp fun h ↦ hξ (support_dyadicCutoff_subset_traceBand hn h)
    simp [traceBandMultiplier, hz]

/-- Full frequency square of a dyadic piece, with explicit derivative cost and heat decay. -/
theorem weightedChar_multiplier_square (hk : 1 ≤ k) (hm : 1 ≤ m) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ]
      (n : ℕ) (X : ℝ), 0 < n →
      (∀ x, μ (Metric.ball x (side n)) ≤ ENNReal.ofReal X) →
      ∀ (S : Set (Z k m)) (w : Z k m → ℝ), MeasurableSet S → Measurable w →
      (∀ y, |w y| ≤ 1) → (∀ y ∉ S, w y = 0) →
      ∀ (L : List (Fin m)) (u : ℝ), 0 ≤ u →
      (∫⁻ A, ∫⁻ ξ, ENNReal.ofReal (‖traceBandMultiplier L n u ξ * weightedChar μ w A ξ‖ ^ 2)
        ∂volume ∂matrixLaw k m B) ≤
      ENNReal.ofReal (((2 / side n) ^ L.length * Real.exp (-u / (8 * side n ^ 2))) ^ 2 *
        (C * side n ^ (-(m : ℝ)) * X)) * μ S := by
  obtain ⟨C, hC, h⟩ := weightedChar_square hk hm hB
  refine ⟨C, hC, ?_⟩
  intro μ _ n X hn hball S w hS hw hb hs L u hu
  rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  exact (weightedChar_multiplier_le μ w B L hn hu).trans (mul_le_mul_right
    (h μ (side n) X (side_pos n) hball S w hS hw hb hs) _)

end NullSections
