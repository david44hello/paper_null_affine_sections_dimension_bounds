-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Vanishing

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Summability of random band bounds -/

/-- Tonelli turns a summable bound on the first moments into almost sure summability. -/
theorem ae_summable_of_band_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → ℕ → ℝ} {b : ℕ → ℝ}
    (hS : ∀ n, AEMeasurable (fun w ↦ S w n) μ)
    (hpos : ∀ᵐ w ∂μ, ∀ n, 0 ≤ S w n) (hb : Summable b)
    (hmom : ∀ n, (∫⁻ w, ENNReal.ofReal (S w n) ∂μ) ≤ ENNReal.ofReal (b n)) :
    ∀ᵐ w ∂μ, Summable (S w) := by
  have hm (n : ℕ) : AEMeasurable (fun w ↦ ENNReal.ofReal (S w n)) μ :=
    (hS n).ennreal_ofReal
  have hfin : (∫⁻ w, ∑' n, ENNReal.ofReal (S w n) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    exact ne_top_of_le_ne_top hb.tsum_ofReal_ne_top (tsum_le_tsum hmom)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin, hpos] with w hw hnonneg
  exact (ENNReal.summable_toReal hw.ne).congr fun n ↦ ENNReal.toReal_ofReal (hnonneg n)

/-- In particular, any positive power of the dyadic side suffices for the moment bound. -/
theorem ae_summable_of_band_moments_side {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → ℕ → ℝ} {C κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ n, AEMeasurable (fun w ↦ S w n) μ)
    (hpos : ∀ᵐ w ∂μ, ∀ n, 0 ≤ S w n)
    (hmom : ∀ n, (∫⁻ w, ENNReal.ofReal (S w n) ∂μ) ≤ ENNReal.ofReal (C * side n ^ κ)) :
    ∀ᵐ w ∂μ, Summable (S w) := by
  apply ae_summable_of_band_moments (b := fun n ↦ C * side n ^ κ) hS hpos _ hmom
  have hgeo := summable_geometric_of_lt_one (r := ((2 : ℝ)⁻¹) ^ κ)
    (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) hκ)
  simpa only [side, zpow_neg, zpow_natCast,
    Real.rpow_pow_comm (show (0 : ℝ) ≤ 2⁻¹ by norm_num), inv_pow] using hgeo.mul_left C

/-! ### Uniform convergence and integration of signed bands -/

variable {m q : ℕ} {F : ℕ → E m → ℝ} {S : ℕ → ℝ}

/-- Weak convergence on compactly supported continuous real tests. The partial sums
may have either sign. -/
def BandWeakLimit (F : ℕ → E m → ℝ) (μ : Measure (E m)) : Prop :=
  ∀ φ : E m → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun N : ℕ ↦ ∫ y, φ y * (∑ n ∈ Finset.range N, F n y)) atTop
      (𝓝 (∫ y, φ y ∂μ))

theorem tendstoUniformly_bandSum (hbound : ∀ n y, |F n y| ≤ S n) (hsum : Summable S) :
    TendstoUniformly (fun N : ℕ ↦ fun y ↦ ∑ n ∈ Finset.range N, F n y)
      (fun y ↦ ∑' n, F n y) atTop :=
  tendstoUniformly_tsum_nat hsum fun n y ↦ (Real.norm_eq_abs _).trans_le (hbound n y)

private theorem continuous_bandPartialSum (hF : ∀ n, Continuous (F n)) (N : ℕ) :
    Continuous (fun y ↦ ∑ n ∈ Finset.range N, F n y) :=
  continuous_finsetSum _ fun n _ ↦ hF n

/-- Dominated convergence against any integrable multiplier, including the constant
one for a restriction of volume to a closed ball. -/
theorem tendsto_integral_mul_bandSum (hF : ∀ n, Continuous (F n))
    (hbound : ∀ n y, |F n y| ≤ S n) (hsum : Summable S)
    {μ : Measure (E m)} {φ : E m → ℝ} (hφ : Integrable φ μ) :
    Tendsto (fun N : ℕ ↦ ∫ y, φ y * (∑ n ∈ Finset.range N, F n y) ∂μ) atTop
      (𝓝 (∫ y, φ y * (∑' n, F n y) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖φ y‖ * ∑' n, S n)
    (fun N ↦ hφ.aestronglyMeasurable.mul
      (continuous_bandPartialSum hF N).aestronglyMeasurable)
    (hφ.norm.mul_const _) (fun N ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦
      (Real.norm_eq_abs _).trans_le (hbound n y)).trans
        (hsum.sum_le_tsum _ fun n _ ↦ (abs_nonneg _).trans (hbound n y)))
  · exact tendsto_const_nhds.mul ((tendstoUniformly_bandSum hbound hsum).tendsto_at y)

/-- A continuous function representing a positive measure on tests is nonnegative
everywhere. A negative value would give a nonnegative test supported in its negative set. -/
private theorem nonneg_of_test_integrals {μ : Measure (E m)} {g : E m → ℝ}
    (hg : Continuous g)
    (htest : ∀ φ : E m → ℝ, Continuous φ → HasCompactSupport φ →
      (∫ y, φ y * g y) = ∫ y, φ y ∂μ) (x : E m) : 0 ≤ g x := by
  by_contra! hx
  obtain ⟨φ, hone, hc, hsub, hφ⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := x)) (isOpen_lt hg continuous_const) (singleton_subset_iff.mpr hx)
  have hnonneg : 0 ≤ fun y ↦ φ y * -g y := by
    intro y
    by_cases hy : y ∈ tsupport φ
    · exact mul_nonneg (hφ y).1 (neg_nonneg.mpr (hsub hy).le)
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hne : φ x * -g x ≠ 0 := by
    have hφx : φ x = 1 := hone (mem_singleton x)
    rw [hφx, one_mul]
    exact neg_ne_zero.mpr hx.ne
  have hcomp : HasCompactSupport φ := hc
  have hlt : 0 < ∫ y, φ y * -g y :=
    (φ.continuous.mul hg.neg).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hcomp.mul_right (f' := -g)) hnonneg hne
  simp only [mul_neg, integral_neg, htest φ φ.continuous hcomp] at hlt
  exact (neg_nonpos.mpr (integral_nonneg (μ := μ) (f := φ) fun y ↦ (hφ y).1)).not_gt hlt

/-- The real band sum itself is a continuous nonnegative density of the weak limit. -/
theorem bandSum_density (hF : ∀ n, Continuous (F n))
    (hbound : ∀ n y, |F n y| ≤ S n) (hsum : Summable S)
    {μ : Measure (E m)} [IsLocallyFiniteMeasure μ] (hweak : BandWeakLimit F μ) :
    ∃ ρ : E m → ℝ≥0, Continuous ρ ∧ (∀ y, (ρ y : ℝ) = ∑' n, F n y) ∧
      μ = volume.withDensity (fun y ↦ (ρ y : ℝ≥0∞)) := by
  have hc := (tendstoUniformly_bandSum hbound hsum).continuous
    (Frequently.of_forall (continuous_bandPartialSum hF))
  have htest (φ : E m → ℝ) (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
      (∫ y, φ y * (∑' n, F n y)) = ∫ y, φ y ∂μ :=
    tendsto_nhds_unique (tendsto_integral_mul_bandSum hF hbound hsum
      (hφ.integrable_of_hasCompactSupport hsupp)) (hweak φ hφ hsupp)
  have hnonneg := nonneg_of_test_integrals hc htest
  let ρ : E m → ℝ≥0 := fun y ↦ ⟨∑' n, F n y, hnonneg y⟩
  have hρ : Continuous ρ := hc.nnRealMk hnonneg
  refine ⟨ρ, hρ, fun _ ↦ rfl, ?_⟩
  have : IsLocallyFiniteMeasure (volume.withDensity fun y ↦ (ρ y : ℝ≥0∞)) :=
    IsLocallyFiniteMeasure.withDensity_coe hρ
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
  rw [integral_withDensity_eq_integral_smul hρ.measurable,
    ← htest φ φ.continuous φ.hasCompactSupport]
  exact integral_congr_ae (ae_of_all _ fun y ↦ mul_comm (φ y) (ρ y : ℝ))

/-- Closed-ball integrals of the partial sums recover the mass of the weak limit. -/
theorem tendsto_integral_closedBall_bandSum (hF : ∀ n, Continuous (F n))
    (hbound : ∀ n y, |F n y| ≤ S n) (hsum : Summable S)
    {μ : Measure (E m)} [IsLocallyFiniteMeasure μ] (hweak : BandWeakLimit F μ)
    (x : E m) (r : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ y in Metric.closedBall x r, ∑ n ∈ Finset.range N, F n y)
      atTop (𝓝 (μ.real (Metric.closedBall x r))) := by
  obtain ⟨ρ, hρ, heq, hμ⟩ := bandSum_density hF hbound hsum hweak
  have hi : Integrable (fun _ ↦ (1 : ℝ)) (volume.restrict (Metric.closedBall x r)) :=
    integrableOn_const measure_closedBall_lt_top.ne
  rw [hμ, ← setIntegral_one_eq_measureReal,
    setIntegral_withDensity_eq_setIntegral_smul hρ.measurable _ measurableSet_closedBall]
  simpa only [one_mul, NNReal.smul_def, smul_eq_mul, mul_one, heq] using
    tendsto_integral_mul_bandSum hF hbound hsum hi

variable {K : Set (E m × E q)} {ν : Measure (E m × E q)} {M : ℝ}

/-- Domination on the compact source ensures finiteness of the projected measure.
The density agrees with the signed band sum at every point. -/
theorem bandSum_projectionDensity (hK : IsCompact K)
    (hν : ν ≤ ENNReal.ofReal M • (volume.prod volume).restrict K)
    (hF : ∀ n, Continuous (F n)) (hbound : ∀ n y, |F n y| ≤ S n) (hsum : Summable S)
    (hweak : BandWeakLimit F (ν.map Prod.fst)) :
    ∃ ρ : E m → ℝ≥0, Continuous ρ ∧ (∀ y, (ρ y : ℝ) = ∑' n, F n y) ∧
      ν.map Prod.fst = volume.withDensity (fun y ↦ (ρ y : ℝ≥0∞)) := by
  have : IsFiniteMeasure ((volume.prod volume).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have : IsFiniteMeasure (ENNReal.ofReal M • (volume.prod volume).restrict K) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  exact bandSum_density hF hbound hsum hweak

/-- The ball comparison for the projected density forces pointwise vanishing at
every output whose fiber has zero volume. -/
theorem bandSum_eq_zero_of_null_fiber (hK : IsCompact K)
    (hν : ν ≤ ENNReal.ofReal M • (volume.prod volume).restrict K)
    (hF : ∀ n, Continuous (F n)) (hbound : ∀ n y, |F n y| ≤ S n) (hsum : Summable S)
    (hweak : BandWeakLimit F (ν.map Prod.fst)) {x : E m}
    (hfiber : volume {v | (x, v) ∈ K} = 0) : (∑' n, F n x) = 0 := by
  obtain ⟨ρ, hρ, heq, hproj⟩ := bandSum_projectionDensity hK hν hF hbound hsum hweak
  rw [← heq x, vanishing_at_tests_of_le hK hν hρ hproj hfiber]
  rfl

end NullSections
