-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.CapIncrement
public import NullSections.CapSpectrum
public import NullSections.CapQuotient
public import NullSections.CutoffBand
public import NullSections.BandVanishing

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.CapLimit

/-! ### The limiting quotient for one finite measure

The majorant is a real pointwise sum. Absolute convergence in L² identifies
its representative almost everywhere. Compact tests identify the corresponding
band series with the density of the original measure. -/

open CapIncrement CapQuotient CapSpectrum

variable {d : ℕ}

/-- The nonnegative series in the denominator, with the real `tsum` convention
at exceptional points. -/
def D (ν : Measure (E d)) (l : ℕ) (x : E d) : ℝ := ∑' i, major ν l i x

theorem D_nonneg (ν : Measure (E d)) (l : ℕ) (x : E d) : 0 ≤ D ν l x :=
  tsum_nonneg fun i ↦ major_nonneg ν l i x

private theorem ae_hasSum_toLp {f : ℕ → E d → ℝ} (hf : ∀ i, MemLp (f i) 2 volume)
    (hs : Summable (fun i ↦ lpNorm (f i) 2 volume)) :
    ∀ᵐ x ∂volume, HasSum (fun i ↦ f i x) ((∑' i, (hf i).toLp (f i)) x) := by
  let F i := (hf i).toLp (f i)
  have hF : Summable (fun i ↦ ‖F i‖) := by
    simpa only [F, Lp.norm_toLp, toReal_eLpNorm] using hs
  have he : ∀ᵐ x ∂volume, ∀ i, F i x = f i x :=
    ae_all_iff.mpr fun i ↦ (hf i).coeFn_toLp
  filter_upwards [Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hF), he]
    with x hx hxe
  simpa only [hxe] using hx

variable (ν : Measure (E d)) [IsFiniteMeasure ν]

theorem measurable_D (l : ℕ) : Measurable (D ν l) :=
  Measurable.tsum fun i ↦ (continuous_major ν l i).measurable

theorem summable_lpNorm_major (l : ℕ)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    Summable (fun i ↦ lpNorm (major ν l i) 2 volume) :=
  Summable.of_nonneg_of_le (fun _ ↦ lpNorm_nonneg) (lpNorm_two_major_le ν l)
    (hs.mul_left (majorNormConst d l))

theorem ae_hasSum_major (l : ℕ)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    ∀ᵐ x ∂volume, HasSum (fun i ↦ major ν l i x) (D ν l x) := by
  filter_upwards [ae_hasSum_toLp (memLp_major ν l) (summable_lpNorm_major ν l hs)] with x hx
  exact hx.summable.hasSum

theorem D_bounds (l : ℕ)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    MemLp (D ν l) 2 volume ∧
      lpNorm (D ν l) 2 volume ≤ majorNormConst d l * ∑' i, lpNorm (dyadicBands ν i) 2 volume := by
  let F i := (memLp_major ν l i).toLp (major ν l i)
  have h : ⇑(∑' i, F i) =ᵐ[volume] D ν l := by
    filter_upwards [ae_hasSum_toLp (memLp_major ν l) (summable_lpNorm_major ν l hs)] with x hx
    exact hx.tsum_eq.symm
  refine ⟨(Lp.memLp _).ae_eq h, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae h, ← Lp.norm_def]
  refine tsum_of_norm_bounded (hs.hasSum.mul_left (majorNormConst d l)) fun i ↦ ?_
  simpa only [F, Lp.norm_toLp, toReal_eLpNorm] using lpNorm_two_major_le ν l i

theorem memLp_D (l : ℕ)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    MemLp (D ν l) 2 volume := (D_bounds ν l hs).1

theorem lpNorm_D_le (l : ℕ)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    lpNorm (D ν l) 2 volume ≤ majorNormConst d l * ∑' i, lpNorm (dyadicBands ν i) 2 volume :=
  (D_bounds ν l hs).2

theorem ae_prefixMajor_le_D (l : ℕ)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    ∀ᵐ x ∂volume, ∀ n, prefixSum (major ν l) n x ≤ D ν l x := by
  filter_upwards [ae_hasSum_major ν l hs] with x hx n
  exact hx.summable.sum_le_tsum (Finset.range n) fun i _ ↦ major_nonneg ν l i x

/-! ### Identifying the band sum by testing the L² limit -/

variable {g : E d → ℝ}

private theorem band_sum_ae_eq
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (h0 : 0 ≤ᵐ[volume] g) (h₂ : MemLp g 2 volume)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    ⇑(∑' i, (memLp_band ν i).toLp (dyadicBands ν i)) =ᵐ[volume] g := by
  let F i := (memLp_band ν i).toLp (dyadicBands ν i)
  have hF : Summable (fun i ↦ ‖F i‖) := by
    simpa only [F, Lp.norm_toLp, toReal_eLpNorm] using hs
  have he : ∀ᵐ x ∂volume, ∀ i, F i x = dyadicBands ν i x :=
    ae_all_iff.mpr fun i ↦ (memLp_band ν i).coeFn_toLp
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (∑' i, F i)).locallyIntegrable (by norm_num)) (h₂.locallyIntegrable (by norm_num))
  intro φ hφ hc
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hlim : Tendsto (fun n ↦ ∫ x, φ x * prefixSum (dyadicBands ν) n x) atTop
      (𝓝 (inner ℝ (hp.toLp φ) (∑' i, F i))) := by
    refine ((tendsto_const_nhds (x := hp.toLp φ)).inner (𝕜 := ℝ)
      hF.of_norm.tendsto_sum_tsum_nat).congr' (.of_forall fun n ↦ ?_)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp, Lp.coeFn_fun_finsetSum (Finset.range n) F, he]
      with x hx hy hz
    simp only [Real.inner_apply, hx, hy, hz, prefixSum]
  calc
    _ = inner ℝ (hp.toLp φ) (∑' i, F i) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hp.coeFn_toLp] with x hx
      rw [Real.inner_apply, hx, smul_eq_mul]
    _ = ∫ x, φ x ∂ν := tendsto_nhds_unique hlim
      (bandWeakLimit_dyadicBands ν φ hφ.continuous hc)
    _ = _ := by
      rw [hν, integral_withDensity_eq_integral_toReal_smul₀
        h₂.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [h0] with x hx
      rw [ENNReal.toReal_ofReal hx, smul_eq_mul, smul_eq_mul, mul_comm]

theorem ae_hasSum_dyadicBands
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (h0 : 0 ≤ᵐ[volume] g) (h₂ : MemLp g 2 volume)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    ∀ᵐ x ∂volume, HasSum (fun i ↦ dyadicBands ν i x) (g x) := by
  filter_upwards [ae_hasSum_toLp (memLp_band ν) hs, band_sum_ae_eq ν hν h0 h₂ hs] with x hx he
  exact he ▸ hx

theorem le_D_ae (l : ℕ)
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (h0 : 0 ≤ᵐ[volume] g) (h₂ : MemLp g 2 volume)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    g ≤ᵐ[volume] D ν l := by
  filter_upwards [ae_hasSum_dyadicBands ν hν h0 h₂ hs, ae_hasSum_major ν l hs] with x hx hy
  exact hasSum_le (fun i ↦ (le_abs_self _).trans (abs_dyadicBands_le_major ν l i x)) hx hy

/-! ### Physical convergence of the capped partial sums -/

variable {M : ℝ}

theorem memLp_limit (l : ℕ) (hM : 0 < M) (h₂ : MemLp g 2 volume) :
    MemLp (cap M g (D ν l)) 2 volume :=
  memLp_cap hM h₂ (measurable_D ν l).aestronglyMeasurable (ae_of_all _ (D_nonneg ν l))

theorem integrable_limit (l : ℕ) (hM : 0 < M) (h₁ : Integrable g) :
    Integrable (cap M g (D ν l)) :=
  integrable_cap hM h₁ (measurable_D ν l).aestronglyMeasurable (ae_of_all _ (D_nonneg ν l))

theorem integrable_capped (l : ℕ) (hM : 0 < M) (n : ℕ) : Integrable (capped ν l M n) := by
  rw [← sum_increment]
  exact integrable_finsetSum' _ fun i _ ↦ integrable_increment ν hM l i

theorem memLp_capped (l : ℕ) (hM : 0 < M) (n : ℕ) : MemLp (capped ν l M n) 2 volume := by
  rw [← sum_increment]
  exact memLp_finsetSum' _ fun i _ ↦ memLp_increment ν hM l i

theorem tendsto_capped_L2 (l : ℕ) (hM : 0 < M)
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (h0 : 0 ≤ᵐ[volume] g) (h₂ : MemLp g 2 volume)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    Tendsto (fun n ↦ eLpNorm (capped ν l M n - cap M g (D ν l)) 2 volume) atTop (𝓝 0) := by
  have hm (f : ℕ → E d → ℝ) (hf : ∀ i, Continuous (f i)) (n : ℕ) :
      AEStronglyMeasurable (prefixSum f n) volume :=
    (show Continuous (prefixSum f n) from continuous_finsetSum _ (fun i _ ↦ hf i)).aestronglyMeasurable
  refine (tendsto_cap_L2 (g := g) hM (memLp_D ν l hs)
    (hm _ (continuous_dyadicBands ν)) (hm _ (continuous_major ν l)) ?_ ?_ ?_).2.2
  · intro n
    filter_upwards [ae_prefixMajor_le_D ν l hs] with x hx
    exact ⟨abs_prefixSum_le ν l n x, hx n⟩
  · filter_upwards [ae_hasSum_dyadicBands ν hν h0 h₂ hs] with x hx using hx.tendsto_sum_nat
  · filter_upwards [ae_hasSum_major ν l hs] with x hx using hx.tendsto_sum_nat

/-! ### Plancherel and the Fourier series of increments -/

theorem transform_sub {f : E d → ℝ} (hf : Integrable f) (hg : Integrable g) :
    transform (f - g) = transform f - transform g := by
  funext ξ
  let P (x : E d) := Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)
  have hi {u : E d → ℝ} (hu : Integrable u) : Integrable (fun x ↦ (u x : ℂ) * P x) :=
    hu.ofReal.mul_bdd (c := 1) (show Continuous P by unfold P; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  simp only [transform, Pi.sub_apply, Complex.ofReal_sub, sub_mul]
  exact integral_sub (hi hf) (hi hg)

/-- Plancherel with the angular-frequency normalization of `CapSpectrum.transform`. -/
theorem lpNorm_transform (h₁ : Integrable g) (h₂ : MemLp g 2 volume) :
    lpNorm (transform g) 2 volume = √((2 * Real.pi) ^ d) * lpNorm g 2 volume := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (memLp_transform h₁ h₂).aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h₂.aestronglyMeasurable]
  norm_num [← one_div, ← Real.sqrt_eq_rpow]
  rw [integral_norm_sq h₁ h₂, Real.sqrt_mul (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]

theorem memLp_transform_limit (l : ℕ) (hM : 0 < M) (h₁ : Integrable g) (h₂ : MemLp g 2 volume) :
    MemLp (transform (cap M g (D ν l))) 2 volume :=
  memLp_transform (integrable_limit ν l hM h₁) (memLp_limit ν l hM h₂)

theorem memLp_transform_capped (l : ℕ) (hM : 0 < M) (n : ℕ) :
    MemLp (transform (capped ν l M n)) 2 volume :=
  memLp_transform (integrable_capped ν l hM n) (memLp_capped ν l hM n)

theorem tendsto_transform_capped (l : ℕ) (hM : 0 < M)
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (h0 : 0 ≤ᵐ[volume] g) (h₁ : Integrable g) (h₂ : MemLp g 2 volume)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    Tendsto (fun n ↦ (memLp_transform_capped ν l hM n).toLp (transform (capped ν l M n)))
      atTop (𝓝 ((memLp_transform_limit ν l hM h₁ h₂).toLp (transform (cap M g (D ν l))))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_capped_L2 ν l hM hν h0 h₂ hs)
  have hl : Tendsto (fun n ↦ √((2 * Real.pi) ^ d) *
      lpNorm (capped ν l M n - cap M g (D ν l)) 2 volume) atTop (𝓝 0) := by
    simpa only [Function.comp_def, toReal_eLpNorm, ENNReal.toReal_zero, mul_zero] using
      ht.const_mul (√((2 * Real.pi) ^ d))
  refine hl.congr' (.of_forall fun n ↦ ?_)
  dsimp only
  rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm,
    ← transform_sub (integrable_capped ν l hM n) (integrable_limit ν l hM h₁),
    lpNorm_transform ((integrable_capped ν l hM n).sub (integrable_limit ν l hM h₁))
      ((memLp_capped ν l hM n).sub (memLp_limit ν l hM h₂))]

theorem sum_transform_increment (l : ℕ) (hM : 0 < M) (n : ℕ) :
    ∑ i ∈ Finset.range n, (memLp_transform_increment ν hM l i).toLp
      (transform (increment ν l M i)) =
    (memLp_transform_capped ν l hM n).toLp (transform (capped ν l M n)) := by
  let F i := (memLp_transform_capped ν l hM i).toLp (transform (capped ν l M i))
  have hdiff (i : ℕ) : (memLp_transform_increment ν hM l i).toLp
      (transform (increment ν l M i)) = F (i + 1) - F i := by
    unfold F
    rw [← MemLp.toLp_sub]
    apply MemLp.toLp_congr
    exact EventuallyEq.of_eq (transform_sub (integrable_capped ν l hM (i + 1))
      (integrable_capped ν l hM i))
  have hz : F 0 = 0 := by
    apply Lp.ext
    refine (memLp_transform_capped ν l hM 0).coeFn_toLp.trans ?_
    filter_upwards with x
    simp [transform]
  simp_rw [hdiff]
  rw [Finset.sum_range_sub, hz, sub_zero]

theorem summable_norm_transform_increment (l : ℕ) (hM : 0 < M)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    Summable (fun i ↦ ‖(memLp_transform_increment ν hM l i).toLp
      (transform (increment ν l M i))‖) := by
  refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) ?_
    ((hs.mul_left (normConst d l)).mul_left (√((2 * Real.pi) ^ d)))
  intro i
  rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_transform (integrable_increment ν hM l i)
    (memLp_increment ν hM l i)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  simpa only [directional_zero, pow_zero, mul_one] using
    (lpNorm_two_directional_increment_le ν hM i 0 (Nat.zero_le l) 0 (by simp)).2

/-- The increment transforms sum absolutely in complex L² to the transform
of the quotient with the limiting denominator. -/
theorem hasSum_transform_increment (l : ℕ) (hM : 0 < M)
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (h0 : 0 ≤ᵐ[volume] g) (h₁ : Integrable g) (h₂ : MemLp g 2 volume)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume)) :
    HasSum (fun i ↦ (memLp_transform_increment ν hM l i).toLp (transform (increment ν l M i)))
      ((memLp_transform_limit ν l hM h₁ h₂).toLp (transform (cap M g (D ν l)))) := by
  apply (hasSum_iff_tendsto_nat_of_summable_norm
    (summable_norm_transform_increment ν l hM hs)).mpr
  simp_rw [sum_transform_increment ν l hM]
  exact tendsto_transform_capped ν l hM hν h0 h₁ h₂ hs

end NullSections.CapLimit
