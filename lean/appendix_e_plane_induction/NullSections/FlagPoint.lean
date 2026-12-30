-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Flag

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- Translation and reflection preserve volume. The Jacobian of the dilation
cancels the normalization of the probability density. -/
private theorem flag_dilate_mass {m : ℕ} {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ)
    {r : ℝ} (hr : 0 < r) (u : E m) :
    (∫⁻ x, ENNReal.ofReal (dilate m ψ r (u - x))) = 1 := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (ψ x)) :=
    ENNReal.continuous_ofReal.measurable.comp hs.1.continuous.measurable
  have hscale : Measurable (fun x : E m ↦ r⁻¹ • x) :=
    (continuous_id.const_smul r⁻¹).measurable
  have hmass : (∫⁻ x, ENNReal.ofReal (ψ x)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hs.1.continuous.integrable_of_hasCompactSupport hs.2.1)
      (Eventually.of_forall hs.2.2.1), hs.2.2.2, ENNReal.ofReal_one]
  rw [lintegral_sub_left_eq_self (fun x ↦ ENNReal.ofReal (dilate m ψ r x)) u]
  simp only [dilate, Real.rpow_neg hr.le, Real.rpow_natCast,
    ENNReal.ofReal_mul (show 0 ≤ (r ^ m)⁻¹ by positivity)]
  have hcomp : Measurable (fun x : E m ↦ ENNReal.ofReal (ψ (r⁻¹ • x))) := hm.comp hscale
  rw [lintegral_const_mul _ hcomp, ← lintegral_map hm hscale,
    Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'), lintegral_smul_measure,
    smul_eq_mul, hmass, mul_one, finrank_euclideanSpace_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hr m), ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), ENNReal.ofReal_one]

/-- Let τ have density at most M on K. If the mollifier at u is nonzero only at points of K with
second coordinate in V, the flag value is at most M times the volume of V. -/
theorem flag_value_le {m q : ℕ} {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ)
    (n : ℕ) (u : E m) {τ : Measure (E m × E q)} {K : Set (E m × E q)} {M : ℕ}
    (hK : IsCompact K) (ht : τ ≤ (M : ℝ≥0∞) • (volume.prod volume).restrict K)
    {V : Set (E q)} (hV : MeasurableSet V)
    (hcov : ∀ y ∈ K, dilate m ψ (side n) (u - y.1) ≠ 0 → y.2 ∈ V) :
    flagValue ψ n u τ ≤ (M : ℝ≥0∞) * volume V := by
  let f (x : E m) := ENNReal.ofReal (dilate m ψ (side n) (u - x))
  let g : E q → ℝ≥0∞ := V.indicator 1
  have hf : Measurable f := ENNReal.continuous_ofReal.measurable.comp
    (continuous_const.mul (hs.1.continuous.comp
      ((continuous_const.sub continuous_id).const_smul (side n)⁻¹))).measurable
  have hg : Measurable g := measurable_const.indicator hV
  have hmass : (∫⁻ x, f x) = 1 := flag_dilate_mass hs (side_pos n) u
  unfold flagValue
  refine (lintegral_mono' ht le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_indicator hK.measurableSet]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  calc
    _ ≤ ∫⁻ y : E m × E q, f y.1 * g y.2 ∂volume.prod volume := by
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
        by_cases hz : dilate m ψ (side n) (u - y.1) = 0
        · simp [hz]
        · simp [f, g, hcov y hy hz]
      · simp [hy]
    _ = volume V := by
      rw [lintegral_prod_mul hf.aemeasurable hg.aemeasurable, hmass, one_mul]
      exact lintegral_indicator_one hV

/-- The projection of the part of `K` with second coordinate outside `V` is compact
and misses `u`. The kernel centered at `u` eventually avoids this projection. -/
private theorem flag_eventually_covered {m q : ℕ} {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ)
    (u : E m) {K : Set (E m × E q)} (hK : IsCompact K)
    {V : Set (E q)} (hV : IsOpen V) (hsub : {v | (u, v) ∈ K} ⊆ V) :
    ∀ᶠ n in atTop, ∀ y ∈ K, dilate m ψ (side n) (u - y.1) ≠ 0 → y.2 ∈ V := by
  have hc : IsClosed (Prod.fst '' (K ∩ Prod.snd ⁻¹' Vᶜ)) :=
    ((hK.inter_right (hV.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have hu : u ∉ Prod.fst '' (K ∩ Prod.snd ⁻¹' Vᶜ) := by
    rintro ⟨⟨x, v⟩, ⟨hp, hv⟩, rfl⟩
    exact hv (hsub hp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hu)
  obtain ⟨R, hR⟩ := hs.2.1.isCompact.isBounded.exists_norm_le
  have hlim := tendsto_side.mul_const R
  rw [zero_mul] at hlim
  filter_upwards [hlim.eventually_lt_const hδ] with n hn y hy hne
  have hv : (side n)⁻¹ • (u - y.1) ∈ Function.support ψ := by
    intro hz
    exact hne (by simp [dilate, hz])
  have hnorm := hR _ (subset_tsupport ψ hv)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (side_pos n).le),
    inv_mul_le_iff₀ (side_pos n)] at hnorm
  have hnear : y.1 ∈ Metric.ball u δ := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hnorm.trans_lt hn
  by_contra hb
  exact hball hnear ⟨y, ⟨hy, hb⟩, rfl⟩

/-- The flag values of a bounded truncation vanish at each null fiber. -/
theorem flag_value_zero {m q : ℕ} {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ)
    (u : E m) {τ : Measure (E m × E q)} {K : Set (E m × E q)} {M : ℕ}
    (hK : IsCompact K) (ht : τ ≤ (M : ℝ≥0∞) • (volume.prod volume).restrict K)
    (hz : volume {v : E q | (u, v) ∈ K} = 0) :
    Tendsto (fun n => flagValue ψ n u τ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  let μ : Measure (E q) := (M : ℝ≥0∞) • volume
  have : μ.OuterRegular := Measure.OuterRegular.smul volume (ENNReal.natCast_ne_top M)
  have hzero : μ {v : E q | (u, v) ∈ K} = 0 := by
    simp [μ, hz]
  obtain ⟨V, hsub, hV, hsmall⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) _ ε (hzero.trans_lt hε)
  filter_upwards [flag_eventually_covered hs u hK hV hsub] with n hn
  exact (flag_value_le hs n u hK ht hV.measurableSet hn).trans hsmall.le

end NullSections
