-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Geometry
public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace NullSections.Tube

/-!
# Translated unit tubes and the power moment

The external input for this argument is the Kakeya inequality in *Local smoothing for
the Euclidean wave equation* (October 25, 2026), Corollary 9.1,
p. 27, second inequality. Section 9.2, p. 29, specifies the open
neighborhood of a segment. We compare it below to the flat cylinder used here.

The dimension `p` is `m + 1` in the application to null sections. Functions are
nonnegative amplitudes (take the norm of a real or complex band). All moments
are lower integrals. In particular there is no convention setting a divergent
moment to zero.

* `WaveKakeya.power_moment` applies the cited estimate to bounded families
  with mean square energy. It uses no line or band assumptions.
* `Reproduced.line_le` proves the pointwise comparison from reproduction
  and a tail estimate. `WaveKakeya.line_power_moment` combines the two steps.
* `WaveKakeya.output_power_moment` transfers the result to a sampled output.
  Its hypotheses include the application-specific law and projection bound.
-/

variable {p : ℕ}

theorem volume_translate (c : E p) (B : Set (E p)) :
    volume (translate c B) = volume B := by
  simpa only [translate, sub_eq_add_neg] using measure_preimage_add_right volume (-c) B

/-- Equivalent form with the volume of each translated body inside the supremum. -/
theorem maximal_eq_iSup (B : Direction p → Set (E p)) (f : E p → ℝ≥0∞) (ω : Direction p) :
    maximal B f ω = ⨆ c : E p,
      (∫⁻ x in translate c (B ω), f x) / volume (translate c (B ω)) := by
  simp only [maximal, volume_translate, ENNReal.iSup_div]

/-- Conversion of the power of the logarithm in the PDF to moment form. -/
theorem log_norm_to_moment (hp : 2 ≤ p) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    (Real.log (2 / t) ^ (4 / (2 * (p : ℝ) / (p - 1)))) ^ p =
      Real.log (2 / t) ^ (2 * (p - 1)) := by
  have hl : 0 ≤ Real.log (2 / t) := Real.log_nonneg ((one_le_div ht).mpr (by linarith))
  have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have hn : (p : ℝ) ≠ 0 := by linarith
  have hd : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [← Real.rpow_mul_natCast hl, ← Real.rpow_natCast,
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, Nat.cast_ofNat]
  congr 1
  field_simp
  norm_num

/-! ### Geometry of the two conventions -/

theorem cylinder_subset (t : ℝ) (ω : Direction p) :
    cylinder t ω ⊆ segmentTube t ω :=
  fun x hx ↦ ⟨⟪x, (ω : E p)⟫_ℝ, hx.1.le, hx.2⟩

theorem isOpen_segmentTube (t : ℝ) :
    IsOpen {z : Direction p × E p | z.2 ∈ segmentTube t z.1} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨a, ha, hz⟩
  have hc : Continuous (fun y : Direction p × E p ↦ ‖y.2 - a • (y.1 : E p)‖) := by
    fun_prop
  exact mem_of_superset ((isOpen_lt hc continuous_const).mem_nhds hz)
    fun y hy ↦ ⟨a, ha, hy⟩

theorem isOpen_cylinder (t : ℝ) :
    IsOpen {z : Direction p × E p | z.2 ∈ cylinder t z.1} := by
  change IsOpen ({z : Direction p × E p | |⟪z.2, (z.1 : E p)⟫_ℝ| < 1 / 2} ∩
    {z | ‖z.2 - ⟪z.2, (z.1 : E p)⟫_ℝ • (z.1 : E p)‖ < t})
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)

theorem segmentTube_volume {t : ℝ} (ht : 0 < t) (ω : Direction p) :
    volume (segmentTube t ω) ≠ 0 ∧ volume (segmentTube t ω) ≠ ∞ := by
  constructor
  · have ho : IsOpen (segmentTube t ω) :=
      (isOpen_segmentTube t).preimage (continuous_const.prodMk continuous_id)
    exact ho.measure_ne_zero volume ⟨0, 0, by norm_num, by simpa⟩
  · have hs : segmentTube t ω ⊆ Metric.ball 0 (t + 1) := by
      rintro x ⟨a, ha, hx⟩
      rw [Metric.mem_ball, dist_zero_right]
      have h' := norm_add_le (x - a • (ω : E p)) (a • (ω : E p))
      rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one] at h'
      linarith
    exact ne_of_lt ((measure_mono hs).trans_lt measure_ball_lt_top)

private theorem axis_sub (x : E p) (ω : Direction p) (a : ℝ) :
    ⟪x - a • (ω : E p), (ω : E p)⟫_ℝ = ⟪x, (ω : E p)⟫_ℝ - a := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, one_pow, mul_one]

private theorem transverse_le (x : E p) (ω : Direction p) (a : ℝ) :
    ‖x - ⟪x, (ω : E p)⟫_ℝ • (ω : E p)‖ ≤ ‖x - a • (ω : E p)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    norm_eq_of_mem_sphere, mul_one, sq_abs]
  nlinarith [sq_nonneg (⟪x, (ω : E p)⟫_ℝ - a)]

/-- Four overlapping translates suffice even at radius one. -/
theorem segmentTube_volume_le {t : ℝ} (ht : t ≤ 1) (ω : Direction p) :
    volume (segmentTube t ω) ≤ 4 * volume (cylinder t ω) := by
  let T : ℝ → Set (E p) := fun b ↦ translate (b • (ω : E p)) (cylinder t ω)
  have hsub : segmentTube t ω ⊆ (T (-9/8) ∪ T (-3/8)) ∪ (T (3/8) ∪ T (9/8)) := by
    rintro x ⟨a, ha, hx⟩
    have h : |⟪x, (ω : E p)⟫_ℝ - a| < t := by
      rw [← axis_sub]
      refine (abs_real_inner_le_norm _ _).trans_lt ?_
      rwa [norm_eq_of_mem_sphere, mul_one]
    have hT (b : ℝ) (hb : |⟪x, (ω : E p)⟫_ℝ - b| < 1 / 2) : x ∈ T b := by
      change x - b • (ω : E p) ∈ cylinder t ω
      unfold cylinder
      rw [mem_ofPred_eq, axis_sub, sub_smul]
      refine ⟨hb, ?_⟩
      rw [show x - b • (ω : E p) - (⟪x, (ω : E p)⟫_ℝ • (ω : E p) - b • (ω : E p)) =
          x - ⟪x, (ω : E p)⟫_ℝ • (ω : E p) by abel]
      exact (transverse_le x ω a).trans_lt hx
    rw [abs_lt] at h
    rw [abs_le] at ha
    rcases le_total ⟪x, (ω : E p)⟫_ℝ 0 with h0 | h0
    · left
      rcases le_total ⟪x, (ω : E p)⟫_ℝ (-3/4) with h1 | h1
      · exact Or.inl (hT _ (abs_lt.mpr (by constructor <;> linarith)))
      · exact Or.inr (hT _ (abs_lt.mpr (by constructor <;> linarith)))
    · right
      rcases le_total ⟪x, (ω : E p)⟫_ℝ (3/4) with h1 | h1
      · exact Or.inl (hT _ (abs_lt.mpr (by constructor <;> linarith)))
      · exact Or.inr (hT _ (abs_lt.mpr (by constructor <;> linarith)))
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans ?_
  simp only [T, volume_translate]
  exact le_of_eq (by ring)

/-- Pointwise transfer from the paper's tubes to flat cylinders. -/
theorem maximal_cylinder_le {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (f : E p → ℝ≥0∞) (ω : Direction p) :
    maximal (cylinder t) f ω ≤ 4 * maximal (segmentTube t) f ω := by
  have hv := segmentTube_volume ht ω
  unfold maximal
  apply ENNReal.div_le_of_le_mul
  rw [mul_comm (4 : ℝ≥0∞), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (segmentTube_volume_le ht₁ ω) bot_le)
  rw [ENNReal.div_mul_cancel hv.1 hv.2]
  exact iSup_mono fun c ↦ lintegral_mono_set (preimage_mono (cylinder_subset t ω))

/-! ### Measurability, including families of amplitudes -/

private theorem isOpen_translate {B : Set (E p)} (hB : IsOpen B) (c : E p) :
    IsOpen (translate c B) :=
  hB.preimage (continuous_id.sub continuous_const)

/-- For an open body, Fatou's lemma gives lower semicontinuity in the center.
No regularity of the amplitude beyond measurability is needed. -/
theorem lowerSemicontinuous_mass {B : Set (E p)} (hB : IsOpen B)
    {f : E p → ℝ≥0∞} (hf : Measurable f) :
    LowerSemicontinuous fun c ↦ ∫⁻ x in translate c B, f x := by
  let g (c : E p) := (translate c B).indicator f
  have heq (c : E p) : (∫⁻ x in translate c B, f x) = ∫⁻ x, g c x :=
    (lintegral_indicator (isOpen_translate hB c).measurableSet f).symm
  simp_rw [heq]
  rw [lowerSemicontinuous_iff_le_liminf]
  intro c
  have hg (d : E p) : Measurable (g d) :=
    hf.indicator (isOpen_translate hB d).measurableSet
  refine le_trans ?_ (lintegral_liminf_le (u := 𝓝 c) hg)
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ translate c B
  · have hm : ∀ᶠ d in 𝓝 c, x ∈ translate d B :=
      (hB.preimage (continuous_const.sub continuous_id)).mem_nhds hx
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hm] with d hd
    simp only [g, indicator_of_mem hx, indicator_of_mem hd, le_refl]
  · simp only [g, indicator_of_notMem hx, zero_le]

open TopologicalSpace in
private theorem iSup_eq_dense {g : E p → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    (⨆ c, g c) = ⨆ n : ℕ, g (denseSeq (E p) n) := by
  apply le_antisymm
  · refine iSup_le fun c ↦ ?_
    by_contra! h
    obtain ⟨i, hi⟩ := (denseRange_denseSeq (E p)).exists_mem_open
      (hg.isOpen_preimage _) ⟨c, h⟩
    exact (not_lt_of_ge (le_iSup (fun n ↦ g (denseSeq (E p) n)) i)) hi
  · exact iSup_le fun _ ↦ le_iSup g _

open TopologicalSpace in
/-- The supremum still ranges over all translates, even though a single
countable set of centers suffices to compute it. -/
theorem iSup_mass_eq_dense {B : Set (E p)} (hB : IsOpen B)
    {f : E p → ℝ≥0∞} (hf : Measurable f) :
    (⨆ c : E p, ∫⁻ x in translate c B, f x) =
      ⨆ n : ℕ, ∫⁻ x in translate (denseSeq (E p) n) B, f x :=
  iSup_eq_dense (lowerSemicontinuous_mass hB hf)

variable {A : Type*} [MeasurableSpace A]

/-- Jointly measurable families can include the direction as a parameter. -/
theorem measurable_maximal {B : Direction p → Set (E p)}
    (hB : IsOpen {z : Direction p × E p | z.2 ∈ B z.1})
    {ω : A → Direction p} (hω : Measurable ω)
    {F : A → E p → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable fun a ↦ maximal B (F a) (ω a) := by
  have ho (a : A) : IsOpen (B (ω a)) :=
    hB.preimage (continuous_const.prodMk continuous_id)
  have hf (a : A) : Measurable (F a) := hF.comp measurable_prodMk_left
  have hv : Measurable fun v ↦ volume (B v) :=
    measurable_measure_prodMk_left hB.measurableSet
  have hc (c : E p) : Measurable fun a ↦ ∫⁻ x in translate c (B (ω a)), F a x := by
    let S : Set (A × E p) := {z | z.2 - c ∈ B (ω z.1)}
    have hS : MeasurableSet S := hB.measurableSet.preimage
      ((hω.comp measurable_fst).prodMk (measurable_snd.sub measurable_const))
    have h (a : A) : (∫⁻ x in translate c (B (ω a)), F a x) =
        ∫⁻ x, S.indicator (Function.uncurry F) (a, x) := by
      rw [← lintegral_indicator (isOpen_translate (ho a) c).measurableSet]
      rfl
    simp_rw [h]
    exact (hF.indicator hS).lintegral_prod_right'
  have heq (a : A) := iSup_mass_eq_dense (ho a) (hf a)
  simp_rw [maximal, heq, div_eq_mul_inv]
  exact (Measurable.iSup fun n ↦ hc _).mul (hv.comp hω).inv

theorem measurable_moment {B : Direction p → Set (E p)}
    (hB : IsOpen {z : Direction p × E p | z.2 ∈ B z.1})
    {F : A → E p → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable fun a ↦ moment B (F a) := by
  have h : Measurable fun z : A × Direction p ↦ maximal B (F z.1) z.2 :=
    measurable_maximal (F := fun z : A × Direction p ↦ F z.1) hB measurable_snd
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact (h.pow_const p).lintegral_prod_right'

/-! ### Interpolation and uniform absorption of the logarithm -/

/-- Volume-null changes do not affect any translated average. This also
holds for an uncountable set of centers and directions. -/
theorem maximal_congr {f g : E p → ℝ≥0∞} (h : f =ᵐ[volume] g)
    (B : Direction p → Set (E p)) : maximal B f = maximal B g := by
  funext ω
  unfold maximal
  have heq (c : E p) : (∫⁻ x in translate c (B ω), f x) =
      ∫⁻ x in translate c (B ω), g x :=
    lintegral_congr_ae (ae_restrict_of_ae h)
  simp_rw [heq]

/-- Extension to arbitrary measurable amplitudes. The finite-moment case
uses a real representative. An infinite moment gives an infinite bound. -/
theorem WaveKakeya.segment_moment (wave : WaveKakeya p) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ f : E p → ℝ≥0∞, Measurable f →
        moment (segmentTube t) f ≤
          ENNReal.ofReal (C * Real.log (2 / t) ^ (2 * (p - 1))) * ∫⁻ x, f x ^ p := by
  obtain ⟨C, hC, h⟩ := wave hp
  refine ⟨C, hC, fun t ht ht₁ f hf ↦ ?_⟩
  by_cases hfin : (∫⁻ x, f x ^ p) = ∞
  · have hl : 0 < Real.log (2 / t) :=
      Real.log_pos ((one_lt_div ht).mpr (by linarith))
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  let g := fun x ↦ (f x).toReal
  have heq : (fun x ↦ ENNReal.ofReal |g x|) =ᵐ[volume] f := by
    filter_upwards [ae_lt_top (hf.pow_const p) hfin] with x hx
    have hx' : f x ≠ ∞ := fun htop ↦
      hx.ne (ENNReal.pow_eq_top_iff.mpr ⟨htop, by omega⟩)
    rw [show |g x| = (f x).toReal from abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx']
  have hpow : (∫⁻ x, ENNReal.ofReal |g x| ^ p) = ∫⁻ x, f x ^ p := by
    apply lintegral_congr_ae
    filter_upwards [heq] with x hx
    exact congrArg (· ^ p) hx
  have hbound := h t ht ht₁ g hf.ennreal_toReal (hpow.trans_ne hfin)
  rw [moment, maximal_congr heq, hpow] at hbound
  exact hbound

/-- Interpolation at the level of moments, valid also when `p = 2` or `M = 0`. -/
theorem lp_le_energy (hp : 2 ≤ p) {M : ℝ} {f : E p → ℝ≥0∞}
    (hM : ∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal M) :
    (∫⁻ x, f x ^ p) ≤ ENNReal.ofReal M ^ (p - 2) * ∫⁻ x, f x ^ 2 := by
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [hM] with x hx
  calc
    f x ^ p = f x ^ (p - 2) * f x ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hp]
    _ ≤ _ := by gcongr

/-- One constant handles every scale in `(0,1]`, including the endpoint.
The loss `ε` applies directly to the moment. -/
theorem log_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Real.log (2 / t) ^ k ≤ C * t ^ (-ε) := by
  by_cases hk : k = 0
  · refine ⟨1, one_pos, fun t ht ht₁ ↦ ?_⟩
    rw [hk, pow_zero, one_mul]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (neg_nonpos.mpr hε.le)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  let a := ε / k
  have ha : 0 < a := div_pos hε hk'
  have hak : a * k = ε := div_mul_cancel₀ _ hk'.ne'
  refine ⟨((2 : ℝ) ^ a / a) ^ k, by positivity, fun t ht ht₁ ↦ ?_⟩
  have hl : 0 ≤ Real.log (2 / t) :=
    Real.log_nonneg ((one_le_div ht).mpr (by linarith))
  calc
    Real.log (2 / t) ^ k ≤ ((2 / t) ^ a / a) ^ k :=
      pow_le_pow_left₀ hl (Real.log_le_rpow_div (by positivity) ha) k
    _ = ((2 : ℝ) ^ a / a) ^ k * t ^ (-ε) := by
      rw [Real.div_rpow (by norm_num) ht.le, div_right_comm, div_pow,
        ← Real.rpow_mul_natCast ht.le, hak, Real.rpow_neg ht.le, div_eq_mul_inv]

theorem moment_cylinder_le {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (f : E p → ℝ≥0∞) :
    moment (cylinder t) f ≤ 4 ^ p * moment (segmentTube t) f := by
  unfold moment
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num))]
  refine lintegral_mono fun ω ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ bot_le (maximal_cylinder_le ht ht₁ f ω) p

/-- Corollary 9.1 applied before any energy bound. The constant depends
only on the dimension and the prescribed loss. -/
theorem WaveKakeya.cylinder_moment (wave : WaveKakeya p) (hp : 2 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ f : E p → ℝ≥0∞, Measurable f →
        moment (cylinder t) f ≤ ENNReal.ofReal (K * t ^ (-ε)) * ∫⁻ x, f x ^ p := by
  obtain ⟨C, hC, hwave⟩ := wave.segment_moment hp
  obtain ⟨D, hD, hlog⟩ := log_pow_le_rpow (2 * (p - 1)) hε
  refine ⟨4 ^ p * (C * D), by positivity, fun t ht ht₁ f hf ↦ ?_⟩
  refine (moment_cylinder_le ht ht₁ f).trans ?_
  calc
    _ ≤ (4 : ℝ≥0∞) ^ p * (ENNReal.ofReal (C * (D * t ^ (-ε))) * ∫⁻ x, f x ^ p) := by
      refine mul_le_mul_of_nonneg_left ((hwave t ht ht₁ f hf).trans ?_) bot_le
      gcongr
      exact hlog t ht ht₁
    _ = _ := by
      rw [mul_assoc (4 ^ p : ℝ), mul_assoc C,
        ENNReal.ofReal_mul (p := (4 : ℝ) ^ p) (by positivity),
        ENNReal.ofReal_pow (by norm_num)]
      norm_num [mul_assoc]

/-- A single bounded amplitude with arbitrary square energy.
The constant precedes the quantifiers over radius, bound and function. -/
theorem WaveKakeya.energy_moment (wave : WaveKakeya p) (hp : 2 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ t M : ℝ, 0 < t → t ≤ 1 → 0 ≤ M →
      ∀ f : E p → ℝ≥0∞, Measurable f → (∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal M) →
        moment (cylinder t) f ≤
          ENNReal.ofReal (K * M ^ (p - 2) * t ^ (-ε)) * ∫⁻ x, f x ^ 2 := by
  obtain ⟨K, hK, h⟩ := wave.cylinder_moment hp hε
  refine ⟨K, hK, fun t M ht ht₁ hM f hf hb ↦ (h t ht ht₁ f hf).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (lp_le_energy hp hb) bot_le).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_pow hM, ← ENNReal.ofReal_mul (by positivity),
    mul_right_comm K]

/-- Energy form with an arbitrary parameter measure. In particular the band
energy need only be bounded on average over the pairs `(W,U)`. -/
theorem WaveKakeya.averaged_energy (wave : WaveKakeya p) (hp : 2 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (μ : Measure A) (t M : ℝ), 0 < t → t ≤ 1 → 0 ≤ M →
      ∀ F : A → E p → ℝ≥0∞, Measurable (Function.uncurry F) →
        (∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal M) →
        (∫⁻ a, moment (cylinder t) (F a) ∂μ) ≤
          ENNReal.ofReal (K * M ^ (p - 2) * t ^ (-ε)) * ∫⁻ a, ∫⁻ x, F a x ^ 2 ∂volume ∂μ := by
  obtain ⟨K, hK, h⟩ := wave.energy_moment hp hε
  refine ⟨K, hK, fun μ t M ht ht₁ hM F hF hb ↦ ?_⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hb] with a ha
  exact h t M ht ht₁ hM (F a) (hF.comp measurable_prodMk_left) ha

/-- The cylinder contribution to the projected band estimate.
Here `B M` is the amplitude bound and `L t^(s-p)` bounds the mean square
energy. Both constants are fixed before choosing the scale, amplitude,
energy exponent, parameter measure or family. -/
theorem WaveKakeya.power_moment (wave : WaveKakeya p) (hp : 2 ≤ p)
    {ε B L : ℝ} (hε : 0 < ε) (hB : 0 < B) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (μ : Measure A) (t M s : ℝ), 0 < t → t ≤ 1 → 0 ≤ M →
      ∀ F : A → E p → ℝ≥0∞, Measurable (Function.uncurry F) →
        (∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal (B * M)) →
        (∫⁻ a, ∫⁻ x, F a x ^ 2 ∂volume ∂μ) ≤ ENNReal.ofReal (L * t ^ (s - p)) →
        (∫⁻ a, moment (cylinder t) (F a) ∂μ) ≤
          ENNReal.ofReal (K * M ^ (p - 2) * t ^ (s - p - ε)) := by
  obtain ⟨K, hK, h⟩ := wave.averaged_energy (A := A) hp hε
  refine ⟨K * B ^ (p - 2) * L, by positivity, fun μ t M s ht ht₁ hM F hF hb he ↦ ?_⟩
  refine (h μ t (B * M) ht ht₁ (by positivity) F hF hb).trans ?_
  refine (mul_le_mul_of_nonneg_left he bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow,
    sub_eq_add_neg (s - (p : ℝ)) ε, Real.rpow_add ht]
  congr 1
  ring

/-! ### Transfer to a dominated output, with a separate tail -/

private theorem pow_sum_bound (x y : ℝ≥0∞) (n : ℕ) :
    (x + y) ^ n ≤ (2 * x) ^ n + (2 * y) ^ n := by
  rcases le_total x y with h | h
  · refine le_trans ?_ le_add_self
    rw [two_mul]
    gcongr
  · refine le_trans ?_ le_self_add
    rw [two_mul]
    gcongr

/-- The output may be a supremum. No exchange of integrals, nor any
measurability of that supremum, is needed for this lower-integral inequality. -/
theorem dominated_moment {μ : Measure A} [IsProbabilityMeasure μ]
    {t C R : ℝ} {F : A → E p → ℝ≥0∞} {S : A → Direction p → ℝ≥0∞}
    (hS : ∀ᵐ a ∂μ, ∀ᵐ ω ∂surface p,
      S a ω ≤ ENNReal.ofReal C * maximal (cylinder t) (F a) ω + ENNReal.ofReal R) :
    (∫⁻ a, ∫⁻ ω, S a ω ^ p ∂surface p ∂μ) ≤
      (2 * ENNReal.ofReal C) ^ p * (∫⁻ a, moment (cylinder t) (F a) ∂μ) +
      (2 * ENNReal.ofReal R) ^ p * surface p univ := by
  let c := (2 * ENNReal.ofReal C) ^ p
  let r := (2 * ENNReal.ofReal R) ^ p
  have hc : c ≠ ∞ := ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  calc
    _ ≤ ∫⁻ a, ∫⁻ ω, c * maximal (cylinder t) (F a) ω ^ p + r ∂surface p ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hS] with a ha
      apply lintegral_mono_ae
      filter_upwards [ha] with ω hω
      refine (pow_le_pow_left₀ bot_le hω p).trans ((pow_sum_bound _ _ p).trans_eq ?_)
      rw [← mul_assoc, mul_pow (2 * ENNReal.ofReal C)]
    _ = _ := by
      simp only [lintegral_add_right _ measurable_const, lintegral_const_mul' c _ hc,
        lintegral_const, measure_univ, mul_one, moment, c, r]

private theorem tail_le {t D M b : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hM : 1 ≤ M)
    (hD : b ≤ D * p) : (t ^ D) ^ p ≤ M ^ (p - 2) * t ^ b := by
  rw [← Real.rpow_mul_natCast ht.le]
  exact (Real.rpow_le_rpow_of_exponent_ge ht ht₁ hD).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM))

/-- Transfer to an output bounded by a constant times the maximal average
plus a tail. The displayed domination is a hypothesis about the output,
separate from the cited inequality. One constant works simultaneously for
all tail exponents `D` with `D p ≥ s - p - ε`. -/
theorem WaveKakeya.majorized_power_moment (wave : WaveKakeya p) (hp : 2 ≤ p)
    {ε B L C H : ℝ} (hε : 0 < ε) (hB : 0 < B) (hL : 0 < L)
    (hC : 0 < C) (hH : 0 ≤ H) (μ : Measure A) [IsProbabilityMeasure μ] :
    ∃ K : ℝ, 0 < K ∧ ∀ t M s D : ℝ, 0 < t → t ≤ 1 → 1 ≤ M → s - p - ε ≤ D * p →
      ∀ (F : A → E p → ℝ≥0∞) (S : A → Direction p → ℝ≥0∞),
        Measurable (Function.uncurry F) →
        (∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal (B * M)) →
        (∫⁻ a, ∫⁻ x, F a x ^ 2 ∂volume ∂μ) ≤ ENNReal.ofReal (L * t ^ (s - p)) →
        (∀ᵐ a ∂μ, ∀ᵐ ω ∂surface p, S a ω ≤
          ENNReal.ofReal C * maximal (cylinder t) (F a) ω + ENNReal.ofReal (H * t ^ D)) →
        (∫⁻ a, ∫⁻ ω, S a ω ^ p ∂surface p ∂μ) ≤
          ENNReal.ofReal (K * M ^ (p - 2) * t ^ (s - p - ε)) := by
  obtain ⟨K, hK, h⟩ := wave.power_moment (A := A) hp hε hB hL
  let V := (surface p univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hv : surface p univ = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  refine ⟨(2 * C) ^ p * K + (2 * H) ^ p * V, by positivity,
    fun t M s D ht ht₁ hM hD F S hF hb he hS ↦ ?_⟩
  refine (dominated_moment hS).trans ?_
  have hM' : 0 < M := lt_of_lt_of_le one_pos hM
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (h μ t M s ht ht₁ hM'.le F hF hb he) bot_le) le_rfl).trans ?_
  rw [hv, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc 2 H, mul_pow (2 * H) (t ^ D)]
  calc
    _ ≤ (2 * C) ^ p * (K * M ^ (p - 2) * t ^ (s - p - ε)) +
        ((2 * H) ^ p * (M ^ (p - 2) * t ^ (s - p - ε))) * V := by
      gcongr
      exact tail_le ht ht₁ hM hD
    _ = _ := by ring

/-! ### From a decaying segment kernel to the maximal average

We bound a thick shell by integrating over possible centers of thin cylinders.
This replaces the selection of a finite cylinder cover in lines 460–461.
Only the volume of a set containing the possible centers is needed.
-/

theorem cylinder_volume {t : ℝ} (ht : 0 < t) (ω : Direction p) :
    volume (cylinder t ω) ≠ 0 ∧ volume (cylinder t ω) ≠ ∞ := by
  have ho : IsOpen (cylinder t ω) :=
    (isOpen_cylinder t).preimage (continuous_const.prodMk continuous_id)
  exact ⟨ho.measure_ne_zero volume ⟨0, by simp [cylinder, ht]⟩,
    ne_top_of_le_ne_top (segmentTube_volume ht ω).2 (measure_mono (cylinder_subset t ω))⟩

/-- If all centers of cylinders meeting `U` belong to `V`, integrate first
in the center, then in space. The cylinder volume cancels exactly. -/
theorem mass_le_maximal {t : ℝ} (ht : 0 < t) {ω : Direction p}
    {f : E p → ℝ≥0∞} (hf : Measurable f) {U V : Set (E p)} (hU : MeasurableSet U)
    (hV : ∀ x ∈ U, ∀ y : E p, x - y ∈ cylinder t ω → y ∈ V) :
    (∫⁻ x in U, f x) ≤ maximal (cylinder t) f ω * volume V := by
  let T := cylinder t ω
  have hT : IsOpen T :=
    (isOpen_cylinder t).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨h0, htop⟩ := cylinder_volume ht ω
  let g (x y : E p) := (translate y T).indicator f x
  have hg : Measurable (Function.uncurry g) := by
    have hS : MeasurableSet {z : E p × E p | z.1 - z.2 ∈ T} :=
      hT.measurableSet.preimage (measurable_fst.sub measurable_snd)
    exact (hf.comp measurable_fst).indicator hS
  have hx (x : E p) (hx : x ∈ U) : (∫⁻ y in V, g x y) = f x * volume T := by
    let W := (fun y ↦ x - y) ⁻¹' T
    have hW : MeasurableSet W := hT.measurableSet.preimage (measurable_const.sub measurable_id)
    have hsub : W ⊆ V := hV x hx
    have hw : volume W = volume T := by
      change volume ((fun y : E p ↦ -y) ⁻¹' ((fun z ↦ x + z) ⁻¹' T)) = _
      rw [Measure.measure_preimage_neg, measure_preimage_add]
    change (∫⁻ y in V, W.indicator (fun _ ↦ f x) y) = _
    rw [lintegral_indicator hW, setLIntegral_const, Measure.restrict_apply hW,
      inter_eq_self_of_subset_left hsub, hw]
  have hy (y : E p) : (∫⁻ x in U, g x y) ≤ maximal (cylinder t) f ω * volume T := by
    have hle : (∫⁻ x in U, g x y) ≤ ∫⁻ x, g x y :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    refine hle.trans ?_
    change (∫⁻ x, (translate y T).indicator f x) ≤ _
    unfold maximal
    rw [lintegral_indicator (isOpen_translate hT y).measurableSet,
      ENNReal.div_mul_cancel h0 htop]
    exact le_iSup (fun c ↦ ∫⁻ x in translate c T, f x) y
  apply (ENNReal.mul_le_mul_iff_left h0 htop).mp
  calc
    _ = ∫⁻ x in U, f x * volume T := (lintegral_mul_const' _ _ htop).symm
    _ ≤ ∫⁻ x in U, ∫⁻ y in V, g x y :=
      setLIntegral_mono' hU fun x hx' ↦ (hx x hx').ge
    _ = ∫⁻ y in V, ∫⁻ x in U, g x y := lintegral_lintegral_swap hg.aemeasurable
    _ ≤ ∫⁻ _ in V, maximal (cylinder t) f ω * volume T := lintegral_mono hy
    _ = _ := by rw [setLIntegral_const, mul_right_comm]

private def centerBall (c : E p) (ω : Direction p) (t R : ℝ) (i : ℕ) :=
  Metric.ball (c + ((i : ℝ) * t - 1) • (ω : E p)) (3 * R)

private def centers (c : E p) (ω : Direction p) (t R : ℝ) :=
  ⋃ i ∈ Finset.range (⌊2 / t⌋₊ + 1), centerBall c ω t R i

/-- A grid of spacing `t` on the doubled axis covers all possible centers
by balls of radius `3R` when the shell radius is `R ≥ t`. -/
private theorem mem_centers {c : E p} {ω : Direction p} {t R : ℝ}
    (ht : 0 < t) (hR : t ≤ R) {x y : E p}
    (hx : x ∈ translate c (segmentTube R ω)) (hy : x - y ∈ cylinder t ω) :
    y ∈ centers c ω t R := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := cylinder_subset t ω hy
  rw [abs_le] at ha hb
  let i := ⌊(a - b + 1) / t⌋₊
  have hi : i < ⌊2 / t⌋₊ + 1 := Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) ht.le))
  have hi₀ : (i : ℝ) * t ≤ a - b + 1 :=
    (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (by linarith) ht.le))
  have hi₁ : a - b + 1 < ((i : ℝ) + 1) * t :=
    (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hg : ‖(a - b - (i * t - 1)) • (ω : E p)‖ < t := by
    rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one, abs_lt]
    constructor <;> linarith
  refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
  rw [centerBall, Metric.mem_ball, dist_eq_norm]
  have heq : y - (c + (i * t - 1) • (ω : E p)) =
      (x - c - a • (ω : E p)) - (x - y - b • (ω : E p)) +
        (a - b - (i * t - 1)) • (ω : E p) := by
    simp only [sub_smul]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans_lt ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans_lt ?_
  linarith

private theorem volume_centers_le (c : E p) (ω : Direction p) {t R : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hR : 0 < R) :
    volume (centers c ω t R) ≤
      ENNReal.ofReal (3 / t * (3 * R) ^ p) * volume (Metric.ball (0 : E p) 1) := by
  let N := ⌊2 / t⌋₊ + 1
  have hN : (N : ℝ) ≤ 3 / t := by
    have h : 2 / t + 1 ≤ 3 / t := by
      field_simp
      linarith
    simpa only [N, Nat.cast_add, Nat.cast_one] using
      (add_le_add (Nat.floor_le (show 0 ≤ 2 / t by positivity)) le_rfl).trans h
  have heq (i : ℕ) : volume (centerBall c ω t R i) =
      ENNReal.ofReal ((3 * R) ^ p) * volume (Metric.ball (0 : E p) 1) := by
    rw [centerBall, Measure.addHaar_ball_of_pos volume _ (by positivity)]
    simp
  refine (measure_biUnion_finset_le (μ := volume) (Finset.range N) (centerBall c ω t R)).trans ?_
  simp only [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  gcongr

/-- Uniform volume bound for a thickened segment, measured against the
amplitude. Valid even when the shell is larger than the unit segment. -/
theorem segment_mass_le (c : E p) (ω : Direction p) {t R : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hR : t ≤ R) {f : E p → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in translate c (segmentTube R ω), f x) ≤
      ENNReal.ofReal (3 / t * (3 * R) ^ p) * volume (Metric.ball (0 : E p) 1) *
        maximal (cylinder t) f ω := by
  have hU : IsOpen (segmentTube R ω) :=
    (isOpen_segmentTube R).preimage (continuous_const.prodMk continuous_id)
  rw [mul_comm _ (maximal _ _ _)]
  exact (mass_le_maximal (ω := ω) ht hf (isOpen_translate hU c).measurableSet
    (V := centers c ω t R) fun _ hx _ hy ↦ mem_centers ht hR hx hy).trans
      (mul_le_mul_of_nonneg_left (volume_centers_le c ω ht ht₁ (ht.trans_le hR)) bot_le)

/-- A closed segment of length one, centered at `c`. -/
def axis (c : E p) (ω : Direction p) : Set (E p) :=
  (fun a : ℝ ↦ c + a • (ω : E p)) '' {a | |a| ≤ 1 / 2}

theorem mem_translate_iff {t : ℝ} {x c : E p} {ω : Direction p} :
    x ∈ translate c (segmentTube t ω) ↔ Metric.infDist x (axis c ω) < t := by
  have hn : (axis c ω).Nonempty := ⟨c, 0, by norm_num, by simp⟩
  rw [Metric.infDist_lt_iff hn]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ⟨a, ha, rfl⟩, by rwa [dist_eq_norm, ← sub_sub]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    rw [dist_eq_norm, ← sub_sub] at h
    exact ⟨a, ha, h⟩

/-- The segment kernel of lines 457–459 with decay exponent `p+1`.
Writing `t / t^p` avoids truncated natural subtraction in the scaling. -/
def segmentWeight (t : ℝ) (c : E p) (ω : Direction p) (x : E p) : ℝ≥0∞ :=
  ENNReal.ofReal (t / t ^ p * (1 / (1 + Metric.infDist x (axis c ω) / t)) ^ (p + 1))

private def radius (t : ℝ) (i : ℕ) := (2 : ℝ) ^ i * (2 * t)
private def weight (p : ℕ) (t : ℝ) (i : ℕ) := t / t ^ p * (1 / 2 ^ i) ^ (p + 1)

private theorem shell_cost (p i : ℕ) {t : ℝ} (ht : 0 < t) :
    weight p t i * (3 / t * (3 * radius t i) ^ p) = (1 / 2 : ℝ) ^ i * (3 * 6 ^ p) := by
  unfold weight radius
  rw [pow_succ, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
  rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow (3 : ℝ) 2 p]
  field_simp
  simp

private theorem exists_shell {t : ℝ} (ht : 0 < t) (x c : E p) (ω : Direction p) :
    ∃ i : ℕ, x ∈ translate c (segmentTube (radius t i) ω) ∧
      segmentWeight t c ω x ≤ ENNReal.ofReal (weight p t i) := by
  have hd : 0 ≤ Metric.infDist x (axis c ω) / t :=
    div_nonneg Metric.infDist_nonneg ht.le
  obtain ⟨i, hlo, hhi⟩ := exists_nat_pow_near
    (show 1 ≤ 1 + Metric.infDist x (axis c ω) / t by linarith) (by norm_num : (1 : ℝ) < 2)
  refine ⟨i, mem_translate_iff.mpr ?_, ?_⟩
  · rw [radius, ← mul_assoc, ← pow_succ]
    exact (div_lt_iff₀ ht).mp (by linarith)
  · unfold segmentWeight weight
    gcongr

/-- Constant arising from the grid and the geometric series of ratio `1/2`. -/
def segmentConstant (p : ℕ) : ℝ :=
  2 * (3 * 6 ^ p) * (volume (Metric.ball (0 : E p) 1)).toReal

theorem segmentConstant_pos (p : ℕ) : 0 < segmentConstant p := by
  have hv := ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E p) one_pos).ne'
    measure_ball_lt_top.ne
  unfold segmentConstant
  positivity

/-- The decaying-kernel estimate of lines 457–464, uniform over all centers.
There is no integrability or pointwise boundedness assumption on `f`. -/
theorem segmentWeight_le {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    {f : E p → ℝ≥0∞} (hf : Measurable f) (c : E p) (ω : Direction p) :
    (∫⁻ x, segmentWeight t c ω x * f x) ≤
      ENNReal.ofReal (segmentConstant p) * maximal (cylinder t) f ω := by
  let S (i : ℕ) := translate c (segmentTube (radius t i) ω)
  let g (i : ℕ) := (S i).indicator (fun x ↦ ENNReal.ofReal (weight p t i) * f x)
  let V := volume (Metric.ball (0 : E p) 1)
  let K := maximal (cylinder t) f ω
  have hS (i : ℕ) : MeasurableSet (S i) := by
    have ho : IsOpen (segmentTube (radius t i) ω) :=
      (isOpen_segmentTube _).preimage (continuous_const.prodMk continuous_id)
    exact (isOpen_translate ho c).measurableSet
  have hg (i : ℕ) : Measurable (g i) := (measurable_const.mul hf).indicator (hS i)
  have hcost (i : ℕ) : (∫⁻ x, g i x) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ i) * (ENNReal.ofReal (3 * 6 ^ p) * V * K) := by
    have hr : t ≤ radius t i := by
      have h : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
      unfold radius
      nlinarith
    have hw : 0 ≤ weight p t i := by unfold weight; positivity
    unfold g
    rw [lintegral_indicator (hS i), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left (segment_mass_le c ω ht ht₁ hr hf) bot_le).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hw, shell_cost p i ht,
      ENNReal.ofReal_mul (by positivity)]
    simp only [mul_assoc, V, K]
  calc
    _ ≤ ∫⁻ x, ∑' i, g i x := by
      refine lintegral_mono fun x ↦ ?_
      obtain ⟨i, hi, hle⟩ := exists_shell ht x c ω
      refine le_trans ?_ (le_tsum (fun j ↦ g j x) i)
      simp only [g, indicator_of_mem (show x ∈ S i from hi)]
      exact mul_le_mul_of_nonneg_right hle bot_le
    _ = ∑' i, ∫⁻ x, g i x := lintegral_tsum fun i ↦ (hg i).aemeasurable
    _ ≤ ∑' i : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ i) *
        (ENNReal.ofReal (3 * 6 ^ p) * V * K) := tsum_le_tsum hcost
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ by positivity) summable_geometric_two, tsum_geometric_two]
      unfold segmentConstant
      rw [ENNReal.ofReal_mul (p := (2 : ℝ) * (3 * 6 ^ p)) (by positivity),
        ENNReal.ofReal_mul (p := (2 : ℝ)) (by positivity),
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      simp only [mul_assoc, V, K]

/-! ### Integrating a reproducing majorant along the line -/

/-- Positive majorant for a reproducing kernel at scale `t`, with decay `p+3`. -/
def kernel (t : ℝ) (x y : E p) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / t ^ p * (1 / (1 + ‖x - y‖ / t)) ^ (p + 3))

/-- Explicit input about an amplitude. This is pointwise, since values on a
single line are invisible to ambient almost-everywhere bounds. -/
def Reproduced (t C : ℝ) (f : E p → ℝ≥0∞) : Prop :=
  ∀ y, f y ≤ ENNReal.ofReal C * ∫⁻ x, kernel t x y * f x

/-- A reproducing convolution identity and a scaled kernel bound suffice.
This step takes absolute values after reproduction. -/
theorem reproduced_of_convolution {t C : ℝ} {F ψ : E p → ℂ}
    (hrepr : ∀ y, F y = ∫ x, ψ (y - x) * F x)
    (hψ : ∀ z, ‖ψ z‖ₑ ≤ ENNReal.ofReal C * kernel t z 0) :
    Reproduced t C (fun y ↦ ‖F y‖ₑ) := by
  intro y
  change ‖F y‖ₑ ≤ ENNReal.ofReal C * ∫⁻ x, kernel t x y * ‖F x‖ₑ
  rw [hrepr y, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  rw [eNorm_mul, ← mul_assoc]
  have heq : kernel t (y - x) 0 = kernel t x y := by
    simp only [kernel, sub_zero, norm_sub_rev y x]
  rw [← heq]
  exact mul_le_mul_of_nonneg_right (hψ _) bot_le

private theorem cauchy_integral {t : ℝ} (ht : 0 < t) (b : ℝ) :
    (∫⁻ a : ℝ, ENNReal.ofReal ((1 + (t⁻¹ * (b - a)) ^ 2)⁻¹)) =
      ENNReal.ofReal (Real.pi * t) := by
  rw [lintegral_sub_left_eq_self (fun u ↦ ENNReal.ofReal ((1 + (t⁻¹ * u) ^ 2)⁻¹)) b,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_mul_sq (inv_ne_zero ht.ne'))
      (ae_of_all _ fun x ↦ by dsimp; positivity),
    integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr ht), div_inv_eq_mul]

private theorem kernel_split {t : ℝ} (ht : 0 < t) (x c : E p) (ω : Direction p)
    (a : ℝ) (ha : a ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    kernel t x (c + a • (ω : E p)) ≤
      ENNReal.ofReal (1 / t ^ p * (1 / (1 + Metric.infDist x (axis c ω) / t)) ^ (p + 1)) *
      ENNReal.ofReal ((1 + (t⁻¹ * (⟪x - c, (ω : E p)⟫_ℝ - a)) ^ 2)⁻¹) := by
  have hd : Metric.infDist x (axis c ω) ≤ ‖x - (c + a • (ω : E p))‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ⟨a, abs_le.mpr ha, rfl⟩
  have hax : |t⁻¹ * (⟪x - c, (ω : E p)⟫_ℝ - a)| ≤ ‖x - (c + a • (ω : E p))‖ / t := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht), ← axis_sub, ← sub_sub, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using abs_real_inner_le_norm (x - c - a • (ω : E p)) (ω : E p)
  have hd₀ := Metric.infDist_nonneg (x := x) (s := axis c ω)
  unfold kernel
  rw [← ENNReal.ofReal_mul (by positivity), show p + 3 = p + 1 + 2 by omega, pow_add,
    ← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · gcongr
  · rw [div_pow, one_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hs := pow_le_pow_left₀ (abs_nonneg _) hax 2
    rw [sq_abs] at hs
    nlinarith [show 0 ≤ ‖x - (c + a • (ω : E p))‖ / t by positivity]

/-- Line integration gains one power of `t`. The one-dimensional factor has
integral `π t` over the whole real line. -/
theorem kernel_segment_le {t : ℝ} (ht : 0 < t) (x c : E p) (ω : Direction p) :
    (∫⁻ a in Icc (-(1 / 2 : ℝ)) (1 / 2), kernel t x (c + a • (ω : E p))) ≤
      ENNReal.ofReal Real.pi * segmentWeight t c ω x := by
  let w := 1 / t ^ p * (1 / (1 + Metric.infDist x (axis c ω) / t)) ^ (p + 1)
  let g := fun a : ℝ ↦ ENNReal.ofReal w *
    ENNReal.ofReal ((1 + (t⁻¹ * (⟪x - c, (ω : E p)⟫_ℝ - a)) ^ 2)⁻¹)
  calc
    _ ≤ ∫⁻ a in Icc (-(1 / 2 : ℝ)) (1 / 2), g a :=
      setLIntegral_mono' measurableSet_Icc (kernel_split ht x c ω)
    _ ≤ ∫⁻ a, g a := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      unfold g w segmentWeight
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, cauchy_integral ht,
        ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul Real.pi_pos.le]
      congr 1
      ring

private theorem measurable_kernel (t : ℝ) (c : E p) (ω : Direction p) :
    Measurable fun z : ℝ × E p ↦ kernel t z.2 (c + z.1 • (ω : E p)) := by
  unfold kernel
  fun_prop

/-- Reproduction and Tonelli give a bound for each unit segment, with a
constant independent of the offset. -/
theorem Reproduced.segment_le {t C : ℝ} {f : E p → ℝ≥0∞}
    (hr : Reproduced t C f) (ht : 0 < t) (ht₁ : t ≤ 1) (hC : 0 < C)
    (hf : Measurable f) (c : E p) (ω : Direction p) :
    (∫⁻ a in Icc (-(1 / 2 : ℝ)) (1 / 2), f (c + a • (ω : E p))) ≤
      ENNReal.ofReal (C * (Real.pi * segmentConstant p)) * maximal (cylinder t) f ω := by
  let I := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let g (a : ℝ) (x : E p) := kernel t x (c + a • (ω : E p)) * f x
  have hg : Measurable (Function.uncurry g) :=
    (measurable_kernel t c ω).mul (hf.comp measurable_snd)
  have hx (x : E p) : (∫⁻ a in I, g a x) ≤
      ENNReal.ofReal Real.pi * (segmentWeight t c ω x * f x) := by
    have hm : Measurable fun a : ℝ ↦ kernel t x (c + a • (ω : E p)) := by
      unfold kernel
      fun_prop
    unfold g
    rw [← mul_assoc, lintegral_mul_const _ hm]
    exact mul_le_mul_of_nonneg_right (kernel_segment_le ht x c ω) bot_le
  calc
    _ ≤ ∫⁻ a in I, ENNReal.ofReal C * ∫⁻ x, g a x :=
      lintegral_mono fun a ↦ hr _
    _ = ENNReal.ofReal C * ∫⁻ x, ∫⁻ a in I, g a x := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hg.aemeasurable]
    _ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal Real.pi * (segmentWeight t c ω x * f x) :=
      mul_le_mul_of_nonneg_left (lintegral_mono hx) bot_le
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_mul Real.pi_pos.le, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (segmentWeight_le ht ht₁ hf c ω) bot_le) bot_le

/-- All affine lines parallel to the direction, with unit speed. -/
def lineMaximal (f : E p → ℝ≥0∞) (ω : Direction p) : ℝ≥0∞ :=
  ⨆ c : E p, ∫⁻ a : ℝ, f (c + a • (ω : E p))

/-- Once projection has been identified with integration on parallel lines,
this triangle inequality handles the supremum over any set of offsets.
It makes no assertion of Fourier restriction or of integrability. -/
theorem line_integrals_le {ι : Type*} (F : E p → ℂ) (ω : Direction p) (c : ι → E p) :
    (⨆ i, ‖∫ a : ℝ, F (c i + a • (ω : E p))‖ₑ) ≤ lineMaximal (fun x ↦ ‖F x‖ₑ) ω := by
  refine iSup_le fun i ↦ (eNorm_integral_le_lintegral_eNorm _).trans ?_
  exact le_iSup (fun x : E p ↦ ∫⁻ a : ℝ, ‖F (x + a • (ω : E p))‖ₑ) (c i)

/-- The part outside a fixed ball is an explicit, independent input. -/
def LineTail (N : ℕ) (R : ℝ) (f : E p → ℝ≥0∞) (ω : Direction p) : Prop :=
  ∀ c : E p, (∫⁻ a in {a : ℝ | (N : ℝ) < ‖c + a • (ω : E p)‖},
    f (c + a • (ω : E p))) ≤ ENNReal.ofReal R

private def unitInterval (b : ℝ) : Set ℝ := {a | |a - b| ≤ 1 / 2}

private theorem unitInterval_integral (f : E p → ℝ≥0∞) (c : E p) (ω : Direction p) (b : ℝ) :
    (∫⁻ a in unitInterval b, f (c + a • (ω : E p))) =
      ∫⁻ a in Icc (-(1 / 2 : ℝ)) (1 / 2), f (c + b • (ω : E p) + a • (ω : E p)) := by
  have hm : MeasurableSet (unitInterval b) :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← lintegral_indicator hm, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_add_right_eq_self _ b]
  apply lintegral_congr
  intro a
  have h : a + b ∈ unitInterval b ↔ a ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    simp only [unitInterval, mem_ofPred_eq, add_sub_cancel_right, abs_le, mem_Icc]
  by_cases ha : a ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
  · rw [indicator_of_mem (h.mpr ha), indicator_of_mem ha, add_smul]
    congr 1
    abel
  · rw [indicator_of_notMem (mt h.mp ha), indicator_of_notMem ha]

private theorem cover_inside (N : ℕ) (c : E p) (ω : Direction p) :
    ∃ b : Fin (2 * N + 1) → ℝ, {a : ℝ | ‖c + a • (ω : E p)‖ ≤ N} ⊆
      ⋃ i, unitInterval (b i) := by
  let u := ⟪c, (ω : E p)⟫_ℝ
  refine ⟨fun i ↦ (i.val : ℝ) + 1 / 2 - N - u, ?_⟩
  intro a ha
  have h : |u + a| ≤ N := by
    have h₀ := abs_real_inner_le_norm (c + a • (ω : E p)) (ω : E p)
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, one_pow, mul_one, mul_one] at h₀
    exact h₀.trans ha
  rw [abs_le] at h
  let j := ⌊u + a + N⌋₊
  have hj : (j : ℝ) ≤ u + a + N := Nat.floor_le (by linarith)
  have hj' : u + a + N < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjN : j ≤ 2 * N := by
    have : (j : ℝ) ≤ 2 * (N : ℝ) := by linarith
    exact_mod_cast this
  refine mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hjN⟩, ?_⟩
  change |a - ((j : ℝ) + 1 / 2 - N - u)| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith

/-- A line meets the ball in at most `2 N + 1` unit intervals in the cover.
The line may have arbitrary offset. -/
theorem Reproduced.line_le {t C R : ℝ} {N : ℕ} {f : E p → ℝ≥0∞}
    (hr : Reproduced t C f) (ht : 0 < t) (ht₁ : t ≤ 1) (hC : 0 < C)
    (hf : Measurable f) {ω : Direction p} (hTail : LineTail N R f ω) :
    lineMaximal f ω ≤
      ENNReal.ofReal ((2 * (N : ℝ) + 1) * (C * (Real.pi * segmentConstant p))) *
        maximal (cylinder t) f ω + ENNReal.ofReal R := by
  refine iSup_le fun c ↦ ?_
  let U := {a : ℝ | ‖c + a • (ω : E p)‖ ≤ N}
  have hU : MeasurableSet U := measurableSet_le (by fun_prop) measurable_const
  rw [← lintegral_add_compl _ hU]
  apply add_le_add
  · obtain ⟨b, hb⟩ := cover_inside N c ω
    refine (lintegral_mono_set hb).trans ((lintegral_iUnion_le _ _).trans ?_)
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun i _ ↦ (unitInterval_integral f c ω (b i)).trans_le
      (hr.segment_le ht ht₁ hC hf _ ω)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (p := 2 * (N : ℝ) + 1) (by positivity), mul_assoc,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := (2 : ℝ)) (by positivity)]
    simp
  · have h : Uᶜ = {a : ℝ | (N : ℝ) < ‖c + a • (ω : E p)‖} := by
      ext; simp [U]
    rw [h]
    exact hTail c

/-- A pointwise spatial decay estimate outside the ball gives the required
line tail uniformly in both offsets and directions. -/
theorem lineTail_of_decay {N : ℕ} {R : ℝ} (hR : 0 ≤ R) {f : E p → ℝ≥0∞}
    (hdec : ∀ x, (N : ℝ) < ‖x‖ → f x ≤ ENNReal.ofReal (R * (1 + ‖x‖ ^ 2)⁻¹))
    (ω : Direction p) : LineTail N (R * Real.pi) f ω := by
  intro c
  let g := fun a : ℝ ↦ ENNReal.ofReal R *
    ENNReal.ofReal ((1 + (-⟪c, (ω : E p)⟫_ℝ - a) ^ 2)⁻¹)
  let U := {a : ℝ | (N : ℝ) < ‖c + a • (ω : E p)‖}
  have hU : MeasurableSet U := measurableSet_lt measurable_const (by fun_prop)
  calc
    _ ≤ ∫⁻ a in U, g a := by
      refine setLIntegral_mono' hU fun a ha ↦ (hdec _ ha).trans ?_
      have h := abs_real_inner_le_norm (c + a • (ω : E p)) (ω : E p)
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere, one_pow, mul_one, mul_one] at h
      have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hs
      unfold g
      rw [← ENNReal.ofReal_mul hR, show -⟪c, (ω : E p)⟫_ℝ - a = -(⟪c, (ω : E p)⟫_ℝ + a) by ring, neg_sq]
      gcongr
    _ ≤ ∫⁻ a, g a := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      unfold g
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hR]
      exact congrArg (ENNReal.ofReal R * ·)
        (by simpa using cauchy_integral one_pos (-⟪c, (ω : E p)⟫_ℝ))

/-- Line version of the power moment. The two pointwise hypotheses are
local reproduction at scale `t` and decay outside a fixed ball. In particular
no maximal comparison or estimate for the projected band is assumed. -/
theorem WaveKakeya.line_power_moment (wave : WaveKakeya p) (hp : 2 ≤ p)
    {ε B L C H : ℝ} (hε : 0 < ε) (hB : 0 < B) (hL : 0 < L)
    (hC : 0 < C) (hH : 0 ≤ H) (N : ℕ) (μ : Measure A) [IsProbabilityMeasure μ] :
    ∃ K : ℝ, 0 < K ∧ ∀ t M s D : ℝ, 0 < t → t ≤ 1 → 1 ≤ M → s - p - ε ≤ D * p →
      ∀ F : A → E p → ℝ≥0∞, Measurable (Function.uncurry F) →
        (∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal (B * M)) →
        (∫⁻ a, ∫⁻ x, F a x ^ 2 ∂volume ∂μ) ≤ ENNReal.ofReal (L * t ^ (s - p)) →
        (∀ᵐ a ∂μ, Reproduced t C (F a)) →
        (∀ᵐ a ∂μ, ∀ x : E p, (N : ℝ) < ‖x‖ →
          F a x ≤ ENNReal.ofReal (H * t ^ D * (1 + ‖x‖ ^ 2)⁻¹)) →
        (∫⁻ a, ∫⁻ ω, lineMaximal (F a) ω ^ p ∂surface p ∂μ) ≤
          ENNReal.ofReal (K * M ^ (p - 2) * t ^ (s - p - ε)) := by
  have hc : 0 < (2 * (N : ℝ) + 1) * (C * (Real.pi * segmentConstant p)) := by
    have := segmentConstant_pos p
    positivity
  obtain ⟨K, hK, h⟩ := wave.majorized_power_moment hp hε hB hL hc
    (mul_nonneg hH Real.pi_pos.le) μ
  refine ⟨K, hK, fun t M s D ht ht₁ hM hD F hF hb he hr hd ↦ ?_⟩
  refine h t M s D ht ht₁ hM hD F (fun a ↦ lineMaximal (F a)) hF hb he ?_
  filter_upwards [hr, hd] with a hra hda
  refine ae_of_all _ fun ω ↦ ?_
  rw [mul_right_comm H Real.pi]
  exact hra.line_le ht ht₁ hC (hF.comp measurable_prodMk_left)
    (lineTail_of_decay (by positivity) hda ω)

/-! ### Uniform direction sampling and a dominated output -/

private theorem lowerSemicontinuous_line {f : E p → ℝ≥0∞}
    (hf : LowerSemicontinuous f) (ω : Direction p) :
    LowerSemicontinuous fun c ↦ ∫⁻ u : ℝ, f (c + u • (ω : E p)) := by
  let g (c : E p) (u : ℝ) := f (c + u • (ω : E p))
  have hm (c : E p) : Measurable (g c) :=
    hf.measurable.comp (show Measurable (fun u : ℝ ↦ c + u • (ω : E p)) by fun_prop)
  rw [lowerSemicontinuous_iff_le_liminf]
  intro c
  refine le_trans ?_ (lintegral_liminf_le (u := 𝓝 c) hm)
  refine lintegral_mono fun u ↦ ?_
  have h : LowerSemicontinuous fun d : E p ↦ f (d + u • (ω : E p)) :=
    hf.comp (continuous_id.add continuous_const)
  exact h.le_liminf c

/-- For continuous bands (even lower semicontinuous amplitudes), the full
line supremum is measurable jointly in the parameter and the direction. -/
theorem measurable_lineMaximal {F : A → E p → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (hc : ∀ a, LowerSemicontinuous (F a)) :
    Measurable fun z : A × Direction p ↦ lineMaximal (F z.1) z.2 := by
  have h (c : E p) : Measurable fun z : A × Direction p ↦
      ∫⁻ u : ℝ, F z.1 (c + u • (z.2 : E p)) := by
    have h₀ : Measurable (fun w : (A × Direction p) × ℝ ↦
        (w.1.1, c + w.2 • (w.1.2 : E p))) := by fun_prop
    exact (hF.comp h₀).lintegral_prod_right'
  have heq (z : A × Direction p) := iSup_eq_dense (lowerSemicontinuous_line (hc z.1) z.2)
  simp_rw [lineMaximal, heq]
  exact Measurable.iSup fun n ↦ h _

/-- Uniform direction as a probability measure for positive dimension. -/
def uniform (p : ℕ) : Measure (Direction p) := (surface p univ)⁻¹ • surface p

theorem surface_univ_ne_zero (hp : 0 < p) : surface p univ ≠ 0 := by
  rw [Ne, Measure.measure_univ_eq_zero, surface, Measure.toSphere_eq_zero_iff_finrank]
  simpa using hp.ne'

theorem uniform_isProbabilityMeasure (hp : 0 < p) : IsProbabilityMeasure (uniform p) := by
  have : NeZero (surface p) :=
    ⟨fun h ↦ surface_univ_ne_zero hp (Measure.measure_univ_eq_zero.mpr h)⟩
  unfold uniform
  infer_instance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sampling the parameter and a conditionally uniform direction. The
output need only be almost everywhere dominated by the sampled line supremum.
The sampling law and the domination are explicit inputs to the transfer. -/
theorem sampled_moment_le (hp : 0 < p) {μ : Measure A} {ν : Measure Ω}
    {F : A → E p → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    (hc : ∀ a, LowerSemicontinuous (F a)) {q : Ω → A × Direction p}
    (hq : Measurable q) (hlaw : ν.map q = μ.prod (uniform p))
    {S : Ω → ℝ≥0∞} (hS : ∀ᵐ z ∂ν, S z ≤ lineMaximal (F (q z).1) (q z).2) :
    (∫⁻ z, S z ^ p ∂ν) ≤
      (surface p univ)⁻¹ * ∫⁻ a, ∫⁻ ω, lineMaximal (F a) ω ^ p ∂surface p ∂μ := by
  have := uniform_isProbabilityMeasure hp
  let g (z : A × Direction p) := lineMaximal (F z.1) z.2 ^ p
  have hg : Measurable g := (measurable_lineMaximal hF hc).pow_const _
  calc
    _ ≤ ∫⁻ z, g (q z) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hS] with z hz
      exact pow_le_pow_left₀ bot_le hz p
    _ = ∫⁻ z, g z ∂μ.prod (uniform p) := by rw [← hlaw, lintegral_map hg hq]
    _ = _ := by
      rw [lintegral_prod g hg.aemeasurable]
      simp only [uniform, lintegral_smul_measure, smul_eq_mul, g,
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (surface_univ_ne_zero hp))]

/-- Application to `eq:prodmoment` under the stated inputs. A point of `Ω`
records the full sampling experiment. The pair `q z` consists of the
parameter (for example `(W,U)`) and a unit direction in its Euclidean frame.
The output `S` may ignore the inserted plane and the sign of the direction.

The law of that pair, the amplitude estimates, and domination of the output
by the corresponding line integrals must be supplied by the application.
Only `wave` refers to Corollary 9.1. -/
theorem WaveKakeya.output_power_moment (wave : WaveKakeya p) (hp : 2 ≤ p)
    {ε B L C H : ℝ} (hε : 0 < ε) (hB : 0 < B) (hL : 0 < L)
    (hC : 0 < C) (hH : 0 ≤ H) (N : ℕ) (μ : Measure A) [IsProbabilityMeasure μ] :
    ∃ K : ℝ, 0 < K ∧ ∀ t M s D : ℝ, 0 < t → t ≤ 1 → 1 ≤ M → s - p - ε ≤ D * p →
      ∀ F : A → E p → ℝ≥0∞, Measurable (Function.uncurry F) →
        (∀ a, LowerSemicontinuous (F a)) →
        (∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal (B * M)) →
        (∫⁻ a, ∫⁻ x, F a x ^ 2 ∂volume ∂μ) ≤ ENNReal.ofReal (L * t ^ (s - p)) →
        (∀ᵐ a ∂μ, Reproduced t C (F a)) →
        (∀ᵐ a ∂μ, ∀ x : E p, (N : ℝ) < ‖x‖ →
          F a x ≤ ENNReal.ofReal (H * t ^ D * (1 + ‖x‖ ^ 2)⁻¹)) →
        ∀ (ν : Measure Ω) (q : Ω → A × Direction p), Measurable q →
          ν.map q = μ.prod (uniform p) → ∀ S : Ω → ℝ≥0∞,
          (∀ᵐ z ∂ν, S z ≤ lineMaximal (F (q z).1) (q z).2) →
          (∫⁻ z, S z ^ p ∂ν) ≤ ENNReal.ofReal (K * M ^ (p - 2) * t ^ (s - p - ε)) := by
  obtain ⟨K, hK, h⟩ := wave.line_power_moment hp hε hB hL hC hH N μ
  have hp' : 0 < p := by omega
  have hV := ENNReal.toReal_pos (surface_univ_ne_zero hp') (measure_ne_top _ _)
  refine ⟨(surface p univ).toReal⁻¹ * K, by positivity,
    fun t M s D ht ht₁ hM hD F hF hc hb he hr hd ν q hq hlaw S hS ↦ ?_⟩
  refine (sampled_moment_le hp' hF hc hq hlaw hS).trans ?_
  refine (mul_le_mul_of_nonneg_left (h t M s D ht ht₁ hM hD F hF hb he hr hd) bot_le).trans_eq ?_
  rw [mul_assoc (surface p univ).toReal⁻¹, mul_assoc (surface p univ).toReal⁻¹,
    ENNReal.ofReal_mul (inv_pos.mpr hV).le, ENNReal.ofReal_inv_of_pos hV,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end NullSections.Tube
