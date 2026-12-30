-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Frequencies

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal FourierTransform SchwartzMap
namespace NullSections

variable {N : ℕ}

/-! ### Shells -/

private lemma ts_tr_measurable_shell (m i : ℕ) : MeasurableSet (shell m i) :=
  (measurableSet_le measurable_id.norm measurable_const).inter
    ((MeasurableSet.const _).union (measurableSet_lt measurable_const measurable_id.norm))

private lemma ts_tr_disjoint_shells (m : ℕ) :
    Pairwise (fun i j => Disjoint (shell m i) (shell m j)) := by
  have hlt {i j : ℕ} (h : i < j) : Disjoint (shell m i) (shell m j) := by
    refine Set.disjoint_left.mpr fun ξ hi hj => ?_
    have hpow : (2 : ℝ) ^ i ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (hi.1.trans hpow)) (hj.2.resolve_left (by omega))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

private lemma ts_tr_cover_shells (m : ℕ) : (⋃ i, shell m i) = univ := by
  refine eq_univ_of_forall fun ξ => mem_iUnion.mpr ?_
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖ξ‖ (show (1 : ℝ) < 2 by norm_num)
  have hex : ∃ i : ℕ, ‖ξ‖ ≤ (2 : ℝ) ^ i := ⟨N, hN.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, or_iff_not_imp_left.mpr fun hi => ?_⟩
  exact lt_of_not_ge (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.one_pos))

private lemma ts_tr_sum_shells (g : E N → ℝ≥0∞) :
    ∫⁻ ξ, g ξ = ∑' i : ℕ, ∫⁻ ξ in shell N i, g ξ := by
  rw [← setLIntegral_univ, ← ts_tr_cover_shells N]
  exact lintegral_iUnion (ts_tr_measurable_shell N) (ts_tr_disjoint_shells N) _

/-! ### Plancherel -/

private lemma ts_tr_sq {u : E N → ℂ} (hu : AEStronglyMeasurable u) : eLpNorm u 2 volume ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure (E N))) (f := u)
    (p := 2) two_ne_zero hu
  simpa using h

private lemma ts_tr_schwartz {φ : E N → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ∃ Φ : 𝓢(E N, ℂ), ∀ x, Φ x = (φ x : ℂ) := by
  have h : HasCompactSupport (fun x => (φ x : ℂ)) := hc.comp_left Complex.ofReal_zero
  exact ⟨h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ), fun _ => rfl⟩

/-- The Fourier integral of an integrable square integrable function represents its
transform in the square integrable sense. -/
private lemma ts_tr_fourier_ae {u : E N → ℂ} (h1 : Integrable u) (h2 : MemLp u 2) :
    ∀ᵐ x, (𝓕 (h2.toLp u) : Lp ℂ 2 (volume : Measure (E N))) x = 𝓕 u x := by
  have hcont : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h1
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    hcont.locallyIntegrable fun φ hφ hc => ?_
  obtain ⟨Φ, hΦ⟩ := ts_tr_schwartz hφ hc
  have e1 := Lp.toTemperedDistribution_apply (μ := volume) (𝓕 (h2.toLp u) : Lp ℂ 2 (volume : Measure (E N))) Φ
  have e2 := Lp.toTemperedDistribution_apply (μ := volume) (h2.toLp u) (𝓕 Φ)
  rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply, e2] at e1
  have e3 : ∫ x, (𝓕 Φ) x • u x = ∫ x, Φ x • 𝓕 u x := by
    rw [SchwartzMap.fourier_coe]
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := innerₗ (E N)) Real.continuous_fourierChar continuous_inner Φ.integrable h1
    rw [flip_innerₗ] at h
    exact h
  have e4 : ∫ x, (𝓕 Φ) x • h2.toLp u x = ∫ x, (𝓕 Φ) x • u x :=
    integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])
  rw [e4, e3] at e1
  simp only [hΦ, Complex.coe_smul] at e1
  exact e1.symm

private lemma ts_tr_plancherel {u : E N → ℂ} (h1 : Integrable u) (h2 : MemLp u 2) :
    ∫⁻ ξ, ‖𝓕 u ξ‖ₑ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  have hcont : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h1
  have h : eLpNorm (𝓕 u) 2 volume = eLpNorm u 2 volume := by
    rw [← eLpNorm_congr_ae (ts_tr_fourier_ae h1 h2), ← eLpNorm_congr_ae h2.coeFn_toLp,
      ← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  rw [← ts_tr_sq hcont.aestronglyMeasurable, ← ts_tr_sq h1.aestronglyMeasurable, h]

/-! ### Existence of the density -/

private lemma ts_tr_transform (ρ : Measure (E N)) (ξ : E N) :
    ‖charFun ρ (-((2*Real.pi) • ξ))‖ₑ = magnitude ρ ξ := by
  rw [charFun_neg, ← ofReal_norm, RCLike.norm_conj]
  rfl

/-- The inverse transform of the characteristic function represents the measure. -/
private lemma ts_tr_represent (ρ : Measure (E N)) [IsFiniteMeasure ρ]
    (hS : (∑' i, freqSquare ρ i) ≠ ∞) :
    ∃ g : E N → ℂ, MemLp g 2 ∧ ∀ φ : E N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, (φ x : ℂ) ∂ρ = ∫ x, φ x • g x := by
  let G : E N → ℂ := fun ξ => charFun ρ (-((2*Real.pi) • ξ))
  have hchar : Continuous (charFun ρ) := continuous_charFun
  have hG : Continuous G := hchar.comp (continuous_const_smul _).neg
  have hG2 : MemLp G 2 := by
    have h : eLpNorm G 2 volume ^ 2 ≠ ∞ := by
      rw [ts_tr_sq hG.aestronglyMeasurable, ts_tr_sum_shells]
      simp only [G, ts_tr_transform]
      exact hS
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ?_
    exact lt_top_iff_ne_top.mpr fun h' => h (by simp [h'])
  refine ⟨(𝓕⁻ (hG2.toLp G) : Lp ℂ 2 (volume : Measure (E N))), Lp.memLp _, fun φ hφ hc => ?_⟩
  obtain ⟨Φ, hΦ⟩ := ts_tr_schwartz hφ hc
  have e1 := Lp.toTemperedDistribution_apply (μ := volume) (𝓕⁻ (hG2.toLp G) : Lp ℂ 2 (volume : Measure (E N))) Φ
  have e2 := Lp.toTemperedDistribution_apply (μ := volume) (hG2.toLp G) (𝓕⁻ Φ)
  rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply, e2] at e1
  have e4 : ∫ x, (𝓕⁻ Φ) x • hG2.toLp G x = ∫ x, (𝓕⁻ Φ) x • G x :=
    integral_congr_ae (hG2.coeFn_toLp.mono fun x hx => by simp only [hx])
  have e3 : ∫ x, Φ x ∂ρ = ∫ x, (𝓕⁻ Φ) x • G x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := ρ)
      (L := innerₗ (E N)) (g := fun _ => (1:ℂ)) Real.continuous_fourierChar continuous_inner
      (𝓕⁻ Φ).integrable (integrable_const _)
    rw [flip_innerₗ] at h
    have h' (x : E N) : VectorFourier.fourierIntegral Real.fourierChar ρ (innerₗ (E N))
        (fun _ => (1:ℂ)) x = G x := by
      have h0 := charFun_eq_fourierIntegral' (μ := ρ) (-((2*Real.pi) • x))
      rw [smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ (by positivity : (2*Real.pi) ≠ 0), one_smul] at h0
      exact h0.symm
    simp only [h', smul_eq_mul, mul_one] at h
    simp only [smul_eq_mul]
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h5 : 𝓕 (𝓕⁻ Φ) = Φ := FourierTransform.fourier_fourierInv_eq Φ
    calc Φ x = (𝓕 (𝓕⁻ Φ)) x := by rw [h5]
      _ = _ := by rw [SchwartzMap.fourier_coe]; rfl
  rw [e4, ← e3] at e1
  simp only [hΦ, Complex.coe_smul] at e1
  exact e1

/-- A finite measure with square integrable transform has a square integrable density. -/
private lemma ts_tr_density (ρ : Measure (E N)) [IsFiniteMeasure ρ]
    (hS : (∑' i, freqSquare ρ i) ≠ ∞) :
    ρ ≪ volume ∧ MemLp (fun x => ((ρ.rnDeriv volume x).toReal : ℂ)) 2 := by
  obtain ⟨g, hg2, hg⟩ := ts_tr_represent ρ hS
  have hgl : LocallyIntegrable g := hg2.locallyIntegrable one_le_two
  let ν : Measure (E N) := volume.withDensity (fun x => ‖g x‖ₑ)
  have hνf : IsLocallyFiniteMeasure ν := by
    refine ⟨fun x => ?_⟩
    obtain ⟨S, hS, hi⟩ := hgl x
    obtain ⟨t, htS, hto, hxt⟩ := mem_nhds_iff.mp hS
    refine ⟨t, hto.mem_nhds hxt, ?_⟩
    rw [withDensity_apply _ hto.measurableSet]
    exact (hi.mono_set htS).2
  have hopen (K V : Set (E N)) (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
      ρ K ≤ ν V := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    let W := V ∩ Metric.ball 0 R
    have hW : IsOpen W := hV.inter Metric.isOpen_ball
    obtain ⟨φ, hφ, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      hW hK.isClosed (subset_inter hKV hR)
    have hcs : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E N) R) ?_
      rw [hsupp]
      exact inter_subset_right.trans Metric.ball_subset_closedBall
    have h01 (x : E N) : 0 ≤ φ x ∧ φ x ≤ 1 := hrange (mem_range_self x)
    have hint : Integrable φ ρ := hφ.continuous.integrable_of_hasCompactSupport hcs
    calc ρ K = ∫⁻ x, K.indicator 1 x ∂ρ := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (φ x) ∂ρ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ K
          · rw [indicator_of_mem hx, (hone x).mp hx, ENNReal.ofReal_one]; rfl
          · rw [indicator_of_notMem hx]; exact zero_le
      _ = ENNReal.ofReal (∫ x, φ x ∂ρ) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (h01 x).1)).symm
      _ = ‖∫ x, (φ x : ℂ) ∂ρ‖ₑ := by
          rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (integral_nonneg fun x => (h01 x).1)]
      _ = ‖∫ x, φ x • g x‖ₑ := by rw [hg φ hφ hcs]
      _ ≤ ∫⁻ x, ‖φ x • g x‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, V.indicator (fun x => ‖g x‖ₑ) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ W
          · rw [indicator_of_mem hx.1, eNorm_smul]
            refine mul_le_of_le_one_left zero_le ?_
            rw [← ofReal_norm, Real.norm_of_nonneg (h01 x).1]
            exact ENNReal.ofReal_le_one.mpr (h01 x).2
          · have h0 : φ x = 0 := by
              rw [← hsupp] at hx
              exact Function.notMem_support.mp hx
            simp [h0]
      _ = ν V := by
          rw [lintegral_indicator hV.measurableSet, withDensity_apply _ hV.measurableSet]
  have hcompact (K : Set (E N)) (hK : IsCompact K) : ρ K ≤ ν K := by
    rw [K.measure_eq_iInf_isOpen ν]
    exact le_iInf₂ fun V hKV => le_iInf fun hV => hopen K V hK hV hKV
  have hac : ρ ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    have hν0 : ν s = 0 := withDensity_absolutelyContinuous _ _ h0
    rw [hs.measure_eq_iSup_isCompact]
    refine le_antisymm (iSup₂_le fun K hKs => iSup_le fun hK => ?_) zero_le
    exact (hcompact K hK).trans ((measure_mono hKs).trans hν0.le)
  refine ⟨hac, ?_⟩
  have hint : Integrable (fun x => ((ρ.rnDeriv volume x).toReal : ℂ)) :=
    Measure.integrable_toReal_rnDeriv.ofReal
  have hae : ∀ᵐ x, ((ρ.rnDeriv volume x).toReal : ℂ) = g x := by
    refine ae_eq_of_integral_contDiff_smul_eq hint.locallyIntegrable hgl fun φ hφ hc => ?_
    rw [← hg φ hφ hc, ← integral_rnDeriv_smul hac]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [mul_comm]
  exact hg2.ae_eq (hae.mono fun x hx => hx.symm)

/-! ### Shifts of a real density -/

section Shift

variable {w : E N → ℝ}

private lemma ts_tr_magnitude (h1 : Integrable w) (h0 : ∀ x, 0 ≤ w x) (ξ : E N) :
    magnitude (volume.withDensity (fun x => ENNReal.ofReal (w x))) ξ =
      ‖𝓕 (fun x => (w x : ℂ)) (-ξ)‖ₑ := by
  rw [← ofReal_norm, magnitude, charFun_apply, Real.fourier_eq',
    integral_withDensity_eq_integral_toReal_smul₀ h1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (h0 x), Complex.real_smul, smul_eq_mul, mul_comm, inner_neg_right,
    real_inner_smul_right]
  congr 4
  ring

private lemma ts_tr_energy (h1 : Integrable w) (h0 : ∀ x, 0 ≤ w x)
    (h2 : MemLp (fun x => (w x : ℂ)) 2) :
    ∫⁻ ξ, magnitude (volume.withDensity (fun x => ENNReal.ofReal (w x))) ξ ^ 2 =
      ∫⁻ x, ‖w x‖ₑ ^ 2 := by
  simp only [ts_tr_magnitude h1 h0]
  refine (lintegral_neg_eq_self (fun ξ => ‖𝓕 (fun x => (w x : ℂ)) ξ‖ₑ ^ 2)).trans
    ((ts_tr_plancherel (u := fun x => (w x : ℂ)) h1.ofReal h2).trans (lintegral_congr fun x => ?_))
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

private lemma ts_tr_character (t : ℝ) :
    ‖((Real.fourierChar t : Circle) : ℂ) - 1‖ₑ ^ 2 =
      ENNReal.ofReal (4 * Real.sin (Real.pi * t) ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.fourierChar_apply, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring]
  congr 1
  ring

/-- Plancherel for the increment of a density in a fixed direction. -/
private lemma ts_tr_shift (h1 : Integrable w) (h0 : ∀ x, 0 ≤ w x)
    (h2 : MemLp (fun x => (w x : ℂ)) 2) (y : E N) :
    ∫⁻ ξ, ENNReal.ofReal (4 * Real.sin (Real.pi * inner ℝ y ξ) ^ 2) *
        magnitude (volume.withDensity (fun x => ENNReal.ofReal (w x))) ξ ^ 2 =
      ∫⁻ x, ‖w (x+y) - w x‖ₑ ^ 2 := by
  let u : E N → ℂ := fun x => (w x : ℂ)
  have hu1 : Integrable u := h1.ofReal
  have hs1 : Integrable (u ∘ fun x => x + y) := hu1.comp_add_right y
  have hs2 : MemLp (u ∘ fun x => x + y) 2 :=
    h2.comp_measurePreserving (measurePreserving_add_right volume y)
  have hD (ξ : E N) : 𝓕 ((u ∘ fun x => x + y) - u) ξ =
      (((Real.fourierChar (inner ℝ y ξ) : Circle) : ℂ) - 1) * 𝓕 u ξ := by
    have e1 : 𝓕 ((u ∘ fun x => x + y) - u) ξ = 𝓕 (u ∘ fun x => x + y) ξ - 𝓕 u ξ := by
      simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
      exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hs1)
        ((Real.fourierIntegral_convergent_iff ξ).mpr hu1)
    have e2 : 𝓕 (u ∘ fun x => x + y) ξ = Real.fourierChar (inner ℝ y ξ) • 𝓕 u ξ :=
      congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
        (innerₗ (E N)) u y) ξ
    rw [e1, e2, Circle.smul_def, smul_eq_mul]
    ring
  calc _ = ∫⁻ ξ, ‖𝓕 ((u ∘ fun x => x + y) - u) ξ‖ₑ ^ 2 := by
        rw [← lintegral_neg_eq_self (fun ξ => ‖𝓕 ((u ∘ fun x => x + y) - u) ξ‖ₑ ^ 2)]
        refine lintegral_congr fun ξ => ?_
        rw [hD, eNorm_mul, mul_pow, ts_tr_character, ts_tr_magnitude h1 h0, inner_neg_right,
          mul_neg, Real.sin_neg, neg_sq]
    _ = ∫⁻ x, ‖((u ∘ fun x => x + y) - u) x‖ₑ ^ 2 :=
        ts_tr_plancherel (hs1.sub hu1) (hs2.sub h2)
    _ = _ := by
        refine lintegral_congr fun x => ?_
        simp only [Pi.sub_apply, Function.comp_apply, u]
        rw [← Complex.ofReal_sub, ← ofReal_norm, ← ofReal_norm, Complex.norm_real]

end Shift

/-! ### The multiplier of the coordinate shifts -/

private def ts_tr_step (i : ℕ) : ℝ := (2 * 2^i)⁻¹

private def ts_tr_mult (i : ℕ) (ξ : E N) : ℝ :=
  ∑ j, 4 * Real.sin (Real.pi * inner ℝ (EuclideanSpace.single j (ts_tr_step i)) ξ) ^ 2

private lemma ts_tr_inner (j : Fin N) (t : ℝ) (ξ : E N) :
    inner ℝ (EuclideanSpace.single j t) ξ = t * ξ j := by
  rw [EuclideanSpace.inner_single_left]
  rfl

private lemma ts_tr_sum_sq (c : ℝ) (ξ : E N) : ∑ j, c * (ξ j) ^ 2 = c * ‖ξ‖ ^ 2 := by
  rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (sq_abs _).symm

private lemma ts_tr_mult_lower {i : ℕ} (hi : 1 ≤ i) {ξ : E N} (hξ : ξ ∈ shell N i) :
    1 ≤ ts_tr_mult i ξ := by
  have hlow : (2:ℝ)^(i-1) < ‖ξ‖ := hξ.2.resolve_left (by omega)
  have hpow : (2:ℝ)^i = 2 * 2^(i-1) := by
    rw [← pow_succ']; congr 1; omega
  have hp : (0:ℝ) < 2^(i-1) := by positivity
  have hs : 0 < ts_tr_step i := by unfold ts_tr_step; positivity
  have hs2 : ts_tr_step i * 2^i = 1/2 := by unfold ts_tr_step; field_simp
  have hs4 : 1 ≤ 4 * ts_tr_step i * ‖ξ‖ := by
    calc (1:ℝ) = 4 * ts_tr_step i * 2^(i-1) := by
          have := hs2; rw [hpow] at this; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow.le (by positivity)
  calc (1:ℝ) ≤ (4 * ts_tr_step i * ‖ξ‖)^2 := one_le_pow₀ hs4
    _ = ∑ j, (16 * ts_tr_step i ^ 2) * (ξ j)^2 := by rw [ts_tr_sum_sq]; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ts_tr_inner]
      have hj : |ts_tr_step i * ξ j| ≤ 1/2 := by
        rw [abs_mul, abs_of_pos hs, ← hs2]
        exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le ξ j).trans hξ.1) hs.le
      have hsin := Real.mul_abs_le_abs_sin (x := Real.pi * (ts_tr_step i * ξ j)) (by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        calc _ ≤ Real.pi * (1/2) := mul_le_mul_of_nonneg_left hj Real.pi_pos.le
          _ = _ := by ring)
      rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc,
        div_mul_cancel₀ _ Real.pi_pos.ne'] at hsin
      have hsq := pow_le_pow_left₀ (by positivity) hsin 2
      rw [mul_pow, sq_abs, sq_abs] at hsq
      nlinarith

private lemma ts_tr_power (l i : ℕ) :
    (2:ℝ)^(2*((l:ℝ)-i)) = (2^l)^2 / (2^i)^2 := by
  rw [show 2*((l:ℝ)-i) = ((l*2:ℕ):ℝ) - ((i*2:ℕ):ℝ) by push_cast; ring,
    Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, pow_mul, pow_mul]

private lemma ts_tr_mult_upper {i l : ℕ} {ξ : E N} (hξ : ξ ∈ shell N l) :
    ts_tr_mult i ξ ≤ (4*N+10) * min 1 ((2:ℝ)^(2*((l:ℝ)-i))) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · calc ts_tr_mult i ξ ≤ ∑ _j : Fin N, (4:ℝ) := Finset.sum_le_sum fun j _ => by
          nlinarith [Real.sin_sq_le_one (Real.pi * inner ℝ (EuclideanSpace.single j (ts_tr_step i)) ξ)]
      _ = N * 4 := by simp
      _ ≤ _ := by linarith
  · rw [ts_tr_power]
    have hs : 0 < ts_tr_step i := by unfold ts_tr_step; positivity
    have hpi : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hn : ‖ξ‖^2 ≤ (2^l)^2 := pow_le_pow_left₀ (norm_nonneg _) hξ.1 2
    calc ts_tr_mult i ξ ≤ ∑ j, (4 * Real.pi^2 * ts_tr_step i ^ 2) * (ξ j)^2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [ts_tr_inner]
          have h := Real.abs_sin_le_abs (x := Real.pi * (ts_tr_step i * ξ j))
          have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs, sq_abs] at h'
          calc _ ≤ 4 * (Real.pi * (ts_tr_step i * ξ j))^2 := by linarith
            _ = _ := by ring
      _ = (4 * Real.pi^2 * ts_tr_step i ^ 2) * ‖ξ‖^2 := ts_tr_sum_sq _ _
      _ ≤ (4 * Real.pi^2 * ts_tr_step i ^ 2) * (2^l)^2 :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ = Real.pi^2 * ((2^l)^2 / (2^i)^2) := by unfold ts_tr_step; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
          (by positivity)

private lemma ts_tr_measurable_magnitude (ρ : Measure (E N)) [IsFiniteMeasure ρ] :
    Measurable (magnitude ρ) := by
  have hchar : Continuous (charFun ρ) := continuous_charFun
  exact (hchar.comp (continuous_const_smul _)).norm.measurable.ennreal_ofReal

/-- The total cost of the coordinate shifts, on the side of the frequencies. -/
private lemma ts_tr_mult_integral {w : E N → ℝ} (h1 : Integrable w) (h0 : ∀ x, 0 ≤ w x)
    (h2 : MemLp (fun x => (w x : ℂ)) 2) (i : ℕ) :
    ∫⁻ ξ, ENNReal.ofReal (ts_tr_mult i ξ) *
        magnitude (volume.withDensity (fun x => ENNReal.ofReal (w x))) ξ ^ 2 =
      ∑ j : Fin N, ∫⁻ x, ‖w (x + EuclideanSpace.single j (ts_tr_step i)) - w x‖ₑ ^ 2 := by
  have hfin : IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (w x))) :=
    isFiniteMeasure_withDensity_ofReal h1.2
  have hm := ts_tr_measurable_magnitude (volume.withDensity (fun x => ENNReal.ofReal (w x)))
  simp only [← ts_tr_shift h1 h0 h2]
  rw [← lintegral_finsetSum]
  · refine lintegral_congr fun ξ => ?_
    rw [ts_tr_mult, ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), Finset.sum_mul]
  · intro j _
    refine Measurable.mul ?_ (hm.pow_const 2)
    exact (by fun_prop : Continuous fun ξ : E N => 4 * Real.sin (Real.pi *
      inner ℝ (EuclideanSpace.single j (ts_tr_step i)) ξ) ^ 2).measurable.ennreal_ofReal

/-- The comparison of two densities, the first with the smaller values and increments. -/
private lemma ts_tr_compare {w f : E N → ℝ} (hw1 : Integrable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw2 : MemLp (fun x => (w x : ℂ)) 2) (hf1 : Integrable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf2 : MemLp (fun x => (f x : ℂ)) 2) (hle : ∀ x, w x ≤ f x)
    (hinc : ∀ x y, |w y - w x| ≤ |f y - f x|) (i : ℕ) :
    freqSquare (volume.withDensity (fun x => ENNReal.ofReal (w x))) i ≤
      ENNReal.ofReal (4*N+10) * ∑' l : ℕ, ENNReal.ofReal (min 1 ((2:ℝ)^(2*((l:ℝ)-i)))) *
        freqSquare (volume.withDensity (fun x => ENNReal.ofReal (f x))) l := by
  set μ := volume.withDensity (fun x => ENNReal.ofReal (w x)) with hμ
  set ν := volume.withDensity (fun x => ENNReal.ofReal (f x)) with hν
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hone (l : ℕ) : min 1 ((2:ℝ)^(2*((l:ℝ)-(0:ℕ)))) = 1 :=
      min_eq_left (Real.one_le_rpow (by norm_num) (by simp))
    simp only [hone, ENNReal.ofReal_one, one_mul]
    calc freqSquare μ 0 ≤ ∫⁻ ξ, magnitude μ ξ ^ 2 := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x, ‖w x‖ₑ ^ 2 := ts_tr_energy hw1 hw0 hw2
      _ ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 := by
          refine lintegral_mono fun x => pow_le_pow_left ?_ 2
          rw [Real.eNorm_of_nonneg (hw0 x), Real.eNorm_of_nonneg (hf0 x)]
          exact ENNReal.ofReal_le_ofReal (hle x)
      _ = ∫⁻ ξ, magnitude ν ξ ^ 2 := (ts_tr_energy hf1 hf0 hf2).symm
      _ = ∑' l, freqSquare ν l := ts_tr_sum_shells _
      _ ≤ _ := le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (by
          linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]))
  · calc freqSquare μ i ≤ ∫⁻ ξ in shell N i, ENNReal.ofReal (ts_tr_mult i ξ) *
            magnitude μ ξ ^ 2 :=
          setLIntegral_mono' (ts_tr_measurable_shell N i) fun ξ hξ =>
            le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (ts_tr_mult_lower hi hξ))
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (ts_tr_mult i ξ) * magnitude μ ξ ^ 2 :=
          setLIntegral_le_lintegral _ _
      _ = ∑ j : Fin N, ∫⁻ x, ‖w (x + EuclideanSpace.single j (ts_tr_step i)) - w x‖ₑ ^ 2 :=
          ts_tr_mult_integral hw1 hw0 hw2 i
      _ ≤ ∑ j : Fin N, ∫⁻ x, ‖f (x + EuclideanSpace.single j (ts_tr_step i)) - f x‖ₑ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => lintegral_mono fun x => pow_le_pow_left ?_ 2
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hinc _ _)
      _ = ∫⁻ ξ, ENNReal.ofReal (ts_tr_mult i ξ) * magnitude ν ξ ^ 2 :=
          (ts_tr_mult_integral hf1 hf0 hf2 i).symm
      _ = ∑' l, ∫⁻ ξ in shell N l, ENNReal.ofReal (ts_tr_mult i ξ) * magnitude ν ξ ^ 2 :=
          ts_tr_sum_shells _
      _ ≤ ∑' l : ℕ, ENNReal.ofReal (4*N+10) *
            (ENNReal.ofReal (min 1 ((2:ℝ)^(2*((l:ℝ)-i)))) * freqSquare ν l) := by
          refine ENNReal.tsum_le_tsum fun l => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), freqSquare,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' (ts_tr_measurable_shell N l) fun ξ hξ => ?_
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (ts_tr_mult_upper hξ)) _
      _ = _ := ENNReal.tsum_mul_left

/-- A finite measure with square integrable transform has a density. Truncate the density at any
height. On the i-th annulus the Fourier square of the result is at most a constant times a
weighted sum over all annuli of the Fourier squares of the measure. The constant depends only on
the dimension. -/
theorem truncate_square (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (ρ : Measure (E N)) [IsFiniteMeasure ρ],
    (∑' i, freqSquare ρ i) ≠ ∞ → ρ ≪ volume ∧ ∀ r i : ℕ,
      freqSquare (volume.withDensity (fun x => min (ρ.rnDeriv volume x) r)) i ≤
        ENNReal.ofReal C * ∑' l : ℕ, ENNReal.ofReal (min 1 ((2:ℝ)^(2*((l:ℝ)-i)))) * freqSquare ρ l := by
  refine ⟨4*N+10, by positivity, fun ρ _ hS => ?_⟩
  obtain ⟨hac, hf2⟩ := ts_tr_density ρ hS
  refine ⟨hac, fun r i => ?_⟩
  let f : E N → ℝ := fun x => (ρ.rnDeriv volume x).toReal
  let w : E N → ℝ := fun x => min (f x) r
  have hfm : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hwm : Measurable w := hfm.min measurable_const
  have hf0 (x : E N) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hw0 (x : E N) : 0 ≤ w x := le_min (hf0 x) (Nat.cast_nonneg r)
  have hle (x : E N) : w x ≤ f x := min_le_left _ _
  have hf1 : Integrable f := Measure.integrable_toReal_rnDeriv
  have hw1 : Integrable w := hf1.mono' hwm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hw0 x)]
    exact hle x)
  have hw2 : MemLp (fun x => (w x : ℂ)) 2 :=
    hf2.mono (Complex.measurable_ofReal.comp hwm).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hw0 x),
        Real.norm_of_nonneg (hf0 x)]
      exact hle x)
  have hinc (x y : E N) : |w y - w x| ≤ |f y - f x| := by
    have h := abs_min_sub_min_le_max (f y) (r:ℝ) (f x) r
    simpa using h
  have hν : volume.withDensity (fun x => ENNReal.ofReal (f x)) = ρ := by
    refine Eq.trans (withDensity_congr_ae ?_) (Measure.withDensity_rnDeriv_eq _ _ hac)
    filter_upwards [ρ.rnDeriv_lt_top volume] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hμ : volume.withDensity (fun x => ENNReal.ofReal (w x)) =
      volume.withDensity (fun x => min (ρ.rnDeriv volume x) r) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ρ.rnDeriv_lt_top volume] with x hx
    change ENNReal.ofReal (min (f x) r) = _
    rw [ENNReal.ofReal_min, ENNReal.ofReal_toReal hx.ne, ENNReal.ofReal_natCast]
  have h := ts_tr_compare hw1 hw0 hw2 hf1 hf0 hf2 hle hinc i
  rwa [hν, hμ] at h

end NullSections
