-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Sec4Iterate

/-!
# Section 4: Stopping by projection and proof of Theorem 4.1 (`Sec4Stop`)

Combines `Sec4Setup`, `Sec4Iterate` (`sec4_universal_comparison`), `FractionalSelectionInputs`,
`StoppingProjectionInputs`, and `FractionalTraceInputs.zero_trace_contradiction` to prove both
parts of Theorem 4.1:
- `theorem_4_1_ae_proved`
- `theorem_4_1_exceptional_proved`
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

private lemma ae_of_measure_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ ≤ ν) {p : α → Prop} (hp : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂μ, p x :=
  ae_iff.mpr (le_antisymm ((h _).trans (ae_iff.mp hp).le) zero_le)

private lemma bind_le_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ μ₂ : Measure α} (h : μ₁ ≤ μ₂) (κ : ProbabilityTheory.Kernel α β) :
    μ₁.bind κ ≤ μ₂.bind κ :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply hs κ.aemeasurable]
    exact lintegral_mono' h le_rfl

private lemma jointSpatialMeasure_le_left {k m : ℕ} {ξ₁ ξ₂ : Measure (Mat k m)}
    (h : ξ₁ ≤ ξ₂) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] :
    jointSpatialMeasure ξ₁ σ ≤ jointSpatialMeasure ξ₂ σ :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [jointSpatialMeasure_apply ξ₁ σ hs, jointSpatialMeasure_apply ξ₂ σ hs]
    exact lintegral_mono' h le_rfl

/-- Helper: if every spatial `2⁻ʲ`-cube for `j ≥ J₀` has `μ`-mass `≤ (2⁻ʲ)^D` and `μ` is finite,
then `AllScaleBallBound μ D C` for some `C ≥ 0`. -/
private theorem allScaleBallBound_of_eventually_spatialCube_bound {k m : ℕ}
    (μ : Measure (Z k m)) [IsFiniteMeasure μ] {D : ℝ} (hD : 0 ≤ D) (J₀ : ℕ)
    (hcube : ∀ j ≥ J₀, ∀ q, μ (spatialCube j q) ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ D)) :
    ∃ C ≥ 0, AllScaleBallBound μ D C := by
  obtain ⟨C_ball, hCball_pos, hball⟩ := ballBound_of_spatialCube_bound (k := k) (m := m)
  set M_tot : ℝ := (μ Set.univ).toReal
  have hM_nn : 0 ≤ M_tot := ENNReal.toReal_nonneg
  set C : ℝ := max (C_ball * (2 : ℝ) ^ D) (M_tot * ((2 : ℝ) ^ (J₀ + 1)) ^ D)
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun t ht0 ht1 x ↦ ?_⟩
  -- Pick j = Nat.floor (-Real.logb 2 t), so 2^{-(j+1)} < t ≤ 2^{-j}.
  have hlog_nn : 0 ≤ -Real.logb 2 t := by
    have h1 : Real.logb 2 t ≤ 0 := by
      calc Real.logb 2 t ≤ Real.logb 2 1 := Real.logb_le_logb_of_le (by norm_num) ht0 ht1
        _ = 0 := Real.logb_one
    linarith
  let j : ℕ := ⌊-Real.logb 2 t⌋₊
  have ht_le : t ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
    have hfl : (j : ℝ) ≤ -Real.logb 2 t := Nat.floor_le hlog_nn
    have ht_eq : t = (2 : ℝ) ^ (Real.logb 2 t) := (Real.rpow_logb (by norm_num) (by norm_num) ht0).symm
    conv_lhs => rw [ht_eq]
    rw [← Real.rpow_intCast (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h2j_le_2t : (2 : ℝ) ^ (-(j : ℤ)) ≤ 2 * t := by
    have hfl : -Real.logb 2 t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have ht_eq : 2 * t = (2 : ℝ) ^ (Real.logb 2 t + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) ht0, mul_comm]
    rw [ht_eq, ← Real.rpow_intCast (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  by_cases hj : J₀ ≤ j
  · calc μ (Metric.closedBall x t)
        ≤ μ (Metric.closedBall x ((2 : ℝ) ^ (-(j : ℤ)))) := measure_mono (Metric.closedBall_subset_closedBall ht_le)
      _ ≤ ENNReal.ofReal (C_ball * ((2 : ℝ) ^ (-(j : ℤ))) ^ D) :=
          hball j μ (((2 : ℝ) ^ (-(j : ℤ))) ^ D) (by positivity) (hcube j hj) x
      _ ≤ ENNReal.ofReal (C * t ^ D) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : ((2 : ℝ) ^ (-(j : ℤ))) ^ D ≤ (2 : ℝ) ^ D * t ^ D := by
            calc ((2 : ℝ) ^ (-(j : ℤ))) ^ D ≤ (2 * t) ^ D := Real.rpow_le_rpow (by positivity) h2j_le_2t hD
              _ = (2 : ℝ) ^ D * t ^ D := Real.mul_rpow (by norm_num) ht0.le
          have hC1 : C_ball * (2 : ℝ) ^ D ≤ C := le_max_left _ _
          calc C_ball * ((2 : ℝ) ^ (-(j : ℤ))) ^ D
              ≤ C_ball * ((2 : ℝ) ^ D * t ^ D) := by gcongr
            _ = (C_ball * (2 : ℝ) ^ D) * t ^ D := by ring
            _ ≤ C * t ^ D := by gcongr
  · push Not at hj
    have ht_ge : ((2 : ℝ) ^ (J₀ + 1))⁻¹ ≤ t := by
      have h1 : (2 : ℝ) ^ (-(j : ℤ)) ≥ ((2 : ℝ) ^ J₀)⁻¹ := by
        rw [zpow_neg, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hj.le)
      have h2 : ((2 : ℝ) ^ (J₀ + 1))⁻¹ = ((2 : ℝ) ^ J₀)⁻¹ / 2 := by rw [pow_succ]; field_simp
      linarith
    have hpow1 : 1 ≤ ((2 : ℝ) ^ (J₀ + 1)) ^ D * t ^ D := by
      have h1 : 1 ≤ ((2 : ℝ) ^ (J₀ + 1) * t) ^ D := by
        refine Real.one_le_rpow ?_ hD
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (J₀ + 1) := by positivity
        have := mul_le_mul_of_nonneg_left ht_ge hpos.le
        rwa [mul_inv_cancel₀ hpos.ne'] at this
      rwa [Real.mul_rpow (by positivity) ht0.le] at h1
    calc μ (Metric.closedBall x t) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal M_tot := (ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)).symm
      _ ≤ ENNReal.ofReal (C * t ^ D) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hC2 : M_tot * ((2 : ℝ) ^ (J₀ + 1)) ^ D ≤ C := le_max_right _ _
          calc M_tot = M_tot * 1 := (mul_one _).symm
            _ ≤ M_tot * (((2 : ℝ) ^ (J₀ + 1)) ^ D * t ^ D) := mul_le_mul_of_nonneg_left hpow1 hM_nn
            _ = (M_tot * ((2 : ℝ) ^ (J₀ + 1)) ^ D) * t ^ D := by ring
            _ ≤ C * t ^ D := by gcongr

/-- Helper: if every output `2⁻ʲ`-cube for `j ≥ J₀` has `ν`-mass `≤ (2⁻ʲ)^B` and `ν univ ≤ M_ν`,
then `AllScaleBallBound ν B C` with `C` depending ONLY on `m, B, J₀, M_ν` (works for all `B : ℝ`). -/
private theorem allScaleBallBound_of_eventually_outputCube_bound {m : ℕ}
    (M_ν : ℝ) (hM_nn : 0 ≤ M_ν) (B : ℝ) (J₀ : ℕ) :
    ∃ C ≥ 0, ∀ (ν : Measure (E m)), ν Set.univ ≤ ENNReal.ofReal M_ν →
      (∀ j ≥ J₀, ∀ q, ν (outputCube j q) ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ B)) →
      AllScaleBallBound ν B C := by
  by_cases hB : 0 ≤ B
  · obtain ⟨C_ball, hCball_pos, hball⟩ := ballBound_of_outputCube_bound (m := m)
    set C : ℝ := max (C_ball * (2 : ℝ) ^ B) (M_ν * ((2 : ℝ) ^ (J₀ + 1)) ^ B)
    refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun ν hν_mass hcube t ht0 ht1 u ↦ ?_⟩
    have hlog_nn : 0 ≤ -Real.logb 2 t := by
      have h1 : Real.logb 2 t ≤ 0 := by
        calc Real.logb 2 t ≤ Real.logb 2 1 := Real.logb_le_logb_of_le (by norm_num) ht0 ht1
          _ = 0 := Real.logb_one
      linarith
    let j : ℕ := ⌊-Real.logb 2 t⌋₊
    have ht_le : t ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
      have hfl : (j : ℝ) ≤ -Real.logb 2 t := Nat.floor_le hlog_nn
      have ht_eq : t = (2 : ℝ) ^ (Real.logb 2 t) := (Real.rpow_logb (by norm_num) (by norm_num) ht0).symm
      conv_lhs => rw [ht_eq]
      rw [← Real.rpow_intCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have h2j_le_2t : (2 : ℝ) ^ (-(j : ℤ)) ≤ 2 * t := by
      have hfl : -Real.logb 2 t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have ht_eq : 2 * t = (2 : ℝ) ^ (Real.logb 2 t + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) ht0, mul_comm]
      rw [ht_eq, ← Real.rpow_intCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    by_cases hj : J₀ ≤ j
    · calc ν (Metric.closedBall u t)
          ≤ ν (Metric.closedBall u ((2 : ℝ) ^ (-(j : ℤ)))) := measure_mono (Metric.closedBall_subset_closedBall ht_le)
        _ ≤ ENNReal.ofReal (C_ball * ((2 : ℝ) ^ (-(j : ℤ))) ^ B) :=
            hball j ν (((2 : ℝ) ^ (-(j : ℤ))) ^ B) (by positivity) (hcube j hj) u
        _ ≤ ENNReal.ofReal (C * t ^ B) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow : ((2 : ℝ) ^ (-(j : ℤ))) ^ B ≤ (2 : ℝ) ^ B * t ^ B := by
              calc ((2 : ℝ) ^ (-(j : ℤ))) ^ B ≤ (2 * t) ^ B := Real.rpow_le_rpow (by positivity) h2j_le_2t hB
                _ = (2 : ℝ) ^ B * t ^ B := Real.mul_rpow (by norm_num) ht0.le
            have hC1 : C_ball * (2 : ℝ) ^ B ≤ C := le_max_left _ _
            calc C_ball * ((2 : ℝ) ^ (-(j : ℤ))) ^ B
                ≤ C_ball * ((2 : ℝ) ^ B * t ^ B) := by gcongr
              _ = (C_ball * (2 : ℝ) ^ B) * t ^ B := by ring
              _ ≤ C * t ^ B := by gcongr
    · push Not at hj
      have ht_ge : ((2 : ℝ) ^ (J₀ + 1))⁻¹ ≤ t := by
        have h1 : (2 : ℝ) ^ (-(j : ℤ)) ≥ ((2 : ℝ) ^ J₀)⁻¹ := by
          rw [zpow_neg, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hj.le)
        have h2 : ((2 : ℝ) ^ (J₀ + 1))⁻¹ = ((2 : ℝ) ^ J₀)⁻¹ / 2 := by rw [pow_succ]; field_simp
        linarith
      have hpow1 : 1 ≤ ((2 : ℝ) ^ (J₀ + 1)) ^ B * t ^ B := by
        have h1 : 1 ≤ ((2 : ℝ) ^ (J₀ + 1) * t) ^ B := by
          refine Real.one_le_rpow ?_ hB
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (J₀ + 1) := by positivity
          have := mul_le_mul_of_nonneg_left ht_ge hpos.le
          rwa [mul_inv_cancel₀ hpos.ne'] at this
        rwa [Real.mul_rpow (by positivity) ht0.le] at h1
      calc ν (Metric.closedBall u t) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
        _ ≤ ENNReal.ofReal M_ν := hν_mass
        _ ≤ ENNReal.ofReal (C * t ^ B) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hC2 : M_ν * ((2 : ℝ) ^ (J₀ + 1)) ^ B ≤ C := le_max_right _ _
            calc M_ν = M_ν * 1 := (mul_one _).symm
              _ ≤ M_ν * (((2 : ℝ) ^ (J₀ + 1)) ^ B * t ^ B) := mul_le_mul_of_nonneg_left hpow1 hM_nn
              _ = (M_ν * ((2 : ℝ) ^ (J₀ + 1)) ^ B) * t ^ B := by ring
              _ ≤ C * t ^ B := by gcongr
  · push Not at hB
    refine ⟨M_ν, hM_nn, fun ν hν_mass _ t ht0 ht1 u ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ t ^ B := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 hB.le
    calc ν (Metric.closedBall u t) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      _ ≤ ENNReal.ofReal M_ν := hν_mass
      _ ≤ ENNReal.ofReal (M_ν * t ^ B) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Core stopping-by-projection contradiction given `Sec4ChartCtx` and `hStop` + `hSel`:
intersects the Borel supersets from `sec4_universal_comparison` over `(M, j_r)`, selects one
family on the intersection, deduces ball exponents `D' = s + x_*`, `B' = s + m - d_+ + x_*`
via dyadic summation, applies `hStop.zero_trace_high_dim` or `hStop.zero_trace_projection`,
and contradicts positive mass via `hTr.zero_trace_contradiction`. -/
theorem sec4_stopping_contradiction {m k : ℕ} (ctx : Sec4ChartCtx m k)
    (hStop : StoppingProjectionInputs k m ctx.part ctx.hTr)
    (hselect : ∀ U : Set (Mat k m × Z k m), MeasurableSet U → ctx.R_fixed ⊆ U →
      ∃ (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
        (_ : ProbabilityTheory.IsSFiniteKernel σ) (C_ξ C_σ C_μ C_ν : ℝ),
        0 < jointSpatialMeasure ξ σ univ ∧ jointSpatialMeasure ξ σ univ < ⊤ ∧
        jointSpatialMeasure ξ σ Uᶜ = 0 ∧
        ξ (matBox k m ctx.B_chart)ᶜ = 0 ∧
        AllScaleBallBound ξ ((m * k : ℝ) - ctx.θ) C_ξ ∧
        (0 < ctx.θ → FiniteEnergy ξ ((m * k : ℝ) - ctx.θ)) ∧
        (∀ᵐ A ∂ξ, σ A ctx.K'ᶜ = 0 ∧ AllScaleBallBound (σ A) ctx.s C_σ) ∧
        AllScaleBallBound (ξ.bind σ) ctx.s C_μ ∧
        (∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) (ctx.s + (m : ℝ) - ctx.d_plus) C_ν)) :
    False := by
  -- Step 1: Collect universal comparison Borel supersets U_M(j_r) for all M ≥ 1 and j_r ≥ j_min M.
  have huniv : ∀ M : ℕ, 1 ≤ M → ∃ j_r_min : ℕ, ∀ j_r ≥ j_r_min,
      ∃ U : Set (Mat k m × Z k m),
        MeasurableSet U ∧ ctx.R_fixed ⊆ U ∧ U ⊆ ctx.Z_borel ∧
        ∀ fam : ctx.FamilyWithBound M U,
          jointSpatialMeasure fam.ξ fam.σ (ctx.badProdEvent M fam j_r) <
            ENNReal.ofReal (((2 : ℝ) ^ (-(j_r : ℤ))) ^ ctx.η) :=
    fun M hM ↦ ctx.sec4_universal_comparison M hM
  choose j_min hj_min using huniv
  have hU_exists : ∀ (M : ℕ) (hM : 1 ≤ M) (j_r : ℕ), j_min M hM ≤ j_r →
      ∃ U : Set (Mat k m × Z k m),
        MeasurableSet U ∧ ctx.R_fixed ⊆ U ∧ U ⊆ ctx.Z_borel ∧
        ∀ fam : ctx.FamilyWithBound M U,
          jointSpatialMeasure fam.ξ fam.σ (ctx.badProdEvent M fam j_r) <
            ENNReal.ofReal (((2 : ℝ) ^ (-(j_r : ℤ))) ^ ctx.η) :=
    fun M hM j_r hj ↦ hj_min M hM j_r hj
  choose U_Mj hU_meas hU_R hU_Z hU_bad using hU_exists
  let U_all : Set (Mat k m × Z k m) :=
    ⋂ (M : ℕ) (hM : 1 ≤ M) (j_r : ℕ) (hj : j_min M hM ≤ j_r), U_Mj M hM j_r hj
  have hUall_meas : MeasurableSet U_all :=
    MeasurableSet.iInter fun M ↦ MeasurableSet.iInter fun hM ↦
      MeasurableSet.iInter fun j_r ↦ MeasurableSet.iInter fun hj ↦ hU_meas M hM j_r hj
  have hUall_R : ctx.R_fixed ⊆ U_all :=
    Set.subset_iInter fun M ↦ Set.subset_iInter fun hM ↦
      Set.subset_iInter fun j_r ↦ Set.subset_iInter fun hj ↦ hU_R M hM j_r hj
  have hUall_Z : U_all ⊆ ctx.Z_borel :=
    (Set.iInter_subset_of_subset 1 (Set.iInter_subset_of_subset le_rfl
      (Set.iInter_subset_of_subset (j_min 1 le_rfl) (Set.iInter_subset_of_subset le_rfl Subset.rfl)))).trans
      (hU_Z 1 le_rfl (j_min 1 le_rfl) le_rfl)
  -- Step 2: Select one family (ξ₀, σ₀) on U_all.
  obtain ⟨ξ₀, σ₀, hσ₀_sf, C_ξ, C_σ, C_μ, C_ν, hΓ₀_pos, hΓ₀_fin, hΓ₀_U, hξ₀_supp, hξ₀_ball,
      hξ₀_en, hσ₀_supp, hμ₀_ball, hν₀_ball⟩ :=
    hselect U_all hUall_meas hUall_R
  haveI : ProbabilityTheory.IsSFiniteKernel σ₀ := hσ₀_sf
  -- Establish finiteness of ξ₀ on matBox k m ctx.B_chart.
  have hbox_compact : IsCompact (matBox k m ctx.B_chart) := by
    have heq : matBox k m ctx.B_chart = Set.pi Set.univ fun _ : Fin m ↦
        Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-ctx.B_chart) ctx.B_chart := by
      ext A; constructor
      · intro hA i _ j _; exact abs_le.mp (hA i j)
      · intro hA i j; exact abs_le.mpr (hA i (Set.mem_univ i) j (Set.mem_univ j))
    rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hξ₀_fin : IsFiniteMeasure ξ₀ := by
    obtain ⟨S, hS_cov⟩ := hbox_compact.elim_finite_subcover
      (fun A : Mat k m ↦ Metric.ball A 1) (fun _ ↦ Metric.isOpen_ball)
      (fun A _ ↦ Set.mem_iUnion.mpr ⟨A, Metric.mem_ball_self zero_lt_one⟩)
    refine ⟨?_⟩
    have huniv_ξ : ξ₀ Set.univ = ξ₀ (matBox k m ctx.B_chart) := by
      have h1 := measure_add_measure_compl hbox_compact.measurableSet (μ := ξ₀)
      rw [hξ₀_supp, add_zero] at h1; exact h1.symm
    rw [huniv_ξ]
    have hle : ξ₀ (matBox k m ctx.B_chart) ≤ ∑ A ∈ S, ξ₀ (Metric.closedBall A 1) :=
      (measure_mono (hS_cov.trans (Set.iUnion₂_mono fun A _ ↦ Metric.ball_subset_closedBall))).trans
        (measure_biUnion_finset_le _ _)
    exact lt_of_le_of_lt hle (ENNReal.sum_lt_top.mpr fun A _ ↦
      lt_of_le_of_lt (hξ₀_ball 1 zero_lt_one le_rfl A) ENNReal.ofReal_lt_top)
  -- Restrict ξ₀ to {A | σ₀ A univ ≤ L} for some L : ℕ preserving positive jointSpatialMeasure mass!
  have hσ₀_fin_ae : ∀ᵐ A ∂ξ₀, σ₀ A Set.univ < ⊤ := by
    have hint : ∫⁻ A, σ₀ A Set.univ ∂ξ₀ < ⊤ := by
      have heq : ∫⁻ A, σ₀ A Set.univ ∂ξ₀ = jointSpatialMeasure ξ₀ σ₀ Set.univ := by
        rw [jointSpatialMeasure_apply ξ₀ σ₀ MeasurableSet.univ]; rfl
      rw [heq]; exact hΓ₀_fin
    exact ae_lt_top (σ₀.measurable_coe MeasurableSet.univ) hint.ne
  have hex_L : ∃ L : ℕ, 0 < jointSpatialMeasure (ξ₀.restrict {A | σ₀ A Set.univ ≤ ENNReal.ofReal (L : ℝ)}) σ₀ Set.univ := by
    by_contra h0
    push Not at h0
    have hzero_all : ∀ L : ℕ, ∫⁻ A in {A | σ₀ A Set.univ ≤ ENNReal.ofReal (L : ℝ)}, σ₀ A Set.univ ∂ξ₀ = 0 := by
      intro L
      have hL0 := le_antisymm (h0 L) (zero_le)
      rw [jointSpatialMeasure_apply _ σ₀ MeasurableSet.univ] at hL0
      exact hL0
    have hunion : ⋃ L : ℕ, {A | σ₀ A Set.univ ≤ ENNReal.ofReal (L : ℝ)} = {A | σ₀ A Set.univ < ⊤} := by
      ext A
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨L, hL⟩; exact lt_of_le_of_lt hL ENNReal.ofReal_lt_top
      · intro hlt
        refine ⟨Nat.ceil (σ₀ A Set.univ).toReal, ?_⟩
        conv_lhs => rw [← ENNReal.ofReal_toReal hlt.ne]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    have hΓ₀_eq0 : jointSpatialMeasure ξ₀ σ₀ Set.univ = 0 := by
      rw [jointSpatialMeasure_apply ξ₀ σ₀ MeasurableSet.univ]
      have h1 : ∀ᵐ A ∂ξ₀, σ₀ A Set.univ = 0 := by
        have hall : ∀ L : ℕ, ∀ᵐ A ∂(ξ₀.restrict {A | σ₀ A Set.univ ≤ ENNReal.ofReal (L : ℝ)}), σ₀ A Set.univ = 0 :=
          fun L ↦ (lintegral_eq_zero_iff (σ₀.measurable_coe MeasurableSet.univ)).mp (hzero_all L)
        have hae_L : ∀ L : ℕ, ∀ᵐ A ∂ξ₀, A ∈ {A | σ₀ A Set.univ ≤ ENNReal.ofReal (L : ℝ)} → σ₀ A Set.univ = 0 :=
          fun L ↦ (ae_restrict_iff' (measurableSet_le (σ₀.measurable_coe MeasurableSet.univ) measurable_const)).mp (hall L)
        filter_upwards [hσ₀_fin_ae, ae_all_iff.mpr hae_L] with A hfinA hA_L
        have hmem : A ∈ ⋃ L : ℕ, {A | σ₀ A Set.univ ≤ ENNReal.ofReal (L : ℝ)} := by
          rw [hunion]; exact hfinA
        obtain ⟨L, hLA⟩ := Set.mem_iUnion.mp hmem
        exact hA_L L hLA
      exact (lintegral_eq_zero_iff (σ₀.measurable_coe MeasurableSet.univ)).mpr h1
    exact hΓ₀_pos.ne' hΓ₀_eq0
  obtain ⟨L_bd, hΓ₁_pos⟩ := hex_L
  let S_L : Set (Mat k m) := {A | σ₀ A Set.univ ≤ ENNReal.ofReal (L_bd : ℝ)}
  have hSL_meas : MeasurableSet S_L :=
    measurableSet_le (σ₀.measurable_coe MeasurableSet.univ) measurable_const
  let ξ : Measure (Mat k m) := ξ₀.restrict S_L
  have hξ_le : ξ ≤ ξ₀ := Measure.restrict_le_self
  have hΓ₁_le : jointSpatialMeasure ξ σ₀ ≤ jointSpatialMeasure ξ₀ σ₀ :=
    jointSpatialMeasure_le_left hξ_le σ₀
  have hΓ₁_fin : jointSpatialMeasure ξ σ₀ Set.univ < ⊤ :=
    lt_of_le_of_lt (hΓ₁_le Set.univ) hΓ₀_fin
  have hΓ₁_U : jointSpatialMeasure ξ σ₀ U_allᶜ = 0 :=
    le_antisymm ((hΓ₁_le U_allᶜ).trans hΓ₀_U.le) (zero_le)
  have hξ_fin : IsFiniteMeasure ξ := ⟨lt_of_le_of_lt (hξ_le Set.univ) (measure_lt_top ξ₀ Set.univ)⟩
  have hμ₁_le : ξ.bind σ₀ ≤ ξ₀.bind σ₀ := bind_le_left hξ_le σ₀
  -- Check σ₀ A ctx.K''ᶜ = 0 for ξ-a.e. A (from hΓ₁_U and U_all ⊆ Z_borel ⊆ matBox × K'').
  have hΦ_cont : Continuous ctx.Φ :=
    (Matrix.toEuclideanCLM (n := Fin (m + k)) (𝕜 := ℝ) (ctx.Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ)).continuous.comp
      (glueMK m k).continuous
  have hK''_compact : IsCompact ctx.K'' := ctx.hK'.inter_right (ctx.hK.isClosed.preimage hΦ_cont)
  have hσ_K''_ae : ∀ᵐ A ∂ξ, σ₀ A ctx.K''ᶜ = 0 := by
    have hsub : (Set.univ ×ˢ ctx.K''ᶜ : Set (Mat k m × Z k m)) ⊆ U_allᶜ := by
      intro p hp hpU
      exact hp.2 (hUall_Z hpU).2.1
    have h0 : jointSpatialMeasure ξ σ₀ (Set.univ ×ˢ ctx.K''ᶜ) = 0 :=
      measure_mono_null hsub hΓ₁_U
    rw [jointSpatialMeasure_apply ξ σ₀ (MeasurableSet.univ.prod hK''_compact.measurableSet.compl)] at h0
    have heq : (fun A ↦ σ₀ A (Prod.mk A ⁻¹' (Set.univ ×ˢ ctx.K''ᶜ))) = fun A ↦ σ₀ A ctx.K''ᶜ := by
      funext A; congr 1; ext x; simp
    rw [heq] at h0
    exact (lintegral_eq_zero_iff (σ₀.measurable_coe hK''_compact.measurableSet.compl)).mp h0
  -- Choose M : ℕ bounding all masses and constants of (ξ, σ₀).
  set M_raw : ℝ := max (max (ξ Set.univ).toReal (jointSpatialMeasure ξ σ₀ Set.univ).toReal)
    (max (max C_ξ C_σ) (max (max C_μ C_ν) (L_bd : ℝ)))
  let M : ℕ := max 1 (Nat.ceil M_raw)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_ge : M_raw ≤ (M : ℝ) := (Nat.le_ceil M_raw).trans (by exact_mod_cast le_max_right 1 (Nat.ceil M_raw))
  have hξ_M : ξ Set.univ ≤ ENNReal.ofReal (M : ℝ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ξ Set.univ)]
    exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans ((le_max_left _ _).trans hM_ge))
  have hΓ_M : jointSpatialMeasure ξ σ₀ Set.univ ≤ ENNReal.ofReal (M : ℝ) := by
    rw [← ENNReal.ofReal_toReal hΓ₁_fin.ne]
    exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans ((le_max_left _ _).trans hM_ge))
  have hCξ_M : C_ξ ≤ (M : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM_ge))
  have hCσ_M : C_σ ≤ (M : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM_ge))
  have hCμ_M : C_μ ≤ (M : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM_ge)))
  have hCν_M : C_ν ≤ (M : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM_ge)))
  have hL_M : (L_bd : ℝ) ≤ (M : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM_ge))
  have hball_C_mono : ∀ {X : Type} [PseudoMetricSpace X] [MeasurableSpace X]
      {μ : Measure X} {D C₁ C₂ : ℝ}, C₁ ≤ C₂ → AllScaleBallBound μ D C₁ → AllScaleBallBound μ D C₂ :=
    fun hle h t ht0 ht1 x ↦ (h t ht0 ht1 x).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  -- Step 3: Build FamilyWithBound ctx M (U_Mj M hM1 j_r hj) for every j_r ≥ j_min M hM1!
  have hbad_lt : ∀ j_r ≥ j_min M hM1,
      jointSpatialMeasure ξ σ₀
        {p | ((2 : ℝ) ^ (-(j_r : ℤ))) ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η) <
          ((ξ.bind σ₀) (spatialCube j_r (spatialCell j_r p.2))).toReal *
            ((pushPAKernel σ₀ p.1) (outputCube j_r (outputCell j_r (PA p.1 p.2)))).toReal} <
        ENNReal.ofReal (((2 : ℝ) ^ (-(j_r : ℤ))) ^ ctx.η) := by
    intro j_r hj
    let fam : ctx.FamilyWithBound M (U_Mj M hM1 j_r hj) :=
      { ξ := ξ
        σ := σ₀
        hσ_sf := hσ₀_sf
        hU := measure_mono_null (Set.compl_subset_compl.mpr
          (Set.iInter_subset_of_subset M (Set.iInter_subset_of_subset hM1
            (Set.iInter_subset_of_subset j_r (Set.iInter_subset_of_subset hj Subset.rfl))))) hΓ₁_U
        hξ_supp := le_antisymm ((hξ_le _).trans hξ₀_supp.le) (zero_le)
        hξ_mass := hξ_M
        hξ_ball := hball_C_mono hCξ_M (hξ₀_ball.of_le hξ_le)
        hΓ_mass := hΓ_M
        hσ_supp := by
          have hae_L : ∀ᵐ A ∂ξ, σ₀ A Set.univ ≤ ENNReal.ofReal (L_bd : ℝ) :=
            ae_restrict_mem hSL_meas
          filter_upwards [hσ_K''_ae, hae_L, ae_of_measure_le hξ_le hσ₀_supp] with A hK''A hLA hσA
          exact ⟨hK''A, hLA.trans (ENNReal.ofReal_le_ofReal hL_M), hball_C_mono hCσ_M hσA.2⟩
        hμ_ball := hball_C_mono hCμ_M (hμ₀_ball.of_le hμ₁_le)
        hν_ball := (ae_of_measure_le hξ_le hν₀_ball).mono fun A hA ↦ hball_C_mono hCν_M hA }
    exact hU_bad M hM1 j_r hj fam
  -- By Borel-Cantelli, Γ-a.e., eventually q_j * p_j ≤ (2^{-j})^{s + m + β - 2v - η}.
  have hae_prod : ∀ᵐ p ∂(jointSpatialMeasure ξ σ₀), ∀ᶠ j_r in atTop,
      ((ξ.bind σ₀) (spatialCube j_r (spatialCell j_r p.2))).toReal *
        ((pushPAKernel σ₀ p.1) (outputCube j_r (outputCell j_r (PA p.1 p.2)))).toReal ≤
          ((2 : ℝ) ^ (-(j_r : ℤ))) ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η) := by
    let E_b : ℕ → Set (Mat k m × Z k m) := fun j_r ↦
      {p | ((2 : ℝ) ^ (-(j_r : ℤ))) ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η) <
        ((ξ.bind σ₀) (spatialCube j_r (spatialCell j_r p.2))).toReal *
          ((pushPAKernel σ₀ p.1) (outputCube j_r (outputCell j_r (PA p.1 p.2)))).toReal}
    have hsum_ne_top : ∑' j_r : ℕ, jointSpatialMeasure ξ σ₀ (E_b j_r) ≠ ⊤ := by
      have hgeom : Summable (fun j_r : ℕ ↦ ((2 : ℝ) ^ (-ctx.η)) ^ j_r) :=
        summable_geometric_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [ctx.hη0]))
      have htail : ∑' j_r : ℕ, jointSpatialMeasure ξ σ₀ (E_b (j_r + j_min M hM1)) ≠ ⊤ := by
        have hle : ∀ j_r : ℕ, jointSpatialMeasure ξ σ₀ (E_b (j_r + j_min M hM1)) ≤
            ENNReal.ofReal (((2 : ℝ) ^ (-ctx.η)) ^ j_r) := fun j_r ↦ by
          refine (hbad_lt (j_r + j_min M hM1) (Nat.le_add_left _ _)).le.trans ?_
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast; nlinarith [ctx.hη0]
        have hsum_le : ∑' j_r : ℕ, jointSpatialMeasure ξ σ₀ (E_b (j_r + j_min M hM1)) ≤
            ENNReal.ofReal (∑' j_r : ℕ, ((2 : ℝ) ^ (-ctx.η)) ^ j_r) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
          exact tsum_le_tsum hle
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
      have hsplit_le : ∑' j_r : ℕ, jointSpatialMeasure ξ σ₀ (E_b j_r) ≤
          (∑ j_r ∈ Finset.range (j_min M hM1), jointSpatialMeasure ξ σ₀ (E_b j_r)) +
          ∑' j_r : ℕ, jointSpatialMeasure ξ σ₀ (E_b (j_r + j_min M hM1)) := by
        rw [tsum_eq_iSup_sum]
        refine iSup_le fun s ↦ ?_
        have h1 : ∑ j ∈ s, jointSpatialMeasure ξ σ₀ (E_b j) =
            ∑ j ∈ s.filter (· < j_min M hM1), jointSpatialMeasure ξ σ₀ (E_b j) +
            ∑ j ∈ s.filter (fun j ↦ ¬ j < j_min M hM1), jointSpatialMeasure ξ σ₀ (E_b j) :=
          (Finset.sum_filter_add_sum_filter_not s (· < j_min M hM1) _).symm
        rw [h1]
        refine add_le_add ?_ ?_
        · exact Finset.sum_le_sum_of_subset fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · let s' : Finset ℕ := (s.filter (fun j ↦ ¬ j < j_min M hM1)).image (· - j_min M hM1)
          have h2 : ∑ j ∈ s.filter (fun j ↦ ¬ j < j_min M hM1), jointSpatialMeasure ξ σ₀ (E_b j) =
              ∑ j ∈ s', jointSpatialMeasure ξ σ₀ (E_b (j + j_min M hM1)) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hge : j_min M hM1 ≤ j := not_lt.mp (Finset.mem_filter.mp hj).2
              rw [Nat.sub_add_cancel hge]
            · intro a ha b hb hab
              have ha' : j_min M hM1 ≤ a := not_lt.mp (Finset.mem_filter.mp ha).2
              have hb' : j_min M hM1 ≤ b := not_lt.mp (Finset.mem_filter.mp hb).2
              dsimp only at hab; omega
          rw [h2]
          exact sum_le_tsum s'
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨(ENNReal.sum_lt_top.mpr fun j _ ↦
        lt_of_le_of_lt (measure_mono (Set.subset_univ _)) hΓ₁_fin).ne, htail⟩) hsplit_le
    filter_upwards [ae_eventually_notMem hsum_ne_top] with p hp
    exact hp.mono fun j hj ↦ not_lt.mp hj
  -- Step 4: Cell-counting lower bounds:
  -- (a) q_j ≥ (2^{-j})^{d_plus} eventually (from BoxCount K' d_0 and d_0 < d_plus).
  have hae_q_lb : ∀ᵐ p ∂(jointSpatialMeasure ξ σ₀), ∀ᶠ (j : ℕ) in atTop,
      ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus ≤ ((ξ.bind σ₀) (spatialCube j (spatialCell j p.2))).toReal := by
    obtain ⟨C_box, hbox⟩ := ctx.hBox
    let E_q : ℕ → Set (Mat k m × Z k m) := fun j ↦
      {p | ((ξ.bind σ₀) (spatialCube j (spatialCell j p.2))).toReal < ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus}
    have hsum_ne_top : ∑' j : ℕ, jointSpatialMeasure ξ σ₀ (E_q j) ≠ ⊤ := by
      have hbd : ∀ j : ℕ, jointSpatialMeasure ξ σ₀ (E_q j) ≤
          ENNReal.ofReal (max C_box 0 * ((2 : ℝ) ^ (-(ctx.d_plus - ctx.d_0))) ^ j) := by
        intro j
        have hμ_supp_K' : (ξ.bind σ₀) ctx.K'ᶜ = 0 := by
          rw [Measure.bind_apply ctx.hK'.measurableSet.compl (ProbabilityTheory.Kernel.aemeasurable σ₀)]
          exact (lintegral_eq_zero_iff' (σ₀.measurable_coe ctx.hK'.measurableSet.compl).aemeasurable).mpr
            ((ae_of_measure_le hξ_le hσ₀_supp).mono fun A hA ↦ hA.1)
        have hΓ_eq_μ : jointSpatialMeasure ξ σ₀ (E_q j) =
            (ξ.bind σ₀) {x | ((ξ.bind σ₀) (spatialCube j (spatialCell j x))).toReal <
              ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus} := by
          have hmeas_S : MeasurableSet {x : Z k m |
              ((ξ.bind σ₀) (spatialCube j (spatialCell j x))).toReal <
                ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus} := by
            have h1 : Measurable (fun x : Z k m ↦ ((ξ.bind σ₀) (spatialCube j (spatialCell j x))).toReal) :=
              (measurable_of_countable (fun q ↦ ((ξ.bind σ₀) (spatialCube j q)).toReal)).comp
                (measurable_spatialCell j)
            exact measurableSet_lt h1 measurable_const
          have hEq_eq : E_q j = Set.univ ×ˢ {x : Z k m |
              ((ξ.bind σ₀) (spatialCube j (spatialCell j x))).toReal <
                ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus} := by
            ext p; simp [E_q]
          rw [hEq_eq, jointSpatialMeasure_apply ξ σ₀ (MeasurableSet.univ.prod hmeas_S),
            Measure.bind_apply hmeas_S (ProbabilityTheory.Kernel.aemeasurable σ₀)]
          refine lintegral_congr fun A ↦ by congr 1; ext x; simp
        rw [hΓ_eq_μ]
        set S_bad : Set (Z k m) := {x | ((ξ.bind σ₀) (spatialCube j (spatialCell j x))).toReal <
          ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus}
        have hfin_cells := (hbox j).1
        let cells := hfin_cells.toFinset
        have hcov : S_bad ∩ ctx.K' ⊆ ⋃ q ∈ cells.filter (fun q ↦
            ((ξ.bind σ₀) (spatialCube j q)).toReal < ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus),
            spatialCube j q := by
          rintro x ⟨hx_bad, hxK'⟩
          refine Set.mem_iUnion₂.mpr ⟨spatialCell j x, Finset.mem_filter.mpr
            ⟨hfin_cells.mem_toFinset.mpr ⟨x, hxK', rfl⟩, hx_bad⟩, rfl⟩
        have hμ_fin : IsFiniteMeasure (ξ.bind σ₀) := ⟨by
          have heq : (ξ.bind σ₀) Set.univ = jointSpatialMeasure ξ σ₀ Set.univ := by
            rw [Measure.bind_apply MeasurableSet.univ (ProbabilityTheory.Kernel.aemeasurable σ₀),
              jointSpatialMeasure_apply ξ σ₀ MeasurableSet.univ]
            rfl
          rw [heq]; exact hΓ₁_fin⟩
        have hle1 : (ξ.bind σ₀) S_bad ≤ (ξ.bind σ₀) (S_bad ∩ ctx.K') := by
          have hsub : S_bad ⊆ (S_bad ∩ ctx.K') ∪ ctx.K'ᶜ := fun x hx ↦ by
            by_cases hK : x ∈ ctx.K'
            · exact Or.inl ⟨hx, hK⟩
            · exact Or.inr hK
          calc (ξ.bind σ₀) S_bad ≤ (ξ.bind σ₀) ((S_bad ∩ ctx.K') ∪ ctx.K'ᶜ) := measure_mono hsub
            _ ≤ (ξ.bind σ₀) (S_bad ∩ ctx.K') + (ξ.bind σ₀) ctx.K'ᶜ := measure_union_le _ _
            _ = (ξ.bind σ₀) (S_bad ∩ ctx.K') := by rw [hμ_supp_K', add_zero]
        have hcard_le : (cells.card : ℝ) ≤ max C_box 0 * (2 : ℝ) ^ ((j : ℝ) * ctx.d_0) := by
          have h1 := (hbox j).2
          rw [Set.ncard_eq_toFinset_card _ hfin_cells] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        calc (ξ.bind σ₀) S_bad ≤ (ξ.bind σ₀) (S_bad ∩ ctx.K') := hle1
          _ ≤ ∑ q ∈ cells.filter (fun q ↦
                ((ξ.bind σ₀) (spatialCube j q)).toReal < ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus),
                (ξ.bind σ₀) (spatialCube j q) :=
              (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
          _ ≤ ∑ _q ∈ cells.filter (fun q ↦
                ((ξ.bind σ₀) (spatialCube j q)).toReal < ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus),
                ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hq).2.le
          _ ≤ ((cells.card : ℝ≥0∞)) * ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (zero_le)
          _ = ENNReal.ofReal ((cells.card : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal (max C_box 0 * ((2 : ℝ) ^ (-(ctx.d_plus - ctx.d_0))) ^ j) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hpow : (2 : ℝ) ^ ((j : ℝ) * ctx.d_0) * ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus =
                  ((2 : ℝ) ^ (-(ctx.d_plus - ctx.d_0))) ^ j := by
                rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                  ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                congr 1; push_cast; ring
              calc (cells.card : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus
                  ≤ (max C_box 0 * (2 : ℝ) ^ ((j : ℝ) * ctx.d_0)) * ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus := by gcongr
                _ = max C_box 0 * ((2 : ℝ) ^ ((j : ℝ) * ctx.d_0) * ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus) := by ring
                _ = max C_box 0 * ((2 : ℝ) ^ (-(ctx.d_plus - ctx.d_0))) ^ j := by rw [hpow]
      have hgeom : Summable (fun j : ℕ ↦ max C_box 0 * ((2 : ℝ) ^ (-(ctx.d_plus - ctx.d_0))) ^ j) :=
        (summable_geometric_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [ctx.hd0]))).mul_left _
      have hsum_le : ∑' j : ℕ, jointSpatialMeasure ξ σ₀ (E_q j) ≤
          ENNReal.ofReal (∑' j : ℕ, max C_box 0 * ((2 : ℝ) ^ (-(ctx.d_plus - ctx.d_0))) ^ j) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
        exact tsum_le_tsum hbd
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
    filter_upwards [ae_eventually_notMem hsum_ne_top] with p hp
    exact hp.mono fun j hj ↦ not_lt.mp hj
  -- (b) p_j ≥ (2^{-j})^{m + ε_gap} eventually where ε_gap = (β - 2v - η) - x_* > 0 (from outputCell_closedBall_card_le).
  set ε_gap : ℝ := (ctx.β - 2 * ctx.v - ctx.η) - ctx.xStar
  have hε_pos : 0 < ε_gap := by
    have := ctx.hx_lt
    dsimp [ε_gap, Sec4ChartCtx.xStar, Sec4ChartCtx.z, Sec4ChartCtx.qNat, Sec4ChartCtx.v]
    linarith
  obtain ⟨R_s0, hRs0⟩ := ctx.hK'.isBounded.subset_closedBall (0 : Z k m)
  let R_s : ℝ := max R_s0 1
  have hRs_pos : 0 < R_s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBchart_pos : 0 < ctx.B_chart := ctx.hB_chart
  let R_o : ℝ := (1 + ctx.B_chart * (k : ℝ) * Real.sqrt m) * R_s + 1
  have hRo_pos : 0 < R_o := by positivity
  have hPA_ball : ∀ A ∈ matBox k m ctx.B_chart, ∀ x ∈ ctx.K', PA A x ∈ Metric.closedBall (0 : E m) R_o := by
    intro A hA x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_norm : ‖x‖ ≤ R_s :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hRs0 hx : ‖x‖ ≤ R_s0).trans (le_max_left _ _)
    have h2 : ‖Matrix.toEuclideanLin A x.1‖ ≤ ctx.B_chart * (k : ℝ) * Real.sqrt m * R_s := by
      rw [EuclideanSpace.norm_eq]
      have hcoord : ∀ i : Fin m, ‖(Matrix.toEuclideanLin A x.1) i‖ ≤ ctx.B_chart * (k : ℝ) * R_s := by
        intro i
        change |∑ l : Fin k, A i l * x.1 l| ≤ _
        calc |∑ l : Fin k, A i l * x.1 l|
            ≤ ∑ l : Fin k, |A i l| * |x.1 l| := (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
          _ ≤ ∑ _l : Fin k, ctx.B_chart * R_s := Finset.sum_le_sum fun l _ ↦
              mul_le_mul (hA i l) ((PiLp.norm_apply_le x.1 l).trans ((norm_fst_le x).trans hx_norm))
                (abs_nonneg _) hBchart_pos.le
          _ = ctx.B_chart * (k : ℝ) * R_s := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hsum : ∑ i : Fin m, ‖(Matrix.toEuclideanLin A x.1) i‖ ^ 2 ≤
          (m : ℝ) * (ctx.B_chart * (k : ℝ) * R_s) ^ 2 := by
        calc ∑ i : Fin m, ‖(Matrix.toEuclideanLin A x.1) i‖ ^ 2
            ≤ ∑ _i : Fin m, (ctx.B_chart * (k : ℝ) * R_s) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ sq_le_sq' (by linarith [norm_nonneg ((Matrix.toEuclideanLin A x.1) i),
                show (0 : ℝ) ≤ ctx.B_chart * (k : ℝ) * R_s by positivity]) (hcoord i)
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
      calc Real.sqrt (∑ i : Fin m, ‖(Matrix.toEuclideanLin A x.1) i‖ ^ 2)
          ≤ Real.sqrt ((m : ℝ) * (ctx.B_chart * (k : ℝ) * R_s) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (m : ℝ) * (ctx.B_chart * (k : ℝ) * R_s) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
        _ = ctx.B_chart * (k : ℝ) * Real.sqrt m * R_s := by ring
    calc ‖PA A x‖ = ‖x.2 - Matrix.toEuclideanLin A x.1‖ := rfl
      _ ≤ ‖x.2‖ + ‖Matrix.toEuclideanLin A x.1‖ := norm_sub_le _ _
      _ ≤ R_s + ctx.B_chart * (k : ℝ) * Real.sqrt m * R_s := by linarith [(norm_snd_le x).trans hx_norm]
      _ ≤ R_o := by dsimp [R_o]; linarith
  have hae_p_lb : ∀ᵐ p ∂(jointSpatialMeasure ξ σ₀), ∀ᶠ (j : ℕ) in atTop,
      ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap) ≤
        ((pushPAKernel σ₀ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal := by
    obtain ⟨C_out, hCout_pos, hout_card⟩ := outputCell_closedBall_card_le (m := m) hRo_pos
    let E_p : ℕ → Set (Mat k m × Z k m) := fun j ↦
      {p | ((pushPAKernel σ₀ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal <
        ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap)}
    have hsum_ne_top : ∑' j : ℕ, jointSpatialMeasure ξ σ₀ (E_p j) ≠ ⊤ := by
      have hbd : ∀ j : ℕ, jointSpatialMeasure ξ σ₀ (E_p j) ≤
          ENNReal.ofReal ((ξ Set.univ).toReal * C_out * ((2 : ℝ) ^ (-ε_gap)) ^ j) := by
        intro j
        have hfin_out := (hout_card j).1
        let cells := hfin_out.toFinset
        have hmeas_Ep : MeasurableSet (E_p j) := by
          have heq : E_p j = ⋃ q : Fin m → ℤ,
              {p : Mat k m × Z k m | outputCell j (PA p.1 p.2) = q} ∩
              {p : Mat k m × Z k m | ((pushPAKernel σ₀ p.1) (outputCube j q)).toReal <
                ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap)} := by
            ext p; simp [E_p]
          rw [heq]
          refine MeasurableSet.iUnion fun q ↦ MeasurableSet.inter ?_ ?_
          · exact measurableSet_eq_fun ((measurable_outputCell j).comp continuous_PA.measurable) measurable_const
          · have h1 : Measurable (fun A : Mat k m ↦ ((pushPAKernel σ₀ A) (outputCube j q)).toReal) :=
              ((pushPAKernel σ₀).measurable_coe (measurableSet_outputCube j q)).ennreal_toReal
            exact measurableSet_lt (h1.comp measurable_fst) measurable_const
        rw [jointSpatialMeasure_apply ξ σ₀ hmeas_Ep]
        have hae_A : ∀ᵐ A ∂ξ,
            σ₀ A (Prod.mk A ⁻¹' E_p j) ≤
              ENNReal.ofReal (C_out * ((2 : ℝ) ^ (-ε_gap)) ^ j) := by
          have hξ_box_ae : ∀ᵐ A ∂ξ, A ∈ matBox k m ctx.B_chart :=
            ae_iff.mpr (le_antisymm ((hξ_le _).trans hξ₀_supp.le) (zero_le))
          filter_upwards [hξ_box_ae, ae_of_measure_le hξ_le hσ₀_supp, ae_restrict_mem hSL_meas] with A hAbox hσA hLA
          haveI : IsFiniteMeasure (σ₀ A) := ⟨lt_of_le_of_lt hLA ENNReal.ofReal_lt_top⟩
          have hPA_meas : Measurable (PA A) :=
            (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
          have hν_fin : IsFiniteMeasure (pushPAKernel σ₀ A) :=
            ⟨by rw [show pushPAKernel σ₀ A Set.univ = σ₀ A Set.univ from by
                  change (σ₀ A).map (PA A) Set.univ = _; rw [Measure.map_apply hPA_meas MeasurableSet.univ]; rfl]
                exact measure_lt_top _ _⟩
          have hν_supp : pushPAKernel σ₀ A (Metric.closedBall 0 R_o)ᶜ = 0 := by
            change (σ₀ A).map (PA A) (Metric.closedBall 0 R_o)ᶜ = 0
            rw [Measure.map_apply hPA_meas Metric.isClosed_closedBall.measurableSet.compl]
            exact measure_mono_null (show PA A ⁻¹' (Metric.closedBall 0 R_o)ᶜ ⊆ ctx.K'ᶜ from
              fun x hx hxK' ↦ hx (hPA_ball A hAbox x hxK')) hσA.1
          set S_A : Set (E m) := {u | ((pushPAKernel σ₀ A) (outputCube j (outputCell j u))).toReal <
            ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap)}
          have hSA_meas : MeasurableSet S_A :=
            measurableSet_lt ((measurable_of_countable fun q ↦ ((pushPAKernel σ₀ A) (outputCube j q)).toReal).comp
              (measurable_outputCell j)) measurable_const
          have heq_map : σ₀ A (Prod.mk A ⁻¹' E_p j) = pushPAKernel σ₀ A S_A := by
            change σ₀ A _ = (σ₀ A).map (PA A) S_A
            rw [Measure.map_apply hPA_meas hSA_meas]; rfl
          rw [heq_map]
          have hle1 : pushPAKernel σ₀ A S_A ≤ pushPAKernel σ₀ A (S_A ∩ Metric.closedBall 0 R_o) := by
            have hsub : S_A ⊆ (S_A ∩ Metric.closedBall 0 R_o) ∪ (Metric.closedBall 0 R_o)ᶜ := fun u hu ↦ by
              by_cases hB : u ∈ Metric.closedBall 0 R_o
              · exact Or.inl ⟨hu, hB⟩
              · exact Or.inr hB
            calc pushPAKernel σ₀ A S_A ≤ pushPAKernel σ₀ A ((S_A ∩ Metric.closedBall 0 R_o) ∪ (Metric.closedBall 0 R_o)ᶜ) :=
                  measure_mono hsub
              _ ≤ pushPAKernel σ₀ A (S_A ∩ Metric.closedBall 0 R_o) + pushPAKernel σ₀ A (Metric.closedBall 0 R_o)ᶜ :=
                  measure_union_le _ _
              _ = pushPAKernel σ₀ A (S_A ∩ Metric.closedBall 0 R_o) := by rw [hν_supp, add_zero]
          have hcov : S_A ∩ Metric.closedBall 0 R_o ⊆ ⋃ q ∈ cells.filter (fun q ↦
              ((pushPAKernel σ₀ A) (outputCube j q)).toReal < ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap)),
              outputCube j q := by
            rintro u ⟨huS, huB⟩
            exact Set.mem_iUnion₂.mpr ⟨outputCell j u, Finset.mem_filter.mpr
              ⟨hfin_out.mem_toFinset.mpr ⟨u, huB, rfl⟩, huS⟩, rfl⟩
          have hcard_le : (cells.card : ℝ) ≤ C_out * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) := by
            have h1 := (hout_card j).2
            rwa [Set.ncard_eq_toFinset_card _ hfin_out] at h1
          calc pushPAKernel σ₀ A S_A ≤ pushPAKernel σ₀ A (S_A ∩ Metric.closedBall 0 R_o) := hle1
            _ ≤ ∑ q ∈ cells.filter (fun q ↦
                  ((pushPAKernel σ₀ A) (outputCube j q)).toReal < ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap)),
                  pushPAKernel σ₀ A (outputCube j q) :=
                (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
            _ ≤ ((cells.card : ℝ≥0∞)) * ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap)) := by
                calc _ ≤ ∑ _q ∈ cells.filter (fun q ↦
                      ((pushPAKernel σ₀ A) (outputCube j q)).toReal < ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap)),
                      ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap)) := by
                        refine Finset.sum_le_sum fun q hq ↦ ?_
                        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
                        exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hq).2.le
                  _ ≤ _ := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (zero_le)
            _ = ENNReal.ofReal ((cells.card : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap)) := by
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            _ ≤ ENNReal.ofReal (C_out * ((2 : ℝ) ^ (-ε_gap)) ^ j) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hpow : ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) * ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap) =
                    ((2 : ℝ) ^ (-ε_gap)) ^ j := by
                  rw [← Real.rpow_add (by positivity), neg_add_cancel_left,
                    ← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  congr 1; push_cast; ring
                calc (cells.card : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap)
                    ≤ (C_out * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ))) * ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap) := by gcongr
                  _ = C_out * (((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) * ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap)) := by ring
                  _ = C_out * ((2 : ℝ) ^ (-ε_gap)) ^ j := by rw [hpow]
        calc ∫⁻ A, σ₀ A (Prod.mk A ⁻¹' E_p j) ∂ξ
            ≤ ∫⁻ _A, ENNReal.ofReal (C_out * ((2 : ℝ) ^ (-ε_gap)) ^ j) ∂ξ := lintegral_mono_ae hae_A
          _ = ENNReal.ofReal (C_out * ((2 : ℝ) ^ (-ε_gap)) ^ j) * ξ Set.univ := lintegral_const _
          _ = ENNReal.ofReal ((ξ Set.univ).toReal * C_out * ((2 : ℝ) ^ (-ε_gap)) ^ j) := by
              conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top ξ Set.univ)]
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      have hgeom : Summable (fun j : ℕ ↦ (ξ Set.univ).toReal * C_out * ((2 : ℝ) ^ (-ε_gap)) ^ j) :=
        (summable_geometric_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left _
      have hsum_le : ∑' j : ℕ, jointSpatialMeasure ξ σ₀ (E_p j) ≤
          ENNReal.ofReal (∑' j : ℕ, (ξ Set.univ).toReal * C_out * ((2 : ℝ) ^ (-ε_gap)) ^ j) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
        exact tsum_le_tsum hbd
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
    filter_upwards [ae_eventually_notMem hsum_ne_top] with p hp
    exact hp.mono fun j hj ↦ not_lt.mp hj
  -- Step 5: Combine the 3 a.e. eventual inequalities to get D' = s + x_* and B' = s + m - d_+ + x_*!
  set D' : ℝ := ctx.s + ctx.xStar
  set B' : ℝ := ctx.s + (m : ℝ) - ctx.d_plus + ctx.xStar
  have hxStar_nn : 0 ≤ ctx.xStar := by
    dsimp [Sec4ChartCtx.xStar, Sec4ChartCtx.z, Sec4ChartCtx.qNat]
    have hq_pos : 0 < ((⌊ctx.τ⌋₊ + 1 : ℕ) : ℝ) - ctx.τ := by
      have := Nat.lt_floor_add_one ctx.τ; push_cast; linarith
    have hz_nn : 0 ≤ max 0 (ctx.τ - ctx.θ) := le_max_left _ _
    positivity
  have hD'_pos : 0 < D' := by dsimp [D']; linarith [ctx.hs0]
  have hae_both : ∀ᵐ p ∂(jointSpatialMeasure ξ σ₀), ∀ᶠ j in atTop,
      ((ξ.bind σ₀) (spatialCube j (spatialCell j p.2))).toReal ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ D' ∧
      ((pushPAKernel σ₀ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ B' := by
    filter_upwards [hae_prod, hae_q_lb, hae_p_lb] with p hprod hq hp
    filter_upwards [hprod, hq, hp] with j hpr hqj hpj
    have h2j : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
    have h2j_le1 : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    constructor
    · have hp_pos : (0 : ℝ) < ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap) := by positivity
      have hmul : ((ξ.bind σ₀) (spatialCube j (spatialCell j p.2))).toReal *
            ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap) ≤
            ((2 : ℝ) ^ (-(j : ℤ))) ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η) :=
        (mul_le_mul_of_nonneg_left hpj ENNReal.toReal_nonneg).trans hpr
      have hsplit : ((2 : ℝ) ^ (-(j : ℤ))) ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η) =
          ((2 : ℝ) ^ (-(j : ℤ))) ^ D' * ((2 : ℝ) ^ (-(j : ℤ))) ^ ((m : ℝ) + ε_gap) := by
        rw [← Real.rpow_add h2j]; congr 1; dsimp [D', ε_gap]; ring
      rw [hsplit] at hmul
      exact le_of_mul_le_mul_right hmul hp_pos
    · have hq_pos : (0 : ℝ) < ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus := by positivity
      have hmul : ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus *
            ((pushPAKernel σ₀ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal ≤
            ((2 : ℝ) ^ (-(j : ℤ))) ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η) :=
        (mul_le_mul_of_nonneg_right hqj ENNReal.toReal_nonneg).trans hpr
      have hsplit : ((2 : ℝ) ^ (-(j : ℤ))) ^ (ctx.s + (m : ℝ) + ctx.β - 2 * ctx.v - ctx.η) =
          ((2 : ℝ) ^ (-(j : ℤ))) ^ ctx.d_plus *
            ((2 : ℝ) ^ (-(j : ℤ))) ^ (ctx.s + (m : ℝ) - ctx.d_plus + (ctx.β - 2 * ctx.v - ctx.η)) := by
        rw [← Real.rpow_add h2j]; congr 1; ring
      rw [hsplit] at hmul
      have h1 := le_of_mul_le_mul_left hmul hq_pos
      refine h1.trans (Real.rpow_le_rpow_of_exponent_ge h2j h2j_le1 ?_)
      dsimp [B']; linarith [hε_pos]
  -- Pick J₀ such that the Borel set E_good J₀ has positive Γ-measure!
  let E_good : ℕ → Set (Mat k m × Z k m) := fun J₀ ↦
    U_all ∩ ⋂ j ≥ J₀,
      ({p | ((ξ.bind σ₀) (spatialCube j (spatialCell j p.2))).toReal ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ D'} ∩
       {p | ((pushPAKernel σ₀ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ B'})
  have hEgood_meas : ∀ J₀ : ℕ, MeasurableSet (E_good J₀) := fun J₀ ↦ by
    refine hUall_meas.inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.inter ?_ ?_)
    · exact measurableSet_le
        (((measurable_of_countable fun q ↦ ((ξ.bind σ₀) (spatialCube j q)).toReal).comp
          (measurable_spatialCell j)).comp measurable_snd) measurable_const
    · have heq : {p : Mat k m × Z k m |
          ((pushPAKernel σ₀ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal ≤
            ((2 : ℝ) ^ (-(j : ℤ))) ^ B'} =
          ⋃ q : Fin m → ℤ,
            {p | outputCell j (PA p.1 p.2) = q} ∩
            {p | ((pushPAKernel σ₀ p.1) (outputCube j q)).toReal ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ B'} := by
        ext p; simp
      rw [heq]
      refine MeasurableSet.iUnion fun q ↦ MeasurableSet.inter ?_ ?_
      · exact measurableSet_eq_fun ((measurable_outputCell j).comp continuous_PA.measurable) measurable_const
      · exact measurableSet_le
          (((pushPAKernel σ₀).measurable_coe (measurableSet_outputCube j q)).ennreal_toReal.comp measurable_fst)
          measurable_const
  have hex_J0 : ∃ J₀ : ℕ, 0 < jointSpatialMeasure ξ σ₀ (E_good J₀) := by
    by_contra h0
    push Not at h0
    have hzero : jointSpatialMeasure ξ σ₀ (⋃ J₀ : ℕ, E_good J₀) = 0 :=
      measure_iUnion_null fun J₀ ↦ le_antisymm (h0 J₀) (zero_le)
    have hfull : ∀ᵐ p ∂(jointSpatialMeasure ξ σ₀), p ∈ ⋃ J₀ : ℕ, E_good J₀ := by
      have hae_U : ∀ᵐ p ∂(jointSpatialMeasure ξ σ₀), p ∈ U_all := ae_iff.mpr hΓ₁_U
      filter_upwards [hae_U, hae_both] with p hpU hp_ev
      obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hp_ev
      exact Set.mem_iUnion.mpr ⟨J₀, hpU, Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun hj ↦ hJ₀ j hj⟩
    have hcompl0 : jointSpatialMeasure ξ σ₀ (⋃ J₀ : ℕ, E_good J₀)ᶜ = 0 := ae_iff.mp hfull
    have huniv0 : jointSpatialMeasure ξ σ₀ Set.univ = 0 := by
      have h1 := measure_add_measure_compl (MeasurableSet.iUnion hEgood_meas) (μ := jointSpatialMeasure ξ σ₀)
      rw [hzero, hcompl0, add_zero] at h1; exact h1.symm
    exact hΓ₁_pos.ne' huniv0
  obtain ⟨J₀, hEJ0_pos⟩ := hex_J0
  -- Restrict σ₀ to E_good J₀!
  let σ : ProbabilityTheory.Kernel (Mat k m) (Z k m) :=
    restrictSpatialKernel σ₀ (E_good J₀) (hEgood_meas J₀)
  have hΓ_pos : 0 < jointSpatialMeasure ξ σ Set.univ := by
    rw [jointSpatialMeasure_restrictSpatialKernel ξ σ₀ (E_good J₀) (hEgood_meas J₀),
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hEJ0_pos
  have hΓ_fin : jointSpatialMeasure ξ σ Set.univ < ⊤ := by
    rw [jointSpatialMeasure_restrictSpatialKernel ξ σ₀ (E_good J₀) (hEgood_meas J₀),
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) hΓ₁_fin
  have hμ_le : ξ.bind σ ≤ ξ.bind σ₀ := bind_restrictSpatialKernel_le ξ σ₀ (E_good J₀) (hEgood_meas J₀)
  have hμ_fin : IsFiniteMeasure (ξ.bind σ) := ⟨by
    have heq : (ξ.bind σ) Set.univ = jointSpatialMeasure ξ σ Set.univ := by
      rw [Measure.bind_apply MeasurableSet.univ (ProbabilityTheory.Kernel.aemeasurable σ),
        jointSpatialMeasure_apply ξ σ MeasurableSet.univ]
      rfl
    rw [heq]; exact hΓ_fin⟩
  -- Deduce AllScaleBallBound (ξ.bind σ) D' C'_μ and ∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) B' C'_ν!
  have hμ_cube_bd : ∀ j ≥ J₀, ∀ q, (ξ.bind σ) (spatialCube j q) ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ D') := by
    intro j hj q
    by_cases hocc : ∃ p ∈ E_good J₀, spatialCell j p.2 = q
    · rcases hocc with ⟨p, hpE, hpq⟩
      have h1 : ((ξ.bind σ₀) (spatialCube j q)).toReal ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ D' := by
        have hpj : ((ξ.bind σ₀) (spatialCube j (spatialCell j p.2))).toReal ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ D' :=
          (Set.mem_iInter.mp (Set.mem_iInter.mp hpE.2 j) hj).1
        rwa [hpq] at hpj
      have hμ₀_fin : IsFiniteMeasure (ξ.bind σ₀) := ⟨by
        have heq : (ξ.bind σ₀) Set.univ = jointSpatialMeasure ξ σ₀ Set.univ := by
          rw [Measure.bind_apply MeasurableSet.univ (ProbabilityTheory.Kernel.aemeasurable σ₀),
            jointSpatialMeasure_apply ξ σ₀ MeasurableSet.univ]
          rfl
        rw [heq]; exact hΓ₁_fin⟩
      calc (ξ.bind σ) (spatialCube j q) ≤ (ξ.bind σ₀) (spatialCube j q) := hμ_le (spatialCube j q)
        _ = ENNReal.ofReal (((ξ.bind σ₀) (spatialCube j q)).toReal) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ D') := ENNReal.ofReal_le_ofReal h1
    · -- No point of E_good J₀ lies in spatialCube j q, so (ξ.bind σ) (spatialCube j q) = 0!
      have h0 : (ξ.bind σ) (spatialCube j q) = 0 := by
        have hdisj : (Set.univ ×ˢ spatialCube j q : Set (Mat k m × Z k m)) ∩ E_good J₀ = ∅ := by
          ext p; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hpq, hpE⟩; exact hocc ⟨p, hpE, hpq⟩
        have heq : (ξ.bind σ) (spatialCube j q) = jointSpatialMeasure ξ σ (Set.univ ×ˢ spatialCube j q) := by
          rw [Measure.bind_apply (measurableSet_spatialCube j q) (ProbabilityTheory.Kernel.aemeasurable σ),
            jointSpatialMeasure_apply ξ σ (MeasurableSet.univ.prod (measurableSet_spatialCube j q))]
          refine lintegral_congr fun A ↦ by congr 1; ext x; simp
        rw [heq, jointSpatialMeasure_restrictSpatialKernel ξ σ₀ (E_good J₀) (hEgood_meas J₀),
          Measure.restrict_apply (MeasurableSet.univ.prod (measurableSet_spatialCube j q)), hdisj, measure_empty]
      rw [h0]; exact zero_le
  obtain ⟨C'_μ, hC'μ_nn, hμ'_ball⟩ :=
    allScaleBallBound_of_eventually_spatialCube_bound (ξ.bind σ) hD'_pos.le J₀ hμ_cube_bd
  obtain ⟨C'_ν, hC'ν_nn, hν'_ball_gen⟩ :=
    allScaleBallBound_of_eventually_outputCube_bound (m := m) (L_bd : ℝ) (Nat.cast_nonneg _) B' J₀
  have hν'_ball : ∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) B' C'_ν := by
    filter_upwards [ae_restrict_mem hSL_meas] with A hLA
    have hPA_meas : Measurable (PA A) :=
      (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
    have hνA_mass : pushPAKernel σ A Set.univ ≤ ENNReal.ofReal (L_bd : ℝ) := by
      calc pushPAKernel σ A Set.univ ≤ pushPAKernel σ₀ A Set.univ :=
            pushPAKernel_restrictSpatialKernel_le σ₀ (E_good J₀) (hEgood_meas J₀) A Set.univ
        _ = σ₀ A Set.univ := by
            change (σ₀ A).map (PA A) Set.univ = _; rw [Measure.map_apply hPA_meas MeasurableSet.univ]; rfl
        _ ≤ ENNReal.ofReal (L_bd : ℝ) := hLA
    have hν₀_fin : IsFiniteMeasure (pushPAKernel σ₀ A) := ⟨by
      have heq : pushPAKernel σ₀ A Set.univ = σ₀ A Set.univ := by
        change (σ₀ A).map (PA A) Set.univ = _; rw [Measure.map_apply hPA_meas MeasurableSet.univ]; rfl
      rw [heq]; exact lt_of_le_of_lt hLA ENNReal.ofReal_lt_top⟩
    refine hν'_ball_gen (pushPAKernel σ A) hνA_mass fun j hj q ↦ ?_
    by_cases hocc : ∃ x, (A, x) ∈ E_good J₀ ∧ outputCell j (PA A x) = q
    · rcases hocc with ⟨x, hxE, hxq⟩
      have h1 : ((pushPAKernel σ₀ A) (outputCube j q)).toReal ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ B' := by
        have hxj : ((pushPAKernel σ₀ A) (outputCube j (outputCell j (PA A x)))).toReal ≤ ((2 : ℝ) ^ (-(j : ℤ))) ^ B' :=
          (Set.mem_iInter.mp (Set.mem_iInter.mp hxE.2 j) hj).2
        rwa [hxq] at hxj
      calc pushPAKernel σ A (outputCube j q)
          ≤ pushPAKernel σ₀ A (outputCube j q) :=
            pushPAKernel_restrictSpatialKernel_le σ₀ (E_good J₀) (hEgood_meas J₀) A (outputCube j q)
        _ = ENNReal.ofReal (((pushPAKernel σ₀ A) (outputCube j q)).toReal) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ B') := ENNReal.ofReal_le_ofReal h1
    · have h0 : pushPAKernel σ A (outputCube j q) = 0 := by
        change (σ A).map (PA A) (outputCube j q) = 0
        rw [Measure.map_apply hPA_meas (measurableSet_outputCube j q)]
        change (σ₀ A).restrict {x | (A, x) ∈ E_good J₀} (PA A ⁻¹' outputCube j q) = 0
        rw [Measure.restrict_apply (hPA_meas (measurableSet_outputCube j q))]
        have hemp : PA A ⁻¹' outputCube j q ∩ {x | (A, x) ∈ E_good J₀} = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hxq, hxE⟩; exact hocc ⟨x, hxE, hxq⟩
        rw [hemp, measure_empty]
      rw [h0]; exact zero_le
  -- Step 6: Check D' ≤ m + k and B' ≤ m (otherwise cell counting already contradicts hΓ_pos!).
  have hD'_le_n : D' ≤ (m : ℝ) + (k : ℝ) := by
    by_contra hgt
    push Not at hgt
    obtain ⟨C_sp, hCsp_pos, hsp_card⟩ := spatialCell_closedBall_card_le (k := k) (m := m) hRs_pos
    have hμ_supp_ball : (ξ.bind σ) (Metric.closedBall (0 : Z k m) R_s)ᶜ = 0 := by
      have hμ_K' : (ξ.bind σ) ctx.K'ᶜ = 0 := by
        have h1 : (ξ.bind σ₀) ctx.K'ᶜ = 0 := by
          rw [Measure.bind_apply ctx.hK'.measurableSet.compl (ProbabilityTheory.Kernel.aemeasurable σ₀)]
          exact (lintegral_eq_zero_iff' (σ₀.measurable_coe ctx.hK'.measurableSet.compl).aemeasurable).mpr
            ((ae_of_measure_le hξ_le hσ₀_supp).mono fun A hA ↦ hA.1)
        exact le_antisymm ((hμ_le _).trans h1.le) (zero_le)
      exact measure_mono_null (Set.compl_subset_compl.mpr
        (hRs0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))) hμ_K'
    have hμ_eq0 : (ξ.bind σ) Set.univ = 0 := by
      have hlim : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (C_sp * ((2 : ℝ) ^ (-(D' - ((k + m : ℕ) : ℝ)))) ^ j))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun j : ℕ ↦ C_sp * ((2 : ℝ) ^ (-(D' - ((k + m : ℕ) : ℝ)))) ^ j) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
              (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by push_cast; linarith)))
        have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
        rwa [ENNReal.ofReal_zero] at h2
      refine le_antisymm (ge_of_tendsto hlim ?_) (zero_le)
      refine Filter.eventually_atTop.mpr ⟨J₀, fun j hj ↦ ?_⟩
      have hfin_sp := (hsp_card j).1
      let cells := hfin_sp.toFinset
      have hcov : Metric.closedBall (0 : Z k m) R_s ⊆ ⋃ q ∈ cells, spatialCube j q := fun x hx ↦
        Set.mem_iUnion₂.mpr ⟨spatialCell j x, hfin_sp.mem_toFinset.mpr ⟨x, hx, rfl⟩, rfl⟩
      have huniv : (ξ.bind σ) Set.univ = (ξ.bind σ) (Metric.closedBall (0 : Z k m) R_s) := by
        have h1 := measure_add_measure_compl (s := Metric.closedBall (0 : Z k m) R_s)
          Metric.isClosed_closedBall.measurableSet (μ := ξ.bind σ)
        rw [hμ_supp_ball, add_zero] at h1; exact h1.symm
      rw [huniv]
      have hcard_le : (cells.card : ℝ) ≤ C_sp * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-((k + m : ℕ) : ℝ)) := by
        have h1 := (hsp_card j).2
        rwa [Set.ncard_eq_toFinset_card _ hfin_sp] at h1
      calc (ξ.bind σ) (Metric.closedBall (0 : Z k m) R_s)
          ≤ ∑ q ∈ cells, (ξ.bind σ) (spatialCube j q) := (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _q ∈ cells, ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ D') :=
            Finset.sum_le_sum fun q _ ↦ hμ_cube_bd j hj q
        _ = ENNReal.ofReal ((cells.card : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ D') := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (C_sp * ((2 : ℝ) ^ (-(D' - ((k + m : ℕ) : ℝ)))) ^ j) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow : ((2 : ℝ) ^ (-(j : ℤ))) ^ (-((k + m : ℕ) : ℝ)) * ((2 : ℝ) ^ (-(j : ℤ))) ^ D' =
                ((2 : ℝ) ^ (-(D' - ((k + m : ℕ) : ℝ)))) ^ j := by
              rw [← Real.rpow_add (by positivity), ← Real.rpow_intCast (2 : ℝ),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; push_cast; ring
            calc (cells.card : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ D'
                ≤ (C_sp * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-((k + m : ℕ) : ℝ))) * ((2 : ℝ) ^ (-(j : ℤ))) ^ D' := by gcongr
              _ = C_sp * (((2 : ℝ) ^ (-(j : ℤ))) ^ (-((k + m : ℕ) : ℝ)) * ((2 : ℝ) ^ (-(j : ℤ))) ^ D') := by ring
              _ = C_sp * ((2 : ℝ) ^ (-(D' - ((k + m : ℕ) : ℝ)))) ^ j := by rw [hpow]
    have hΓ_eq0 : jointSpatialMeasure ξ σ Set.univ = 0 := by
      have heq : (ξ.bind σ) Set.univ = jointSpatialMeasure ξ σ Set.univ := by
        rw [Measure.bind_apply MeasurableSet.univ (ProbabilityTheory.Kernel.aemeasurable σ),
          jointSpatialMeasure_apply ξ σ MeasurableSet.univ]
        rfl
      exact heq.symm.trans hμ_eq0
    exact hΓ_pos.ne' hΓ_eq0
  have hB'_le_m : B' ≤ (m : ℝ) := by
    by_contra hgt
    push Not at hgt
    obtain ⟨C_out, hCout_pos, hout_card⟩ := outputCell_closedBall_card_le (m := m) hRo_pos
    have hΓ_eq0 : jointSpatialMeasure ξ σ Set.univ = 0 := by
      rw [jointSpatialMeasure_apply ξ σ MeasurableSet.univ]
      have hae0 : ∀ᵐ A ∂ξ, σ A (Prod.mk A ⁻¹' Set.univ) = 0 := by
        have hξ_box_ae : ∀ᵐ A ∂ξ, A ∈ matBox k m ctx.B_chart :=
          ae_iff.mpr (le_antisymm ((hξ_le _).trans hξ₀_supp.le) (zero_le))
        filter_upwards [hξ_box_ae, ae_of_measure_le hξ_le hσ₀_supp, hν'_ball] with A hAbox hσA hballA
        have hPA_meas : Measurable (PA A) :=
          (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
        have hν_supp : pushPAKernel σ A (Metric.closedBall 0 R_o)ᶜ = 0 := by
          have h1 : pushPAKernel σ₀ A (Metric.closedBall 0 R_o)ᶜ = 0 := by
            change (σ₀ A).map (PA A) (Metric.closedBall 0 R_o)ᶜ = 0
            rw [Measure.map_apply hPA_meas Metric.isClosed_closedBall.measurableSet.compl]
            exact measure_mono_null (show PA A ⁻¹' (Metric.closedBall 0 R_o)ᶜ ⊆ ctx.K'ᶜ from
              fun x hx hxK' ↦ hx (hPA_ball A hAbox x hxK')) hσA.1
          exact le_antisymm ((pushPAKernel_restrictSpatialKernel_le σ₀ (E_good J₀) (hEgood_meas J₀) A _).trans h1.le) (zero_le)
        have hν_eq0 : pushPAKernel σ A Set.univ = 0 := by
          have hlim : Tendsto (fun j : ℕ ↦
              ENNReal.ofReal (C_out * C'_ν * ((Real.sqrt (m : ℝ) + 1) ^ B') *
                ((2 : ℝ) ^ (-(B' - (m : ℝ)))) ^ j)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun j : ℕ ↦
                C_out * C'_ν * ((Real.sqrt (m : ℝ) + 1) ^ B') * ((2 : ℝ) ^ (-(B' - (m : ℝ)))) ^ j) atTop (𝓝 0) := by
              simpa using tendsto_const_nhds.mul
                (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
                  (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
            have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
            rwa [ENNReal.ofReal_zero] at h2
          refine le_antisymm (ge_of_tendsto hlim ?_) (zero_le)
          -- For large j, each output cube of side 2^{-j} is inside a closedBall of radius (√m + 1) * 2^{-j} ≤ 1.
          obtain ⟨J₁, hJ₁⟩ : ∃ J₁ : ℕ, ∀ j ≥ J₁, (Real.sqrt (m : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 := by
            refine ⟨Nat.ceil (Real.logb 2 (Real.sqrt (m : ℝ) + 1)) + 1, fun j hj ↦ ?_⟩
            have hpos : (0 : ℝ) < Real.sqrt (m : ℝ) + 1 := by positivity
            have h1 : Real.logb 2 (Real.sqrt (m : ℝ) + 1) ≤ (j : ℝ) := by
              have := Nat.le_ceil (Real.logb 2 (Real.sqrt (m : ℝ) + 1))
              have : (Nat.ceil (Real.logb 2 (Real.sqrt (m : ℝ) + 1)) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : _ ≤ j)
              linarith
            have h2 : Real.sqrt (m : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
              rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpos, ← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
            rw [zpow_neg, zpow_natCast]
            exact (mul_inv_le_iff₀ (by positivity)).mpr (by simpa using h2)
          refine Filter.eventually_atTop.mpr ⟨J₁, fun j hj ↦ ?_⟩
          have hfin_out := (hout_card j).1
          let cells := hfin_out.toFinset
          have hcov : Metric.closedBall (0 : E m) R_o ⊆ ⋃ q ∈ cells, outputCube j q := fun u hu ↦
            Set.mem_iUnion₂.mpr ⟨outputCell j u, hfin_out.mem_toFinset.mpr ⟨u, hu, rfl⟩, rfl⟩
          have huniv : pushPAKernel σ A Set.univ = pushPAKernel σ A (Metric.closedBall 0 R_o) := by
            have h1 := measure_add_measure_compl (s := Metric.closedBall (0 : E m) R_o)
              Metric.isClosed_closedBall.measurableSet (μ := pushPAKernel σ A)
            rw [hν_supp, add_zero] at h1; exact h1.symm
          rw [huniv]
          have hcard_le : (cells.card : ℝ) ≤ C_out * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) := by
            have h1 := (hout_card j).2
            rwa [Set.ncard_eq_toFinset_card _ hfin_out] at h1
          have hcube_ball : ∀ q : Fin m → ℤ, pushPAKernel σ A (outputCube j q) ≤
              ENNReal.ofReal (C'_ν * ((Real.sqrt (m : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))) ^ B') := fun q ↦ by
            by_cases hne : (outputCube j q).Nonempty
            · rcases hne with ⟨u₀, hu₀⟩
              have hsub : outputCube j q ⊆ Metric.closedBall u₀ ((Real.sqrt (m : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))) := by
                intro u hu
                rw [Metric.mem_closedBall]
                have hd := outputCube_dist_le hu hu₀
                have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
                linarith
              exact (measure_mono hsub).trans (hballA _ (by positivity) (hJ₁ j hj) u₀)
            · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
          calc pushPAKernel σ A (Metric.closedBall 0 R_o)
              ≤ ∑ q ∈ cells, pushPAKernel σ A (outputCube j q) :=
                (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
            _ ≤ ∑ _q ∈ cells, ENNReal.ofReal (C'_ν * ((Real.sqrt (m : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))) ^ B') :=
                Finset.sum_le_sum fun q _ ↦ hcube_ball q
            _ = ENNReal.ofReal ((cells.card : ℝ) * (C'_ν * ((Real.sqrt (m : ℝ) + 1) * (2 : ℝ) ^ (-(j : ℤ))) ^ B')) := by
                rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            _ ≤ ENNReal.ofReal (C_out * C'_ν * ((Real.sqrt (m : ℝ) + 1) ^ B') *
                  ((2 : ℝ) ^ (-(B' - (m : ℝ)))) ^ j) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [Real.mul_rpow (by positivity) (by positivity)]
                have hpow : ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) * ((2 : ℝ) ^ (-(j : ℤ))) ^ B' =
                    ((2 : ℝ) ^ (-(B' - (m : ℝ)))) ^ j := by
                  rw [← Real.rpow_add (by positivity), ← Real.rpow_intCast (2 : ℝ),
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  congr 1; push_cast; ring
                calc (cells.card : ℝ) * (C'_ν * ((Real.sqrt (m : ℝ) + 1) ^ B' * ((2 : ℝ) ^ (-(j : ℤ))) ^ B'))
                    ≤ (C_out * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ))) *
                        (C'_ν * ((Real.sqrt (m : ℝ) + 1) ^ B' * ((2 : ℝ) ^ (-(j : ℤ))) ^ B')) := by gcongr
                  _ = C_out * C'_ν * ((Real.sqrt (m : ℝ) + 1) ^ B') *
                        (((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) * ((2 : ℝ) ^ (-(j : ℤ))) ^ B') := by ring
                  _ = _ := by rw [hpow]
        have heq_univ : σ A (Prod.mk A ⁻¹' Set.univ) = pushPAKernel σ A Set.univ := by
          change σ A Set.univ = (σ A).map (PA A) Set.univ
          rw [Measure.map_apply hPA_meas MeasurableSet.univ]; rfl
        rw [heq_univ, hν_eq0]
      exact (lintegral_eq_zero_iff' (σ.measurable_coe MeasurableSet.univ).aemeasurable).mpr hae0
    exact hΓ_pos.ne' hΓ_eq0
  -- Step 7: Apply hStop.zero_trace_high_dim or hStop.zero_trace_projection on K''!
  have hσ_K'' : ∀ᵐ A ∂ξ, σ A ctx.K''ᶜ = 0 := by
    filter_upwards [hσ_K''_ae] with A hA
    change (σ₀ A).restrict {x | (A, x) ∈ E_good J₀} ctx.K''ᶜ = 0
    exact le_antisymm ((Measure.restrict_le_self _).trans hA.le) (zero_le)
  have hae_dim_fiber : ∀ᵐ p ∂(jointSpatialMeasure ξ σ),
      dimH {x' ∈ ctx.K'' | PA p.1 x' = PA p.1 p.2} ≤ ENNReal.ofReal ctx.τ := by
    have hE_Z : E_good J₀ ⊆ ctx.Z_borel := Set.inter_subset_left.trans hUall_Z
    have hcompl0 : jointSpatialMeasure ξ σ (E_good J₀)ᶜ = 0 := by
      rw [jointSpatialMeasure_restrictSpatialKernel ξ σ₀ (E_good J₀) (hEgood_meas J₀),
        Measure.restrict_apply (hEgood_meas J₀).compl, Set.compl_inter_self, measure_empty]
    exact (ae_iff.mpr hcompl0).mono fun p hp ↦ (hE_Z hp).2.2
  have hξ_en' : 0 < ctx.θ → FiniteEnergy ξ ((m * k : ℝ) - ctx.θ) := fun hθ ↦ by
    unfold FiniteEnergy
    have hle : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (dist x y ^ (-((m * k : ℝ) - ctx.θ))) ∂ξ ∂ξ ≤
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (dist x y ^ (-((m * k : ℝ) - ctx.θ))) ∂ξ₀ ∂ξ₀ :=
      (lintegral_mono fun x ↦ lintegral_mono' hξ_le le_rfl).trans (lintegral_mono' hξ_le le_rfl)
    exact lt_of_le_of_lt hle (hξ₀_en hθ)
  have htrace_zero : ∀ᵐ p ∂(jointOutputMeasure ξ (pushPAKernel σ)),
      ctx.hTr.trace (ξ.bind σ) ξ (pushPAKernel σ) p = 0 := by
    by_cases hhigh : (ctx.qNat : ℝ) < D' - (m : ℝ)
    · have hqk : ctx.qNat < k := by
        have : (ctx.qNat : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast this
      have hsum_gt : 2 * (m : ℝ) + ctx.θ < D' + B' := by
        dsimp [D', B']; linarith [ctx.hdplus]
      exact hStop.zero_trace_high_dim ctx.B_chart ctx.hB_chart ctx.K'' hK''_compact
        ctx.θ ctx.τ D' B' ctx.qNat ctx.hθ0 ctx.hθk ctx.hτ0 ctx.hτk rfl hqk hhigh hsum_gt
        ctx.hθ_nonint ξ σ C_ξ C'_μ C'_ν (le_antisymm ((hξ_le _).trans hξ₀_supp.le) (zero_le))
        (hξ₀_ball.of_le hξ_le) hξ_en' hσ_K'' hμ'_ball hν'_ball hae_dim_fiber
    · push Not at hhigh
      have hq_le_k : ctx.qNat ≤ k := (Nat.floor_lt ctx.hτ0).mpr ctx.hτk
      have hc0_ge : ctx.θ ≤ (m : ℝ) + ctx.θ - B' := by linarith
      have hc0_lt_d : (m : ℝ) + ctx.θ - B' < D' - (m : ℝ) := by
        dsimp [D', B']; linarith [ctx.hdplus]
      have hproj_ineq : ((ctx.qNat : ℝ) - ctx.τ) * ((m : ℝ) + ctx.θ - B' - ctx.θ) <
          ((ctx.qNat : ℝ) - ctx.θ) * (D' - (m : ℝ) - ctx.τ) := by
        have hparam := (sec4_param_choice ctx.hm ctx.hk ctx.hτ0 ctx.hτk ctx.hθ0 ctx.hθk
          ctx.hτs ctx.hd0 ctx.hdplus ctx.hsθ).2.2.2.2.2.2.1
        have hdiff_eq : ((ctx.qNat : ℝ) - ctx.θ) * (D' - (m : ℝ) - ctx.τ) -
            ((ctx.qNat : ℝ) - ctx.τ) * ((m : ℝ) + ctx.θ - B' - ctx.θ) =
            2 * ((ctx.qNat : ℝ) - ctx.τ) * (ctx.xStar + ctx.γ) -
              (ctx.τ - ctx.θ) * ((m : ℝ) + (ctx.qNat : ℝ) - ctx.s - ctx.xStar) := by
          dsimp [D', B', Sec4ChartCtx.γ]; ring
        have hmq_nn : 0 ≤ (m : ℝ) + (ctx.qNat : ℝ) - ctx.s - ctx.xStar := by dsimp [D'] at hhigh; linarith
        have h1 : (ctx.τ - ctx.θ) * ((m : ℝ) + (ctx.qNat : ℝ) - ctx.s - ctx.xStar) ≤
            ctx.z * max 0 ((m : ℝ) + (ctx.qNat : ℝ) - ctx.s - ctx.xStar) := by
          rw [max_eq_right hmq_nn]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hmq_nn
        have h2 : ctx.z * max 0 ((m : ℝ) + (ctx.qNat : ℝ) - ctx.s - ctx.xStar) <
            2 * ((ctx.qNat : ℝ) - ctx.τ) * (ctx.xStar + ctx.γ) := hparam
        linarith
      exact hStop.zero_trace_projection ctx.B_chart ctx.hB_chart ctx.K'' hK''_compact
        ctx.θ ctx.τ D' B' ctx.qNat ctx.hθ0 ctx.hθk ctx.hτ0 ctx.hτk rfl hq_le_k
        hc0_ge hc0_lt_d hhigh hproj_ineq ctx.hθ_nonint ξ σ C_ξ C'_μ C'_ν
        (le_antisymm ((hξ_le _).trans hξ₀_supp.le) (zero_le))
        (hξ₀_ball.of_le hξ_le) hξ_en' hσ_K'' hμ'_ball hν'_ball hae_dim_fiber
  -- Step 8: Contradict positive mass via hTr.zero_trace_contradiction!
  have hBox_K'' : BoxCount ctx.K'' ctx.d_0 := by
    obtain ⟨C_box, hbox⟩ := ctx.hBox
    refine ⟨C_box, fun j ↦ ?_⟩
    have hsub : spatialCell j '' ctx.K'' ⊆ spatialCell j '' ctx.K' :=
      Set.image_mono Set.inter_subset_left
    refine ⟨(hbox j).1.subset hsub, ?_⟩
    exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (hbox j).1)).trans (hbox j).2
  have hσ_supp' : ∀ᵐ A ∂ξ, σ A ctx.K''ᶜ = 0 ∧ AllScaleBallBound (σ A) ctx.s C_σ := by
    filter_upwards [hσ_K'', ae_of_measure_le hξ_le hσ₀_supp] with A hK''A hσA
    refine ⟨hK''A, hσA.2.of_le ?_⟩
    intro s; exact Measure.restrict_le_self s
  have hΓ_zero := ctx.hTr.zero_trace_contradiction ctx.B_chart ctx.hB_chart ctx.K'' hK''_compact
    ctx.θ ctx.s ctx.d_0 ctx.d_plus ctx.xStar ctx.hθ0 ctx.hθk ctx.hd0 ctx.hdplus hxStar_nn hBox_K''
    ξ σ C_ξ C_σ C'_μ C'_ν (le_antisymm ((hξ_le _).trans hξ₀_supp.le) (zero_le))
    (hξ₀_ball.of_le hξ_le) hσ_supp' hμ'_ball hν'_ball htrace_zero
  exact hΓ_pos.ne' hΓ_zero

private theorem dimH_chart_fiber_le_sectionAt {m k : ℕ}
    (K : Set (E (m + k))) (K' : Set (Z k m))
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ) (A : Mat k m) (x : Z k m) :
    let Φ : Z k m → E (m + k) := fun w ↦
      Matrix.toEuclideanLin (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) (glueMK m k w)
    let K'' : Set (Z k m) := K' ∩ Φ ⁻¹' K
    dimH {x' ∈ K'' | PA A x' = PA A x} ≤
      dimH (sectionAt K (rotate Q (graphSubspace A)).1 (Φ x)) := by
  intro Φ K''
  let f : E (m + k) → Z k m := fun v ↦ (glueMK m k).symm ((orthIso Q).symm v)
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, f, ← map_sub, Prod.norm_def, max_le_iff]
    set z : E (m + k) := (orthIso Q).symm (u - v)
    have hz_norm : ‖z‖ = ‖u - v‖ := (orthIso Q).symm.norm_map (u - v)
    rw [← hz_norm]
    constructor
    · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have h1 : ∑ i : Fin k, ‖((glueMK m k).symm z).1 i‖ ^ 2 =
          ∑ i : Fin k, ‖z (Fin.natAdd m i)‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [h1]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (s := Finset.univ.image (Fin.natAdd m)) (t := Finset.univ)
        (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)).trans_eq' (by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.natAdd_injective k m h)])
    · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have h1 : ∑ i : Fin m, ‖((glueMK m k).symm z).2 i‖ ^ 2 =
          ∑ i : Fin m, ‖z (Fin.castAdd k i)‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [h1]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (s := Finset.univ.image (Fin.castAdd k)) (t := Finset.univ)
        (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)).trans_eq' (by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castAdd_injective m k h)])
  have hsub : {x' ∈ K'' | PA A x' = PA A x} ⊆
      f '' sectionAt K (rotate Q (graphSubspace A)).1 (Φ x) := by
    intro x' hx'
    refine ⟨Φ x', chart_fiber_subset_sectionAt K K' Q A x ⟨x', hx', rfl⟩, ?_⟩
    dsimp only [f, Φ]
    have h1 : (orthIso Q).symm (Matrix.toEuclideanLin (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) (glueMK m k x')) =
        glueMK m k x' := (orthIso Q).symm_apply_apply (glueMK m k x')
    rw [h1, (glueMK m k).symm_apply_apply]
  exact (dimH_mono hsub).trans (hf_lip.dimH_image_le _)

private theorem isCompact_sectionAt {n : ℕ} {K : Set (E n)} (hK : IsCompact K)
    (V : Submodule ℝ (E n)) (x : E n) : IsCompact (sectionAt K V x) := by
  have hV_cl : IsClosed ((fun v ↦ x + v) '' (V : Set (E n))) := by
    have hsub_cl : IsClosed (V : Set (E n)) := Submodule.isClosed_of_finiteDimensional _
    have heq : (fun v ↦ x + v) '' (V : Set (E n)) = (fun y ↦ y - x) ⁻¹' (V : Set (E n)) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨v, hv, hy⟩ ↦ by rw [← hy, add_sub_cancel_left]; exact hv,
        fun hy ↦ ⟨y - x, hy, add_sub_cancel _ _⟩⟩
    rw [heq]; exact hsub_cl.preimage (continuous_id.sub continuous_const)
  exact hK.inter_right hV_cl

/-- Proof of **Theorem 4.1 (a.e. direction bound)**. -/
theorem theorem_4_1_ae_proved {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    (hStop : StoppingProjectionInputs k m part hTr)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (seqs : Set AvgSeq) (hseqs : seqs.Countable) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (freqSectionSet K τ seqs V.1) ≤
        max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2) := by
  by_contra hfail
  obtain ⟨s, d_0, d_plus, hτs, hs0, hsP, hPd0, hd0, hdplus, hviol⟩ :=
    violation_upgrade_ae hm hk hK hτ0 hτk (R := fun V ↦ freqSectionSet K τ seqs V.1)
      (fun _ _ hx ↦ hx.1) hfail
  have hsd0 : s < d_0 := by
    have h1 : ENNReal.ofReal s < ENNReal.ofReal d_0 := hsP.trans hPd0
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hs0 (by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) h1))).mp h1
  have hθk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsθ : (m : ℝ) + 0 < s := by linarith
  obtain ⟨_, _, _, _, _, _, _, β, a, η, hβ_low, hβ_high, ha_low, ha_high, hη0, hv_lt2, hx_lt⟩ :=
    sec4_param_choice hm hk hτ0 hτk le_rfl hθk hτs hd0 (by simpa using hdplus) hsθ
  -- Fix rational σ_rat with τ < σ_rat < min (s - m) (⌊τ⌋₊ + 1).
  have hlt_min : τ < min (s - (m : ℝ)) ((⌊τ⌋₊ + 1 : ℕ) : ℝ) :=
    lt_min (by linarith) (by push_cast; exact Nat.lt_floor_add_one τ)
  obtain ⟨σ_rat, hσ_low, hσ_high⟩ := exists_rat_btwn hlt_min
  -- Countable stability in points and directions fixes (C_cov, seq, j0_unif).
  let R_pt : ℕ → AvgSeq → ℕ → Gr (m + k) k → Set (E (m + k)) := fun C seq j₀ V ↦
    {x ∈ K | dimH (sectionAt K V.1 x) ≤ ENNReal.ofReal τ ∧
      HasUniformFreqCover (sectionAt K V.1 x) (σ_rat : ℝ) C seq a j₀}
  have hcov_pt : ∀ V : Gr (m + k) k, freqSectionSet K τ seqs V.1 ⊆
      ⋃ p : {C : ℕ // 2 ≤ C} × {seq : AvgSeq // seq ∈ seqs} × ℕ, R_pt p.1.1 p.2.1.1 p.2.2 V := by
    intro V x hx
    have hdim_le : dimH (sectionAt K V.1 x) ≤ ENNReal.ofReal τ :=
      dimH_le_tau_of_freq (isCompact_sectionAt hK V.1 x) hτ0 fun σ hσ ↦ by
        obtain ⟨C, seq, _, hC, hfreq⟩ := hx.2 σ hσ
        exact ⟨C, seq, hC, hfreq⟩
    obtain ⟨C, seq, hseq_mem, hC, hfreq⟩ := hx.2 σ_rat hσ_low
    obtain ⟨j₀, hj₀⟩ := freqSectionSet_uniform_tolerance ha_low hfreq
    exact Set.mem_iUnion.mpr ⟨⟨⟨C, hC⟩, ⟨seq, hseq_mem⟩, j₀⟩, hx.1, hdim_le, hj₀⟩
  haveI : Countable {seq : AvgSeq // seq ∈ seqs} := hseqs.to_subtype
  have hex_triple : ∃ p : {C : ℕ // 2 ≤ C} × {seq : AvgSeq // seq ∈ seqs} × ℕ,
      ¬ ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
        dimH (R_pt p.1.1 p.2.1.1 p.2.2 V) ≤ ENNReal.ofReal s := by
    by_contra hall
    push Not at hall
    apply hviol
    filter_upwards [ae_all_iff.mpr hall] with V hV
    calc dimH (freqSectionSet K τ seqs V.1)
        ≤ dimH (⋃ p : {C : ℕ // 2 ≤ C} × {seq : AvgSeq // seq ∈ seqs} × ℕ,
            R_pt p.1.1 p.2.1.1 p.2.2 V) := dimH_mono (hcov_pt V)
      _ = ⨆ p : {C : ℕ // 2 ≤ C} × {seq : AvgSeq // seq ∈ seqs} × ℕ,
            dimH (R_pt p.1.1 p.2.1.1 p.2.2 V) := dimH_iUnion _
      _ ≤ ENNReal.ofReal s := iSup_le hV
  obtain ⟨⟨⟨C_cov, hC_cov⟩, ⟨seq, _⟩, j0_unif⟩, hviol_fixed⟩ := hex_triple
  obtain ⟨K', Q, B_chart, hK', hBox, hB_chart, hselect⟩ :=
    hSel.select_on_borel_superset K hK (R_pt C_cov seq j0_unif) (fun _ _ hx ↦ hx.1)
      0 s d_0 d_plus le_rfl hθk hs0 hsP hPd0 hd0 (by simpa using hdplus) (Or.inl ⟨rfl, hviol_fixed⟩)
  let ctx : Sec4ChartCtx m k :=
    { hm := hm, hk := hk, part := part, hBand := hBand, hTr := hTr, K := K, hK := hK,
      τ := τ, hτ0 := hτ0, hτk := hτk, θ := 0, hθ0 := le_rfl, hθk := hθk,
      hθ_nonint := Or.inl rfl, s := s, d_0 := d_0, d_plus := d_plus,
      hτs := hτs, hs0 := hs0, hsd0 := hsd0, hd0 := hd0, hdplus := by simpa using hdplus, hsθ := hsθ,
      β := β, a := a, η := η, hβ_low := hβ_low, hβ_high := hβ_high, ha_low := ha_low,
      ha_high := ha_high, hη0 := hη0, hv_lt2 := hv_lt2, hx_lt := hx_lt,
      σ_rat := σ_rat, hσ_low := hσ_low, hσ_high := hσ_high,
      C_cov := C_cov, hC_cov := hC_cov, seq := seq, j0_unif := j0_unif,
      K' := K', hK' := hK', hBox := hBox, Q := Q, B_chart := B_chart, hB_chart := hB_chart }
  refine sec4_stopping_contradiction ctx hStop fun U hU hR ↦ ?_
  have hR_sub : {p : Mat k m × Z k m | p.1 ∈ matBox k m B_chart ∧ p.2 ∈ K' ∧
      (Matrix.toEuclideanLin (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ)) (glueMK m k p.2) ∈
        R_pt C_cov seq j0_unif (rotate Q (graphSubspace p.1))} ⊆ ctx.R_fixed := by
    rintro ⟨A, x⟩ ⟨hp1, hp2, hpK, hpdim, hpfreq⟩
    refine ⟨⟨hp1, ⟨hp2, hpK⟩, ?_⟩, hpfreq⟩
    exact (dimH_chart_fiber_le_sectionAt K K' Q A x).trans hpdim
  obtain ⟨ξ, σ, hσ_sf, C_ξ, C_σ, C_μ, C_ν, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ :=
    hselect U hU (hR_sub.trans hR)
  exact ⟨ξ, σ, hσ_sf, C_ξ, C_σ, C_μ, C_ν, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Proof of **Theorem 4.1 (exceptional direction bound)**. -/
theorem theorem_4_1_exceptional_proved {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    (hStop : StoppingProjectionInputs k m part hTr)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (hmb : (m : ℝ) + τ ≤ b) (hbP : ENNReal.ofReal b < packingDim K)
    (seqs : Set AvgSeq) (hseqs : seqs.Countable) :
    dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (freqSectionSet K τ seqs V.1)} ≤
      ENNReal.ofReal ((m * k : ℝ) - max 0 (2 * b - (m : ℝ) - (packingDim K).toReal)) := by
  by_contra hfail
  obtain ⟨θ, s, d_0, d_plus, hθ0, hθk, hθ_nonint, hbs, hs0, hsP, hPd0, hd0, hdplus, hviol⟩ :=
    violation_upgrade_exceptional hm hk hK hτ0 hτk hmb hbP
      (R := fun V ↦ freqSectionSet K τ seqs V.1) (fun _ _ hx ↦ hx.1) hfail
  have hsd0 : s < d_0 := by
    have h1 : ENNReal.ofReal s < ENNReal.ofReal d_0 := hsP.trans hPd0
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hs0 (by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) h1))).mp h1
  have hτs : (m : ℝ) + τ < s := by linarith
  have hsθ : (m : ℝ) + θ < s := by linarith
  obtain ⟨_, _, _, _, _, _, _, β, a, η, hβ_low, hβ_high, ha_low, ha_high, hη0, hv_lt2, hx_lt⟩ :=
    sec4_param_choice hm hk hτ0 hτk hθ0.le hθk hτs hd0 hdplus hsθ
  have hlt_min : τ < min (s - (m : ℝ)) ((⌊τ⌋₊ + 1 : ℕ) : ℝ) :=
    lt_min (by linarith) (by push_cast; exact Nat.lt_floor_add_one τ)
  obtain ⟨σ_rat, hσ_low, hσ_high⟩ := exists_rat_btwn hlt_min
  let R_pt : ℕ → AvgSeq → ℕ → Gr (m + k) k → Set (E (m + k)) := fun C seq j₀ V ↦
    {x ∈ K | dimH (sectionAt K V.1 x) ≤ ENNReal.ofReal τ ∧
      HasUniformFreqCover (sectionAt K V.1 x) (σ_rat : ℝ) C seq a j₀}
  have hcov_pt : ∀ V : Gr (m + k) k, freqSectionSet K τ seqs V.1 ⊆
      ⋃ p : {C : ℕ // 2 ≤ C} × {seq : AvgSeq // seq ∈ seqs} × ℕ, R_pt p.1.1 p.2.1.1 p.2.2 V := by
    intro V x hx
    have hdim_le : dimH (sectionAt K V.1 x) ≤ ENNReal.ofReal τ :=
      dimH_le_tau_of_freq (isCompact_sectionAt hK V.1 x) hτ0 fun σ hσ ↦ by
        obtain ⟨C, seq, _, hC, hfreq⟩ := hx.2 σ hσ
        exact ⟨C, seq, hC, hfreq⟩
    obtain ⟨C, seq, hseq_mem, hC, hfreq⟩ := hx.2 σ_rat hσ_low
    obtain ⟨j₀, hj₀⟩ := freqSectionSet_uniform_tolerance ha_low hfreq
    exact Set.mem_iUnion.mpr ⟨⟨⟨C, hC⟩, ⟨seq, hseq_mem⟩, j₀⟩, hx.1, hdim_le, hj₀⟩
  haveI : Countable {seq : AvgSeq // seq ∈ seqs} := hseqs.to_subtype
  have hcov_dir : {V : Gr (m + k) k | ENNReal.ofReal s < dimH (freqSectionSet K τ seqs V.1)} ⊆
      ⋃ p : {C : ℕ // 2 ≤ C} × {seq : AvgSeq // seq ∈ seqs} × ℕ,
        {V : Gr (m + k) k | ENNReal.ofReal s < dimH (R_pt p.1.1 p.2.1.1 p.2.2 V)} := by
    intro V hV
    have h1 : ENNReal.ofReal s < ⨆ p : {C : ℕ // 2 ≤ C} × {seq : AvgSeq // seq ∈ seqs} × ℕ,
        dimH (R_pt p.1.1 p.2.1.1 p.2.2 V) := by
      rw [← dimH_iUnion]
      exact lt_of_lt_of_le hV (dimH_mono (hcov_pt V))
    obtain ⟨p, hp⟩ := lt_iSup_iff.mp h1
    exact Set.mem_iUnion.mpr ⟨p, hp⟩
  have hviol_iSup : ENNReal.ofReal ((m * k : ℝ) - θ) <
      ⨆ p : {C : ℕ // 2 ≤ C} × {seq : AvgSeq // seq ∈ seqs} × ℕ,
        dimH {V : Gr (m + k) k | ENNReal.ofReal s < dimH (R_pt p.1.1 p.2.1.1 p.2.2 V)} := by
    rw [← dimH_iUnion]
    exact lt_of_lt_of_le hviol (dimH_mono hcov_dir)
  obtain ⟨⟨⟨C_cov, hC_cov⟩, ⟨seq, _⟩, j0_unif⟩, hviol_fixed⟩ := lt_iSup_iff.mp hviol_iSup
  obtain ⟨K', Q, B_chart, hK', hBox, hB_chart, hselect⟩ :=
    hSel.select_on_borel_superset K hK (R_pt C_cov seq j0_unif) (fun _ _ hx ↦ hx.1)
      θ s d_0 d_plus hθ0.le hθk hs0 hsP hPd0 hd0 hdplus (Or.inr ⟨hθ0, hviol_fixed⟩)
  let ctx : Sec4ChartCtx m k :=
    { hm := hm, hk := hk, part := part, hBand := hBand, hTr := hTr, K := K, hK := hK,
      τ := τ, hτ0 := hτ0, hτk := hτk, θ := θ, hθ0 := hθ0.le, hθk := hθk,
      hθ_nonint := Or.inr hθ_nonint, s := s, d_0 := d_0, d_plus := d_plus,
      hτs := hτs, hs0 := hs0, hsd0 := hsd0, hd0 := hd0, hdplus := hdplus, hsθ := hsθ,
      β := β, a := a, η := η, hβ_low := hβ_low, hβ_high := hβ_high, ha_low := ha_low,
      ha_high := ha_high, hη0 := hη0, hv_lt2 := hv_lt2, hx_lt := hx_lt,
      σ_rat := σ_rat, hσ_low := hσ_low, hσ_high := hσ_high,
      C_cov := C_cov, hC_cov := hC_cov, seq := seq, j0_unif := j0_unif,
      K' := K', hK' := hK', hBox := hBox, Q := Q, B_chart := B_chart, hB_chart := hB_chart }
  refine sec4_stopping_contradiction ctx hStop fun U hU hR ↦ ?_
  have hR_sub : {p : Mat k m × Z k m | p.1 ∈ matBox k m B_chart ∧ p.2 ∈ K' ∧
      (Matrix.toEuclideanLin (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ)) (glueMK m k p.2) ∈
        R_pt C_cov seq j0_unif (rotate Q (graphSubspace p.1))} ⊆ ctx.R_fixed := by
    rintro ⟨A, x⟩ ⟨hp1, hp2, hpK, hpdim, hpfreq⟩
    refine ⟨⟨hp1, ⟨hp2, hpK⟩, ?_⟩, hpfreq⟩
    exact (dimH_chart_fiber_le_sectionAt K K' Q A x).trans hpdim
  obtain ⟨ξ, σ, hσ_sf, C_ξ, C_σ, C_μ, C_ν, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ :=
    hselect U hU (hR_sub.trans hR)
  exact ⟨ξ, σ, hσ_sf, C_ξ, C_σ, C_μ, C_ν, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end SparseCovers
