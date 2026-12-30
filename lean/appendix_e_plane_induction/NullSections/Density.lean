-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Targets
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory
variable {k m j : ℕ} {s B M : ℝ} {P : Chart k m}

private theorem density_measurableSet_matBox (k m : ℕ) (B : ℝ) :
    MeasurableSet (matBox k m B) := by
  simp only [matBox, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
    (isClosed_le (continuous_id.matrix_elem i l).abs continuous_const).measurableSet

/-- The matrix box has finite volume, also when k or m is zero or B is negative. -/
theorem matrixVolume_matBox_lt_top (k m : ℕ) (B : ℝ) :
    matrixVolume k m (matBox k m B) < ∞ := by
  have hm : Measurable (Matrix.of : (Fin m → Fin k → ℝ) → Mat k m) :=
    continuous_id.matrixOf.measurable
  rw [matrixVolume, Measure.map_apply hm (density_measurableSet_matBox k m B)]
  refine lt_of_le_of_lt (measure_mono ?_)
    (isCompact_Icc (a := fun (_ : Fin m) (_ : Fin k) ↦ -B)
      (b := fun _ _ ↦ B)).measure_lt_top
  intro A hA
  exact ⟨fun i l ↦ (abs_le.mp (hA i l)).1, fun i l ↦ (abs_le.mp (hA i l)).2⟩

/-- The matrix law of a box is a finite measure. -/
theorem matrixLaw_isFinite (k m : ℕ) (B : ℝ) : IsFiniteMeasure (matrixLaw k m B) := by
  constructor
  rw [matrixLaw, Measure.restrict_apply_univ]
  exact matrixVolume_matBox_lt_top k m B

/-- The matrix law gives no mass to the complement of its box. -/
theorem matrixLaw_compl_matBox (k m : ℕ) (B : ℝ) :
    matrixLaw k m B (matBox k m B)ᶜ = 0 :=
  ae_iff.mp (ae_restrict_mem (μ := matrixVolume k m) (density_measurableSet_matBox k m B))

/-- A direction law with bounded density is the matrix law times a measurable weight. The weight
is bounded at every matrix and zero off the box. -/
theorem BoundedDensity.exists_weight (hd : BoundedDensity P B) :
    ∃ C : ℝ, 0 < C ∧ ∃ w : Mat k m → ℝ≥0∞, Measurable w ∧
      (∀ A, w A ≤ ENNReal.ofReal C) ∧ (∀ A ∉ matBox k m B, w A = 0) ∧
      (matrixLaw k m B).withDensity w = P.ξ := by
  obtain ⟨c, hc⟩ := hd
  let μ := matrixLaw k m B
  have : IsFiniteMeasure μ := matrixLaw_isFinite k m B
  have hac : P.ξ ≪ μ := Measure.absolutelyContinuous_of_le_smul hc
  have hle : P.ξ.rnDeriv μ ≤ᵐ[μ] fun _ ↦ (c : ℝ≥0∞) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun S _ _ ↦ ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le S).trans (hc S)
  let w := (matBox k m B).indicator (fun A ↦ min (P.ξ.rnDeriv μ A) (c : ℝ≥0∞))
  refine ⟨(c : ℝ) + 1, by positivity, w,
    ((Measure.measurable_rnDeriv _ _).min measurable_const).indicator
      (density_measurableSet_matBox k m B), ?_, fun A hA ↦ indicator_of_notMem hA _, ?_⟩
  · intro A
    have h : (c : ℝ≥0∞) ≤ ENNReal.ofReal ((c : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    by_cases hA : A ∈ matBox k m B
    · exact (indicator_of_mem hA _).le.trans ((min_le_right _ _).trans h)
    · exact (indicator_of_notMem hA _).le.trans zero_le
  · have hmem : ∀ᵐ A ∂μ, A ∈ matBox k m B := ae_iff.mpr (matrixLaw_compl_matBox k m B)
    refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ hac)
    filter_upwards [hmem, hle] with A hA hleA
    exact (indicator_of_mem hA _).trans (min_eq_left hleA)

section Rescale

variable {w : Mat k m → ℝ≥0∞} {C : ℝ} {Q : Chart k m}

/-- Move a bounded weight from the matrix law to the spatial kernel. -/
private theorem rescale_chart (hw : Measurable w) (hle : ∀ A, w A ≤ ENNReal.ofReal C)
    (hξ : (matrixLaw k m B).withDensity w = P.ξ) :
    ∃ Q : Chart k m, Q.K = P.K ∧ Q.ξ = matrixLaw k m B ∧
      (∀ A, Q.σ A = w A • P.σ A) ∧ Q.joint = P.joint := by
  let σ : Kernel (Mat k m) (Z k m) :=
    ⟨fun A ↦ w A • P.σ A, by
      refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
      exact hw.mul (P.σ.measurable_coe hS)⟩
  have hσ : IsFiniteKernel σ := by
    obtain ⟨D, hD, hD'⟩ := P.finiteKernel.exists_univ_le
    refine ⟨ENNReal.ofReal C * D, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD, fun A ↦ ?_⟩
    change w A * P.σ A univ ≤ _
    exact mul_le_mul' (hle A) (hD' A)
  let Q : Chart k m := ⟨P.K, matrixLaw k m B, σ, matrixLaw_isFinite k m B, hσ⟩
  refine ⟨Q, rfl, rfl, fun _ ↦ rfl, ?_⟩
  ext S hS
  rw [Chart.joint, Chart.joint, jointSpatialMeasure_apply _ _ hS,
    jointSpatialMeasure_apply _ _ hS, ← hξ, lintegral_withDensity_eq_lintegral_mul _ hw
      (Kernel.measurable_kernel_prodMk_left (κ := P.σ) hS)]
  rfl

/-- A bound on the original measure is only needed where the weight is nonzero. -/
private theorem rescale_le {u : ℝ≥0∞} {t : ℝ} (hC : 0 < C) (hu : u ≤ ENNReal.ofReal C)
    {x : ℝ≥0∞} (hx : u ≠ 0 → x ≤ ENNReal.ofReal t) :
    u * x ≤ ENNReal.ofReal (C * t) := by
  rw [ENNReal.ofReal_mul hC.le]
  by_cases h : u = 0
  · simp [h]
  · exact mul_le_mul' hu (hx h)

private theorem rescale_valid (hP : P.Valid j s B M) (hC : 0 < C)
    (hw : Measurable w) (hle : ∀ A, w A ≤ ENNReal.ofReal C)
    (hξ : (matrixLaw k m B).withDensity w = P.ξ)
    (hK : Q.K = P.K) (hlaw : Q.ξ = matrixLaw k m B)
    (hσ : ∀ A, Q.σ A = w A • P.σ A) (hjoint : Q.joint = P.joint) :
    Q.Valid j s B (C * M) := by
  have transfer {F : Mat k m → Prop} (h : ∀ᵐ A ∂P.ξ, F A) :
      ∀ᵐ A ∂Q.ξ, w A ≠ 0 → F A := by
    rw [hlaw, ← ae_withDensity_iff hw, hξ]
    exact h
  refine ⟨hK.symm ▸ hP.compact, hlaw.symm ▸ matrixLaw_compl_matBox k m B, ?_, ?_, ?_, ?_⟩
  · filter_upwards [transfer hP.onK] with A hA
    rw [hK, hσ, smul_apply, smul_eq_mul]
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr hA)
  · filter_upwards [transfer hP.bounded] with A hA
    rw [hσ, smul_apply, smul_eq_mul]
    exact rescale_le hC (hle A) hA
  · filter_upwards [transfer hP.growth] with A hA
    intro t ht ht1 x
    rw [hσ, smul_apply, smul_eq_mul, mul_assoc]
    exact rescale_le hC (hle A) (fun h ↦ hA h t ht ht1 x)
  · rw [hjoint, hK]
    exact hP.zero

/-- A zero weight kills the entire conditional measure, hence gives no joint samples. -/
private theorem rescale_weight_pos (hw : Measurable w) (hle : ∀ A, w A ≤ ENNReal.ofReal C)
    (hσ : ∀ A, Q.σ A = w A • P.σ A) :
    ∀ᵐ p ∂Q.joint, 0 < (w p.1).toReal := by
  have hne : ∀ᵐ p ∂Q.joint, w p.1 ≠ 0 := by
    have hm : MeasurableSet {p : Sample k m | w p.1 = 0} :=
      measurableSet_eq_fun (hw.comp measurable_fst) measurable_const
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [Chart.joint, jointSpatialMeasure_apply _ _ hm, ← lintegral_zero (μ := Q.ξ)]
    refine lintegral_congr fun A ↦ ?_
    rw [hσ]
    by_cases hA : w A = 0
    · simp [hA]
    · simp [preimage, hA]
  filter_upwards [hne] with p hp
  exact ENNReal.toReal_pos hp ((hle p.1).trans_lt ENNReal.ofReal_lt_top).ne

/-- Only the output factor scales. The average is the second marginal of the same joint. -/
private theorem rescale_product (hσ : ∀ A, Q.σ A = w A • P.σ A)
    (hjoint : Q.joint = P.joint) (n : ℕ) (p : Sample k m) :
    Q.product n p = (w p.1).toReal * P.product n p := by
  have havg : Q.avg = P.avg := by rw [← Q.snd_map, ← P.snd_map, hjoint]
  have hout : Q.out p.1 = w p.1 • P.out p.1 := by
    have hm : Measurable (PA p.1) :=
      (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
    change (Q.σ p.1).map (PA p.1) = w p.1 • (P.σ p.1).map (PA p.1)
    rw [hσ, Measure.map_smul _ hm.aemeasurable]
  unfold Chart.product Chart.q Chart.pOut
  rw [havg, hout, smul_apply, smul_eq_mul, ENNReal.toReal_mul, mul_left_comm]

end Rescale

/-- If every valid chart with the matrix law has product exponent 2s, then so does a valid chart
whose direction law has a bounded density. -/
theorem Chart.Valid.exponent_of_boundedDensity (hP : P.Valid j s B M)
    (_hB : 0 < B) (hM : 0 < M) (_hs : 0 < s) (hd : BoundedDensity P B)
    (h : ∀ (P' : Chart k m) (M' : ℝ), 0 < M' → P'.Valid j s B M' →
      P'.ξ = matrixLaw k m B → P'.Exponent (2*s)) :
    P.Exponent (2*s) := by
  obtain ⟨C, hC, w, hw, hle, _, hξ⟩ := hd.exists_weight
  obtain ⟨Q, hK, hlaw, hσ, hjoint⟩ := rescale_chart hw hle hξ
  have hQ := rescale_valid hP hC hw hle hξ hK hlaw hσ hjoint
  have hexp := h Q (C * M) (mul_pos hC hM) hQ hlaw
  unfold Chart.Exponent
  rw [← hjoint]
  filter_upwards [rescale_weight_pos hw hle hσ, hexp] with p hp he
  intro z hz
  obtain ⟨t, hzt, ht⟩ := exists_between hz
  filter_upwards [he t ht, absorb_constant (C := (w p.1).toReal⁻¹) hzt] with n hn hc
  refine le_trans ((le_inv_mul_iff₀ hp).mpr ?_) hc
  rwa [← rescale_product hσ hjoint]

/-- A valid chart whose direction law has a bounded density has the same samples as a valid chart
with the plain matrix law. The individual measures of the new chart vanish off the box. -/
theorem Chart.Valid.to_matrixLaw (hP : P.Valid j s B M) (hM : 0 < M) (hd : BoundedDensity P B) :
    ∃ (Q : Chart k m) (M' : ℝ), 0 < M' ∧ Q.Valid j s B M' ∧ Q.ξ = matrixLaw k m B ∧
      (∀ A ∉ matBox k m B, Q.σ A = 0) ∧ Q.joint = P.joint := by
  obtain ⟨C, hC, w, hw, hle, hoff, hξ⟩ := hd.exists_weight
  obtain ⟨Q, hK, hlaw, hσ, hjoint⟩ := rescale_chart hw hle hξ
  refine ⟨Q, C*M, mul_pos hC hM, rescale_valid hP hC hw hle hξ hK hlaw hσ hjoint, hlaw,
    fun A hA => ?_, hjoint⟩
  rw [hσ, hoff A hA, zero_smul]

end NullSections
