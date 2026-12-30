-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.FlagShear
public import NullSections.ProjectFlag

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Annular Fourier energy of the projection within a flag

The output frequency ξ lifts to (ξ, -Uᵀξ). Translating U by a rank-one
matrix averages the second component over a ball of radius ‖ξ‖.
-/

variable {q m : ℕ}

attribute [local instance] matrixLaw_isFinite

/-- Outer cutoff for the lifted annulus in graph coordinates. -/
def flagAnnulusRadius (q m : ℕ) : ℝ := 2 * Real.sqrt (1 + (q : ℝ) * m)

theorem flagAnnulusRadius_ge_two (q m : ℕ) : 2 ≤ flagAnnulusRadius q m := by
  unfold flagAnnulusRadius
  exact le_mul_of_one_le_right (by norm_num)
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))

/-- Cost of averaging over the unnormalized unit matrix box. -/
def flagAnnulusConst (q m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ q) * (flagUnitVol q)⁻¹ * matrixLaw q m 2 univ

theorem flagAnnulusConst_pos (q m : ℕ) : 0 < flagAnnulusConst q m :=
  ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (ENNReal.inv_ne_zero.mpr measure_closedBall_lt_top.ne)).ne'
    (FlagShear.matrixLaw_univ_pos q m (by norm_num)).ne'

theorem flagAnnulusConst_ne_top (q m : ℕ) : flagAnnulusConst q m ≠ ∞ := by
  have hv : flagUnitVol q ≠ 0 := (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'
  unfold flagAnnulusConst
  finiteness

private def dualTail (U : Mat q m) (ξ : E m) : E q :=
  -Matrix.toEuclideanLin U.transpose ξ

private theorem dualTail_apply (U : Mat q m) (ξ : E m) (j : Fin q) :
    dualTail U ξ j = -∑ i, U i j * ξ i := rfl

private theorem continuous_dualTail :
    Continuous fun p : Mat q m × E m ↦ dualTail p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  change Continuous fun p : Mat q m × E m ↦ -∑ i, p.1 i j * p.2 i
  refine Continuous.neg (continuous_finsetSum _ fun i _ ↦ ?_)
  exact (continuous_fst.matrix_elem i j).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)

private theorem flag_inner (x y : E m × E q) :
    inner ℝ (flagCoords x) (flagCoords y) =
      inner ℝ x.1 y.1 + inner ℝ x.2 y.2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, flagCoords, glueMK]
  simp

private theorem project_inner (U : Mat q m) (x : E m × E q) (ξ : E m) :
    inner ℝ (FlagShear.project U x) ξ =
      inner ℝ (flagCoords x) (flagCoords (ξ, dualTail U ξ)) := by
  have hadj : Matrix.toEuclideanLin U.transpose = (Matrix.toEuclideanLin U).adjoint := by
    simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint U
  rw [flag_inner, FlagShear.project, inner_sub_left]
  simp only [dualTail, hadj, inner_neg_right, LinearMap.adjoint_inner_right, sub_eq_add_neg]

private theorem charFun_project (ν : Measure (E m × E q)) (U : Mat q m) (ξ : E m) :
    charFun (ν.map (FlagShear.project U)) ξ =
      charFun (ν.map flagCoords) (flagCoords (ξ, dualTail U ξ)) := by
  rw [charFun_apply, charFun_apply,
    integral_map (FlagShear.continuous_project U).measurable.aemeasurable (by fun_prop),
    integral_map continuous_flagCoords.measurable.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [project_inner])

private theorem dualTail_norm_sq_le {U : Mat q m} (hU : U ∈ matBox q m 1) (ξ : E m) :
    ‖dualTail U ξ‖ ^ 2 ≤ (q : ℝ) * ((m : ℝ) * ‖ξ‖ ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin q, (m : ℝ) * ‖ξ‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [dualTail_apply, neg_sq]
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ U i j * ξ i)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, EuclideanSpace.real_norm_sq_eq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
      rw [mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hU i j) 2
    _ = _ := by simp

private theorem lift_mem {U : Mat q m} (hU : U ∈ matBox q m 1)
    {t : ℝ} (ht : 0 < t) {ξ : E m} (hlo : 1/2 ≤ t * ‖ξ‖) (hhi : t * ‖ξ‖ ≤ 2) :
    1/2 ≤ t * ‖flagCoords (ξ, dualTail U ξ)‖ ∧
      t * ‖flagCoords (ξ, dualTail U ξ)‖ ≤ flagAnnulusRadius q m := by
  constructor
  · refine hlo.trans (mul_le_mul_of_nonneg_left ?_ ht.le)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [flagCoords_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have h : ‖flagCoords (ξ, dualTail U ξ)‖ ≤ ‖ξ‖ * Real.sqrt (1 + (q : ℝ) * m) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [flagCoords_norm_sq, mul_pow, Real.sq_sqrt (by positivity)]
      exact (add_le_add le_rfl (dualTail_norm_sq_le hU ξ)).trans_eq (by dsimp; ring)
    refine (mul_le_mul_of_nonneg_left h ht.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhi (Real.sqrt_nonneg _)

/-- Factor the translating matrix through a single coordinate, so both factors
are in their unit boxes. Subtraction shifts the dual frequency by a. -/
private theorem dualTail_translate {ξ : E m} (hξ : ξ ≠ 0) {a : E q}
    (ha : a ∈ Metric.closedBall (0 : E q) ‖ξ‖) {f : E q → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U, f (dualTail U ξ) ∂matrixLaw q m 1) ≤
      ∫⁻ U, f (dualTail U ξ - a) ∂matrixLaw q m 2 := by
  let R : Mat 1 m := Matrix.of fun i _ ↦ ξ i / ‖ξ‖
  let S : Mat q 1 := Matrix.of fun _ j ↦ a j / ‖ξ‖
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hR : R ∈ matBox 1 m 1 := by
    intro i j
    change |ξ i / ‖ξ‖| ≤ 1
    rw [abs_div, abs_of_pos hn, div_le_one hn]
    exact PiLp.norm_apply_le ξ i
  have hS : S ∈ matBox q 1 1 := by
    intro i j
    change |a j / ‖ξ‖| ≤ 1
    rw [abs_div, abs_of_pos hn, div_le_one hn]
    exact (PiLp.norm_apply_le a j).trans (mem_closedBall_zero_iff.mp ha)
  have hshift (U : Mat q m) : dualTail (U - R * S) ξ = dualTail U ξ + a := by
    ext j
    have hsum : ∑ i, (U - R * S) i j * ξ i =
        ∑ i, U i j * ξ i - a j / ‖ξ‖ ^ 2 * ∑ i, (ξ i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, R, S, Matrix.of_apply]
      ring
    rw [dualTail_apply, hsum, ← EuclideanSpace.real_norm_sq_eq, div_mul_cancel₀ _ (by positivity),
      PiLp.add_apply, dualTail_apply]
    ring
  have hsub : Measurable (fun U : Mat q m ↦ U - R * S) :=
    (Homeomorph.subRight (R * S)).continuous.measurable
  have hg : Measurable (fun U : Mat q m ↦ f (dualTail U ξ - a)) :=
    hf.comp ((continuous_dualTail.comp (continuous_id.prodMk continuous_const)).measurable.sub
      measurable_const)
  have hμ : (matrixLaw q m 1).map (fun U ↦ U - R * S) ≤ matrixLaw q m 2 := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using FlagShear.map_sub_matrixLaw_le 1 hS hR
  refine le_trans ?_ (lintegral_mono' hμ le_rfl)
  rw [lintegral_map hg hsub]
  simp only [hshift, add_sub_cancel_right, le_refl]

/-- The q-dimensional ball volume accounts for the full frequency Jacobian. -/
private theorem dualTail_average {ξ : E m} (hξ : ξ ≠ 0) {f : E q → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (‖ξ‖ ^ q) * flagUnitVol q *
        (∫⁻ U, f (dualTail U ξ) ∂matrixLaw q m 1) ≤
      matrixLaw q m 2 univ * ∫⁻ η, f η := by
  have hvol : volume (Metric.closedBall (0 : E q) ‖ξ‖) =
      ENNReal.ofReal (‖ξ‖ ^ q) * flagUnitVol q := by
    rw [Measure.addHaar_closedBall' volume _ (norm_nonneg ξ), finrank_euclideanSpace_fin]
    rfl
  have hm : Measurable (fun p : E q × Mat q m ↦ f (dualTail p.2 ξ - p.1)) :=
    hf.comp ((continuous_dualTail.measurable.comp (measurable_snd.prodMk measurable_const)).sub
      measurable_fst)
  calc
    _ = ∫⁻ _a in Metric.closedBall (0 : E q) ‖ξ‖,
        ∫⁻ U, f (dualTail U ξ) ∂matrixLaw q m 1 := by rw [setLIntegral_const, hvol, mul_comm]
    _ ≤ ∫⁻ a in Metric.closedBall (0 : E q) ‖ξ‖,
        ∫⁻ U, f (dualTail U ξ - a) ∂matrixLaw q m 2 :=
      setLIntegral_mono' measurableSet_closedBall fun _ ha ↦ dualTail_translate hξ ha hf
    _ ≤ ∫⁻ a, ∫⁻ U, f (dualTail U ξ - a) ∂matrixLaw q m 2 := setLIntegral_le_lintegral _ _
    _ = ∫⁻ U, ∫⁻ a, f (dualTail U ξ - a) ∂volume ∂matrixLaw q m 2 :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ _U, (∫⁻ η, f η) ∂matrixLaw q m 2 :=
      lintegral_congr fun U ↦ lintegral_sub_left_eq_self f (dualTail U ξ)
    _ = _ := by rw [lintegral_const, mul_comm]

private theorem dualTail_scaled {t : ℝ} (ht : 0 < t) {ξ : E m} (hlo : 1/2 ≤ t * ‖ξ‖)
    {f : E q → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U, f (dualTail U ξ) ∂matrixLaw q m 1) ≤
      flagAnnulusConst q m * ENNReal.ofReal (t ^ q) * ∫⁻ η, f η := by
  have hξ : ξ ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hlo
    norm_num at hlo
  let c := ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (t ^ q)
  have hc : 1 ≤ c * ENNReal.ofReal (‖ξ‖ ^ q) := by
    unfold c
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← mul_pow, ← mul_pow, ENNReal.one_le_ofReal]
    exact one_le_pow₀ (by linarith)
  have hv : (flagUnitVol q)⁻¹ * flagUnitVol q = 1 :=
    ENNReal.inv_mul_cancel (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  calc
    _ ≤ (c * ENNReal.ofReal (‖ξ‖ ^ q)) *
        (∫⁻ U, f (dualTail U ξ) ∂matrixLaw q m 1) := le_mul_of_one_le_left' hc
    _ = (c * (flagUnitVol q)⁻¹) * (ENNReal.ofReal (‖ξ‖ ^ q) * flagUnitVol q *
        (∫⁻ U, f (dualTail U ξ) ∂matrixLaw q m 1)) := by
      rw [← one_mul (c * _), ← hv]
      ac_rfl
    _ ≤ c * (flagUnitVol q)⁻¹ * (matrixLaw q m 2 univ * ∫⁻ η, f η) :=
      mul_le_mul_right (dualTail_average hξ hf) _
    _ = _ := by unfold c flagAnnulusConst; ac_rfl

private theorem measurable_annulus (d : ℕ) (t R : ℝ) :
    MeasurableSet {ξ : E d | 1/2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ R} := by
  have hm : Measurable (fun ξ : E d ↦ t * ‖ξ‖) := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

/-- Tonelli over the output annulus, followed by the volume-preserving
concatenation of the two frequency blocks. -/
private theorem lift_lintegral_le {t : ℝ} (ht : 0 < t)
    {F : E (m+q) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ U, ∫⁻ ξ in {ξ : E m | 1/2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ 2},
      F (flagCoords (ξ, dualTail U ξ)) ∂volume ∂matrixLaw q m 1) ≤
    flagAnnulusConst q m * ENNReal.ofReal (t ^ q) * ∫⁻ ζ, F ζ := by
  let A := {ξ : E m | 1/2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ 2}
  let K := flagAnnulusConst q m * ENNReal.ofReal (t ^ q)
  have hm : Measurable (fun p : E m × E q ↦ F (flagCoords p)) :=
    hF.comp continuous_flagCoords.measurable
  have hU : Measurable (fun p : Mat q m × E m ↦ F (flagCoords (p.2, dualTail p.1 p.2))) :=
    hm.comp (measurable_snd.prodMk continuous_dualTail.measurable)
  calc
    _ = ∫⁻ ξ in A, ∫⁻ U, F (flagCoords (ξ, dualTail U ξ)) ∂matrixLaw q m 1 :=
      lintegral_lintegral_swap hU.aemeasurable
    _ ≤ ∫⁻ ξ in A, K * ∫⁻ η : E q, F (flagCoords (ξ, η)) := by
      refine setLIntegral_mono' (measurable_annulus m t 2) fun ξ hξ ↦ ?_
      exact dualTail_scaled ht hξ.1 (hm.comp measurable_prodMk_left)
    _ ≤ ∫⁻ ξ : E m, K * ∫⁻ η : E q, F (flagCoords (ξ, η)) := setLIntegral_le_lintegral _ _
    _ = K * ∫⁻ p : E m × E q, F (flagCoords p) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (flagAnnulusConst_ne_top _ _)
        ENNReal.ofReal_ne_top)]
      exact congrArg (K * ·) (lintegral_prod _ hm.aemeasurable).symm
    _ = _ := congrArg (K * ·) (volume_flagCoords.lintegral_comp hF)

/-- Averaged annular energy for projection inside the intermediate flag.
The constants are independent of the scale and of the finite positive measure.
The inner cutoff excludes zero, so no dimension hypothesis is needed. -/
theorem flagAnnulus_le (ν : Measure (E m × E q)) [IsFiniteMeasure ν] {t : ℝ} (ht : 0 < t) :
    (∫⁻ U, ∫⁻ ξ in {ξ : E m | 1/2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ 2},
      ENNReal.ofReal (‖charFun (ν.map (FlagShear.project U)) ξ‖ ^ 2)
        ∂volume ∂matrixLaw q m 1) ≤
    flagAnnulusConst q m * ENNReal.ofReal (t ^ q) *
      ∫⁻ ζ in {ζ : E (m+q) | 1/2 ≤ t * ‖ζ‖ ∧ t * ‖ζ‖ ≤ flagAnnulusRadius q m},
        ENNReal.ofReal (‖charFun (ν.map flagCoords) ζ‖ ^ 2) := by
  let B := {ζ : E (m+q) | 1/2 ≤ t * ‖ζ‖ ∧ t * ‖ζ‖ ≤ flagAnnulusRadius q m}
  let F := fun ζ ↦ ENNReal.ofReal (‖charFun (ν.map flagCoords) ζ‖ ^ 2)
  have hF : Measurable F := (measurable_charFun.norm.pow_const 2).ennreal_ofReal
  have hB : MeasurableSet B := measurable_annulus _ _ _
  rw [← lintegral_indicator hB F]
  refine le_trans ?_ (lift_lintegral_le ht (hF.indicator hB))
  refine lintegral_mono_ae ?_
  filter_upwards [ae_iff.mpr (matrixLaw_compl_matBox q m 1)] with U hU
  refine setLIntegral_mono' (measurable_annulus m t 2) fun ξ hξ ↦ ?_
  have hmem : flagCoords (ξ, dualTail U ξ) ∈ B := lift_mem hU ht hξ.1 hξ.2
  rw [charFun_project, indicator_of_mem hmem]

/-- The low-frequency ball only costs its volume, the mass of the unit
matrix box, and the square of the mass of the original measure. -/
theorem flagLowBall_le (ν : Measure (E m × E q)) [IsFiniteMeasure ν] (R : ℝ) :
    (∫⁻ U, ∫⁻ ξ in Metric.closedBall (0 : E m) R,
      ENNReal.ofReal (‖charFun (ν.map (FlagShear.project U)) ξ‖ ^ 2)
        ∂volume ∂matrixLaw q m 1) ≤
    (matrixLaw q m 1 univ * volume (Metric.closedBall (0 : E m) R)) * (ν univ) ^ 2 := by
  calc
    _ ≤ ∫⁻ _U, ∫⁻ _ξ in Metric.closedBall (0 : E m) R, (ν univ) ^ 2
          ∂volume ∂matrixLaw q m 1 := by
      refine lintegral_mono fun U ↦ lintegral_mono fun ξ ↦ ?_
      refine (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ξ) 2)).trans ?_
      rw [ENNReal.ofReal_pow measureReal_nonneg, Measure.real, ENNReal.ofReal_toReal
        (measure_ne_top _ _), Measure.map_apply (FlagShear.continuous_project U).measurable
        MeasurableSet.univ, preimage_univ]
    _ = _ := by rw [setLIntegral_const, lintegral_const]; ac_rfl

end NullSections
