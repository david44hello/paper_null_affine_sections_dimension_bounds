-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.SliceCore
import all NullSections.LineEnergy

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.FlatSlice

/-! ### Angular damping for flat slices

A maximal row of the frequency matrix
gives the full q-dimensional Gaussian decay in the angular average.
-/

open FlagShear

variable {k m q : ℕ}

private def sliceRow (x : E (m*k)) (i : Fin m) : E k :=
  WithLp.toLp 2 (unflat x i)

private theorem norm_sq_rows (x : E (m*k)) :
    ‖x‖ ^ 2 = ∑ i : Fin m, ‖sliceRow x i‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,
    ← (finProdFinEquiv (m := m) (n := k)).sum_comp (fun j ↦ x j ^ 2),
    Fintype.sum_prod_type]
  simp only [EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem exists_large_row (hm : 1 ≤ m) (x : E (m*k)) :
    ∃ i : Fin m, ‖x‖ ≤ Real.sqrt m * ‖sliceRow x i‖ := by
  have hn : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image _ (fun j : Fin m ↦ ‖sliceRow x j‖ ^ 2) hn
  refine ⟨i, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [norm_sq_rows, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  exact (Finset.sum_le_sum hi).trans_eq (by simp)

private theorem dual_row (B : Mat k q) (x : E (m*k)) (i : Fin m) :
    sliceRow (dual B x) i = LineEnergy.dualTail B.transpose (sliceRow x i) := by
  ext j
  rw [LineEnergy.dualTail_apply]
  simp only [sliceRow, dual, unflat, flat, WithLp.ofLp_toLp, Matrix.of_apply,
    Equiv.symm_apply_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply]
  simp only [mul_comm]

private theorem dual_row_sq_le (B : Mat k q) (x : E (m*k)) (i : Fin m) :
    ‖LineEnergy.dualTail B.transpose (sliceRow x i)‖ ^ 2 ≤ ‖dual B x‖ ^ 2 := by
  rw [← dual_row, norm_sq_rows (dual B x)]
  exact Finset.single_le_sum (f := fun j ↦ ‖sliceRow (dual B x) j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

attribute [local instance] matrixVolume_isAddHaarMeasure

/-- Transpose preserves Haar volume up to a scalar. The half-unit boxes
on both sides have mass one, so the scalar is one. -/
private theorem lintegral_transpose (g : Mat q k → ℝ≥0∞) :
    (∫⁻ B, g B.transpose ∂matrixLaw k q (1/2)) =
      ∫⁻ U, g U ∂matrixLaw q k (1/2) := by
  let e : Mat k q ≃L[ℝ] Mat q k :=
    (Matrix.transposeLinearEquiv (Fin q) (Fin k) ℝ ℝ).toContinuousLinearEquiv
  have he : MeasurableEmbedding (fun B : Mat k q ↦ B.transpose) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hhaar : Measure.IsAddHaarMeasure ((matrixVolume k q).map (fun B ↦ B.transpose)) :=
    e.isAddHaarMeasure_map (matrixVolume k q)
  have : LocallyCompactSpace (Mat q k) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin q → ℝ))
  have : SecondCountableTopology (Mat q k) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin q → ℝ))
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (matrixVolume k q).map (fun B ↦ B.transpose) =
      a • matrixVolume q k := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hpre : (fun B : Mat k q ↦ B.transpose) ⁻¹' matBox q k (1/2) = matBox k q (1/2) := by
    ext B
    exact ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩
  have h := he.restrict_map (matrixVolume k q) (matBox q k (1/2))
  rw [hpre, ha, Measure.restrict_smul] at h
  change a • matrixLaw q k (1/2) = (matrixLaw k q (1/2)).map (fun B ↦ B.transpose) at h
  have hmass := congrArg (fun μ : Measure (Mat q k) ↦ μ univ) h
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, he.map_apply, preimage_univ,
    matrixLaw_univ, matrixLaw_univ] at hmass
  have ha1 : a = 1 := by norm_num at hmass; exact hmass
  rw [← he.lintegral_map g, ← h, ha1, one_smul]

private theorem lintegral_exp_le (q : ℕ) :
    (∫⁻ y : E q, ENNReal.ofReal (Real.exp (-‖y‖ ^ 2))) ≤
      ENNReal.ofReal (bandGaussianMass q) := by
  calc
    _ ≤ ∫⁻ y : E q, ENNReal.ofReal (gaussianWeight 1 y) := by
      refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
      simp only [gaussianWeight, Real.one_rpow, one_mul, one_pow, mul_one, Real.exp_le_exp]
      linarith [sq_nonneg ‖y‖]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianWeight zero_lt_one)
        (ae_of_all _ fun y ↦ by unfold gaussianWeight; positivity),
        integral_gaussianWeight zero_lt_one]

private theorem bandHeat_sq_le (r : ℝ) (B : Mat k q) (x : E (m*k)) (i : Fin m) :
    bandHeat r (dual B x) ^ 2 ≤
      Real.exp (-‖LineEnergy.dualTail B.transpose (r • sliceRow x i)‖ ^ 2) := by
  have hscale : LineEnergy.dualTail B.transpose (r • sliceRow x i) =
      r • LineEnergy.dualTail B.transpose (sliceRow x i) := by
    rw [LineEnergy.dualTail, LineEnergy.dualTail, map_smul, smul_neg]
  rw [bandHeat, sq, ← Real.exp_add, Real.exp_le_exp, hscale, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  linarith [mul_le_mul_of_nonneg_left (dual_row_sq_le B x i) (sq_nonneg r)]

private theorem angular_at_scale {r t : ℝ} (ht : 0 < t) (x : E (m*k)) (i : Fin m)
    (hlo : 1/2 ≤ t * ‖r • sliceRow x i‖) :
    (∫⁻ B, ENNReal.ofReal (bandHeat r (dual B x) ^ 2) ∂matrixLaw k q (1/2)) ≤
      LineEnergy.boxConst q k * ENNReal.ofReal (t ^ q) *
        ENNReal.ofReal (bandGaussianMass q) := by
  let f := fun y : E q ↦ ENNReal.ofReal (Real.exp (-‖y‖ ^ 2))
  have hf : Measurable f := by unfold f; fun_prop
  let g := fun U : Mat q k ↦ f (LineEnergy.dualTail U (r • sliceRow x i))
  calc
    _ ≤ ∫⁻ B, g B.transpose ∂matrixLaw k q (1/2) :=
      lintegral_mono fun B ↦ ENNReal.ofReal_le_ofReal (bandHeat_sq_le r B x i)
    _ = ∫⁻ U, g U ∂matrixLaw q k (1/2) := lintegral_transpose g
    _ ≤ ∫⁻ U, g U ∂matrixLaw q k 2 :=
      lintegral_mono' (matrixLaw_mono (by norm_num)) le_rfl
    _ ≤ LineEnergy.boxConst q k * ENNReal.ofReal (t ^ q) * ∫⁻ y, f y :=
      LineEnergy.dualTail_scaled ht hlo hf
    _ ≤ _ := mul_le_mul_right (lintegral_exp_le q) _

/-- Averaging the squared Gaussian multiplier over the angular box gains
q powers of the scaled frequency, uniformly in the slice direction. -/
theorem angular_damping (_hk : 1 ≤ k) (hm : 1 ≤ m) (_hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ x : E (m*k), 0 < ‖x‖ →
      (∫⁻ B, ENNReal.ofReal (bandHeat r (dual B x) ^ 2) ∂matrixLaw k q (1/2)) ≤
        ENNReal.ofReal (C * (r * ‖x‖) ^ (-(q : ℝ))) := by
  have hbox := ENNReal.toReal_pos (LineEnergy.boxConst_pos q k).ne'
    (LineEnergy.boxConst_ne_top q k)
  have hmass := bandGaussianMass_pos q
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  refine ⟨(LineEnergy.boxConst q k).toReal * Real.sqrt m ^ q * bandGaussianMass q,
    by positivity, ?_⟩
  intro r hr x hx
  obtain ⟨i, hi⟩ := exists_large_row hm x
  let t := Real.sqrt m / (r * ‖x‖)
  have ht : 0 < t := div_pos hs (mul_pos hr hx)
  have hlo : 1/2 ≤ t * ‖r • sliceRow x i‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    unfold t
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hr hx)]
    linarith only [mul_le_mul_of_nonneg_left hi hr.le, mul_pos hr hx]
  refine (angular_at_scale (q := q) ht x i hlo).trans_eq ?_
  conv_lhs => rw [← ENNReal.ofReal_toReal (LineEnergy.boxConst_ne_top q k)]
  rw [← ENNReal.ofReal_mul hbox.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_neg (mul_pos hr hx).le, Real.rpow_natCast]
  unfold t
  rw [div_pow, div_eq_mul_inv]
  ring

end NullSections.FlatSlice
