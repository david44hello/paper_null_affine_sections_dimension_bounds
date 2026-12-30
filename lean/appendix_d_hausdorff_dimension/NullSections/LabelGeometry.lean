-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Targets

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m : ℕ}

/-- Product Lebesgue measure on the entries is additive Haar measure on matrix space. -/
theorem matrixVolume_isAddHaarMeasure (k m : ℕ) :
    Measure.IsAddHaarMeasure (matrixVolume k m) := by
  let e : (Fin m → Fin k → ℝ) ≃ₗ[ℝ] Mat k m := Matrix.ofLinearEquiv ℝ
  exact e.toContinuousLinearEquiv.isAddHaarMeasure_map volume

attribute [local instance] matrixVolume_isAddHaarMeasure

namespace Frame

variable (L : Frame k m)

theorem H_pos (hw : ∀ i, 0 < L.width i) : 0 < L.H :=
  Finset.prod_pos fun i _ ↦ hw i

theorem abs_det_scaling (hw : ∀ i, 0 < L.width i) :
    |L.scaling.det| = L.H⁻¹ := by
  have ho : |L.orth.val.det| = 1 := by
    rw [← Real.norm_eq_abs]
    exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary L.orth.property)
  rw [scaling, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib,
    abs_mul, ho, mul_one, abs_inv]
  exact congrArg Inv.inv (abs_of_pos (L.H_pos hw))

theorem isUnit_det_scaling (hw : ∀ i, 0 < L.width i) : IsUnit L.scaling.det := by
  rw [isUnit_iff_ne_zero, ← abs_pos, L.abs_det_scaling hw]
  exact inv_pos.mpr (L.H_pos hw)

/-! ### Spatial coordinates and graph fibers -/

/-- Rescale the output of a graph projection by the rows of the frame. -/
def outputEquiv (hw : ∀ i, 0 < L.width i) : E m ≃L[ℝ] E m :=
  (LinearEquiv.ofLinearMap (Matrix.toEuclideanLin L.scaling)
    (Matrix.toEuclideanLin L.scaling⁻¹)
    (by rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ (L.isUnit_det_scaling hw),
      Matrix.toLpLin_one])
    (by rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ (L.isUnit_det_scaling hw),
      Matrix.toLpLin_one])).toContinuousLinearEquiv

@[simp] theorem outputEquiv_apply (hw : ∀ i, 0 < L.width i) (u : E m) :
    L.outputEquiv hw u = Matrix.toEuclideanLin L.scaling u := rfl

theorem outputEquiv_symm_apply (hw : ∀ i, 0 < L.width i) (u : E m) :
    (L.outputEquiv hw).symm u = Matrix.toEuclideanLin L.scaling⁻¹ u := rfl

/-- Shear by the center of the label, then apply the row scaling. -/
def spatial : Z k m →L[ℝ] Z k m :=
  letI : ContinuousSMul ℝ (Z k m) := Prod.continuousSMul
  let fst := LinearMap.fst ℝ (E k) (E m)
  let snd := LinearMap.snd ℝ (E k) (E m)
  (fst.prod (Matrix.toEuclideanLin L.scaling ∘ₗ
    (snd - Matrix.toEuclideanLin L.center ∘ₗ fst))).toContinuousLinearMap

theorem spatial_apply (x : Z k m) :
    L.spatial x = (x.1, Matrix.toEuclideanLin L.scaling (PA L.center x)) := rfl

/-- Positive widths make the spatial transformation a continuous linear equivalence. -/
def spatialEquiv (hw : ∀ i, 0 < L.width i) : Z k m ≃L[ℝ] Z k m :=
  letI : ContinuousSMul ℝ (Z k m) := Prod.continuousSMul
  let e := L.outputEquiv hw
  let T : Z k m ≃ₗ[ℝ] Z k m :=
    { L.spatial.toLinearMap with
      invFun := fun x ↦ (x.1, e.symm x.2 + Matrix.toEuclideanLin L.center x.1)
      left_inv := fun x ↦ by
        change (x.1, e.symm (e (PA L.center x)) + Matrix.toEuclideanLin L.center x.1) = x
        rw [e.symm_apply_apply, PA, sub_add_cancel]
      right_inv := fun x ↦ by
        change (x.1, e (e.symm x.2 + Matrix.toEuclideanLin L.center x.1 -
          Matrix.toEuclideanLin L.center x.1)) = x
        rw [add_sub_cancel_right, e.apply_symm_apply] }
  T.toContinuousLinearEquiv

@[simp] theorem spatialEquiv_apply (hw : ∀ i, 0 < L.width i) (x : Z k m) :
    L.spatialEquiv hw x = L.spatial x := rfl

theorem spatialEquiv_symm_apply (hw : ∀ i, 0 < L.width i) (x : Z k m) :
    (L.spatialEquiv hw).symm x =
      (x.1, Matrix.toEuclideanLin L.scaling⁻¹ x.2 + Matrix.toEuclideanLin L.center x.1) := rfl

theorem PA_transform (A : Mat k m) (x : Z k m) :
    PA (L.transform A) (L.spatial x) = Matrix.toEuclideanLin L.scaling (PA A x) := by
  rw [spatial_apply, transform, PA, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    map_sub, LinearMap.sub_apply, ← map_sub]
  simp only [PA, sub_sub_sub_cancel_right]

theorem PA_transform_eq_iff (hw : ∀ i, 0 < L.width i) (A : Mat k m) (x y : Z k m) :
    PA (L.transform A) (L.spatial x) = PA (L.transform A) (L.spatial y) ↔
      PA A x = PA A y := by
  rw [PA_transform, PA_transform]
  exact (L.outputEquiv hw).injective.eq_iff

/-- The transformed graph fiber is exactly the spatial image of the original fiber. -/
theorem fiber_transform (hw : ∀ i, 0 < L.width i) (K : Set (Z k m)) (p : Sample k m) :
    fiber (L.spatial '' K) (L.transform p.1, L.spatial p.2) = L.spatial '' fiber K p := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, he⟩
    exact ⟨y, ⟨hy, (L.PA_transform_eq_iff hw p.1 y p.2).mp he⟩, rfl⟩
  · rintro ⟨y, ⟨hy, he⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, (L.PA_transform_eq_iff hw p.1 y p.2).mpr he⟩

private theorem null_image (e : Z k m ≃L[ℝ] Z k m) (j : ℕ) (S : Set (Z k m))
    (h : Measure.hausdorffMeasure (j : ℝ≥0) S = 0) :
    Measure.hausdorffMeasure (j : ℝ≥0) (e '' S) = 0 := by
  apply nonpos_iff_eq_zero.mp
  exact (e.lipschitzWith.hausdorffMeasure_image_le (NNReal.coe_nonneg (j : ℝ≥0)) S).trans
    (by rw [h, mul_zero])

/-- The frame and its inverse preserve null sections, with no regularity required of K. -/
theorem hausdorffMeasure_fiber_transform_eq_zero_iff (hw : ∀ i, 0 < L.width i)
    (K : Set (Z k m)) (p : Sample k m) (j : ℕ) :
    Measure.hausdorffMeasure (j : ℝ≥0)
        (fiber (L.spatial '' K) (L.transform p.1, L.spatial p.2)) = 0 ↔
      Measure.hausdorffMeasure (j : ℝ≥0) (fiber K p) = 0 := by
  rw [L.fiber_transform hw]
  let e := L.spatialEquiv hw
  change Measure.hausdorffMeasure (j : ℝ≥0) (e '' fiber K p) = 0 ↔ _
  refine ⟨fun h ↦ ?_, null_image e j (fiber K p)⟩
  simpa only [image_image, ContinuousLinearEquiv.symm_apply_apply, image_id'] using
    null_image e.symm j (e '' fiber K p) h

/-! ### Determinant on matrix space -/

/-- Linear part of the affine change of matrix coordinates. -/
def matrixLinear : Mat k m →ₗ[ℝ] Mat k m :=
  mulLeftLinearMap (Fin k) ℝ L.scaling

theorem matrixLinear_apply (A : Mat k m) : L.matrixLinear A = L.scaling * A := rfl

/-- In column coordinates the linear part acts independently on each of the k columns. -/
theorem det_matrixLinear : LinearMap.det L.matrixLinear = L.scaling.det ^ k := by
  let e : Mat k m ≃ₗ[ℝ] (Fin k → Fin m → ℝ) :=
    (Matrix.transposeLinearEquiv (Fin m) (Fin k) ℝ ℝ).trans (Matrix.ofLinearEquiv ℝ).symm
  let f := fun _ : Fin k ↦ L.scaling.mulVecLin
  have he : e.toLinearMap ∘ₗ L.matrixLinear ∘ₗ e.symm.toLinearMap =
      LinearMap.pi (fun i ↦ (f i).comp (LinearMap.proj i)) := by
    exact LinearMap.ext fun _ ↦ rfl
  rw [← LinearMap.det_conj L.matrixLinear e, he, LinearMap.det_pi f]
  simp [f, Matrix.det_mulVecLin]

theorem abs_det_matrixLinear (hw : ∀ i, 0 < L.width i) :
    |LinearMap.det L.matrixLinear| = (L.H ^ k)⁻¹ := by
  rw [L.det_matrixLinear, abs_pow, L.abs_det_scaling hw, inv_pow]

theorem det_matrixLinear_ne_zero (hw : ∀ i, 0 < L.width i) :
    LinearMap.det L.matrixLinear ≠ 0 := by
  rw [L.det_matrixLinear]
  exact pow_ne_zero _ (L.isUnit_det_scaling hw).ne_zero

/-! ### Affine change of variables -/

theorem continuous_transform : Continuous L.transform :=
  L.matrixLinear.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)

/-- The coordinate change on the direction parameter, with inverse translation last. -/
def transformEquiv (hw : ∀ i, 0 < L.width i) : Mat k m ≃ₜ Mat k m where
  toFun := L.transform
  invFun := fun A ↦ L.scaling⁻¹ * A + L.center
  left_inv A := by
    change L.scaling⁻¹ * L.transform A + L.center = A
    rw [transform, Matrix.nonsing_inv_mul_cancel_left _ _ (L.isUnit_det_scaling hw),
      sub_add_cancel]
  right_inv A := by
    rw [transform, add_sub_cancel_right,
      Matrix.mul_nonsing_inv_cancel_left _ _ (L.isUnit_det_scaling hw)]
  continuous_toFun := L.continuous_transform
  continuous_invFun :=
    (mulLeftLinearMap (Fin k) ℝ L.scaling⁻¹).continuous_of_finiteDimensional.add
      continuous_const

@[simp] theorem transformEquiv_apply (hw : ∀ i, 0 < L.width i) (A : Mat k m) :
    L.transformEquiv hw A = L.transform A := rfl

theorem transformEquiv_symm_apply (hw : ∀ i, 0 < L.width i) (A : Mat k m) :
    (L.transformEquiv hw).symm A = L.scaling⁻¹ * A + L.center := rfl

theorem measurableEmbedding_transform (hw : ∀ i, 0 < L.width i) :
    MeasurableEmbedding L.transform :=
  (L.transformEquiv hw).toMeasurableEquiv.measurableEmbedding

/-- Pushing forward matrix Lebesgue measure introduces the inverse Jacobian. -/
theorem map_transform_matrixVolume (hw : ∀ i, 0 < L.width i) :
    (matrixVolume k m).map L.transform = ENNReal.ofReal (L.H ^ k) • matrixVolume k m := by
  have ht : Measurable (fun A : Mat k m ↦ A - L.center) :=
    (Homeomorph.subRight L.center).continuous.measurable
  change (matrixVolume k m).map (L.matrixLinear ∘ (· - L.center)) = _
  rw [← Measure.map_map L.matrixLinear.continuous_of_finiteDimensional.measurable ht,
    map_sub_right_eq_self,
    @Measure.map_linearMap_addHaar_eq_smul_addHaar (Mat k m) _ _ _
      (inferInstanceAs (BorelSpace (Mat k m))) _
      (matrixVolume k m) (matrixVolume_isAddHaarMeasure k m) _ (L.det_matrixLinear_ne_zero hw),
    abs_inv, L.abs_det_matrixLinear hw, inv_inv]

theorem matrixVolume_preimage_transform (hw : ∀ i, 0 < L.width i) (S : Set (Mat k m)) :
    matrixVolume k m (L.transform ⁻¹' S) = ENNReal.ofReal (L.H ^ k) * matrixVolume k m S := by
  rw [← (L.measurableEmbedding_transform hw).map_apply, L.map_transform_matrixVolume hw]
  rfl

theorem matrixVolume_image_transform (hw : ∀ i, 0 < L.width i) (S : Set (Mat k m)) :
    matrixVolume k m (L.transform '' S) =
      ENNReal.ofReal ((L.H ^ k)⁻¹) * matrixVolume k m S := by
  change matrixVolume k m ((L.matrixLinear ∘ (· - L.center)) '' S) = _
  rw [Set.image_comp, @Measure.addHaar_image_linearMap (Mat k m) _ _ _
      (inferInstanceAs (BorelSpace (Mat k m))) _
      (matrixVolume k m) (matrixVolume_isAddHaarMeasure k m) L.matrixLinear,
    L.abs_det_matrixLinear hw,
    Set.image_sub_right, measure_preimage_add_right]

/-- Restricting directions before the change of variables restricts the result to their image. -/
theorem map_transform_restrict_matrixVolume (hw : ∀ i, 0 < L.width i) (S : Set (Mat k m)) :
    ((matrixVolume k m).restrict S).map L.transform =
      ENNReal.ofReal (L.H ^ k) • (matrixVolume k m).restrict (L.transform '' S) := by
  have he := L.measurableEmbedding_transform hw
  have h := he.restrict_map (matrixVolume k m) (L.transform '' S)
  rw [he.injective.preimage_image, L.map_transform_matrixVolume hw, Measure.restrict_smul] at h
  exact h.symm

theorem lintegral_transform_matrixVolume (hw : ∀ i, 0 < L.width i) (f : Mat k m → ℝ≥0∞) :
    (∫⁻ A, f (L.transform A) ∂matrixVolume k m) =
      ENNReal.ofReal (L.H ^ k) * ∫⁻ A, f A ∂matrixVolume k m := by
  rw [← (L.measurableEmbedding_transform hw).lintegral_map f,
    L.map_transform_matrixVolume hw, lintegral_smul_measure, smul_eq_mul]

theorem setLIntegral_transform_matrixVolume (hw : ∀ i, 0 < L.width i)
    (S : Set (Mat k m)) (f : Mat k m → ℝ≥0∞) :
    (∫⁻ A in S, f (L.transform A) ∂matrixVolume k m) =
      ENNReal.ofReal (L.H ^ k) * ∫⁻ A in L.transform '' S, f A ∂matrixVolume k m := by
  rw [← (L.measurableEmbedding_transform hw).lintegral_map f,
    L.map_transform_restrict_matrixVolume hw, lintegral_smul_measure, smul_eq_mul]

theorem integral_transform_matrixVolume (hw : ∀ i, 0 < L.width i) (f : Mat k m → ℝ) :
    (∫ A, f (L.transform A) ∂matrixVolume k m) = L.H ^ k * ∫ A, f A ∂matrixVolume k m := by
  rw [← (L.measurableEmbedding_transform hw).integral_map f,
    L.map_transform_matrixVolume hw, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (L.H_pos hw).le k), smul_eq_mul]

/-- The change of variables on a joint sample, including its direction. -/
def sampleEquiv (hw : ∀ i, 0 < L.width i) : Sample k m ≃ₜ Sample k m :=
  (L.transformEquiv hw).prodCongr (L.spatialEquiv hw).toHomeomorph

@[simp] theorem sampleEquiv_apply (hw : ∀ i, 0 < L.width i) (p : Sample k m) :
    L.sampleEquiv hw p = (L.transform p.1, L.spatial p.2) := rfl

/-- The null-fiber condition in chart validity passes through the joint pushforward. -/
theorem ae_null_fiber_map_iff (hw : ∀ i, 0 < L.width i) (K : Set (Z k m))
    (μ : Measure (Sample k m)) (j : ℕ) :
    (∀ᵐ p ∂μ.map (L.sampleEquiv hw),
      Measure.hausdorffMeasure (j : ℝ≥0) (fiber (L.spatial '' K) p) = 0) ↔
    ∀ᵐ p ∂μ, Measure.hausdorffMeasure (j : ℝ≥0) (fiber K p) = 0 := by
  have he : MeasurableEmbedding (L.sampleEquiv hw) :=
    (L.sampleEquiv hw).toMeasurableEquiv.measurableEmbedding
  rw [he.ae_map_iff]
  simp only [sampleEquiv_apply, L.hausdorffMeasure_fiber_transform_eq_zero_iff hw]

end Frame
end NullSections
