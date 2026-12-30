-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m l b : ℕ}

private theorem replaceColumns_mul (A : Mat k m) (U : Ortho k) (C : Mat l m) :
    replaceColumns A U C * U.val =
      Matrix.of (fun i (j : Fin k) => if hj : j.val < l then C i ⟨j.val, hj⟩
        else (A * U.val) i j) := by
  rw [replaceColumns, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.mul_one]

/-- The new free columns are exactly the prescribed matrix. -/
theorem freeColumns_replaceColumns (hl : l ≤ k) (A : Mat k m) (U : Ortho k) (C : Mat l m) :
    freeColumns hl (replaceColumns A U C) U = C := by
  ext i j
  simp [freeColumns, replaceColumns_mul]

private theorem rotated_eval (A : Mat k m) (U : Ortho k) (y : E k) :
    Matrix.toEuclideanLin A y =
      Matrix.toEuclideanLin (A * U.val) ((orthIso U).symm y) := by
  rw [Matrix.toLpLin_mul_same (p := 2)]
  change Matrix.toEuclideanLin A y =
    Matrix.toEuclideanLin A (orthIso U ((orthIso U).symm y))
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem replaceColumns_diff (hl : l ≤ k) (A : Mat k m) (U : Ortho k)
    (C : Mat l m) (y : E k) :
    Matrix.toEuclideanLin (replaceColumns A U C) y - Matrix.toEuclideanLin A y =
      Matrix.toEuclideanLin C (coords hl U y) -
        Matrix.toEuclideanLin (freeColumns hl A U) (coords hl U y) := by
  rw [rotated_eval (replaceColumns A U C) U, rotated_eval A U,
    ← LinearMap.sub_apply, ← LinearMap.sub_apply, ← map_sub, ← map_sub]
  ext i
  change (∑ j : Fin k, ((replaceColumns A U C * U.val - A * U.val) i j) *
      (orthIso U).symm y j) =
    ∑ j : Fin l, (C - freeColumns hl A U) i j * coords hl U y j
  symm
  refine Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective hl) _ _ ?_ ?_
  · intro j hj
    have h : ¬ j.val < l := fun h ↦ hj ⟨⟨j.val, h⟩, rfl⟩
    simp [replaceColumns_mul, h]
  · intro j
    simp [replaceColumns_mul, freeColumns, coords]

/-- At a fixed frame the quotient depends only on the discarded columns. -/
theorem proj_replaceColumns (hl : l ≤ k) (A : Mat k m) (U : Ortho k) (C : Mat l m) :
    proj hl (replaceColumns A U C) U = proj hl A U := by
  funext x
  refine Prod.ext rfl ?_
  simp only [proj, PA, freeColumns_replaceColumns]
  rw [sub_eq_iff_eq_add.mp (replaceColumns_diff hl A U C x.1)]
  abel

/-- For each matrix and frame, the quotient is a linear map in finite dimensions. -/
theorem lipschitz_proj (hl : l ≤ k) (A : Mat k m) (U : Ortho k) :
    ∃ L : ℝ≥0, LipschitzWith L (proj hl A U) := by
  let T : Z k m →ₗ[ℝ] Z l m :=
    { toFun := proj hl A U
      map_add' := by
        intro x y
        have hc : coords hl U (x.1 + y.1) = coords hl U x.1 + coords hl U y.1 := by
          ext i
          simp [coords]
        apply Prod.ext
        · exact hc
        · simp [proj, PA, hc]
          abel
      map_smul' := by
        intro c x
        have hc : coords hl U (c • x.1) = c • coords hl U x.1 := by
          ext i
          simp [coords]
        apply Prod.ext
        · exact hc
        · simp [proj, PA, hc, smul_sub, smul_add] }
  have : ContinuousSMul ℝ (Z k m) := Prod.continuousSMul
  have : ContinuousSMul ℝ (Z l m) := Prod.continuousSMul
  exact ⟨_, T.toContinuousLinearMap.lipschitzWith⟩

/-- At a fixed matrix and frame the quotient map is continuous. -/
theorem continuous_proj (hl : l ≤ k) (A : Mat k m) (U : Ortho k) :
    Continuous (proj hl A U) := by
  obtain ⟨_, h⟩ := lipschitz_proj hl A U
  exact h.continuous

/-- The projection of a compact set is compact. -/
theorem isCompact_proj (hl : l ≤ k) (A : Mat k m) (U : Ortho k)
    {K : Set (Z k m)} (hK : IsCompact K) : IsCompact (proj hl A U '' K) :=
  hK.image (continuous_proj hl A U)

/-- The entire fiber in the projected compact set is null whenever the original fiber is null. -/
theorem fiber_proj_null (hl : l ≤ k) (A : Mat k m) (U : Ortho k)
    {K : Set (Z k m)} {x : Z k m} {j : ℝ≥0}
    (h : Measure.hausdorffMeasure j (fiber K (A, x)) = 0) :
    Measure.hausdorffMeasure j
      (fiber (proj hl A U '' K) (freeColumns hl A U, proj hl A U x)) = 0 := by
  rw [fiber_proj]
  obtain ⟨L, hL⟩ := lipschitz_proj hl A U
  have hi := hL.hausdorffMeasure_image_le j.coe_nonneg (fiber K (A, x))
  rw [h, mul_zero] at hi
  exact nonpos_iff_eq_zero.mp hi

/-- Rotate the retained coordinates by `V`, leaving the discarded coordinates fixed. -/
def extendOrtho (hl : l ≤ k) (V : Ortho l) : Ortho k :=
  let e : Fin l ⊕ Fin (k - l) ≃ Fin k := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hl))
  let D := Matrix.fromBlocks V.val 0 0 (1 : Mat (k - l) (k - l))
  ⟨Matrix.reindex e e D, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have hD : star D * D = 1 := by
      have hV := Matrix.mem_unitaryGroup_iff'.mp V.2
      rw [Matrix.star_eq_conjTranspose] at hV
      simp only [D, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply, hV]
      simp [Matrix.fromBlocks_one]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
      ← Matrix.star_eq_conjTranspose, ← Matrix.coe_reindexAlgEquiv ℝ,
      ← map_mul, hD, map_one]⟩

private theorem sum_extendOrtho (hl : l ≤ k) (V : Ortho l) (f : Fin k → ℝ) (j : Fin l) :
    ∑ i, f i * (extendOrtho hl V).val i (Fin.castLE hl j) =
      ∑ i, f (Fin.castLE hl i) * V.val i j := by
  let e : Fin l ⊕ Fin (k - l) ≃ Fin k := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hl))
  let D := Matrix.fromBlocks V.val 0 0 (1 : Mat (k - l) (k - l))
  change ∑ i, f i * Matrix.reindex e e D i (e (.inl j)) = _
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp [Matrix.reindex_apply, D]
  rfl

/-- Taking the free columns twice amounts to rotating inside the first block. -/
theorem freeColumns_comp (hl : l ≤ k) (hb : b ≤ l) (A : Mat k m) (U : Ortho k) (V : Ortho l) :
    freeColumns hb (freeColumns hl A U) V =
      freeColumns (hb.trans hl) A (U * extendOrtho hl V) := by
  ext i j
  change (freeColumns hl A U * V.val) i (Fin.castLE hb j) =
    (A * (U.val * (extendOrtho hl V).val)) i (Fin.castLE hl (Fin.castLE hb j))
  rw [← Matrix.mul_assoc]
  exact (sum_extendOrtho hl V ((A * U.val) i) (Fin.castLE hb j)).symm

private theorem orthIso_symm_mul (U W : Ortho k) (y : E k) :
    (orthIso (U * W)).symm y = (orthIso W).symm ((orthIso U).symm y) := by
  change Matrix.toEuclideanLin (star (U.val * W.val)) y = _
  rw [star_mul, Matrix.toLpLin_mul_same (p := 2)]
  rfl

private theorem coords_comp (hl : l ≤ k) (hb : b ≤ l) (U : Ortho k) (V : Ortho l) (y : E k) :
    coords hb V (coords hl U y) = coords (hb.trans hl) (U * extendOrtho hl V) y := by
  ext j
  let a := Fin.castLE hb j
  change (orthIso V).symm (coords hl U y) a =
    (orthIso (U * extendOrtho hl V)).symm y (Fin.castLE hl a)
  rw [orthIso_symm_mul]
  change ∑ i, (star V.val) a i * coords hl U y i =
    ∑ i, (star (extendOrtho hl V).val) (Fin.castLE hl a) i * (orthIso U).symm y i
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial]
  simpa only [mul_comm, coords, WithLp.ofLp_toLp] using
    (sum_extendOrtho hl V (fun i ↦ (orthIso U).symm y i) a).symm

/-- Successive quotients agree with a single quotient in the composed frame. -/
theorem proj_comp (hl : l ≤ k) (hb : b ≤ l) (A : Mat k m) (U : Ortho k) (V : Ortho l) :
    proj hb (freeColumns hl A U) V ∘ proj hl A U =
      proj (hb.trans hl) A (U * extendOrtho hl V) := by
  funext x
  change (coords hb V (coords hl U x.1), PA (freeColumns hl A U) (proj hl A U x) +
    Matrix.toEuclideanLin (freeColumns hb (freeColumns hl A U) V)
      (coords hb V (coords hl U x.1))) = _
  rw [output_proj, freeColumns_comp, coords_comp]
  rfl

end NullSections
