-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Transport

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- Product Lebesgue measure on the entries is additive Haar measure on matrix space. -/
theorem matrixVolume_isAddHaarMeasure (k m : ℕ) :
    Measure.IsAddHaarMeasure (matrixVolume k m) := by
  let e : (Fin m → Fin k → ℝ) ≃ₗ[ℝ] Mat k m := Matrix.ofLinearEquiv ℝ
  exact e.toContinuousLinearEquiv.isAddHaarMeasure_map volume

attribute [local instance] matrixVolume_isAddHaarMeasure

private theorem matrix_secondCountable (k m : ℕ) : SecondCountableTopology (Mat k m) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

private theorem matrix_locallyCompact (k m : ℕ) : LocallyCompactSpace (Mat k m) :=
  inferInstanceAs (LocallyCompactSpace (Fin m → Fin k → ℝ))

attribute [local instance] matrix_secondCountable matrix_locallyCompact

variable {k m l : ℕ}

private theorem replace_twice (hl : l ≤ k) (A : Mat k m) (U : Ortho k) (C : Mat l m) :
    replaceColumns (replaceColumns A U C) U (freeColumns hl A U) = A := by
  have h : (Matrix.of fun i (j : Fin k) =>
      if hj : j.val < l then freeColumns hl A U i ⟨j.val, hj⟩
      else (replaceColumns A U C * U.val) i j) = A * U.val := by
    rw [replaceColumns, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.mul_one]
    ext i j
    by_cases hj : j.val < l
    · simp [hj, freeColumns]
    · simp [hj]
  rw [replaceColumns, h, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.mul_one]

/-- In the basis given by U, exchange the first l columns with the independent matrix. -/
private def columnSwap (hl : l ≤ k) (U : Ortho k) :
    (Mat k m × Mat l m) ≃L[ℝ] (Mat k m × Mat l m) := by
  let T : (Mat k m × Mat l m) →ₗ[ℝ] (Mat k m × Mat l m) :=
    { toFun := fun p ↦ (replaceColumns p.1 U p.2, freeColumns hl p.1 U)
      map_add' := by
        intro p q
        apply Prod.ext
        · change replaceColumns (p.1 + q.1) U (p.2 + q.2) =
            replaceColumns p.1 U p.2 + replaceColumns q.1 U q.2
          unfold replaceColumns
          rw [← Matrix.add_mul]
          congr 1
          ext i j
          by_cases hj : j.val < l <;> simp [hj, Matrix.add_mul]
        · ext i j
          simp [freeColumns, Matrix.add_mul]
      map_smul' := by
        intro a p
        apply Prod.ext
        · change replaceColumns (a • p.1) U (a • p.2) = a • replaceColumns p.1 U p.2
          unfold replaceColumns
          rw [← Matrix.smul_mul]
          congr 1
          ext i j
          by_cases hj : j.val < l <;> simp [hj]
        · ext i j
          simp [freeColumns] }
  have hT : Function.Involutive T := fun p ↦
    Prod.ext (replace_twice hl p.1 U p.2) (freeColumns_replaceColumns hl p.1 U p.2)
  exact (LinearEquiv.ofInvolutive T hT).toContinuousLinearEquiv

/-- At a fixed frame, replacing the free columns preserves and reflects conullity. -/
theorem replace_ae_iff (hl : l ≤ k) (U : Ortho k) {f : Mat k m → Prop}
    (hf : MeasurableSet {A | f A}) :
    (∀ᵐ A ∂matrixVolume k m, ∀ᵐ C ∂matrixVolume l m, f (replaceColumns A U C)) ↔
      ∀ᵐ A ∂matrixVolume k m, f A := by
  let μ := (matrixVolume k m).prod (matrixVolume l m)
  let e := columnSwap (m := m) hl U
  have hm : MeasurableSet {p : Mat k m × Mat l m | f p.1} := measurable_fst hf
  have hreplace : Measurable (fun p : Mat k m × Mat l m ↦ replaceColumns p.1 U p.2) :=
    measurable_fst.comp e.continuous.measurable
  -- Both measures are additive Haar, so their null sets agree.
  have he : ae (μ.map e) = ae μ :=
    le_antisymm (Measure.absolutelyContinuous_isAddHaarMeasure _ _).ae_le
      (Measure.absolutelyContinuous_isAddHaarMeasure _ _).ae_le
  calc
    _ ↔ ∀ᵐ p ∂μ, f (e p).1 :=
      (Measure.ae_prod_iff_ae_ae (p := fun p ↦ f (e p).1) (hreplace hf)).symm
    _ ↔ ∀ᵐ p ∂μ.map e, f p.1 := (ae_map_iff e.continuous.measurable.aemeasurable hm).symm
    _ ↔ ∀ᵐ p ∂μ, f p.1 := by rw [he]
    _ ↔ _ := by
      rw [Measure.ae_prod_iff_ae_ae hm]
      simp only [eventually_const]

end NullSections
