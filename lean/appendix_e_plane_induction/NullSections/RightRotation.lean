-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.MatrixSplit

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- The uniform frame law is invariant under changing the basis on the right. -/
theorem frame_right {k : ℕ} (U : Ortho k) :
    MeasurePreserving (fun V : Ortho k => V * U) (frameLaw k) (frameLaw k) := by
  have h : Measurable (fun V : Ortho k => V * U) := measurable_mul_const U
  have : Measure.IsHaarMeasure (frameLaw k) := by unfold frameLaw; infer_instance
  have : IsProbabilityMeasure ((frameLaw k).map (· * U)) :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance
  exact ⟨h, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

private def rightRotation {k m : ℕ} (U : Ortho k) : Mat k m ≃L[ℝ] Mat k m :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A => A * U.val
      invFun := fun A => A * star U.val
      left_inv := fun A => by
        dsimp only
        rw [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.mul_one]
      right_inv := fun A => by
        dsimp only
        rw [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.mul_one]
      map_add' := fun A B => Matrix.add_mul A B U.val
      map_smul' := fun c A => Matrix.smul_mul c A U.val }

/-- Saturating the closed unit ball by all frames gives a compact neighborhood
of zero, even though the matrix norm need not be rotation invariant. -/
private def rotationBody (k m : ℕ) : TopologicalSpace.PositiveCompacts (Mat k m) := by
  let f : Mat k m × Ortho k → Mat k m := fun p => p.1 * p.2.val
  let B := Metric.closedBall (0 : Mat k m) 1
  have hc : Continuous f := continuous_fst.matrix_mul (continuous_subtypeVal.comp continuous_snd)
  have hB : IsCompact B := isCompact_closedBall _ _
  refine ⟨⟨f '' (B ×ˢ univ), (hB.prod isCompact_univ).image hc⟩, 0, ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (Metric.closedBall_mem_nhds _ zero_lt_one)
  intro A hA
  exact ⟨(A, 1), ⟨hA, mem_univ _⟩, Matrix.mul_one A⟩

private theorem rotationBody_mul {k m : ℕ} (U : Ortho k) {A : Mat k m}
    (hA : A ∈ rotationBody k m) : A * U.val ∈ rotationBody k m := by
  obtain ⟨⟨B, V⟩, h, rfl⟩ := hA
  exact ⟨(B, V * U), ⟨h.1, mem_univ _⟩, (Matrix.mul_assoc B V.val U.val).symm⟩

private theorem rotationBody_preimage {k m : ℕ} (U : Ortho k) :
    rightRotation U ⁻¹' (rotationBody k m : Set (Mat k m)) = rotationBody k m := by
  ext A
  change A * U.val ∈ rotationBody k m ↔ A ∈ rotationBody k m
  refine ⟨fun h => ?_, rotationBody_mul U⟩
  have h' := rotationBody_mul U⁻¹ h
  change A * U.val * star U.val ∈ rotationBody k m at h'
  rwa [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.mul_one] at h'

attribute [local instance] matrixVolume_isAddHaarMeasure

/-- Changing the orthonormal basis of the columns preserves matrix Lebesgue volume. -/
theorem matrix_rotation {k m : ℕ} (U : Ortho k) :
    MeasurePreserving (fun A : Mat k m => A * U.val) (matrixVolume k m) (matrixVolume k m) := by
  have : SecondCountableTopology (Mat k m) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))
  have : SigmaCompactSpace (Mat k m) :=
    inferInstanceAs (SigmaCompactSpace (Fin m → Fin k → ℝ))
  let e := rightRotation (m := m) U
  let μ := matrixVolume k m
  let K := rotationBody k m
  refine ⟨e.continuous.measurable, ?_⟩
  change μ.map e = μ
  -- Normalize both Haar measures on the same invariant compact neighborhood.
  have hm : μ.map e K = μ K := by
    rw [Measure.map_apply e.continuous.measurable K.isCompact.measurableSet,
      rotationBody_preimage U]
  calc
    μ.map e = μ.map e K • Measure.addHaarMeasure K := Measure.addHaarMeasure_unique _ K
    _ = μ K • Measure.addHaarMeasure K := by rw [hm]
    _ = μ := (Measure.addHaarMeasure_unique μ K).symm

end NullSections
