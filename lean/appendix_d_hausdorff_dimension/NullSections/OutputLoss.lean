-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LabelPull
public import NullSections.LabelMeasure
public import NullSections.FrameCount

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

private theorem output_mass_measurable {k m : ℕ} (P : Chart k m) (n : ℕ) :
    Measurable (P.pOut n) := by
  have hm : Measurable (fun p : Mat k m × (Fin m → ℤ) ↦ P.out p.1 (outputCube n p.2)) :=
    measurable_from_prod_countable_left fun i ↦ P.out.measurable_coe (measurableSet_outputCube n i)
  exact (hm.comp (measurable_fst.prodMk
    ((measurable_outputCell n).comp continuous_PA.measurable))).ennreal_toReal

/-- On each direction where the spatial laws agree after transport, the
output law is pushed forward by the row scaling alone. -/
private theorem out_transform {k m : ℕ} (L : Frame k m) (P Q : Chart k m) (A : Mat k m)
    (hA : Q.σ (L.transform A) = (P.σ A).map L.spatial) :
    Q.out (L.transform A) = (P.out A).map (Matrix.toEuclideanLin L.scaling) := by
  have hPA (B : Mat k m) : Measurable (PA B) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  change (Q.σ (L.transform A)).map (PA (L.transform A)) =
    ((P.σ A).map (PA A)).map (Matrix.toEuclideanLin L.scaling)
  rw [hA, Measure.map_map (hPA _) L.spatial.continuous.measurable,
    Measure.map_map (Matrix.toEuclideanLin L.scaling).continuous_of_finiteDimensional.measurable
      (hPA A)]
  exact congrArg (fun f ↦ (P.σ A).map f) (funext (L.PA_transform A))

/-- For one label the reciprocal volume in the cell count cancels the
volume factor in the output mass threshold. -/
theorem output_loss {k m : ℕ} (L : Frame k m) (P Q : Chart k m) (n : ℕ) (η : ℝ)
    (hw : ∀ i, 0 < L.width i ∧ L.width i ≤ 1)
    (hσ : ∀ᵐ A ∂P.ξ, Q.σ (L.transform A) = (P.σ A).map L.spatial) :
    P.joint {p | Q.pOut n (L.transform p.1, L.spatial p.2) < side n ^ η * L.H * P.pOut n p} ≤
      ENNReal.ofReal ((2 * Real.sqrt m + 2) ^ m * side n ^ η) * P.mass := by
  have hpos : ∀ i, 0 < L.width i := fun i ↦ (hw i).1
  have hH := L.H_pos hpos
  have hm : MeasurableSet {p : Sample k m |
      Q.pOut n (L.transform p.1, L.spatial p.2) < side n ^ η * L.H * P.pOut n p} :=
    measurableSet_lt ((output_mass_measurable Q n).comp (L.sampleEquiv hpos).continuous.measurable)
      (measurable_const.mul (output_mass_measurable P n))
  rw [Chart.joint, jointSpatialMeasure_apply _ _ hm, P.mass_eq, P.avg_apply MeasurableSet.univ,
    ← lintegral_const_mul _ (P.σ.measurable_coe MeasurableSet.univ)]
  apply lintegral_mono_ae
  filter_upwards [hσ] with A hA
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  let h (u : E m) := outputCell n (Matrix.toEuclideanLin L.scaling u)
  let T := {u : E m | (P.out A {v | h v = h u}).toReal <
    side n ^ η * L.H * (P.out A (outputCube n (outputCell n u))).toReal}
  refine (measure_mono ?_).trans
    ((Measure.le_map_apply (μ := P.σ A) hPA.aemeasurable T).trans ?_)
  · intro x hx
    change Q.pOut n (L.transform A, L.spatial x) < side n ^ η * L.H * P.pOut n (A, x) at hx
    have hs := (Matrix.toEuclideanLin L.scaling).continuous_of_finiteDimensional.measurable
    simp only [Chart.pOut, L.PA_transform, out_transform L P Q A hA,
      Measure.map_apply hs (measurableSet_outputCube n _)] at hx
    exact hx
  · have ha := mul_nonneg (Real.rpow_nonneg (side_pos n).le η) hH.le
    have hc := measure_small_cell_le ((P.σ A).map (PA A)) (outputCell n) h
      (measurableSet_outputCube n) (B := (2 * Real.sqrt m + 2) ^ m / L.H)
      (by positivity) ha (L.outputCell_image_card_le hw n)
    have hcost : (2 * Real.sqrt m + 2) ^ m / L.H * (side n ^ η * L.H) =
        (2 * Real.sqrt m + 2) ^ m * side n ^ η := by
      rw [mul_comm (side n ^ η) L.H, ← mul_assoc, div_mul_cancel₀ _ hH.ne']
    rw [Measure.map_apply hPA MeasurableSet.univ, preimage_univ, hcost] at hc
    exact hc

end NullSections
