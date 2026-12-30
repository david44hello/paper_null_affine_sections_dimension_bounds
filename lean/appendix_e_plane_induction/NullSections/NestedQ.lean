-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Kernel
public import NullSections.Transport

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private theorem nested_cellPre {k l b m : ℕ} (hl : l ≤ k) (hb : b ≤ l)
    (A : Mat k m) (U : Ortho k) (V : Ortho l) (C : Mat l m) (x : Z k m) (n : ℕ) :
    proj hl A U ⁻¹' cellPre hb ((C, proj hl A U x), V) n =
      cellPre (hb.trans hl) ((replaceColumns A U C, x), U * extendOrtho hl V) n := by
  have h := proj_comp hl hb (replaceColumns A U C) U V
  rw [freeColumns_replaceColumns, proj_replaceColumns] at h
  exact congrArg (fun T : Z k m → Z b m => T ⁻¹' spatialCube n (spatialCell n (T x))) h

/-- Averaging over the remaining columns after two quotients gives the cell mass
in the composed frame, pointwise in the sample and both frames. -/
theorem nested_q {k l b m : ℕ} (hl : l < k) (hb : b < l)
    (hrep : ∀ (A : Mat k m) (U : Ortho k) (V : Ortho l) (C : Mat l m) (D : Mat b m),
      replaceColumns A U (replaceColumns C V D) =
        replaceColumns (replaceColumns A U C) (U * extendOrtho hl.le V) D)
    (P : Chart k m) (A : Mat k m) (U : Ortho k) (V : Ortho l) (C : Mat l m)
    (x : Z k m) (B : ℝ) (n : ℕ) :
    Qcell (quotientChart P hl.le A U B) ((C, proj hl.le A U x), V) b n =
      Qcell P ((replaceColumns A U C, x), U * extendOrtho hl.le V) b n := by
  rw [Qcell, dite_eq_left hb, Qcell, dite_eq_left (hb.trans hl)]
  apply congrArg ENNReal.toReal
  refine lintegral_congr_ae (ae_of_all _ fun D => ?_)
  change quotientKernel P hl.le A U (replaceColumns C V D)
    (cellPre hb.le ((C, proj hl.le A U x), V) n) = _
  have hs : MeasurableSet (cellPre hb.le ((C, proj hl.le A U x), V) n) :=
    (continuous_proj hb.le C V).measurable (measurableSet_spatialCube n _)
  rw [quotientKernel_apply, hrep A U V C D,
    Measure.map_apply (continuous_proj hl.le A U).measurable hs, nested_cellPre]

end NullSections
