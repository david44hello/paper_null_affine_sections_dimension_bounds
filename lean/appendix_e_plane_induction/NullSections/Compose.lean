-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Kernel
public import NullSections.Transport

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m l b : ℕ}

private theorem eq_of_output_eq {A B : Mat k m} (h : ∀ x, PA A x = PA B x) : A = B := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro y
  simpa [PA] using h (y, 0)

/-- Successive replacements agree with replacement in the composed frame. -/
theorem replace_comp (hl : l ≤ k) (hb : b ≤ l) (A : Mat k m) (U : Ortho k) (V : Ortho l)
    (D : Mat b m) :
    replaceColumns A U (replaceColumns (freeColumns hl A U) V D) =
      replaceColumns A (U * extendOrtho hl V) D := by
  apply eq_of_output_eq
  intro x
  rw [← output_proj_replaceColumns hl, ← output_proj_replaceColumns hb,
    ← output_proj_replaceColumns (hb.trans hl)]
  exact congrArg (PA D) (congrFun (proj_comp hl hb A U V) x)

/-- Start the second replacement from any prescribed first block. -/
theorem replace_nested (hl : l ≤ k) (hb : b ≤ l) (A : Mat k m) (U : Ortho k) (V : Ortho l)
    (C : Mat l m) (D : Mat b m) :
    replaceColumns A U (replaceColumns C V D) =
      replaceColumns (replaceColumns A U C) (U * extendOrtho hl V) D := by
  simpa only [freeColumns_replaceColumns, replaceColumns_replaceColumns] using
    replace_comp hl hb (replaceColumns A U C) U V D

/-- Extending a frame by an identity block is measurable. -/
theorem measurable_extendOrtho (hl : l ≤ k) : Measurable (extendOrtho hl) := by
  let e : Fin l ⊕ Fin (k - l) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hl))
  have h : Continuous (fun V : Ortho l =>
      Matrix.fromBlocks V.val 0 0 (1 : Mat (k - l) (k - l))) := by
    refine continuous_matrix fun i j => ?_
    cases i with
    | inl i =>
      cases j with
      | inl j => exact continuous_subtypeVal.matrix_elem i j
      | inr j => exact continuous_const
    | inr i => cases j <;> exact continuous_const
  exact (h.matrix_submatrix e.symm e.symm).measurable.subtype_mk

end NullSections
