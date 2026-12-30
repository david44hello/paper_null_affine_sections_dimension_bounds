-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ExampleDefs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.Example

/-- Upper box dimension by finite strictly separated sets at scales at most one. -/
def upperBox (S : Set Space) : ℝ≥0∞ :=
  ⨅ s : ℝ≥0, ⨅ (_ : BoxBound S (s : ℝ)), (s : ℝ≥0∞)

private theorem spaced_open (d : ℕ) (r : ℝ) :
    IsOpen {f : Fin d → Space | Spaced r f} := by
  simp only [Spaced, ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_lt continuous_const ((continuous_apply i).dist (continuous_apply j))

/-- Finitely many strict distance inequalities persist on an open set of tuples. -/
theorem BoxBound.closure_bound {S : Set Space} {s : ℝ} (h : BoxBound S s) :
    BoxBound (closure S) s := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, fun r hr hr' d f hf hsep ↦ ?_⟩
  have hc : f ∈ closure (Set.pi univ fun _ : Fin d ↦ S) :=
    mem_closure_pi.mpr fun i _ ↦ hf i
  obtain ⟨g,hg,hg'⟩ := mem_closure_iff.mp hc _ (spaced_open d r) hsep
  exact hC r hr hr' d g (fun i ↦ hg' i (mem_univ _)) hg

private theorem box_bound_of_lt {S : Set Space} {s : ℝ≥0} (hs : upperBox S < s) :
    BoxBound S (s : ℝ) := by
  obtain ⟨t,ht⟩ := iInf_lt_iff.mp hs
  obtain ⟨⟨C,hC⟩,hlt⟩ := iInf_lt_iff.mp ht
  have ht' : (t : ℝ) ≤ s := (ENNReal.coe_lt_coe.mp hlt).le
  refine ⟨C, fun r hr hr' d f hf hsep ↦ le_trans ?_ (hC r hr hr' d f hf hsep)⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr' ht') (by positivity)

/-- The compact-piece definition agrees with the usual infimum over countable
bounded covers of the supremum of their upper box dimensions. -/
theorem packingDim_eq (S : Set Space) :
    packingDim S = ⨅ U : ℕ → Set Space, ⨅ (_ : S ⊆ ⋃ i, U i),
      ⨅ (_ : ∀ i, Bornology.IsBounded (U i)), ⨆ i, upperBox (U i) := by
  apply le_antisymm
  · refine le_iInf fun U ↦ le_iInf fun hU ↦ le_iInf fun hbd ↦ ?_
    by_contra! h
    obtain ⟨s,hs,hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    refine hlt.not_ge (iInf_le_of_le s (iInf_le_of_le ?_ le_rfl))
    refine ⟨fun i ↦ closure (U i), hU.trans (iUnion_mono fun _ ↦ subset_closure),
      fun i ↦ ⟨(hbd i).isCompact_closure, ?_⟩⟩
    exact (box_bound_of_lt ((le_iSup (fun j ↦ upperBox (U j)) i).trans_lt hs)).closure_bound
  · unfold packingDim
    refine le_iInf fun s ↦ le_iInf fun ⟨U,hU,h⟩ ↦ ?_
    refine iInf_le_of_le U (iInf_le_of_le hU
      (iInf_le_of_le (fun i ↦ (h i).1.isBounded) (iSup_le fun i ↦ ?_)))
    exact iInf_le_of_le s (iInf_le_of_le (h i).2 le_rfl)

end NullSections.Example
