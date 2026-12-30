-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.TransverseStep
public import NullSections.SelectFamily
public import NullSections.TubeStep
public import NullSections.Project
public import NullSections.GoldenSteps
public import NullSections.HigherOrders
public import NullSections.UniformBounds
public import NullSections.HigherAverage
public import NullSections.HigherTube
public import NullSections.LinePrinted
public import NullSections.CutoffPrinted
public import NullSections.FlagSourceProof
public import NullSections.Sharp

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- The induction step SimpleStep holds for the bounds of the paper. It combines the selection of
Section 2, Proposition 2.1 and Lemma 3.2 at one plane dimension. -/
theorem simple_step (cmp : ComparisonInput) : SimpleStep Bound := by
  intro m k j b d U hm hj hjk hk hb hbk hjd hd hU hu hD hgap
  by_contra hbad
  obtain ⟨P,hP⟩ := selection cmp m k j d hm hk hj hjd hd hbad
  have h := transverse m k j b d U _ P hm hk hj hjd hd hb hbk hP hU hu
    (tube_step cmp ⟨hm,hk,hj,hjd,hd,hP⟩ hb hbk hD)
  unfold gap at hgap
  rcases le_total d (b:ℝ) with hdb|hdb
  · rw [max_eq_left (by linarith)] at hgap
    rw [min_eq_left (by linarith)] at h
    linarith
  · rw [max_eq_right (by linarith)] at hgap
    rw [min_eq_right (by linarith)] at h
    linarith

/-- The induction step HigherStep holds for the bounds of the paper. It combines the selection of
Section 2, Proposition 2.1 and the comparison on the quotient in Section 5. -/
theorem higher_step (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted) : HigherStep Bound := by
  intro m k j b d U hm hj hjk hk hb hbk hjd hd hU hu hp hg hgap
  by_contra hbad
  obtain ⟨P,hP⟩ := selection cmp m k j d hm hk hj hjd hd hbad
  have h := transverse m k j b d U _ P hm hk hj hjd hd (by omega) hbk hP hU hu
    (tube_of_average (cutoff_input cutoff) flag_source ⟨hm,hk,hj,hjd,hd,hP⟩ hb hbk hp hg
      (dens_lower (line_projection line) ⟨hm,hk,hj,hjd,hd,hP⟩ hb hbk.le hp))
  unfold gap at hgap
  rcases le_total d (b:ℝ) with hdb|hdb
  · rw [max_eq_left (by linarith)] at hgap
    rw [min_eq_left (by linarith)] at h
    linarith
  · rw [max_eq_right (by linarith)] at hgap
    rw [min_eq_right (by linarith)] at h
    linarith

/-- The bound m + alpha k + 2/3 for sections of zero length, for every k ≥ 2. -/
theorem golden_base_bound (cmp : ComparisonInput) : GoldenBase Bound :=
  golden_base (B := Bound) bound_mono (half_bound cmp) (simple_step cmp)

end NullSections
