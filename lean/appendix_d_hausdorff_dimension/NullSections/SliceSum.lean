-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.SlicePiece

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m q : ℕ} {θ : ℝ} {hq : q ≤ k}

private theorem flagPieces_zero : FlagPieces (0 : Measure (Mat k m)) q θ hq := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ ⟨zero_lt_one, Eventually.of_forall fun W ↦ ?_⟩, ?_⟩
  · simp [AllScaleBallBound, BallBoundAt]
  · simp

/-- Each kernel keeps its own constant when we enumerate the two indices together. -/
private theorem flagPieces_sum {ξ : ℕ → Measure (Mat k m)}
    (h : ∀ n, FlagPieces (ξ n) q θ hq) : FlagPieces (Measure.sum ξ) q θ hq := by
  choose κ D hκ hsum using h
  let e := Nat.pairEquiv.symm
  refine ⟨fun i ↦ κ (e i).1 (e i).2, fun i ↦ D (e i).1 (e i).2,
    fun i ↦ hκ (e i).1 (e i).2, ?_⟩
  have hgraph : Continuous (graphSubspace (m := m) (k := k)) :=
    (lipschitzWith_graphSubspace m k).continuous
  rw [Measure.map_sum hgraph.measurable.aemeasurable, ← Measure.sum_congr hsum, Measure.sum_sum]
  let Wlaw := grassmannian (m+k) (m+q) (Nat.add_le_add_left hq m)
  exact Measure.sum_comp_equiv e (fun p ↦ Wlaw.bind (κ p.1 p.2))

/-- Exhaust the matrix space by closed balls, assigning each matrix to the first
ball containing it. Once the bounded-piece hypothesis is supplied, the summation
itself is independent of the direction growth bound. -/
theorem flagPieces_of_bounded_pieces (P : Chart k m) (_hg : DirectionGrowth P θ)
    (h : ∀ (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ], ξ ≠ 0 → ξ ≤ P.ξ →
      (∃ S : Set (Mat k m), IsCompact S ∧ ξ Sᶜ = 0) → FlagPieces ξ q θ hq) :
    FlagPieces P.ξ q θ hq := by
  let B (n : ℕ) := Metric.closedBall (0 : Mat k m) n
  have hcompact (n : ℕ) : IsCompact (B n) := isCompact_closedBall _ _
  have hB (n : ℕ) : MeasurableSet (B n) := (hcompact n).measurableSet
  have hsum : Measure.sum (fun n ↦ P.ξ.restrict (disjointed B n)) = P.ξ := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed B) (MeasurableSet.disjointed hB),
      iUnion_disjointed, show (⋃ n, B n) = univ from Metric.iUnion_closedBall_nat _,
      Measure.restrict_univ]
  rw [← hsum]
  apply flagPieces_sum
  intro n
  by_cases hz : P.ξ.restrict (disjointed B n) = 0
  · rw [hz]
    exact flagPieces_zero
  refine h _ hz Measure.restrict_le_self ⟨B n, hcompact n, ?_⟩
  rw [Measure.restrict_apply (hB n).compl,
    disjoint_iff_inter_eq_empty.mp (disjointed_subset B n).disjoint_compl_left, measure_empty]

end NullSections
