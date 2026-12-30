-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Numerics
public import NullSections.Defs

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- A bound of the paper can be replaced by any larger number. -/
theorem bound_mono : MonoBound Bound := by
  intro m k j x y h hxy K hK
  filter_upwards [h K hK] with V hV using hV.trans (ENNReal.ofReal_le_ofReal hxy)

/-- If every number above x is a bound, then so is x. -/
theorem bound_closed (m k j : ℕ) (x : ℝ) (h : ∀ y : ℝ, x < y → Bound m k j y) :
    Bound m k j x := by
  intro K hK
  have hr : ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      ∀ q : { q : ℚ // x < (q : ℝ) }, dimH (nullSet K j V) ≤ ENNReal.ofReal (q.val : ℝ) :=
    ae_all_iff.mpr fun q => h _ q.property K hK
  filter_upwards [hr] with V hV
  by_contra! hf
  have hc := (ENNReal.continuous_ofReal.tendsto x).eventually (gt_mem_nhds hf)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hc
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x+δ by linarith)
  exact (hd (y := (q:ℝ)) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)).not_ge
    (hV ⟨q,hq⟩)

/-- Theorem 1.1 of the companion A Hausdorff dimension bound for points on null affine sections,
for nonempty compact sets. It is proved from ComparisonInput within the proof of half_bound in
ProductExponent.lean. -/
def HausdorffInput : Prop :=
  ∀ (m k j : ℕ), 1 ≤ m → 1 ≤ j → j < k → ∀ K : Set (E (m+k)), IsCompact K → K.Nonempty →
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (m+(j:ℝ)) ((m+(dimH K).toReal)/2))

/-- HausdorffInput gives HalfBound, since a subset of ℝ^(m+k) has dimension at most m + k. -/
theorem half_of_hausdorff (h : HausdorffInput) : HalfBound Bound := by
  intro m k j hm hj hjk K hK
  rcases K.eq_empty_or_nonempty with h0 | hne
  · subst K
    exact ae_of_all _ (by intro V; simp [nullSet])
  have hd : dimH K ≤ ((m+k : ℕ) : ℝ≥0∞) := by
    refine (dimH_mono (subset_univ K)).trans_eq ?_
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
  have hd' : (dimH K).toReal ≤ (m:ℝ)+k := by
    have hreal := ENNReal.toReal_mono (by finiteness) hd
    rw [ENNReal.toReal_natCast, Nat.cast_add] at hreal
    exact hreal
  filter_upwards [h m k j hm hj hjk K hK hne] with V hV
  apply hV.trans
  apply ENNReal.ofReal_le_ofReal
  exact max_le (by linarith [le_max_left (j:ℝ) ((k:ℝ)/2)])
    (by linarith [le_max_right (j:ℝ) ((k:ℝ)/2)])

end NullSections
