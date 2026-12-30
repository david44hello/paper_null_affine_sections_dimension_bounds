-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.LabelConstruct
public import NullSections.SpatialLoss
public import NullSections.OutputLoss
public import NullSections.DenominatorLoss

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j d n : ℕ}

theorem label_partition_le (L : Labels k m d) (P : Chart k m)
    (S : Fin d → Set (Sample k m)) (b : ℝ≥0∞)
    (h : ∀ i, 0 < (L.part P i).mass → (L.part P i).joint (S i) ≤ b * (L.part P i).mass) :
    P.joint {p | p ∈ S (L.label p)} ≤ b * P.mass := by
  have hm : ∑ i, (L.part P i).mass = P.mass := by
    simp only [Chart.mass, Labels.part_joint, Measure.restrict_apply_univ]
    simpa only [Finset.coe_univ, preimage_univ, preimage_singleton] using
      sum_measure_preimage_singleton (μ := P.joint) (f := L.label) Finset.univ
        (fun i _ ↦ L.meas (measurableSet_singleton i))
  calc
    _ ≤ P.joint (⋃ i, S i ∩ {p | L.label p = i}) :=
      measure_mono fun p hp ↦ mem_iUnion.mpr ⟨L.label p,hp,rfl⟩
    _ ≤ ∑ i, P.joint (S i ∩ {p | L.label p = i}) := measure_iUnion_fintype_le _ _
    _ = ∑ i, (L.part P i).joint (S i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Labels.part_joint, Measure.restrict_apply' (show MeasurableSet {p | L.label p = i} from L.meas (measurableSet_singleton i))]
    _ ≤ ∑ i, b * (L.part P i).mass := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : 0 < (L.part P i).mass
      · exact h i hi
      exact (measure_mono (subset_univ _)).trans ((le_of_not_gt hi).trans zero_le)
    _ = b * P.mass := by rw [← Finset.mul_sum, hm]

/-- Summing the costs over labels introduces no factor for the number of labels. -/
theorem label_cell_losses (k m : ℕ) : CellLosses k m := by
  intro N hN
  obtain ⟨F,hF,hf⟩ := denominator_loss k m hN
  let X := (2 * (Real.sqrt m * (1 + k * |(N:ℝ)|)) + 2) ^ m
  let Y := (2 * Real.sqrt m + 2) ^ m
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 < Y := by unfold Y; positivity
  refine ⟨X+(Y+F),by positivity,?_⟩
  intro n d L P Q B C η hfit hctrl ht hσ
  let S (i : Fin d) := {p |
    (Q i).q n (L.send i p) < side n ^ η * (L.rows i).H ^ (1 - (k:ℝ)) * (L.part P i).q n p}
  let T (i : Fin d) := {p |
    (Q i).pOut n (L.send i p) < side n ^ η * (L.rows i).H * (L.part P i).pOut n p}
  let U (i : Fin d) := {p | side n ^ (-η) * P.f n p < (Q i).f n (L.send i p)}
  refine label_partition_le L P (fun i ↦ S i ∪ (T i ∪ U i)) _ ?_
  intro i hi
  obtain ⟨hw,hA,hLip,_⟩ := hctrl i hi
  have hw' : ∀ a, 0 < (L.rows i).width a ∧ (L.rows i).width a ≤ 1 :=
    fun a ↦ ⟨hw a,(hfit.2.1 i a).2⟩
  have hs := spatial_loss (L.rows i) (L.part P i) (Q i) n η N hw' hA (ht i)
  have ho := output_loss (L.rows i) (L.part P i) (Q i) n η hw' (hσ i hi)
  have hu := hf (L.rows i) (L.part P i) (Q i) P n η hw hLip
    (fun _ ↦ Measure.restrict_le_self) (hσ i hi)
  have hr := side_pos n
  rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), add_mul, add_mul]
  exact (measure_union_le _ _).trans (add_le_add hs
    ((measure_union_le _ _).trans (add_le_add ho hu)))

/-- Corollary 4.2 from Proposition 4.1, including the original individual denominator. -/
theorem labels_of_uniform {s : ℝ} (hk : 2 ≤ k) (hs : 0 < s)
    (h : UniformComparison k m j s) : LabelEstimate k m j s :=
  label_from_uniform hk h (label_change_of_cell_losses hs (label_cell_losses k m))

end NullSections
