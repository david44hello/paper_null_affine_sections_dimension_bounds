-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Restoration

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Comparing the masses of two countable partitions -/

variable {X I J : Type*} [MeasurableSpace X]

/-- Charge the small `h`-cells in each `g`-cell to its `ν`-mass. Only the
`g`-fibers need to form a countable measurable partition. -/
theorem measure_small_cell_le_of_ncard [Countable I]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : X → I) (h : X → J) (hg : ∀ i, MeasurableSet {x | g x = i})
    {B a : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hcard : ∀ i, (h '' {x | g x = i}).Finite ∧
      ((h '' {x | g x = i}).ncard : ℝ) ≤ B) :
    μ {x | (μ {y | h y = h x}).toReal < a * (ν {y | g y = g x}).toReal} ≤
      ENNReal.ofReal (B * a) * ν univ := by
  classical
  let G (i : I) := {x | g x = i}
  let H (j : J) := {x | h x = j}
  let bad := {x | (μ (H (h x))).toReal < a * (ν (G (g x))).toReal}
  have hsum : ν univ = ∑' i, ν (G i) := by
    have hcover : (⋃ i, G i) = univ :=
      eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨g x, rfl⟩
    rw [← hcover]
    exact measure_iUnion (pairwise_disjoint_fiber g) hg
  calc
    μ bad ≤ μ (⋃ i, bad ∩ G i) :=
      measure_mono fun x hx ↦ mem_iUnion.mpr ⟨g x, hx, rfl⟩
    _ ≤ ∑' i, μ (bad ∩ G i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (B * a) * ν (G i) := by
      refine tsum_le_tsum fun i ↦ ?_
      obtain ⟨hf, hc⟩ := hcard i
      let S := hf.toFinset.filter fun j ↦ (μ (H j)).toReal < a * (ν (G i)).toReal
      have hS : (S.card : ℝ) ≤ B := by
        rw [Set.ncard_eq_toFinset_card _ hf] at hc
        exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hc
      calc
        μ (bad ∩ G i) ≤ μ (⋃ j ∈ S, H j) := by
          apply measure_mono
          rintro x ⟨hx, hi⟩
          refine mem_iUnion₂.mpr ⟨h x, Finset.mem_filter.mpr
            ⟨hf.mem_toFinset.mpr ⟨x, hi, rfl⟩, ?_⟩, rfl⟩
          change (μ (H (h x))).toReal < a * (ν (G (g x))).toReal at hx
          rwa [show g x = i from hi] at hx
        _ ≤ ∑ j ∈ S, μ (H j) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _j ∈ S, ENNReal.ofReal a * ν (G i) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simpa only [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            using ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hj).2.le
        _ = ENNReal.ofReal S.card * (ENNReal.ofReal a * ν (G i)) := by simp
        _ ≤ ENNReal.ofReal B * (ENNReal.ofReal a * ν (G i)) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hS) _
        _ = _ := by rw [ENNReal.ofReal_mul hB, mul_assoc]
    _ = ENNReal.ofReal (B * a) * ν univ := by rw [ENNReal.tsum_mul_left, hsum]

/-- If each old cell meets at most `B` new cells, the new mass is below
`a` times the old mass on a set of measure at most `B * a` times the total. -/
theorem measure_small_cell_le [Countable I] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → I) (h : X → J) (hg : ∀ i, MeasurableSet {x | g x = i})
    {B a : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hcard : ∀ i, (h '' {x | g x = i}).Finite ∧
      ((h '' {x | g x = i}).ncard : ℝ) ≤ B) :
    μ {x | (μ {y | h y = h x}).toReal < a * (μ {y | g y = g x}).toReal} ≤
      ENNReal.ofReal (B * a) * μ univ :=
  measure_small_cell_le_of_ncard μ μ g h hg hB ha hcard

/-- Charge bad intersections to `h`, allowing arbitrarily many `h`-cells
per `g`-cell. Enlarge the denominator to `ν` while keeping the total cost
proportional to the sampled mass `μ univ`. -/
theorem measure_large_cell_le_of_le [Countable J]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≤ ν)
    (g : X → I) (h : X → J) (hh : ∀ j, MeasurableSet {x | h x = j})
    {N a : ℝ} (hN : 0 ≤ N) (ha : 0 < a)
    (hcard : ∀ j, (g '' {x | h x = j}).Finite ∧
      ((g '' {x | h x = j}).ncard : ℝ) ≤ N) :
    μ {x | a * (ν {y | g y = g x}).toReal < (μ {y | h y = h x}).toReal} ≤
      ENNReal.ofReal (N / a) * μ univ := by
  rw [div_eq_mul_inv]
  refine (measure_mono ?_).trans (measure_small_cell_le μ h g hh hN
    (inv_nonneg.mpr ha.le) hcard)
  intro x hx
  exact lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top ν _) (hμν _))
    ((lt_inv_mul_iff₀ ha).mpr hx)

/-- Reverse comparison for a single measure. -/
theorem measure_large_cell_le [Countable J] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → I) (h : X → J) (hh : ∀ j, MeasurableSet {x | h x = j})
    {N a : ℝ} (hN : 0 ≤ N) (ha : 0 < a)
    (hcard : ∀ j, (g '' {x | h x = j}).Finite ∧
      ((g '' {x | h x = j}).ncard : ℝ) ≤ N) :
    μ {x | a * (μ {y | g y = g x}).toReal < (μ {y | h y = h x}).toReal} ≤
      ENNReal.ofReal (N / a) * μ univ :=
  measure_large_cell_le_of_le μ μ le_rfl g h hh hN ha hcard

/-! ### The denominator before restriction to a label -/

variable {d : ℕ}

/-- Each exceptional set has restricted mass at most `N * a` times the mass
of its label. Thus the sum over labels is independent of their number. -/
theorem sum_measure_large_label_cell_le [Countable J]
    (μ : Measure X) [IsFiniteMeasure μ] (L : X → Fin d) (hL : Measurable L)
    (g : X → I) (h : Fin d → X → J) (hh : ∀ l j, MeasurableSet {x | h l x = j})
    {N a : ℝ} (hN : 0 ≤ N) (ha : 0 < a)
    (hcard : ∀ l j, (g '' {x | h l x = j}).Finite ∧
      ((g '' {x | h l x = j}).ncard : ℝ) ≤ N) :
    (∑ l, (μ.restrict {z | L z = l}) {x |
      a⁻¹ * (μ {y | g y = g x}).toReal <
        ((μ.restrict {z | L z = l}) {y | h l y = h l x}).toReal}) ≤
      ENNReal.ofReal (N * a) * μ univ := by
  have hsum : ∑ l, μ {x | L x = l} = μ univ := by
    simpa only [Finset.coe_univ, preimage_univ, preimage_singleton] using
      sum_measure_preimage_singleton (μ := μ) (f := L) Finset.univ
        (fun l _ ↦ hL (measurableSet_singleton l))
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  simpa only [div_inv_eq_mul, Measure.restrict_apply_univ] using
    measure_large_cell_le_of_le (μ.restrict {z | L z = l}) μ Measure.restrict_le_self
      g (h l) (hh l) hN (inv_pos.mpr ha) (hcard l)

/-- At each point compare the mass within its label to the original
`g`-mass. The partition `h l` may change with the label. -/
theorem measure_large_label_cell_le_of_ncard [Countable J]
    (μ : Measure X) [IsFiniteMeasure μ] (L : X → Fin d) (hL : Measurable L)
    (g : X → I) (h : Fin d → X → J) (hh : ∀ l j, MeasurableSet {x | h l x = j})
    {N a : ℝ} (hN : 0 ≤ N) (ha : 0 < a)
    (hcard : ∀ l j, (g '' {x | h l x = j}).Finite ∧
      ((g '' {x | h l x = j}).ncard : ℝ) ≤ N) :
    μ {x | a⁻¹ * (μ {y | g y = g x}).toReal <
      ((μ.restrict {z | L z = L x}) {y | h (L x) y = h (L x) x}).toReal} ≤
      ENNReal.ofReal (N * a) * μ univ := by
  let bad (l : Fin d) := {x | a⁻¹ * (μ {y | g y = g x}).toReal <
    ((μ.restrict {z | L z = l}) {y | h l y = h l x}).toReal}
  calc
    μ {x | x ∈ bad (L x)} ≤ μ (⋃ l, bad l ∩ {x | L x = l}) :=
      measure_mono fun x hx ↦ mem_iUnion.mpr ⟨L x, hx, rfl⟩
    _ ≤ ∑ l, μ (bad l ∩ {x | L x = l}) := measure_iUnion_fintype_le μ _
    _ = ∑ l, (μ.restrict {x | L x = l}) (bad l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact (Measure.restrict_apply' (hL (measurableSet_singleton l))).symm
    _ ≤ _ := sum_measure_large_label_cell_le μ L hL g h hh hN ha hcard

/-- A common system of neighboring `g`-cells suffices. Only its size at
each center is needed, since we charge to the restricted `h l`-cells. -/
theorem measure_large_label_cell_le [Countable J]
    (μ : Measure X) [IsFiniteMeasure μ] (L : X → Fin d) (hL : Measurable L)
    (g : X → I) (h : Fin d → X → J) (hh : ∀ l j, MeasurableSet {x | h l x = j})
    (neighbors : I → Set I) {N a : ℝ} (hN : 0 ≤ N) (ha : 0 < a)
    (hsize : ∀ i, (neighbors i).Finite ∧ ((neighbors i).ncard : ℝ) ≤ N)
    (hcover : ∀ l x y, h l y = h l x → g y ∈ neighbors (g x)) :
    μ {x | a⁻¹ * (μ {y | g y = g x}).toReal <
      ((μ.restrict {z | L z = L x}) {y | h (L x) y = h (L x) x}).toReal} ≤
      ENNReal.ofReal (N * a) * μ univ := by
  refine measure_large_label_cell_le_of_ncard μ L hL g h hh hN ha fun l j ↦ ?_
  rcases ({x | h l x = j} : Set X).eq_empty_or_nonempty with hempty | ⟨x, hx⟩
  · simp [hempty, hN]
  have hsub : g '' {y | h l y = j} ⊆ neighbors (g x) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hcover l x y ((show h l y = j from hy).trans (Eq.symm hx))
  obtain ⟨hf, hc⟩ := hsize (g x)
  exact ⟨hf.subset hsub, (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hf)).trans hc⟩

/-! ### A single exceptional set for a common enlargement -/

private theorem tsum_measure_le_of_overlap [Countable I] (μ : Measure X)
    (U : I → Set X) (hU : ∀ i, MeasurableSet (U i)) {N : ℝ}
    (hover : ∀ x, {i | x ∈ U i}.Finite ∧ ({i | x ∈ U i}.ncard : ℝ) ≤ N) :
    ∑' i, μ (U i) ≤ ENNReal.ofReal N * μ univ := by
  classical
  let f (i : I) : X → ℝ≥0∞ := (U i).indicator 1
  have hf (i : I) : Measurable (f i) := measurable_const.indicator (hU i)
  calc
    ∑' i, μ (U i) = ∑' i, ∫⁻ x, f i x ∂μ :=
      tsum_congr fun i ↦ (lintegral_indicator_one (hU i)).symm
    _ = ∫⁻ x, ∑' i, f i x ∂μ := (lintegral_tsum fun i ↦ (hf i).aemeasurable).symm
    _ ≤ ∫⁻ _x, ENNReal.ofReal N ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      obtain ⟨hfin, hc⟩ := hover x
      rw [Set.ncard_eq_toFinset_card _ hfin] at hc
      calc
        ∑' i, f i x = ∑ i ∈ hfin.toFinset, f i x := by
          refine tsum_eq_sum fun i hi ↦ ?_
          have hn : x ∉ U i := fun hx ↦ hi (hfin.mem_toFinset.mpr hx)
          exact indicator_of_notMem hn (1 : X → ℝ≥0∞)
        _ = ∑ _i ∈ hfin.toFinset, (1 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact indicator_of_mem (show x ∈ U i from hfin.mem_toFinset.mp hi) (1 : X → ℝ≥0∞)
        _ = ENNReal.ofReal hfin.toFinset.card := by simp
        _ ≤ _ := ENNReal.ofReal_le_ofReal hc
    _ = _ := lintegral_const _

/-- Control the mass of an enlargement of each cell by bounded overlap.
This exceptional set is independent of the labels and their partitions. -/
theorem measure_large_enlargement_le [Countable I] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → I) (U : I → Set X) (hU : ∀ i, MeasurableSet (U i))
    {N a : ℝ} (ha : 0 < a)
    (hover : ∀ x, {i | x ∈ U i}.Finite ∧ ({i | x ∈ U i}.ncard : ℝ) ≤ N) :
    μ {x | a⁻¹ * (μ {y | g y = g x}).toReal < (μ (U (g x))).toReal} ≤
      ENNReal.ofReal (N * a) * μ univ := by
  let G (i : I) := {x | g x = i}
  let bad := {x | a⁻¹ * (μ (G (g x))).toReal < (μ (U (g x))).toReal}
  calc
    μ bad ≤ μ (⋃ i, bad ∩ G i) :=
      measure_mono fun x hx ↦ mem_iUnion.mpr ⟨g x, hx, rfl⟩
    _ ≤ ∑' i, μ (bad ∩ G i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal a * μ (U i) := by
      refine tsum_le_tsum fun i ↦ ?_
      rcases (bad ∩ G i).eq_empty_or_nonempty with hempty | ⟨x, hx, hi⟩
      · simp [hempty]
      change a⁻¹ * (μ (G (g x))).toReal < (μ (U (g x))).toReal at hx
      rw [show g x = i from hi] at hx
      refine (measure_mono inter_subset_right).trans ?_
      simpa only [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        using ENNReal.ofReal_le_ofReal ((inv_mul_lt_iff₀ ha).mp hx).le
    _ = ENNReal.ofReal a * ∑' i, μ (U i) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal a * (ENNReal.ofReal N * μ univ) :=
      mul_le_mul_right (tsum_measure_le_of_overlap μ U hU hover) _
    _ = _ := by rw [mul_comm N a, ENNReal.ofReal_mul ha.le, mul_assoc]

/-- If each neighbor is counted at most `N` times, containment need only
hold inside a label. No measurability or countability of `h l` is needed. -/
theorem measure_large_label_cell_le_of_overlap [Countable I]
    (μ : Measure X) [IsFiniteMeasure μ] (L : X → Fin d) (hL : Measurable L)
    (g : X → I) (h : Fin d → X → J) (hg : ∀ i, MeasurableSet {x | g x = i})
    (neighbors : I → Set I) {N a : ℝ} (ha : 0 < a)
    (hover : ∀ j, {i | j ∈ neighbors i}.Finite ∧ ({i | j ∈ neighbors i}.ncard : ℝ) ≤ N)
    (hcover : ∀ x y, L y = L x → h (L x) y = h (L x) x → g y ∈ neighbors (g x)) :
    μ {x | a⁻¹ * (μ {y | g y = g x}).toReal <
      ((μ.restrict {z | L z = L x}) {y | h (L x) y = h (L x) x}).toReal} ≤
      ENNReal.ofReal (N * a) * μ univ := by
  let U (i : I) := g ⁻¹' neighbors i
  have hU (i : I) : MeasurableSet (U i) := by
    unfold U
    rw [← biUnion_preimage_singleton]
    exact MeasurableSet.biUnion (to_countable _) fun j _ ↦ hg j
  refine (measure_mono ?_).trans
    (measure_large_enlargement_le μ g U hU ha fun x ↦ hover (g x))
  intro x hx
  refine lt_of_lt_of_le hx (ENNReal.toReal_mono (measure_ne_top μ (U (g x))) ?_)
  rw [Measure.restrict_apply' (show MeasurableSet {z | L z = L x} from
    hL (measurableSet_singleton (L x)))]
  exact measure_mono fun y hy ↦ hcover x y hy.2 hy.1

end NullSections
