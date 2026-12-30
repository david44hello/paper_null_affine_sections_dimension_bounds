-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ExampleDefs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.Example

open scoped Pointwise in
private theorem dense_interior_crowded (h : GridSupply) (n : ℕ) :
    Dense (interior {K : CompactSets | Crowded (K : Set Space) n}) := by
  rw [Metric.dense_iff]
  intro K ε hε
  let δ := min (ε / 2) (localRadius n / 4)
  have hδ : 0 < δ := by unfold δ localRadius; positivity
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδn : δ ≤ localRadius n / 4 := min_le_right _ _
  obtain ⟨r, d, f, hr, hr₁, hf, hsep, hcard⟩ := h n δ hδ
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, Nat.cast_zero, zero_mul] at hcard
    exact (Nat.cast_nonneg n).not_gt hcard
  let i₀ : Fin d := ⟨0, hd⟩
  -- The sum is the union of the translates of K by the grid points.
  let L : CompactSets :=
    ⟨⟨(K : Set Space) + range f, K.isCompact.add (finite_range f).isCompact⟩,
      K.nonempty.add ⟨f i₀, mem_range_self i₀⟩⟩
  have hmem {a : Space} (ha : a ∈ K) (j : Fin d) : a + f j ∈ (L : Set Space) :=
    Set.add_mem_add ha (mem_range_self j)
  refine ⟨L, Metric.mem_ball.mpr ?_, mem_interior_iff_mem_nhds.mpr ?_⟩
  · refine lt_of_le_of_lt ?_ hδε
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    refine Metric.hausdorffDist_le_of_mem_dist hδ.le ?_ ?_
    · intro y hy
      change y ∈ (K : Set Space) + range f at hy
      obtain ⟨a, ha, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_add.mp hy
      refine ⟨a, ha, ?_⟩
      rw [dist_self_add_left]
      exact (hf i).le
    · intro a ha
      refine ⟨a + f i₀, hmem ha i₀, ?_⟩
      rw [dist_self_add_right]
      exact (hf i₀).le
  -- Use the same base point a for every witness approximated in M.
  refine Metric.mem_nhds_iff.mpr ⟨min r δ, lt_min hr hδ, ?_⟩
  intro M hM x hx
  have hML : Metric.hausdorffDist (M : Set Space) L < min r δ := Metric.mem_ball.mp hM
  obtain ⟨y, hy, hxy⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt hx hML (edist_ne_top M L)
  change y ∈ (K : Set Space) + range f at hy
  obtain ⟨a, ha, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_add.mp hy
  choose g hg hdist using fun j ↦
    Metric.exists_dist_lt_of_hausdorffDist_lt' (hmem ha j) hML (edist_ne_top M L)
  refine ⟨r, d, g, hr, hr₁, ?_, ?_, hcard⟩
  · intro j
    refine ⟨hg j, Metric.mem_ball.mpr ?_⟩
    have htri := dist_triangle4_right (g j) x (a + f j) (a + f i)
    rw [dist_add_left] at htri
    linarith only [htri, (lt_min_iff.mp (hdist j)).2, (lt_min_iff.mp hxy).2,
      dist_le_norm_add_norm (f j) (f i), hf j, hf i, hδn]
  · intro j k hjk
    have htri := dist_triangle4_left (g j) (g k) (a + f j) (a + f k)
    rw [dist_add_left] at htri
    linarith only [htri, (lt_min_iff.mp (hdist j)).1, (lt_min_iff.mp (hdist k)).1,
      hsep j k hjk]

/-- A generic nonempty compact set has large local packings at every level. -/
theorem crowded_generic (h : GridSupply) :
    ∀ᶠ K : CompactSets in residual CompactSets, ∀ n, Crowded (K : Set Space) n := by
  refine eventually_countable_forall.mpr fun n ↦ ?_
  exact mem_of_superset (residual_of_dense_open isOpen_interior
    (dense_interior_crowded h n)) interior_subset

end NullSections.Example
