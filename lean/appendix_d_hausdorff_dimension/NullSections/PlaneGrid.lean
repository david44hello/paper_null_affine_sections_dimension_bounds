-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MomentGain

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Separated grids and the weight budget near an affine plane

Packing at scale R in the direction of the plane
and then in the ambient space gives the dyadic count needed by the moment argument.
-/

open Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {ι : Type*} {S : Finset ι} {y : ι → X} {B R : ℝ}

/-- Pack open balls of radius `R / 2` in a ball of radius `L * (R / 2)`.
This also applies in dimension zero. The separation hypothesis is on indices. -/
theorem separated_card_le_pow {x : X} {L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R ≤ dist (y i) (y j))
    (hball : ∀ i ∈ S, R / 2 + dist (y i) x ≤ L * (R / 2)) :
    (S.card : ℝ) ≤ L ^ Module.finrank ℝ X := by
  borelize X
  let μ : Measure X := Measure.addHaar
  have hd : PairwiseDisjoint (S : Set ι) (fun i ↦ ball (y i) (R / 2)) := by
    intro i hi j hj hij
    exact ball_disjoint_ball (by rw [add_halves]; exact hsep i hi j hj hij)
  have hsub : (⋃ i ∈ S, ball (y i) (R / 2)) ⊆ ball x (L * (R / 2)) :=
    iUnion₂_subset fun i hi ↦ ball_subset_ball' (hball i hi)
  have hpos : 0 < μ.real (ball 0 (R / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ (half_pos hR)).ne' measure_ball_lt_top.ne
  apply le_of_mul_le_mul_right _ hpos
  calc
    (S.card : ℝ) * μ.real (ball 0 (R / 2)) =
        μ.real (⋃ i ∈ S, ball (y i) (R / 2)) := by
      rw [measureReal_biUnion_finset hd (fun _ _ ↦ measurableSet_ball)
        (fun _ _ ↦ measure_ball_lt_top.ne)]
      simp only [Measure.addHaar_real_ball_center μ, Finset.sum_const, nsmul_eq_mul]
    _ ≤ μ.real (ball x (L * (R / 2))) := measureReal_mono hsub measure_ball_lt_top.ne
    _ = L ^ Module.finrank ℝ X * μ.real (ball 0 (R / 2)) := by
      rw [measureReal_def, μ.addHaar_ball_mul_of_pos x hL, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hL.le _), measureReal_def]

/-- The full cardinality bound, including the full-dimensional case of the plane estimate. -/
theorem separated_card_le_of_norm_le (hR : 0 < R) (hRB : R ≤ B)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R ≤ dist (y i) (y j))
    (hbound : ∀ i ∈ S, ‖y i‖ ≤ B) :
    (S.card : ℝ) ≤ (3 * B / R) ^ Module.finrank ℝ X := by
  have hB := hR.trans_le hRB
  refine separated_card_le_pow (x := 0) hR (by positivity) hsep fun i hi ↦ ?_
  rw [dist_zero_right, show 3 * B / R * (R / 2) = 3 * B / 2 by field_simp]
  linarith [hbound i hi]

/-- A maximum-cardinality separated subset covers by *open* balls. No closedness
or measurability is needed of the set being covered. -/
theorem exists_separated_net {A : Set X} (hR : 0 < R) (hRB : R ≤ B)
    (hbound : ∀ x ∈ A, ‖x‖ ≤ B) :
    ∃ T : Finset X, (∀ q ∈ T, q ∈ A) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → R ≤ dist p q) ∧
      (T.card : ℝ) ≤ (3 * B / R) ^ Module.finrank ℝ X ∧
      ∀ x ∈ A, ∃ q ∈ T, dist x q < R := by
  classical
  let good (T : Finset X) := (∀ q ∈ T, q ∈ A) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → R ≤ dist p q)
  have hcard (T : Finset X) (hT : good T) :
      (T.card : ℝ) ≤ (3 * B / R) ^ Module.finrank ℝ X :=
    separated_card_le_of_norm_le (y := id) hR hRB hT.2 fun q hq ↦ hbound q (hT.1 q hq)
  let sizes : Set ℕ := {n | ∃ T : Finset X, good T ∧ T.card = n}
  have hne : sizes.Nonempty := ⟨0, ∅, by simp [good]⟩
  have hfin : sizes.Finite := by
    refine (Set.finite_Iic ⌈(3 * B / R) ^ Module.finrank ℝ X⌉₊).subset ?_
    rintro _ ⟨T, hT, rfl⟩
    exact (Nat.cast_le (α := ℝ)).mp ((hcard T hT).trans (Nat.le_ceil _))
  obtain ⟨T, hT, hsize⟩ := hne.csSup_mem hfin
  refine ⟨T, hT.1, hT.2, hcard T hT, fun x hx ↦ ?_⟩
  by_contra! hfar
  have hnot : x ∉ T := fun h ↦ hR.not_ge (by simpa using hfar x h)
  have hins : good (insert x T) := by
    constructor
    · simpa only [Finset.forall_mem_insert] using And.intro hx hT.1
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hp' <;>
        rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact (hpq rfl).elim
      · exact hfar q hq'
      · rw [dist_comm]; exact hfar p hp'
      · exact hT.2 p hp' q hq' hpq
  have hle := le_csSup hfin.bddAbove (show (insert x T).card ∈ sizes from ⟨_, hins, rfl⟩)
  rw [Finset.card_insert_of_notMem hnot, hsize] at hle
  exact Nat.not_succ_le_self _ hle

private theorem separated_card_le_of_cover {α : Type*} {T : Finset α} {z : α → X}
    {L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R ≤ dist (y i) (y j))
    (hcover : ∀ i ∈ S, ∃ a ∈ T, R / 2 + dist (y i) (z a) ≤ L * (R / 2)) :
    (S.card : ℝ) ≤ T.card * L ^ Module.finrank ℝ X := by
  classical
  let U (a : α) := S.filter fun i ↦ R / 2 + dist (y i) (z a) ≤ L * (R / 2)
  have hsub : S ⊆ T.biUnion U := by
    intro i hi
    obtain ⟨a, ha, h⟩ := hcover i hi
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hi, h⟩⟩
  calc
    (S.card : ℝ) ≤ ∑ a ∈ T, ((U a).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ T, L ^ Module.finrank ℝ X := by
      refine Finset.sum_le_sum fun a _ ↦ separated_card_le_pow (y := y) (x := z a) hR hL
        (fun i hi j hj ↦ hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
        (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

open EuclideanGeometry

variable {k h : ℕ}

/-- The projection of the origin handles the offset of an arbitrary affine plane.
Thus a net for the projected centers only needs to cover the radius-`B` ball
in the direction space, regardless of the distance from the plane to the origin. -/
private theorem dist_le_infDist_add_projected_dist (F : AffineSubspace ℝ (E k))
    [Nonempty F] (x : E k) (a : F.direction) :
    dist x ((a : E k) + (orthogonalProjection F 0 : E k)) ≤
      infDist x F + dist (F.direction.orthogonalProjectionOnto x) a := by
  have heq : (orthogonalProjection F x : E k) =
      (F.direction.orthogonalProjectionOnto x : E k) + (orthogonalProjection F 0 : E k) := by
    simp only [orthogonalProjection_apply', vsub_eq_sub, vadd_eq_add, zero_sub, map_sub,
      map_neg, Submodule.coe_sub, Submodule.coe_neg]
    abel
  refine (dist_triangle x (orthogonalProjection F x : E k) _).trans ?_
  rw [dist_orthogonalProjection_eq_infDist, heq, dist_add_right]
  exact le_rfl

/-- A tube of radius `2 * t * R` can be counted by one packing in the plane
and one covering estimate in ambient dimension. This includes all `t ≥ 1`,
even when the tube radius exceeds the diameter of the original set. -/
theorem plane_tube_card_le {v : ι → E k} (F : AffineSubspace ℝ (E k)) [Nonempty F]
    (hdim : Module.finrank ℝ F.direction = h) (hR : 0 < R) (hRB : R ≤ B)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R ≤ dist (v i) (v j))
    (hbound : ∀ i ∈ S, ‖v i‖ ≤ B) {t : ℝ} (ht : 1 ≤ t) :
    ((S.filter fun i ↦ infDist (v i) F ≤ 2 * t * R).card : ℝ) ≤
      (3 * B / R) ^ h * (7 * t) ^ k := by
  obtain ⟨T, -, -, hcard, hcover⟩ :=
    exists_separated_net (A := {x : F.direction | ‖x‖ ≤ B}) hR hRB (fun _ hx ↦ hx)
  rw [hdim] at hcard
  let z (a : F.direction) : E k := (a : E k) + (orthogonalProjection F 0 : E k)
  calc
    _ ≤ (T.card : ℝ) * (7 * t) ^ Module.finrank ℝ (E k) := by
      refine separated_card_le_of_cover (y := v) (z := z) hR (by positivity)
        (fun i hi j hj ↦ hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1) ?_
      intro i hi
      obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
      obtain ⟨a, ha, hnear⟩ := hcover (F.direction.orthogonalProjectionOnto (v i))
        ((F.direction.norm_orthogonalProjectionOnto_apply_le _).trans (hbound i hi))
      refine ⟨a, ha, ?_⟩
      have hz : dist (v i) (z a) ≤ infDist (v i) F +
          dist (F.direction.orthogonalProjectionOnto (v i)) a :=
        dist_le_infDist_add_projected_dist F (v i) a
      linarith only [hz, hnear, hd, mul_le_mul_of_nonneg_right ht hR.le]
    _ ≤ _ := by
      rw [finrank_euclideanSpace_fin]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Dyadic shell input for `moment_weight_count`, with an explicit constant
depending only on the ambient dimension. -/
theorem plane_dyadic_card_le {v : ι → E k} (F : AffineSubspace ℝ (E k)) [Nonempty F]
    (hdim : Module.finrank ℝ F.direction = h) (hR : 0 < R) (hR1 : R ≤ 1) (hB : 1 ≤ B)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R ≤ dist (v i) (v j))
    (hbound : ∀ i ∈ S, ‖v i‖ ≤ B) (n : ℕ) :
    ((S.filter fun i ↦ infDist (v i) F ≤ 2 ^ (n + 1) * R).card : ℝ) ≤
      21 ^ k * B ^ h * R ^ (-(h : ℝ)) * ((2 : ℝ) ^ n) ^ k := by
  have hhk : h ≤ k := by
    rw [← hdim]
    simpa only [finrank_euclideanSpace_fin] using F.direction.finrank_le
  rw [pow_succ', Real.rpow_neg hR.le, Real.rpow_natCast]
  refine (plane_tube_card_le F hdim hR (hR1.trans hB) hsep hbound
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n))).trans ?_
  calc
    _ = 3 ^ h * (B ^ h * (R ^ h)⁻¹ * (7 * (2 : ℝ) ^ n) ^ k) := by
      rw [div_pow, mul_pow, div_eq_mul_inv]; ring
    _ ≤ 3 ^ k * (B ^ h * (R ^ h)⁻¹ * (7 * (2 : ℝ) ^ n) ^ k) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hhk) (by positivity)
    _ = _ := by
      rw [show (21 : ℝ) = 3 * 7 by norm_num, mul_pow, mul_pow]
      ring

/-- The moment weights have total mass `O(R^(-h))` for fixed `B`, `k` and `D > k`.
This is uniform in the plane, with no choice of coordinates or normals. -/
theorem plane_moment_weight_count {I : Type} {S : Finset I} {v : I → E k} {D : ℕ}
    (F : AffineSubspace ℝ (E k)) [Nonempty F] (hdim : Module.finrank ℝ F.direction = h)
    (hR : 0 < R) (hR1 : R ≤ 1) (hB : 1 ≤ B) (hD : k < D)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R ≤ dist (v i) (v j))
    (hbound : ∀ i ∈ S, ‖v i‖ ≤ B) :
    ∑ i ∈ S, momentWeight D R (infDist (v i) F) ≤
      21 ^ k * B ^ h * R ^ (-(h : ℝ)) * momentGeom ((D : ℝ) - k) := by
  refine moment_weight_count (k := (k : ℝ)) (h := (h : ℝ)) hR (by positivity)
    (by exact_mod_cast hD) fun n ↦ ?_
  rw [Real.rpow_natCast]
  exact plane_dyadic_card_le F hdim hR hR1 hB hsep hbound n

/-! ### Measurable cells for a finite separated cover -/

/-- Use the centers themselves as indices. On `A`, `index` assigns a center
strictly less than `R` away. Its values outside `A` play no role. -/
structure PlaneGrid (A : Set (E k)) (B R : ℝ) where
  centers : Finset (E k)
  index : E k → E k
  measurable_index : Measurable index
  measurableSet_region : MeasurableSet A
  radius_pos : 0 < R
  radius_le : R ≤ B
  centers_mem : ∀ q ∈ centers, q ∈ A
  bounded : ∀ q ∈ centers, ‖q‖ ≤ B
  separated : ∀ p ∈ centers, ∀ q ∈ centers, p ≠ q → R ≤ dist p q
  index_mem : ∀ x ∈ A, index x ∈ centers
  dist_index_lt : ∀ x ∈ A, dist x (index x) < R

namespace PlaneGrid

/-- Break ties measurably by giving each inserted ball priority over earlier balls. -/
theorem exists_measurable_index (T : Finset (E k)) (R : ℝ) :
    ∃ f : E k → E k, Measurable f ∧
      ∀ x, (∃ q ∈ T, dist x q < R) → f x ∈ T ∧ dist x (f x) < R := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨id, measurable_id, by simp⟩
  | @insert q T _ ih =>
    obtain ⟨f, hf, h⟩ := ih
    refine ⟨(ball q R).piecewise (fun _ ↦ q) f,
      Measurable.piecewise measurableSet_ball measurable_const hf, fun x hx ↦ ?_⟩
    by_cases hxq : x ∈ ball q R
    · rw [Set.piecewise_eq_of_mem _ _ _ hxq]
      exact ⟨Finset.mem_insert_self _ _, hxq⟩
    rw [Set.piecewise_eq_of_notMem _ _ _ hxq]
    obtain ⟨p, hp, hxp⟩ := hx
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact (hxq hxp).elim
    obtain ⟨hm, hd⟩ := h x ⟨p, hp', hxp⟩
    exact ⟨Finset.mem_insert_of_mem hm, hd⟩

variable {A : Set (E k)}

/-- Choose an `R`-separated grid for any bounded measurable horizontal region. -/
def ofBounded (hA : MeasurableSet A) (hR : 0 < R) (hRB : R ≤ B)
    (hbound : ∀ x ∈ A, ‖x‖ ≤ B) : PlaneGrid A B R := by
  apply Classical.choice
  obtain ⟨T, hT, hsep, -, hcover⟩ := exists_separated_net hR hRB hbound
  obtain ⟨f, hf, h⟩ := exists_measurable_index T R
  exact ⟨{
    centers := T
    index := f
    measurable_index := hf
    measurableSet_region := hA
    radius_pos := hR
    radius_le := hRB
    centers_mem := hT
    bounded := fun q hq ↦ hbound q (hT q hq)
    separated := hsep
    index_mem := fun x hx ↦ (h x (hcover x hx)).1
    dist_index_lt := fun x hx ↦ (h x (hcover x hx)).2
  }⟩

/-- In particular a single grid can cover every support in the fixed closed ball. -/
def ofClosedBall (k : ℕ) (hR : 0 < R) (hRB : R ≤ B) :
    PlaneGrid (closedBall (0 : E k) B) B R :=
  ofBounded measurableSet_closedBall hR hRB fun x hx ↦ by
    simpa only [mem_closedBall, dist_zero_right] using hx

variable (g : PlaneGrid A B R)

/-- Restrict fibers to `A`, so even the boundary and the empty region are handled exactly. -/
def cell (q : E k) : Set (E k) := {x | x ∈ A ∧ g.index x = q}

theorem measurableSet_cell (q : E k) : MeasurableSet (g.cell q) :=
  g.measurableSet_region.inter (g.measurable_index (measurableSet_singleton q))

theorem cell_disjoint {p q : E k} (hpq : p ≠ q) : Disjoint (g.cell p) (g.cell q) :=
  Set.disjoint_left.mpr fun _ hp hq ↦ hpq (hp.2.symm.trans hq.2)

theorem pairwiseDisjoint_cell : (g.centers : Set (E k)).PairwiseDisjoint g.cell :=
  fun _ _ _ _ h ↦ g.cell_disjoint h

theorem mem_cell_index {x : E k} (hx : x ∈ A) : x ∈ g.cell (g.index x) := ⟨hx, rfl⟩

theorem biUnion_cell : (⋃ q ∈ g.centers, g.cell q) = A := by
  refine Set.Subset.antisymm (iUnion₂_subset fun _ _ _ hx ↦ hx.1) fun x hx ↦ ?_
  exact mem_iUnion₂.mpr ⟨g.index x, g.index_mem x hx, g.mem_cell_index hx⟩

theorem cell_subset_ball (q : E k) : g.cell q ⊆ ball q R := by
  rintro x ⟨hx, rfl⟩
  exact g.dist_index_lt x hx

theorem index_center {q : E k} (hq : q ∈ g.centers) : g.index q = q := by
  have hx := g.centers_mem q hq
  by_contra h
  exact (g.dist_index_lt q hx).not_ge (g.separated q hq _ (g.index_mem q hx) (Ne.symm h))

theorem center_mem_cell {q : E k} (hq : q ∈ g.centers) : q ∈ g.cell q :=
  ⟨g.centers_mem q hq, g.index_center hq⟩

theorem existsUnique_cell {x : E k} (hx : x ∈ A) : ∃! q, q ∈ g.centers ∧ x ∈ g.cell q :=
  ⟨g.index x, ⟨g.index_mem x hx, g.mem_cell_index hx⟩, fun _ hq ↦ hq.2.2.symm⟩

/-- Recover a horizontal weight on the covered region by summing its cell restrictions. -/
theorem sum_indicator_cell {M : Type*} [AddCommMonoid M] (f : E k → M) (x : E k) :
    ∑ q ∈ g.centers, (g.cell q).indicator f x = A.indicator f x := by
  classical
  by_cases hx : x ∈ A
  · rw [Finset.sum_eq_single_of_mem (g.index x) (g.index_mem x hx),
      Set.indicator_of_mem (g.mem_cell_index hx), Set.indicator_of_mem hx]
    intro q _ hq
    exact Set.indicator_of_notMem (show x ∉ g.cell q from fun h ↦ hq h.2.symm) f
  · rw [Set.indicator_of_notMem hx]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    exact Set.indicator_of_notMem (show x ∉ g.cell q from fun h ↦ hx h.1) f

/-- In the full-dimensional case the same bound applies to the sum with unit weights. -/
theorem card_le : (g.centers.card : ℝ) ≤ (3 * B) ^ k * R ^ (-(k : ℝ)) := by
  have hc := separated_card_le_of_norm_le (y := id) g.radius_pos g.radius_le
    g.separated g.bounded
  rw [finrank_euclideanSpace_fin, div_pow, div_eq_mul_inv] at hc
  rwa [Real.rpow_neg g.radius_pos.le, Real.rpow_natCast]

theorem weight_count {D : ℕ} (F : AffineSubspace ℝ (E k)) [Nonempty F]
    (hdim : Module.finrank ℝ F.direction = h) (hR1 : R ≤ 1) (hB : 1 ≤ B) (hD : k < D) :
    ∑ q ∈ g.centers, momentWeight D R (infDist q F) ≤
      21 ^ k * B ^ h * R ^ (-(h : ℝ)) * momentGeom ((D : ℝ) - k) :=
  plane_moment_weight_count (v := id) F hdim g.radius_pos hR1 hB hD g.separated g.bounded

end PlaneGrid

end NullSections
