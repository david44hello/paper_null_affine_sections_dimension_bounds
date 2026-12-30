-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Targets
public import NullSections.NullGraph

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {n m k j : ℕ} {K : Set (E (m+k))}

/-! ### Estimates up to the first threshold -/

theorem dimH_nullSet_le {S : Set (E n)} (j : ℕ) (V : Gr n k) :
    dimH (nullSet S j V) ≤ dimH S :=
  dimH_mono fun _ hx ↦ hx.1

theorem pointEstimate_of_forall_dimH_nullSet_le
    (h : ∀ V : Gr (m+k) k, dimH (nullSet K j V) ≤ (m : ℝ≥0∞) + j) :
    PointEstimate (m := m) (k := k) K j := by
  apply ae_of_all
  intro V
  refine (h V).trans ?_
  calc
    _ = ENNReal.ofReal ((m : ℝ) + j) := by
      simp [ENNReal.ofReal_add]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_left _ _)

theorem pointEstimate_of_dimH_le (h : dimH K ≤ (m : ℝ≥0∞) + j) :
    PointEstimate (m := m) (k := k) K j :=
  pointEstimate_of_forall_dimH_nullSet_le fun V ↦ (dimH_nullSet_le j V).trans h

theorem exceptional_eq_empty_of_forall_dimH_nullSet_le
    (h : ∀ V : Gr (m+k) k, dimH (nullSet K j V) ≤ (m : ℝ≥0∞) + j)
    {b : ℝ} (hb : (m : ℝ) + j ≤ b) :
    exceptional (m := m) (k := k) K j b = ∅ := by
  have hle : (m : ℝ≥0∞) + j ≤ ENNReal.ofReal b := by
    simpa [ENNReal.ofReal_add] using ENNReal.ofReal_le_ofReal hb
  exact Set.eq_empty_of_forall_notMem fun V ↦ ((h V).trans hle).not_gt

theorem directionEstimate_of_forall_dimH_nullSet_le
    (h : ∀ V : Gr (m+k) k, dimH (nullSet K j V) ≤ (m : ℝ≥0∞) + j) :
    DirectionEstimate (m := m) (k := k) K j := by
  intro b hb _
  rw [exceptional_eq_empty_of_forall_dimH_nullSet_le h hb, dimH_empty]
  exact zero_le

/-- There is no admissible exceptional-direction threshold in this range. -/
theorem directionEstimate_of_dimH_le (h : dimH K ≤ (m : ℝ≥0∞) + j) :
    DirectionEstimate (m := m) (k := k) K j := by
  intro b hb hb'
  have h' : (dimH K).toReal ≤ (m : ℝ) + j := by
    simpa [ENNReal.toReal_add] using ENNReal.toReal_mono (by finiteness) h
  exact (hb'.not_ge (h'.trans hb)).elim

/-! ### Closed unit balls in linear subspaces -/

/-- Compute dimension in the intrinsic metric, then include the ball isometrically. -/
theorem dimH_subspace_closedBall (U : Submodule ℝ (E n)) :
    dimH ((U : Set (E n)) ∩ Metric.closedBall 0 1) = Module.finrank ℝ U := by
  have heq : (U : Set (E n)) ∩ Metric.closedBall 0 1 =
      (Subtype.val : U → E n) '' Metric.closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, hx', rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
  rw [heq, isometry_subtypeVal.dimH_image]
  exact Real.dimH_of_mem_nhds (Metric.closedBall_mem_nhds _ zero_lt_one)

/-- A compact witness at the endpoint H = m + j, for every choice of plane. -/
theorem subspace_closedBall_witness (U : Submodule ℝ (E (m+k)))
    (hU : Module.finrank ℝ U = m + j) :
    let S := (U : Set (E (m+k))) ∩ Metric.closedBall 0 1
    IsCompact S ∧ S.Nonempty ∧ dimH S = (m : ℝ≥0∞) + j ∧
      PointEstimate (m := m) (k := k) S j ∧ DirectionEstimate (m := m) (k := k) S j := by
  intro S
  have hd : dimH S = (m : ℝ≥0∞) + j := by
    simp only [S, dimH_subspace_closedBall, hU, Nat.cast_add]
  exact ⟨(isCompact_closedBall _ _).inter_left U.isClosed_of_finiteDimensional,
    ⟨0, U.zero_mem, Metric.mem_closedBall_self zero_le_one⟩, hd,
    pointEstimate_of_dimH_le hd.le, directionEstimate_of_dimH_le hd.le⟩

/-- The coordinate (m + j)-plane gives a witness for every j ≤ k. -/
theorem exists_section_estimates (m : ℕ) (hjk : j ≤ k) :
    ∃ S : Set (E (m+k)), IsCompact S ∧ S.Nonempty ∧ dimH S = (m : ℝ≥0∞) + j ∧
      PointEstimate (m := m) (k := k) S j ∧ DirectionEstimate (m := m) (k := k) S j := by
  let U := stdSubspace (m+k) (m+j) (Nat.add_le_add_left hjk m)
  exact ⟨_, subspace_closedBall_witness U.1 U.2⟩

/-! ### Zero-length and singleton sections -/

/-- For H ≤ m + 2 the first term of the point bound dominates at j = 1. -/
theorem PointEstimate.zero_length (h : PointEstimate (m := m) (k := k) K 1)
    (hd : dimH K ≤ (m : ℝ≥0∞) + 2) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH {x ∈ K | Measure.hausdorffMeasure 1 (sectionAt K V.1 x) = 0} ≤ (m : ℝ≥0∞) + 1 := by
  have hreal : (dimH K).toReal ≤ (m : ℝ) + 2 := by
    simpa [ENNReal.toReal_add] using ENNReal.toReal_mono (by finiteness) hd
  have heq : pointBound m 1 (dimH K).toReal = (m : ℝ) + 1 := by
    simp only [pointBound, Nat.cast_one]
    exact max_eq_left (by linarith)
  filter_upwards [h] with V hV
  simpa [nullSet, heq, ENNReal.ofReal_add] using hV

/-- Equality of the section with {x} already forces x ∈ K. -/
theorem singleton_sections_subset_nullSet {S : Set (E n)} (V : Gr n k) :
    {x | sectionAt S V.1 x = {x}} ⊆ nullSet S 1 V := by
  intro x hx
  change sectionAt S V.1 x = {x} at hx
  have hxS : x ∈ sectionAt S V.1 x := by rw [hx]; exact mem_singleton _
  have := Measure.nullSingletonClass_hausdorff (E n) (d := 1) zero_lt_one
  exact ⟨hxS.1, by simp [hx]⟩

/-- The singleton bound follows from the zero-length bound for arbitrary K. -/
theorem PointEstimate.singleton_sections (h : PointEstimate (m := m) (k := k) K 1)
    (hd : dimH K ≤ (m : ℝ≥0∞) + 2) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH {x | sectionAt K V.1 x = {x}} ≤ (m : ℝ≥0∞) + 1 := by
  filter_upwards [h.zero_length hd] with V hV
  exact (dimH_mono (singleton_sections_subset_nullSet V)).trans (by simpa [nullSet] using hV)

/-! ### Balls above the first threshold -/

open Module (finrank)

/-- If the closest point of the affine plane inside U lies in the open ball, the
section contains a nonempty relatively open set of dimension at least j. -/
private theorem subspace_closedBall_section_pos (U : Submodule ℝ (E n)) (V : Gr n k)
    (hj : j ≤ finrank ℝ (U ⊓ V.1 : Submodule ℝ (E n))) {x : E n} (hx : x ∈ U)
    (hp : ‖(U ⊓ V.1)ᗮ.starProjection x‖ < 1) :
    0 < Measure.hausdorffMeasure (j : ℝ)
      (sectionAt ((U : Set (E n)) ∩ Metric.closedBall 0 1) V.1 x) := by
  let W := U ⊓ V.1
  let f : W → E n := fun w ↦ x + w.val
  have hf : Isometry f := (isometry_add_left x).comp isometry_subtypeVal
  let A := f ⁻¹' Metric.ball 0 1
  have ho : IsOpen A := Metric.isOpen_ball.preimage hf.continuous
  have hne : A.Nonempty := by
    refine ⟨⟨-W.starProjection x, W.neg_mem (W.starProjection_apply_mem x)⟩, ?_⟩
    change x + -W.starProjection x ∈ Metric.ball 0 1
    rw [Metric.mem_ball, dist_zero_right, ← sub_eq_add_neg,
      ← Submodule.starProjection_orthogonal_val]
    exact hp
  have hsub : f '' A ⊆ sectionAt ((U : Set (E n)) ∩ Metric.closedBall 0 1) V.1 x := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨U.add_mem hx w.property.1, Metric.ball_subset_closedBall hw⟩,
      w.val, w.property.2, rfl⟩
  calc
    0 < Measure.hausdorffMeasure (finrank ℝ W) A :=
      ho.measure_pos (μ := Measure.hausdorffMeasure (finrank ℝ W)) hne
    _ ≤ Measure.hausdorffMeasure (j : ℝ) A :=
      Measure.hausdorffMeasure_mono (Nat.cast_le.mpr hj) _
    _ = Measure.hausdorffMeasure (j : ℝ) (f '' A) :=
      (hf.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg j)) A).symm
    _ ≤ _ := measure_mono hsub

/-- For a ball in U the null sections are precisely the tangent sections, provided
the intersection of the two linear spaces has dimension at least j. -/
theorem nullSet_subspace_closedBall (U : Submodule ℝ (E n)) (V : Gr n k)
    (hj : 1 ≤ j) (hd : j ≤ finrank ℝ (U ⊓ V.1 : Submodule ℝ (E n))) :
    nullSet ((U : Set (E n)) ∩ Metric.closedBall 0 1) j V =
      {x ∈ Metric.sphere (0 : E n) 1 | x ∈ (U ⊓ V.1)ᗮ ⊓ U} := by
  let W := U ⊓ V.1
  ext x
  constructor
  · rintro ⟨⟨hx, hx'⟩, hzero⟩
    have hle : ‖x‖ ≤ 1 := by simpa using hx'
    have hp : 1 ≤ ‖Wᗮ.starProjection x‖ := by
      by_contra! hlt
      exact (subspace_closedBall_section_pos U V hd hx hlt).ne' (by simpa using hzero)
    have hnorm := Wᗮ.norm_starProjection_apply_le x
    exact ⟨Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact le_antisymm hle (hp.trans hnorm)),
      (Wᗮ.mem_iff_norm_starProjection x).mpr (le_antisymm hnorm (hle.trans hp)), hx⟩
  · rintro ⟨hx, hxW, hxU⟩
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hsub : sectionAt ((U : Set (E n)) ∩ Metric.closedBall 0 1) V.1 x ⊆ {x} := by
      intro z hz
      obtain ⟨⟨hzU, hz1⟩, hzV⟩ := mem_sectionAt_iff_sub_mem.mp hz
      have hzW : z - x ∈ W := ⟨U.sub_mem hzU hxU, hzV⟩
      have hproj : Wᗮ.starProjection z = x :=
        Submodule.eq_starProjection_of_mem_orthogonal hxW (W.le_orthogonal_orthogonal hzW)
      have heq : ‖Wᗮ.starProjection z‖ = ‖z‖ := by
        refine le_antisymm (Wᗮ.norm_starProjection_apply_le z) ?_
        rw [hproj, hx1]
        simpa using hz1
      have hz' := (Wᗮ.mem_iff_norm_starProjection z).mpr heq
      exact (Submodule.starProjection_eq_self_iff.mpr hz').symm.trans hproj
    have := Measure.nullSingletonClass_hausdorff (E n) (d := (j : ℝ))
      (Nat.cast_pos.mpr hj)
    refine ⟨⟨hxU, Metric.sphere_subset_closedBall hx⟩, ?_⟩
    simpa using measure_mono_null hsub
      (measure_singleton (μ := Measure.hausdorffMeasure (j : ℝ)) _)

/-- In every direction the null set lies in the orthogonal complement of U ∩ V
inside U, whose dimension is at most the codimension of V. -/
theorem dimH_nullSet_subspace_closedBall (U : Submodule ℝ (E (m+k)))
    (hj : 1 ≤ j) (hU : m + j ≤ finrank ℝ U) (V : Gr (m+k) k) :
    dimH (nullSet ((U : Set (E (m+k))) ∩ Metric.closedBall 0 1) j V) ≤ m := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U V.1
  rw [V.2] at hsum
  have hle : finrank ℝ (U ⊔ V.1 : Submodule ℝ (E (m+k))) ≤ m + k := by
    simpa [E] using (U ⊔ V.1).finrank_le
  have hd : j ≤ finrank ℝ (U ⊓ V.1 : Submodule ℝ (E (m+k))) := by omega
  let T := (U ⊓ V.1)ᗮ ⊓ U
  have ht : finrank ℝ T ≤ m := by
    have h := Submodule.finrank_add_inf_finrank_orthogonal (show U ⊓ V.1 ≤ U from inf_le_left)
    dsimp [T]
    omega
  rw [nullSet_subspace_closedBall U V hj hd]
  refine (dimH_mono (t := (T : Set (E (m+k))) ∩ Metric.closedBall 0 1) ?_).trans ?_
  · exact fun _ hx ↦ ⟨hx.2, Metric.sphere_subset_closedBall hx.1⟩
  · rw [dimH_subspace_closedBall]
    exact Nat.cast_le.mpr ht

/-- Both estimates hold for every subspace ball of dimension at least m + j. -/
theorem subspace_closedBall_estimates (U : Submodule ℝ (E (m+k)))
    (hj : 1 ≤ j) (hU : m + j ≤ finrank ℝ U) :
    let S := (U : Set (E (m+k))) ∩ Metric.closedBall 0 1
    PointEstimate (m := m) (k := k) S j ∧ DirectionEstimate (m := m) (k := k) S j := by
  intro S
  have h : ∀ V : Gr (m+k) k, dimH (nullSet S j V) ≤ (m : ℝ≥0∞) + j :=
    fun V ↦ (dimH_nullSet_subspace_closedBall U hj hU V).trans le_self_add
  exact ⟨pointEstimate_of_forall_dimH_nullSet_le h, directionEstimate_of_forall_dimH_nullSet_le h⟩

/-- For the full unit ball, the null locus is the equator orthogonal to V. -/
theorem nullSet_closedBall (V : Gr n k) (hj : 1 ≤ j) (hjk : j ≤ k) :
    nullSet (Metric.closedBall 0 1) j V =
      Metric.sphere (0 : E n) 1 ∩ (V.1ᗮ : Set (E n)) := by
  have hd : j ≤ finrank ℝ (⊤ ⊓ V.1 : Submodule ℝ (E n)) := by
    rw [top_inf_eq, V.2]
    exact hjk
  simpa [Set.inter_def, top_inf_eq] using nullSet_subspace_closedBall ⊤ V hj hd

/-- In positive codimension there are null sections in every direction. -/
theorem nullSet_closedBall_nonempty (V : Gr n k) (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k < n) :
    (nullSet (Metric.closedBall 0 1) j V).Nonempty := by
  rw [nullSet_closedBall V hj hjk]
  have hne : V.1ᗮ ≠ ⊥ := by
    intro h
    have hd := V.1.finrank_add_finrank_orthogonal
    rw [V.2, h] at hd
    exact hkn.ne (by simpa [E] using hd)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖x‖⁻¹ • x, Metric.mem_sphere.mpr ?_, V.1ᗮ.smul_mem _ hx⟩
  rw [dist_zero_right]
  exact norm_smul_inv_norm (𝕜 := ℝ) hx0

/-- A full-dimensional example with an admissible threshold b = m + j < H.
The two estimates use only the geometry of the unit ball. -/
theorem closedBall_witness (m : ℕ) (hj : 1 ≤ j) (hjk : j < k) :
    let B := Metric.closedBall (0 : E (m+k)) 1
    IsCompact B ∧ B.Nonempty ∧ dimH B = (m : ℝ≥0∞) + k ∧
      (m : ℝ) + j < (dimH B).toReal ∧
      PointEstimate (m := m) (k := k) B j ∧ DirectionEstimate (m := m) (k := k) B j := by
  intro B
  have hd : dimH B = (m : ℝ≥0∞) + k := by
    simpa [B, E] using dimH_subspace_closedBall (⊤ : Submodule ℝ (E (m+k)))
  refine ⟨isCompact_closedBall _ _, ⟨0, Metric.mem_closedBall_self zero_le_one⟩, hd, ?_, ?_⟩
  · rw [hd]
    simpa [ENNReal.toReal_add] using (Nat.cast_lt (α := ℝ)).mpr hjk
  · have hu : m + j ≤ finrank ℝ (⊤ : Submodule ℝ (E (m+k))) := by
      simpa [E] using hjk.le
    simpa [B] using subspace_closedBall_estimates (m := m) (k := k) ⊤ hj hu

end NullSections
