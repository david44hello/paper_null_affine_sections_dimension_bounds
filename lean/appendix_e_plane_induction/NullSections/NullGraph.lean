-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Haar

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {n k : ℕ} {K : Set (E n)}

/-! ### Compact sections and joint containment in an open set -/

/-- A point z lies on the section through x exactly when z lies in K and z - x lies in V. -/
theorem mem_sectionAt_iff_sub_mem {V : Submodule ℝ (E n)} {x z : E n} :
    z ∈ sectionAt K V x ↔ z ∈ K ∧ z - x ∈ V := by
  constructor
  · rintro ⟨hz, y, hy, rfl⟩
    exact ⟨hz, by simpa using hy⟩
  · rintro ⟨hz, hy⟩
    exact ⟨hz, z - x, hy, add_sub_cancel _ _⟩

/-- An affine section of a compact set is compact. -/
theorem isCompact_sectionAt (hK : IsCompact K) (V : Submodule ℝ (E n)) (x : E n) :
    IsCompact (sectionAt K V x) := by
  have h : sectionAt K V x = K ∩ (fun z ↦ z - x) ⁻¹' (V : Set (E n)) :=
    Set.ext fun _ ↦ mem_sectionAt_iff_sub_mem
  rw [h]
  exact hK.inter_right (V.isClosed_of_finiteDimensional.preimage
    (continuous_id.sub continuous_const))

/-- For closed K, the triples of a plane, a point x and a point z on the section of K through x
form a closed set. -/
theorem isClosed_sectionAt_graph (hK : IsClosed K) :
    IsClosed {p : (Gr n k × E n) × E n | p.2 ∈ sectionAt K p.1.1.1 p.1.2} := by
  have hsub : Continuous (fun p : (Gr n k × E n) × E n ↦ p.2 - p.1.2) :=
    continuous_snd.sub continuous_fst.snd
  have hproj : Continuous (fun p : (Gr n k × E n) × E n ↦
      p.1.1.1.starProjection (p.2 - p.1.2)) :=
    (isometry_starProjection.continuous.comp continuous_fst.fst).clm_apply hsub
  simp only [mem_sectionAt_iff_sub_mem, ← Submodule.starProjection_eq_self_iff]
  exact (hK.preimage continuous_snd).inter (isClosed_eq hproj hsub)

/-- For compact K and open U, the planes and points whose whole section lies in U form an open
set. This is the tube lemma. -/
theorem isOpen_sectionAt_subset (hK : IsCompact K) {U : Set (E n)} (hU : IsOpen U) :
    IsOpen {p : Gr n k × E n | sectionAt K p.1.1 p.2 ⊆ U} := by
  let G := {q : (Gr n k × E n) × E n | q.2 ∈ sectionAt K q.1.1.1 q.1.2}
  have hG : IsClosed G := isClosed_sectionAt_graph hK.isClosed
  refine isOpen_iff_forall_mem_open.mpr fun p hp ↦ ?_
  have hcover : {p} ×ˢ K ⊆ Gᶜ ∪ Prod.snd ⁻¹' U := by
    rintro ⟨q, z⟩ ⟨hq, _⟩
    obtain rfl : q = p := hq
    exact or_iff_not_imp_left.mpr fun h ↦ hp (not_not.mp h)
  obtain ⟨A, B, hA, _, hpA, hKB, hAB⟩ := generalized_tube_lemma isCompact_singleton hK
    (hG.isOpen_compl.union (hU.preimage continuous_snd)) hcover
  refine ⟨A, ?_, hA, hpA rfl⟩
  intro q hq z hz
  exact (hAB (show (q, z) ∈ A ×ˢ B from ⟨hq, hKB hz.1⟩)).resolve_left (fun h ↦ h hz)

/-! ### Finite open covers for Hausdorff measure -/

open Metric

variable {d : ℝ} {a r : ℝ≥0∞}

/-- Thicken a member of a countable cover within the allotted error in its cost.
This also works for singletons, whose original cost is zero. -/
private theorem exists_open_superset_ediam_rpow {s : Set (E n)} (hd : 0 < d)
    (hs : ediam s < r) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ U : Set (E n), IsOpen U ∧ s ⊆ U ∧ ediam U ≤ r ∧
      ediam U ^ d ≤ (⨆ _ : s.Nonempty, ediam s ^ d) + δ := by
  have hfinite := ENNReal.rpow_ne_top_of_nonneg hd.le (ne_top_of_lt hs)
  have hc : Continuous (fun ε : ℝ≥0 ↦ ediam s + 2 * (ε : ℝ≥0∞)) :=
    continuous_const.add ((ENNReal.continuous_const_mul (by simp)).comp ENNReal.continuous_coe)
  have ht : Tendsto (fun ε : ℝ≥0 ↦ ediam s + 2 * (ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 (ediam s)) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨ε, hε, hr, herr⟩ := (eventually_mem_nhdsWithin.and
    ((ht.eventually_lt_const hs).and ((ht.ennrpow_const d).eventually_lt_const
      (ENNReal.lt_add_right hfinite hδ.ne')))).exists
  have hb := ediam_thickening_le (s := s) ε
  refine ⟨thickening ε s, isOpen_thickening, self_subset_thickening
    (NNReal.coe_pos.mpr hε) _, hb.trans hr.le, ?_⟩
  refine (ENNReal.rpow_le_rpow hb hd.le).trans (herr.le.trans (add_le_add_left ?_ _))
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp [ENNReal.zero_rpow_of_pos hd]
  · exact le_iSup (fun _ : s.Nonempty ↦ ediam s ^ d) h

/-- Approximate Hausdorff measure from above by a finite open cover at any
prescribed scale. The cover may be empty when the compact set is empty. -/
theorem exists_finite_open_cover_of_hausdorffMeasure_le (hK : IsCompact K) (hd : 0 < d)
    (ha : a ≠ ∞) (h : Measure.hausdorffMeasure d K ≤ a) (hr : 0 < r) :
    ∃ (I : Finset ℕ) (U : I → Set (E n)), (∀ i, IsOpen (U i)) ∧
      K ⊆ ⋃ i, U i ∧ (∀ i, ediam (U i) ≤ r) ∧ (∑ i, ediam (U i) ^ d) ≤ a + r := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_between hr
  have hhalf := ENNReal.half_pos hr.ne'
  have hlt := h.trans_lt (ENNReal.lt_add_right ha hhalf.ne')
  rw [Measure.hausdorffMeasure_apply] at hlt
  obtain ⟨t, hcov, hdiam, hsum⟩ := by
    simpa only [iInf_lt_iff] using (le_iSup₂ ρ hρ).trans_lt hlt
  obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hhalf.ne' ℕ
  choose U hU htU hUr hcost using fun i ↦
    exists_open_superset_ediam_rpow hd ((hdiam i).trans_lt hρr) (hδ i)
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover U hU (hcov.trans (iUnion_mono htU))
  refine ⟨I, fun i ↦ U i, fun i ↦ hU i, ?_, fun i ↦ hUr i, ?_⟩
  · intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hI hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  · rw [Finset.sum_coe_sort I (fun i ↦ ediam (U i) ^ d)]
    calc
      _ ≤ ∑' i, ediam (U i) ^ d := sum_le_tsum I
      _ ≤ ∑' i, ((⨆ _ : (t i).Nonempty, ediam (t i) ^ d) + δ i) := tsum_le_tsum hcost
      _ ≤ a + r / 2 + r / 2 := by rw [tsum_add]; exact add_le_add hsum.le hδsum.le
      _ = a + r := by rw [add_assoc, ENNReal.add_halves]

/-- A countable sequence of finite open cover tests detects an upper bound on
Hausdorff measure. For `a = 0` both the mesh and the cost tend to zero. -/
theorem hausdorffMeasure_le_iff_finite_open_covers (hK : IsCompact K) (hd : 0 < d)
    (ha : a ≠ ∞) :
    Measure.hausdorffMeasure d K ≤ a ↔
      ∀ m : ℕ, ∃ (I : Finset ℕ) (U : I → Set (E n)), (∀ i, IsOpen (U i)) ∧
        K ⊆ ⋃ i, U i ∧ (∀ i, ediam (U i) ≤ (m : ℝ≥0∞)⁻¹) ∧
          (∑ i, ediam (U i) ^ d) ≤ a + (m : ℝ≥0∞)⁻¹ := by
  constructor
  · exact fun h m ↦ exists_finite_open_cover_of_hausdorffMeasure_le hK hd ha h (by simp)
  · intro h
    choose I U _ hcov hdiam hsum using h
    calc
      _ ≤ liminf (fun m ↦ ∑ i : I m, ediam (U m i) ^ d) atTop :=
        Measure.hausdorffMeasure_le_liminf_sum (ι := fun m ↦ ↥(I m)) d K
          (fun m : ℕ ↦ (m : ℝ≥0∞)⁻¹) ENNReal.tendsto_inv_nat_nhds_zero U
          (.of_forall hdiam) (.of_forall hcov)
      _ ≤ liminf (fun m : ℕ ↦ a + (m : ℝ≥0∞)⁻¹) atTop :=
        liminf_le_liminf (.of_forall hsum)
      _ = a := by
        apply Tendsto.liminf_eq
        simpa using (tendsto_const_nhds (x := a)).add ENNReal.tendsto_inv_nat_nhds_zero

/-! ### Joint Borel measurability of the section measure and the null relation -/

/-- For a fixed scale, a witnessing finite open cover still covers every nearby
section. Intersecting over the scales gives a Gδ sublevel set. -/
theorem isGδ_hausdorffMeasure_sectionAt_le (hK : IsCompact K) (hd : 0 < d) (a : ℝ≥0∞) :
    IsGδ {p : Gr n k × E n | Measure.hausdorffMeasure d (sectionAt K p.1.1 p.2) ≤ a} := by
  by_cases ha : a = ∞
  · simp [ha]
  simp_rw [hausdorffMeasure_le_iff_finite_open_covers (isCompact_sectionAt hK _ _) hd ha]
  rw [ofPred_forall]
  refine IsGδ.iInter_of_isOpen fun m ↦ isOpen_iff_forall_mem_open.mpr ?_
  rintro p ⟨I, U, hU, hp, hdiam, hsum⟩
  exact ⟨_, fun q hq ↦ ⟨I, U, hU, hq, hdiam, hsum⟩,
    isOpen_sectionAt_subset hK (isOpen_iUnion hU), hp⟩

/-- Joint Gδ regularity of the null-section relation, including the condition `x ∈ K`. -/
theorem isGδ_nullSet_graph (hK : IsCompact K) {j : ℕ} (hj : 1 ≤ j) :
    IsGδ {p : Gr n k × E n | p.2 ∈ nullSet K j p.1} := by
  have hd : 0 < ((j : ℝ≥0) : ℝ) := by exact_mod_cast (show 0 < j from hj)
  have h := isGδ_hausdorffMeasure_sectionAt_le (k := k) hK hd 0
  simp only [nonpos_iff_eq_zero] at h
  exact (hK.isClosed.preimage continuous_snd).isGδ.inter h

/-- The null-section relation is a Borel set in the plane and the point. -/
theorem measurableSet_nullSet_graph (hK : IsCompact K) {j : ℕ} (hj : 1 ≤ j) :
    MeasurableSet {p : Gr n k × E n | p.2 ∈ nullSet K j p.1} :=
  (isGδ_nullSet_graph hK hj).measurableSet

/-- At each plane the points on null sections form a Gδ set. -/
theorem isGδ_nullSet (hK : IsCompact K) {j : ℕ} (hj : 1 ≤ j) (V : Gr n k) :
    IsGδ (nullSet K j V) :=
  (isGδ_nullSet_graph hK hj).preimage (continuous_const.prodMk continuous_id)

/-- At each plane the points on null sections form a Borel set. -/
theorem measurableSet_nullSet (hK : IsCompact K) {j : ℕ} (hj : 1 ≤ j) (V : Gr n k) :
    MeasurableSet (nullSet K j V) :=
  (isGδ_nullSet hK hj V).measurableSet

end NullSections
