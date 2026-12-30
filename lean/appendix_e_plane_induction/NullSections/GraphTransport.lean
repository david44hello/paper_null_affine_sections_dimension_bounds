-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Haar
public import NullSections.Atlas
public import NullSections.Reductions
public import NullSections.NullGraph

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory

variable {m k j : ℕ} {K : Set (E (m+k))} {s B C : ℝ}

/-! ### From rotated graph sections to chart fibers -/

private def graphCoords (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) :
    Z k m ≃L[ℝ] E (m+k) :=
  (glueMK m k).trans (orthIso Q).toContinuousLinearEquiv

private theorem fiber_subset_section_image (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ)
    (A : Mat k m) (x : Z k m) :
    fiber (graphCoords Q ⁻¹' K) (A, x) ⊆ (graphCoords Q).symm ''
      sectionAt K (rotate Q (graphSubspace A)).1 (graphCoords Q x) := by
  rintro y ⟨hy, heq⟩
  refine ⟨graphCoords Q y, mem_sectionAt_iff_sub_mem.mpr ⟨hy, ?_⟩,
    (graphCoords Q).symm_apply_apply y⟩
  rw [← map_sub]
  refine ⟨glueMK m k (y - x), ⟨(y - x).1, ?_⟩, rfl⟩
  change glueMK m k ((y - x).1, Matrix.toEuclideanLin A (y - x).1) = glueMK m k (y - x)
  apply congrArg (glueMK m k)
  refine Prod.ext rfl ?_
  change Matrix.toEuclideanLin A (y.1 - x.1) = y.2 - x.2
  rw [map_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mp heq).symm

private theorem fiber_null_of_mem (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ)
    {A : Mat k m} {x : Z k m}
    (hx : graphCoords Q x ∈ nullSet K j (rotate Q (graphSubspace A))) :
    Measure.hausdorffMeasure (j : ℝ≥0) (fiber (graphCoords Q ⁻¹' K) (A, x)) = 0 := by
  refine measure_mono_null (fiber_subset_section_image Q A x) ?_
  apply nonpos_iff_eq_zero.mp
  refine ((graphCoords Q).symm.lipschitzWith.hausdorffMeasure_image_le
    (NNReal.coe_nonneg (j : ℝ≥0)) _).trans ?_
  rw [hx.2, mul_zero]

/-! ### Ball bounds in the product norm -/

-- Choose the constant before the measure so that it works simultaneously for all directions.
private theorem exists_map_ball_bound (e : Z k m ≃L[ℝ] E (m+k)) (hs : 0 ≤ s) (C : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ μ : Measure (E (m+k)), IsProbabilityMeasure μ →
      AllScaleBallBound μ s C → AllScaleBallBound (μ.map e.symm) s M := by
  let L := ‖(e : Z k m →L[ℝ] E (m+k))‖ + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (norm_nonneg _)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  refine ⟨max 1 C * L ^ s,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hL hs), ?_⟩
  intro μ hμ hg t ht _ x
  rw [Measure.map_apply e.symm.continuous.measurable measurableSet_closedBall,
    mul_assoc, ← Real.mul_rpow hL'.le ht.le]
  have hsub : e.symm ⁻¹' Metric.closedBall x t ⊆ Metric.closedBall (e x) (L * t) := by
    intro y hy
    have hd := e.lipschitzWith.dist_le_mul (e.symm y) x
    rw [e.apply_symm_apply, coe_nnNorm] at hd
    exact hd.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hy dist_nonneg hL'.le)
  refine (measure_mono hsub).trans ?_
  rcases le_total (L * t) 1 with hr | hr
  · exact (hg _ (mul_pos hL' ht) hr _).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (mul_pos hL' ht).le _)))
  · -- Only the probability bound is needed above the original unit scale.
    exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hr hs)))

/-! ### Joint almost-everywhere selection -/

-- The Borel graph gives a single measurable event for the joint law. The fiber
-- measure itself need not be shown measurable in chart coordinates.
private theorem ae_joint_fiber_null (hK : IsCompact K) (hj : 1 ≤ j)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ)
    {ξ : Measure (Mat k m)} {σ : Kernel (Mat k m) (Z k m)} [IsFiniteKernel σ]
    (h : ∀ᵐ A ∂ξ, ∀ᵐ x ∂σ A, graphCoords Q x ∈ nullSet K j (rotate Q (graphSubspace A))) :
    ∀ᵐ p ∂jointSpatialMeasure ξ σ,
      Measure.hausdorffMeasure (j : ℝ≥0) (fiber (graphCoords Q ⁻¹' K) p) = 0 := by
  let S : Set (Sample k m) :=
    {p | graphCoords Q p.2 ∈ nullSet K j (rotate Q (graphSubspace p.1))}
  have hgraph : Continuous (graphSubspace (m := m) (k := k)) :=
    (lipschitzWith_graphSubspace m k).continuous
  have hdir : Measurable (fun A : Mat k m ↦ rotate Q (graphSubspace A)) :=
    (measurable_rotate_right Q).comp hgraph.measurable
  have hS : MeasurableSet S :=
    ((hdir.comp measurable_fst).prodMk
      ((graphCoords Q).continuous.measurable.comp measurable_snd))
        (measurableSet_nullSet_graph (k := k) hK hj)
  suffices ∀ᵐ p ∂jointSpatialMeasure ξ σ, p ∈ S from
    this.mono fun _ hp ↦ fiber_null_of_mem Q hp
  change S ∈ ae (jointSpatialMeasure ξ σ)
  rw [mem_ae_iff, jointSpatialMeasure_apply ξ σ hS.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [h] with A hA using ae_iff.mp hA

/-- Transport the point measures into the chart of a rotated graph, keeping the direction law
unchanged. The inverse coordinate map acts on both the compact set and the kernel. The result is a
valid chart of positive mass, and its compact set has at most the dimension of K. -/
theorem selected_of_graph_kernel (hK : IsCompact K) (hj : 1 ≤ j) (hs : 0 < s) (hB : 0 < B)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ)
    (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ]
    (hbox : ξ (matBox k m B)ᶜ = 0) (hξ : 0 < ξ univ)
    (τ : Kernel (Mat k m) (E (m+k))) [IsFiniteKernel τ]
    (hτ : ∀ᵐ A ∂ξ, IsProbabilityMeasure (τ A) ∧ AllScaleBallBound (τ A) s C ∧
      ∀ᵐ x ∂τ A, x ∈ nullSet K j (rotate Q (graphSubspace A))) :
    ∃ P : Chart k m, ∃ M : ℝ, P.ξ = ξ ∧ Selected K j s B M P := by
  let e := graphCoords Q
  let σ := τ.map e.symm
  let P : Chart k m := ⟨e ⁻¹' K, ξ, σ, inferInstance, inferInstance⟩
  have hσ (A : Mat k m) : σ A = (τ A).map e.symm :=
    Kernel.map_apply τ e.symm.continuous.measurable A
  have hprob : ∀ᵐ A ∂ξ, σ A univ = 1 := by
    filter_upwards [hτ] with A hA
    rw [hσ, Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ, preimage_univ]
    exact hA.1.measure_univ
  have hmem : ∀ᵐ A ∂ξ, ∀ᵐ x ∂σ A, e x ∈ nullSet K j (rotate Q (graphSubspace A)) := by
    filter_upwards [hτ] with A hA
    rw [hσ]
    apply (ae_map_iff e.symm.continuous.measurable.aemeasurable
      (e.continuous.measurable (measurableSet_nullSet hK hj (rotate Q (graphSubspace A))))).mpr
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hA.2.2
  obtain ⟨M, hM, hg⟩ := exists_map_ball_bound e hs.le C
  refine ⟨P, M, rfl, hB, zero_lt_one.trans_le hM, ?_, ?_, (e.dimH_preimage K).le⟩
  · refine ⟨?_, hbox, ?_, ?_, ?_, ae_joint_fiber_null hK hj Q hmem⟩
    · change IsCompact (e ⁻¹' K)
      rw [← e.image_symm_eq_preimage]
      exact hK.image e.symm.continuous
    · filter_upwards [hmem] with A hA
      exact ae_iff.mp (hA.mono fun _ hx ↦ hx.1)
    · filter_upwards [hprob] with A hA
      exact hA.le.trans (ENNReal.one_le_ofReal.mpr hM)
    · filter_upwards [hτ] with A hA
      change AllScaleBallBound (σ A) s M
      rw [hσ]
      exact hg _ hA.1 hA.2.1
  · rw [P.mass_eq, P.avg_apply MeasurableSet.univ]
    change 0 < ∫⁻ A, σ A univ ∂ξ
    rw [lintegral_congr_ae hprob, lintegral_const, one_mul]
    exact hξ

end NullSections
