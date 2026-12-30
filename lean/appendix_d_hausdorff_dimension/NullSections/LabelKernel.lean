-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LabelGeometry
public import NullSections.Density

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections
namespace Frame

open ProbabilityTheory
open scoped Classical

variable {k m j : ℕ} {s B B' M N : ℝ} {P : Chart k m}

theorem measurableSet_box (k m : ℕ) (B : ℝ) :
    MeasurableSet (matBox k m B) := by
  simp only [matBox, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
    (isClosed_le (continuous_id.matrix_elem i l).abs continuous_const).measurableSet

variable (L : Frame k m) (hw : ∀ i, 0 < L.width i)

/-- Only the direction law is cut down to the target box. The kernel is extended by
zero off the source box before the inverse change of matrix coordinates. -/
def labelChart (P : Chart k m) (B B' : ℝ) : Chart k m where
  K := L.spatial '' P.K
  ξ := matrixLaw k m B'
  σ := (Kernel.piecewise (measurableSet_box k m B) (P.σ.map L.spatial) 0).comap
    (L.transformEquiv hw).symm (L.transformEquiv hw).symm.continuous.measurable
  finiteLaw := matrixLaw_isFinite k m B'
  finiteKernel := by infer_instance

/-- The formula holds at every matrix, even when its transform misses the target box. -/
theorem labelChart_σ_transform (P : Chart k m) (B B' : ℝ) (A : Mat k m) :
    (L.labelChart hw P B B').σ (L.transform A) =
      if A ∈ matBox k m B then (P.σ A).map L.spatial else 0 := by
  have hinv : (L.transformEquiv hw).symm (L.transform A) = A :=
    (L.transformEquiv hw).symm_apply_apply A
  simp only [labelChart, Kernel.comap_apply, hinv, Kernel.piecewise_apply,
    Kernel.map_apply _ L.spatial.continuous.measurable, zero_apply]

theorem labelChart_σ_ae (hξ : P.ξ = matrixLaw k m B) (B' : ℝ) :
    ∀ᵐ A ∂P.ξ, (L.labelChart hw P B B').σ (L.transform A) = (P.σ A).map L.spatial := by
  rw [hξ, matrixLaw]
  filter_upwards [ae_restrict_mem (measurableSet_box k m B)] with A hA
  rw [L.labelChart_σ_transform, ite_eq_left hA]

/-! ### Joint transport -/

private theorem restrict_joint_fst (μ : Measure (Mat k m)) (σ : Kernel (Mat k m) (Z k m))
    [IsSFiniteKernel σ] {U : Set (Mat k m)} (hU : MeasurableSet U) :
    (jointSpatialMeasure μ σ).restrict (Prod.fst ⁻¹' U) =
      jointSpatialMeasure (μ.restrict U) σ := by
  ext S hS
  rw [Measure.restrict_apply hS, jointSpatialMeasure_apply _ _ (hS.inter (measurable_fst hU)),
    jointSpatialMeasure_apply _ _ hS, ← lintegral_indicator hU]
  refine lintegral_congr fun A ↦ ?_
  by_cases hA : A ∈ U
  · rw [indicator_of_mem hA]
    simp [preimage, hA]
  · rw [indicator_of_notMem hA]
    simp [preimage, hA]

/-- First use the full matrix volume. The zero extension accounts for the original
restriction, without requiring the transformed box to fit inside the new box. -/
private theorem map_joint_volume (hξ : P.ξ = matrixLaw k m B) (B' : ℝ) :
    P.joint.map (L.sampleEquiv hw) = ENNReal.ofReal (L.H ^ k) •
      jointSpatialMeasure (matrixVolume k m) (L.labelChart hw P B B').σ := by
  have hm := (L.sampleEquiv hw).continuous.measurable
  ext S hS
  rw [Measure.map_apply hm hS, Chart.joint, jointSpatialMeasure_apply _ _ (hm hS), hξ,
    matrixLaw, ← lintegral_indicator (measurableSet_box k m B), smul_apply, smul_eq_mul,
    jointSpatialMeasure_apply _ _ hS, ← L.lintegral_transform_matrixVolume hw]
  refine lintegral_congr fun A ↦ ?_
  rw [L.labelChart_σ_transform]
  by_cases hA : A ∈ matBox k m B
  · rw [indicator_of_mem hA, ite_eq_left hA,
      Measure.map_apply L.spatial.continuous.measurable (measurable_prodMk_left hS)]
    rfl
  · rw [indicator_of_notMem hA, ite_eq_right hA, zero_apply]

/-- Joint support in the target chart suffices to restrict the transformed law. -/
theorem map_sampleEquiv_joint (hξ : P.ξ = matrixLaw k m B)
    (hA : ∀ᵐ p ∂P.joint, L.transform p.1 ∈ matBox k m B') :
    P.joint.map (L.sampleEquiv hw) =
      ENNReal.ofReal (L.H ^ k) • (L.labelChart hw P B B').joint := by
  have he : MeasurableEmbedding (L.sampleEquiv hw) :=
    (L.sampleEquiv hw).toMeasurableEquiv.measurableEmbedding
  have hmem : ∀ᵐ p ∂P.joint.map (L.sampleEquiv hw), p ∈ Prod.fst ⁻¹' matBox k m B' :=
    he.ae_map_iff.mpr hA
  rw [← Measure.restrict_eq_self_of_ae_mem hmem, L.map_joint_volume hw hξ B',
    Measure.restrict_smul, restrict_joint_fst _ _ (measurableSet_box k m B')]
  rfl

/-! ### Transport of chart validity -/

include hw in
private theorem jacobian_ne_zero : ENNReal.ofReal (L.H ^ k) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (pow_pos (L.H_pos hw) k)).ne'

/-- A property of the spatial measures that holds also for zero extends to the
whole target box. No measurability hypothesis on the property is needed. -/
private theorem ae_labelChart_σ (hξ : P.ξ = matrixLaw k m B) (B' : ℝ)
    {R : Measure (Z k m) → Prop} (hz : R 0)
    (h : ∀ᵐ A ∂P.ξ, R ((P.σ A).map L.spatial)) :
    ∀ᵐ A ∂(L.labelChart hw P B B').ξ, R ((L.labelChart hw P B B').σ A) := by
  refine ae_restrict_of_ae (μ := matrixVolume k m) (s := matBox k m B') ?_
  rw [← Measure.ae_ennreal_smul_measure_iff (L.jacobian_ne_zero hw),
    ← L.map_transform_matrixVolume hw, (L.measurableEmbedding_transform hw).ae_map_iff]
  rw [hξ, matrixLaw, ae_restrict_iff' (measurableSet_box k m B)] at h
  filter_upwards [h] with A hA
  rw [L.labelChart_σ_transform]
  split_ifs with hmem
  · exact hA hmem
  · exact hz

/-- A ball pulls back into a ball of radius N times as large. When that radius
exceeds one, use the total mass bound. -/
private theorem spatial_growth {μ : Measure (Z k m)}
    (hs : 0 ≤ s) (hM : 0 ≤ M) (hN : 1 ≤ N)
    (hLip : LipschitzWith N.toNNReal (L.spatialEquiv hw).symm)
    (hmass : μ univ ≤ ENNReal.ofReal M) (hg : AllScaleBallBound μ s M) :
    AllScaleBallBound (μ.map L.spatial) s (M * N ^ s) := by
  intro t ht _ x
  have hpos : 0 < N := zero_lt_one.trans_le hN
  rw [Measure.map_apply L.spatial.continuous.measurable measurableSet_closedBall,
    mul_assoc, ← Real.mul_rpow hpos.le ht.le]
  rcases le_total (N * t) 1 with hr | hr
  · refine (measure_mono ?_).trans (hg _ (mul_pos hpos ht) hr ((L.spatialEquiv hw).symm x))
    intro y hy
    have hd := hLip.dist_le_mul_of_le (show dist (L.spatialEquiv hw y) x ≤ t from hy)
    rw [ContinuousLinearEquiv.symm_apply_apply, Real.coe_toNNReal _ hpos.le] at hd
    exact hd
  · exact (measure_mono (subset_univ _)).trans (hmass.trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hM (Real.one_le_rpow hr hs))))

/-- Transport compact support, mass, ball growth, and the null-section condition. -/
theorem labelChart_valid (hP : P.Valid j s B M) (hξ : P.ξ = matrixLaw k m B)
    (hA : ∀ᵐ p ∂P.joint, L.transform p.1 ∈ matBox k m B')
    (hM : 0 ≤ M) (hs : 0 ≤ s) (hN : 1 ≤ N)
    (hLip : LipschitzWith N.toNNReal (L.spatialEquiv hw).symm) :
    (L.labelChart hw P B B').Valid j s B' (M * N ^ s) := by
  have hc := hP.compact.image L.spatial.continuous
  refine ⟨hc, matrixLaw_compl_matBox k m B', ?_, ?_, ?_, ?_⟩
  · refine L.ae_labelChart_σ hw hξ B' (R := fun μ ↦ μ (L.spatial '' P.K)ᶜ = 0)
      (by simp) ?_
    filter_upwards [hP.onK] with A hK
    rw [Measure.map_apply L.spatial.continuous.measurable hc.measurableSet.compl]
    refine measure_mono_null ?_ hK
    intro x hx hxK
    exact hx ⟨x, hxK, rfl⟩
  · refine L.ae_labelChart_σ hw hξ B' (R := fun μ ↦ μ univ ≤ ENNReal.ofReal (M * N ^ s))
      (by simp) ?_
    filter_upwards [hP.bounded] with A hmass
    rw [Measure.map_apply L.spatial.continuous.measurable MeasurableSet.univ, preimage_univ]
    exact hmass.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hM
      (Real.one_le_rpow hN hs)))
  · refine L.ae_labelChart_σ hw hξ B' (R := fun μ ↦ AllScaleBallBound μ s (M * N ^ s))
      (by intro t _ _ x; simp) ?_
    filter_upwards [hP.bounded, hP.growth] with A hmass hg
    exact L.spatial_growth hw hs hM hN hLip hmass hg
  · have hz := (L.ae_null_fiber_map_iff hw P.K P.joint j).mpr hP.zero
    rw [L.map_sampleEquiv_joint hw hξ hA,
      Measure.ae_ennreal_smul_measure_iff (L.jacobian_ne_zero hw)] at hz
    exact hz

/-- The chart for one label in Corollary 4.2, with the exact Jacobian on the
joint measure and no Jacobian factor on the individual spatial measures. -/
theorem exists_labelChart (hP : P.Valid j s B M) (hξ : P.ξ = matrixLaw k m B)
    (hA : ∀ᵐ p ∂P.joint, L.transform p.1 ∈ matBox k m B')
    (_hB : 0 < B) (_hB' : 0 < B') (hM : 0 < M) (hs : 0 < s) (hN : 1 ≤ N)
    (hLip : LipschitzWith N.toNNReal (L.spatialEquiv hw).symm) :
    ∃ Q : Chart k m, Q.ξ = matrixLaw k m B' ∧ Q.K = L.spatial '' P.K ∧
      Q.Valid j s B' (M * N ^ s) ∧
      P.joint.map (L.sampleEquiv hw) = ENNReal.ofReal (L.H ^ k) • Q.joint ∧
      ∀ᵐ A ∂P.ξ, Q.σ (L.transform A) = (P.σ A).map L.spatial :=
  ⟨L.labelChart hw P B B', rfl, rfl, L.labelChart_valid hw hP hξ hA hM.le hs.le hN hLip,
    L.map_sampleEquiv_joint hw hξ hA, L.labelChart_σ_ae hw hξ B'⟩

end Frame
end NullSections
