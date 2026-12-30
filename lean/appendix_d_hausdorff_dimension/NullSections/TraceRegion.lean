-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ActualRank
public import NullSections.RankEstimate
public import NullSections.ThinSets
public import NullSections.MomentSlow
public import NullSections.ExpansionMinor

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace TraceInduction
open MinorCount
variable {k m j d : ℕ} {R : ClassOf k m} {s B M θ z : ℝ}
    {r : DeepChain R z} {u : ℕ → ℝ}

/-- Use the image of the compact source to localize the rank selection. -/
def region (Q : Chart k m) (B : ℝ) : Set (Tests k m) :=
  (fun p : Sample k m ↦ (p.1, PA p.1 p.2)) '' (matBox k m B ×ˢ Q.K)

theorem region_fst {Q : Chart k m} {p : Tests k m} (hp : p ∈ region Q B) :
    p.1 ∈ matBox k m B := by
  obtain ⟨p,hp,rfl⟩ := hp
  exact hp.1

theorem region_measurable {Q : Chart k m} (hv : Q.Valid j s B M) :
    MeasurableSet (region Q B) :=
  (((SliceEnergy.compact_matBox k m B).prod hv.compact).image
    (continuous_fst.prodMk continuous_PA)).measurableSet

theorem region_ae {Q : Chart k m} (hv : Q.Valid j s B M) :
    ∀ᵐ p ∂Q.tests, p ∈ region Q B := by
  have he : Q.tests = Q.joint.map (fun p ↦ (p.1, PA p.1 p.2)) :=
    jointOutputMeasure_eq_map_jointSpatialMeasure _ _
  rw [he]
  refine (ae_map_iff (p := fun p ↦ p ∈ region Q B)
    (measurable_fst.prodMk continuous_PA.measurable).aemeasurable (region_measurable hv)).mpr ?_
  have hm : MeasurableSet (matBox k m B ×ˢ Q.K) :=
    (SliceEnergy.compact_matBox k m B).measurableSet.prod hv.compact.measurableSet
  have hf : ∀ᵐ p ∂Q.joint, p ∈ matBox k m B ×ˢ Q.K := by
    apply ae_iff.mpr
    change Q.joint (matBox k m B ×ˢ Q.K)ᶜ = 0
    rw [Chart.joint, jointSpatialMeasure_apply _ _ hm.compl,
      ← lintegral_zero (μ := Q.ξ)]
    refine lintegral_congr_ae ?_
    filter_upwards [show ∀ᵐ A ∂Q.ξ, A ∈ matBox k m B from ae_iff.mpr hv.chart,
      hv.onK] with A hA hσ
    have heq : Prod.mk A ⁻¹' (matBox k m B ×ˢ Q.K)ᶜ = Q.Kᶜ := by
      ext y
      simp [hA]
    rw [heq, hσ]
  exact hf.mono fun p hp ↦ ⟨p,hp,rfl⟩

/-- Compactness at unit scale and homogeneity in the source variables
give a common slowly growing radius, including the matrix component. -/
theorem Setting.region_radius (H : Setting R j s B M θ z) (r : DeepChain R z) :
    ∃ Y : ℕ → ℝ, Slow r.level Y ∧ ∀ᶠ i in atTop, 1 ≤ Y i ∧
      (r.Q i).K ⊆ Metric.closedBall 0 (Y i) ∧ region (r.Q i) B ⊆ Metric.closedBall 0 (Y i) := by
  obtain ⟨U,hU,hs⟩ := H.radius r
  have hc := ((SliceEnergy.compact_matBox k m B).prod
    (isCompact_closedBall (0 : Z k m) 1)).image continuous_PA
  obtain ⟨C,hC,hbound⟩ := hc.isBounded.subset_closedBall_lt 0 0
  refine ⟨fun i ↦ B + U i + C * U i,
    Slow.add r.tendsto_level (Slow.add r.tendsto_level (Slow.const r.tendsto_level B) hU)
      ((Slow.const r.tendsto_level C).mul hU),?_⟩
  filter_upwards [hs] with i hi
  have hu : 0 < U i := zero_lt_one.trans_le hi.1
  have hb := H.hB
  have hle : U i ≤ B + U i + C * U i := by linarith [mul_pos hC hu]
  refine ⟨hi.1.trans hle,hi.2.trans (Metric.closedBall_subset_closedBall hle),?_⟩
  rintro _ ⟨⟨A,y⟩,⟨hA,hy⟩,rfl⟩
  change A ∈ matBox k m B at hA
  have hAb : ‖A‖ ≤ B := (Matrix.norm_le_iff hb.le).mpr hA
  have hy' : ‖y‖ ≤ U i := by simpa using hi.2 hy
  have hv : (U i)⁻¹ • y ∈ Metric.closedBall (0 : Z k m) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hu.le), inv_mul_le_iff₀ hu, mul_one]
    exact hy'
  have hp : ‖PA A ((U i)⁻¹ • y)‖ ≤ C := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      hbound (show PA A ((U i)⁻¹ • y) ∈ _ from ⟨(A,(U i)⁻¹ • y),⟨hA,hv⟩,rfl⟩)
  rw [show PA A ((U i)⁻¹ • y) = (U i)⁻¹ • PA A y by simp [PA, smul_sub],
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu.le), inv_mul_le_iff₀ hu] at hp
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (hAb.trans (by linarith [mul_pos hC hu]))
    (hp.trans (by linarith))

def clip (w : Weight k m) (Y : ℝ) : Weight k m :=
  ⟨(Prod.fst ⁻¹' Metric.closedBall (0 : E k) Y).indicator w.val,
    w.property.1.indicator (measurable_fst measurableSet_closedBall),
    fun y ↦ by simp only [Set.indicator]; split; exact w.property.2 y; simp⟩

theorem clip_support (w : Weight k m) (Y : ℝ) :
    Function.support (clip w Y).val ⊆ Prod.fst ⁻¹' Metric.closedBall 0 Y :=
  fun _ hy ↦ by_contra fun hn ↦ hy (Set.indicator_of_notMem hn _)

theorem clip_ae {Q : Chart k m} (hv : Q.Valid j s B M) {Y : ℝ}
    (hK : Q.K ⊆ Metric.closedBall 0 Y) (w : Weight k m) :
    (clip w Y).val =ᵐ[Q.avg] w.val := by
  filter_upwards [show ∀ᵐ y ∂Q.avg, y ∈ Q.K from ae_iff.mpr hv.avg_on_K] with y hy
  apply Set.indicator_of_mem
  exact Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (norm_fst_le y).trans (by simpa using hK hy))

theorem clip_T (hu : Window r d u) (a : Fin m) (L : List (Fin m))
    (H : Setting R j s B M θ z) (i : ℕ) {Y : ℝ}
    (hK : (r.Q i).K ⊆ Metric.closedBall 0 Y) (w : Weight k m) (x : Tests k m) :
    ActualRank.T hu a L i x (clip w Y).val = ActualRank.V hu a L i w x none := by
  rw [ActualRank.T_apply hu a L i x (weight_integrable _ _),ActualRank.V_none]
  exact Chart.weightedTrace_congr _ (clip_ae (r.valid H.common i) hK w) _ _ _ _

end TraceInduction

end NullSections
