-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Kernel
public import NullSections.Borel
public import NullSections.Joint
public import NullSections.GoodMatrix
public import NullSections.NullFiber
public import NullSections.Steps
public import NullSections.Rates
public import NullSections.Hypotheses
public import NullSections.Tube
public import NullSections.TailGain

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m j l : ℕ} {d : ℝ} {P : Chart k m}

/-- The three mass sequences are measurable functions of the sample. -/
theorem measurable_chartMasses (R : Chart l m) : Measurable (chartMasses R) := by
  have hq (n : ℕ) : Measurable (R.q n) :=
    ((measurable_of_countable (fun q ↦ R.avg (spatialCube n q))).comp
      ((measurable_spatialCell n).comp measurable_snd)).ennreal_toReal
  have hf (n : ℕ) : Measurable (R.f n) := by
    have hσ : Measurable (fun x : Mat l m × ((Fin l → ℤ) × (Fin m → ℤ)) ↦
        R.σ x.1 (spatialCube n x.2)) :=
      measurable_from_prod_countable_left fun q ↦ R.σ.measurable_coe (measurableSet_spatialCube n q)
    exact (hσ.comp (measurable_fst.prodMk
      ((measurable_spatialCell n).comp measurable_snd))).ennreal_toReal
  have hp (n : ℕ) : Measurable (R.pOut n) := by
    have h : Measurable (fun p : Mat l m × (Fin m → ℤ) ↦ R.out p.1 (outputCube n p.2)) :=
      measurable_from_prod_countable_left fun i ↦ R.out.measurable_coe (measurableSet_outputCube n i)
    exact (h.comp (measurable_fst.prodMk
      ((measurable_outputCell n).comp continuous_PA.measurable))).ennreal_toReal
  exact (measurable_pi_iff.mpr hq).prodMk
    ((measurable_pi_iff.mpr hf).prodMk (measurable_pi_iff.mpr hp))

/-- At a fixed frame, the quotient chart of almost every matrix satisfies SliceLaw: null sections,
the compact support, bounded individual masses and the output ball bound. -/
theorem quotient_slice (family : Family P j d) (hj : 1 ≤ j) (hl : l ≤ k)
    (U : Ortho k) (D : ℝ) (hD : 0 < D) :
    ∀ᵐ A ∂matrixVolume k m, SliceLaw (quotientChart P hl A U D) j (loss k d) := by
  obtain ⟨B,M,s,hB,hM,_,_,hv,hξ,hz,_,ho⟩ := family.chart
  filter_upwards [replace_ae hl U (good_matrix hv hξ hz ho hM)] with A hA
  let R := quotientChart P hl A U D
  have hc : IsCompact R.K := isCompact_proj hl A U hv.compact
  have hT := (continuous_proj hl A U).measurable
  have hG : ∀ᵐ C ∂R.ξ, P.σ (replaceColumns A U C) P.Kᶜ = 0 ∧
      P.σ (replaceColumns A U C) univ ≤ ENNReal.ofReal M ∧
      AllScaleBallBound (P.out (replaceColumns A U C)) ((m:ℝ)-loss k d) M ∧
      (∀ᵐ x ∂P.σ (replaceColumns A U C), Measure.hausdorffMeasure (j:ℝ≥0)
        (fiber P.K (replaceColumns A U C,x)) = 0) := ae_restrict_of_ae hA
  have hb : ∀ᵐ C ∂R.ξ, R.σ C univ ≤ ENNReal.ofReal M := by
    filter_upwards [hG] with C hC
    change (P.σ (replaceColumns A U C)).map (proj hl A U) univ ≤ _
    rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ]
    exact hC.2.1
  refine ⟨D,M,hD,hM,⟨hc,?_,?_,hb,?_,?_⟩,rfl,?_⟩
  · change matrixLaw l m D (matBox l m D)ᶜ = 0
    rw [matrixLaw,Measure.restrict_apply (measurableSet_matBox l m D).compl,
      compl_inter_self,measure_empty]
  · filter_upwards [hG] with C hC
    change (P.σ (replaceColumns A U C)).map (proj hl A U) R.Kᶜ = 0
    rw [Measure.map_apply hT hc.measurableSet.compl]
    apply measure_mono_null _ hC.1
    intro x hx hxK
    exact hx (mem_image_of_mem _ hxK)
  · filter_upwards [hb] with C hC t _ _ x
    rw [Real.rpow_zero,mul_one]
    exact (measure_mono (subset_univ _)).trans hC
  · have hm := measurable_fiber_null hc hj
    apply (joint_ae_iff R hm).2
    filter_upwards [hG] with C hC
    change ∀ᵐ y ∂(P.σ (replaceColumns A U C)).map (proj hl A U),
      Measure.hausdorffMeasure (j:ℝ≥0) (fiber R.K (C,y)) = 0
    apply (ae_map_iff hT.aemeasurable (measurable_prodMk_left hm)).2
    filter_upwards [hC.2.2.2] with x hx
    change Measure.hausdorffMeasure (j:ℝ≥0)
      (fiber (proj hl A U '' P.K) (C,proj hl A U x)) = 0
    simpa only [freeColumns_replaceColumns,proj_replaceColumns] using
      fiber_proj_null hl (replaceColumns A U C) U hx
  · filter_upwards [hG] with C hC
    rw [quotientChart_out]
    exact hC.2.2.1

private theorem fixed_frame_transfer (family : Family P j d) (hj : 1 ≤ j) (hl : l < k)
    (U : Ortho k) (S : Set Profile) (hS : MeasurableSet S)
    (h : ∀ R : Chart l m, SliceLaw R j (loss k d) → ∀ᵐ x ∂R.joint, chartMasses R x ∈ S) :
    ∀ᵐ x ∂P.joint, frameMasses P l (x,U) ∈ S := by
  obtain ⟨B,M,s,hB,_,_,_,_,hξ,hz,_⟩ := family.chart
  obtain ⟨D,hD,hsupp⟩ := replace_support P hl.le B hB hz
  have hm : MeasurableSet {x : Sample k m | frameMasses P l (x,U) ∈ S} :=
    measurable_prodMk_right (measurable_frameMasses P hl hS)
  apply (joint_full_iff P hξ hz hm).2
  apply (replace_ae_iff hl.le U (measurable_fiber_ae P hm)).1
  filter_upwards [quotient_slice family hj hl.le U D hD] with A hA
  let R := quotientChart P hl.le A U D
  have hzero : ∀ C ∉ matBox l m D, R.σ C = 0 := by
    intro C hC
    change (P.σ (replaceColumns A U C)).map _ = 0
    rw [hsupp A U C hC,Measure.map_zero]
  have hr := (joint_full_iff R (B := D) rfl hzero (f := fun x => chartMasses R x ∈ S)
    (measurable_chartMasses R hS)).1 (h R hA)
  filter_upwards [hr] with C hC
  have hu : ∀ᵐ y ∂(P.σ (replaceColumns A U C)).map (proj hl.le A U),
      chartMasses R (C,y) ∈ S := hC
  filter_upwards [ae_of_ae_map (continuous_proj hl.le A U).measurable.aemeasurable hu] with x hx
  have heq : chartMasses R (C,proj hl.le A U x) =
      frameMasses P l ((replaceColumns A U C,x),U) := by
    exact Prod.ext (funext fun n => quotientChart_q P hl A U D C x n (hsupp A U))
      (Prod.ext (funext fun n => quotientChart_f P hl A U D C x n)
        (funext fun n => quotientChart_pOut P hl.le A U D C x n))
  exact heq ▸ hx

/-- SliceInput holds. A Borel condition on the three mass sequences that holds almost surely on
every quotient chart also holds almost surely on the original family. -/
theorem slice_transfer : SliceInput := by
  intro m k j d P setup l _ hl S hS h
  have hm : MeasurableSet {a | frameMasses P l a ∉ S} :=
    (measurable_frameMasses P hl hS).compl
  rw [ae_iff,draws,Measure.prod_apply_symm hm,← lintegral_zero (μ := frameLaw k)]
  exact lintegral_congr_ae (ae_of_all _ fun U =>
    ae_iff.mp (fixed_frame_transfer setup.2.2.2.2.2 setup.2.2.1 hl U S hS h))

end NullSections
