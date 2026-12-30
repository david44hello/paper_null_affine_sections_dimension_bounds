-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ColumnChart
public import NullSections.NestedQ
public import NullSections.FrameAE
public import NullSections.Compose
public import NullSections.RightRotation
public import NullSections.Disintegration

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private theorem refine_secondCountableMat (k m : ℕ) :
    SecondCountableTopology (Matrix (Fin m) (Fin k) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

private theorem refine_locallyCompactMat (k m : ℕ) :
    LocallyCompactSpace (Matrix (Fin m) (Fin k) ℝ) :=
  inferInstanceAs (LocallyCompactSpace (Fin m → Fin k → ℝ))

private theorem refine_secondCountableOrtho (k : ℕ) :
    SecondCountableTopology (Ortho k) :=
  (⟨rfl⟩ : IsInducing (fun (U : Ortho k) (i j : Fin k) => U.val i j)).secondCountableTopology

attribute [local instance] refine_secondCountableMat refine_locallyCompactMat
  refine_secondCountableOrtho matrixVolume_isAddHaarMeasure

private lemma measurableSet_ae_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {E : Set (α × β)} (hE : MeasurableSet E) :
    MeasurableSet {a : α | ∀ᵐ b ∂ν, (a, b) ∈ E} := by
  have heq : {a : α | ∀ᵐ b ∂ν, (a, b) ∈ E} =
      (fun a => ν (Prod.mk a ⁻¹' Eᶜ)) ⁻¹' {0} := by
    ext a
    simp only [mem_setOf_eq, mem_preimage, mem_singleton_iff, ae_iff]
    rfl
  rw [heq]
  exact (measurable_measure_prodMk_left hE.compl) (measurableSet_singleton 0)

private lemma ae_ae_of_ae_prod_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {E : Set (α × β)} (hE : MeasurableSet E) (h : ∀ᵐ p ∂μ.prod ν, p ∈ E) :
    ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, (a, b) ∈ E := by
  have h0 : ∫⁻ a, ν (Prod.mk a ⁻¹' Eᶜ) ∂μ = 0 := by
    rw [← Measure.prod_apply hE.compl]
    exact ae_iff.mp h
  have hae := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hE.compl)).mp h0
  filter_upwards [hae] with a ha
  exact ae_iff.mpr ha

variable {k m l b j : ℕ} {d : ℝ} {P : Chart k m}

/-- Almost sure statements about a sampled conditional chart and one independent
refinement of its frame transfer to nested frames of the original family. -/
theorem refine_frames (family : Family P j d) (hj : 1 ≤ j) (hl : l < k) (hb : b < l)
    (S : Set (Profile × (ℕ → ℝ))) (hS : MeasurableSet S)
    (h : ∀ R : Chart l m, SliceLaw R j (loss k d) → Extended R →
      ∀ᵐ ω ∂draws R, (chartMasses R ω.1, Qcell R ω b) ∈ S) :
    ∀ᵐ ω ∂draws P, ∀ᵐ V ∂frameLaw l,
      (frameMasses P l ω, Qcell P (ω.1, ω.2 * extendOrtho hl.le V) b) ∈ S := by
  obtain ⟨B, M, s₀, hB, _hM, _hs₀, _hs₀k, _hval, hξ, hz, _havg, _hout⟩ := family.chart
  obtain ⟨D, hD, hsupp⟩ := replace_support P hl.le B hB hz
  have hQb : Measurable (fun ω : Draw k m => Qcell P ω b) :=
    measurable_pi_lambda fun n =>
      measurable_Qcell P (hb.trans hl) measurable_replaceColumns_joint n
  have hmul : Measurable (fun q : Ortho k × Ortho k => q.1 * q.2) :=
    (show Continuous (fun q : Ortho k × Ortho k => q.1 * q.2) from continuous_mul).measurable
  have hshift : Measurable (fun p : Draw k m × Ortho l =>
      (p.1.1, p.1.2 * extendOrtho hl.le p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (hmul.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_extendOrtho hl.le).comp measurable_snd)))
  let φ : Draw k m × Ortho l → Profile × (ℕ → ℝ) :=
    fun p => (frameMasses P l p.1, Qcell P (p.1.1, p.1.2 * extendOrtho hl.le p.2) b)
  have hφ : Measurable φ :=
    ((measurable_frameMasses P hl).comp measurable_fst).prodMk (hQb.comp hshift)
  have hE : MeasurableSet (φ ⁻¹' S) := hφ hS
  let T : Set (Draw k m) :=
    {ω | ∀ᵐ V ∂frameLaw l, (ω, V) ∈ φ ⁻¹' S}
  have hT : MeasurableSet T := measurableSet_ae_snd hE
  refine draws_ae P T hT fun U => ?_
  have hQ : MeasurableSet {x : Sample k m | (x, U) ∈ T} :=
    measurable_prodMk_right hT
  refine (joint_full_iff P hξ hz hQ).mpr ?_
  refine (replace_ae_iff hl.le U (measurable_fiber_ae P hQ)).mp ?_
  filter_upwards [quotient_slice family hj hl.le U D hD] with A hA
  let Rch := quotientChart P hl.le A U D
  have hext : Extended Rch := ⟨D, hD, rfl, fun C hC => by
    change quotientKernel P hl.le A U C = 0
    rw [quotientKernel_apply, hsupp A U C hC, Measure.map_zero]⟩
  have hQbR : Measurable (fun ω : Draw l m => Qcell Rch ω b) :=
    measurable_pi_lambda fun n =>
      measurable_Qcell Rch hb measurable_replaceColumns_joint n
  let ψ : Draw l m → Profile × (ℕ → ℝ) :=
    fun ω => (chartMasses Rch ω.1, Qcell Rch ω b)
  have hψ : Measurable ψ :=
    ((measurable_chartMasses Rch).comp measurable_fst).prodMk hQbR
  have hER : MeasurableSet (ψ ⁻¹' S) := hψ hS
  have hTR : MeasurableSet {p : Sample l m | ∀ᵐ V ∂frameLaw l, (p, V) ∈ ψ ⁻¹' S} :=
    measurableSet_ae_snd hER
  have hR_joint : ∀ᵐ p ∂Rch.joint, ∀ᵐ V ∂frameLaw l, (p, V) ∈ ψ ⁻¹' S :=
    ae_ae_of_ae_prod_measurable hER (h Rch hA hext)
  have hR_fib : ∀ᵐ C ∂(matrixVolume l m).restrict (matBox l m D),
      ∀ᵐ y ∂Rch.σ C, ∀ᵐ V ∂frameLaw l, ((C, y), V) ∈ ψ ⁻¹' S :=
    (joint_ae_iff Rch hTR).mp hR_joint
  have hR_vol : ∀ᵐ C ∂matrixVolume l m, C ∈ matBox l m D →
      ∀ᵐ y ∂Rch.σ C, ∀ᵐ V ∂frameLaw l, ((C, y), V) ∈ ψ ⁻¹' S :=
    (ae_restrict_iff' (measurableSet_matBox l m D)).mp hR_fib
  filter_upwards [hR_vol] with C hC
  by_cases hCmem : C ∈ matBox l m D
  · have hCy : ∀ᵐ y ∂(P.σ (replaceColumns A U C)).map (proj hl.le A U),
        ∀ᵐ V ∂frameLaw l, ((C, y), V) ∈ ψ ⁻¹' S := by
      have h' := hC hCmem
      change ∀ᵐ y ∂quotientKernel P hl.le A U C, _ at h'
      rwa [quotientKernel_apply] at h'
    have hCx : ∀ᵐ x ∂P.σ (replaceColumns A U C),
        ∀ᵐ V ∂frameLaw l, ((C, proj hl.le A U x), V) ∈ ψ ⁻¹' S :=
      (ae_map_iff (continuous_proj hl.le A U).measurable.aemeasurable
        (measurable_prodMk_left hTR)).mp hCy
    filter_upwards [hCx] with x hx
    filter_upwards [hx] with V hV
    have hcm : chartMasses Rch (C, proj hl.le A U x) =
        frameMasses P l ((replaceColumns A U C, x), U) := by
      refine Prod.ext (funext fun n => ?_) (Prod.ext (funext fun n => ?_) (funext fun n => ?_))
      · exact quotientChart_q P hl A U D C x n (hsupp A U)
      · exact quotientChart_f P hl A U D C x n
      · exact quotientChart_pOut P hl.le A U D C x n
    have hq : Qcell Rch ((C, proj hl.le A U x), V) b =
        Qcell P ((replaceColumns A U C, x), U * extendOrtho hl.le V) b :=
      funext fun n => nested_q hl hb (replace_nested hl.le hb.le) P A U V C x D n
    change (chartMasses Rch (C, proj hl.le A U x),
      Qcell Rch ((C, proj hl.le A U x), V) b) ∈ S at hV
    rwa [hcm, hq] at hV
  · rw [hsupp A U C hCmem, ae_iff]
    simp

end NullSections
