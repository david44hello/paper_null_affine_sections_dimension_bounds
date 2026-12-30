-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GraphDensity
public import NullSections.SlicePiece

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory

namespace FlagShear

/-- Sample the center (A,C), then U conditionally on (A,C), in the order of `Params`. -/
def tripleLaw {k m q : ℕ} (μ : Measure (Centers k m q))
    (κ : Kernel (Centers k m q) (Mat q m)) : Measure (Params k m q) :=
  (μ ⊗ₘ κ).map (fun w ↦ (w.1.1, w.1.2, w.2))

variable {k m q j : ℕ} {s θ B M B₀ : ℝ} {Q : Chart k m}

instance (μ : Measure (Centers k m q)) [IsFiniteMeasure μ]
    (κ : Kernel (Centers k m q) (Mat q m)) [IsFiniteKernel κ] :
    IsFiniteMeasure (tripleLaw μ κ) := by
  unfold tripleLaw
  infer_instance

/- Pull the density back along the direction map. This changes the marginal
without needing any conditional measures for the restricted chart. -/
private theorem exists_plan_le_of_map {ξ : Measure (Mat k m)} [IsFiniteMeasure ξ]
    {μ : Measure (Params k m q)} [IsFiniteMeasure μ] {L : ℝ}
    (hle : ξ ≤ ENNReal.ofReal L • μ.map direction) :
    ∃ a : Plan ξ q, a.law ≤ ENNReal.ofReal L • μ := by
  have hac : ξ ≪ μ.map direction := Measure.absolutelyContinuous_of_le_smul hle
  let w := ξ.rnDeriv (μ.map direction)
  have hm : Measurable w := Measure.measurable_rnDeriv _ _
  have hw : w ≤ᵐ[μ.map direction] fun _ ↦ ENNReal.ofReal L := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun T _ _ ↦ ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le T).trans (hle T)
  let ν := μ.withDensity (fun t ↦ w (direction t))
  have hν : ν ≤ ENNReal.ofReal L • μ := by
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_ae_map measurable_direction.aemeasurable hw)
  have : IsFiniteMeasure (ENNReal.ofReal L • μ) := μ.smul_finite ENNReal.ofReal_ne_top
  refine ⟨⟨ν, isFiniteMeasure_of_le _ hν, ?_⟩, hν⟩
  ext T hT
  unfold ν
  rw [Measure.map_apply measurable_direction hT, withDensity_apply _ (measurable_direction hT),
    ← setLIntegral_map hT hm measurable_direction]
  exact Measure.setLIntegral_rnDeriv hac T

/-- Domination by a triple law costs only the fiber mass bound on projection to centers. -/
theorem Plan.centerBound_of_le_tripleLaw {ξ : Measure (Mat k m)} {a : Plan ξ q}
    {κ : Kernel (Centers k m q) (Mat q m)} [IsSFiniteKernel κ] {L D : ℝ}
    (hL : 0 ≤ L) (hm : ∀ᵐ t ∂centerLaw k m q B₀, κ t univ ≤ ENNReal.ofReal D)
    (ha : a.law ≤ ENNReal.ofReal L • tripleLaw (centerLaw k m q B₀) κ) :
    a.CenterBound B₀ (ENNReal.ofReal (L * D)) := by
  have hr : Measurable (fun w : Centers k m q × Mat q m ↦ (w.1.1, w.1.2, w.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine (Measure.map_mono ha measurable_center).trans ?_
  rw [Measure.map_smul _ measurable_center.aemeasurable, tripleLaw,
    Measure.map_map measurable_center hr]
  change ENNReal.ofReal L • (centerLaw k m q B₀ ⊗ₘ κ).map Prod.fst ≤ _
  refine Measure.le_iff.mpr fun T hT ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.ofReal_mul hL,
    mul_assoc, Measure.map_apply measurable_fst hT, ← Set.prod_univ,
    Measure.compProd_apply_prod hT .univ, ← setLIntegral_const]
  exact mul_le_mul_right (lintegral_mono_ae (ae_restrict_of_ae hm)) _

/-- Select one component on a set of positive sample mass, keeping the original
spatial kernel. The plan has exactly the restricted direction marginal. The box
and ball bounds stay on the dominating kernel, with only its mass needed here. -/
theorem select_graph_plan (hv : Q.Valid j s B M) (hp : 0 < Q.mass) (hg : DirectionGrowth Q θ)
    {κ : ℕ → Kernel (Centers k m q) (Mat q m)} [∀ i, IsFiniteKernel (κ i)] {D : ℕ → ℝ}
    (hκ : ∀ i, ∀ᵐ t ∂centerLaw k m q B₀, κ i t univ ≤ ENNReal.ofReal (D i) ∧
      AllScaleBallBound (κ i t) ((m : ℝ) * q - θ) (D i) ∧ ∀ᵐ U ∂κ i t, U ∈ matBox q m 1)
    (hsum : Measure.sum (fun i ↦ (tripleLaw (centerLaw k m q B₀) (κ i)).map direction) = Q.ξ) :
    ∃ Q' : Chart k m, Q'.K = Q.K ∧ Q'.σ = Q.σ ∧
      (∃ S, MeasurableSet S ∧ Q'.ξ = Q.ξ.restrict S) ∧
      Q'.Valid j s B M ∧ 0 < Q'.mass ∧ DirectionGrowth Q' θ ∧
      ∃ a : Plan Q'.ξ q, ∃ (i : ℕ) (L : ℝ), 0 < L ∧
        a.law ≤ ENNReal.ofReal L • tripleLaw (centerLaw k m q B₀) (κ i) ∧
        a.CenterBound B₀ (ENNReal.ofReal (L * D i)) := by
  let ν := Q.ξ.withDensity (fun A ↦ Q.σ A univ)
  have hν : 0 < ν univ := by
    rw [Q.mass_eq, Q.avg_apply MeasurableSet.univ] at hp
    unfold ν
    rwa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  obtain ⟨i, S, c, hS, hpos, hc, _, hhi⟩ :=
    exists_comparable_restriction_of_sum hsum (withDensity_absolutelyContinuous _ _) hν
  let Q' : Chart k m := ⟨Q.K, Q.ξ.restrict S, Q.σ, inferInstance, Q.finiteKernel⟩
  have hξ : Q'.ξ ≤ Q.ξ := Measure.restrict_le_self
  have hj : Q'.joint ≤ Q.joint := by
    refine Measure.le_iff.mpr fun T hT ↦ ?_
    rw [Chart.joint, Chart.joint, jointSpatialMeasure_apply _ _ hT,
      jointSpatialMeasure_apply _ _ hT]
    exact lintegral_mono' hξ le_rfl
  refine ⟨Q', rfl, rfl, ⟨S, hS, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨hv.compact, nonpos_iff_eq_zero.mp ((hξ _).trans hv.chart.le),
      ae_restrict_of_ae hv.onK, ae_restrict_of_ae hv.bounded, ae_restrict_of_ae hv.growth,
      ae_mono hj hv.zero⟩
  · rw [Q'.mass_eq, Q'.avg_apply MeasurableSet.univ]
    rw [withDensity_apply _ hS] at hpos
    exact hpos
  · obtain ⟨u, C, hu, hC, hbound⟩ := hg
    exact ⟨u, C, hu, hC, hbound.of_le hξ⟩
  · have hdom : Q'.ξ ≤ ENNReal.ofReal (c : ℝ) •
        (tripleLaw (centerLaw k m q B₀) (κ i)).map direction := by
      rw [ENNReal.ofReal_coe_nnreal]
      refine hhi.trans (Measure.le_iff.mpr fun T _ ↦ ?_)
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_le_self T) _
    obtain ⟨a, ha⟩ := exists_plan_le_of_map hdom
    refine ⟨a, i, c, NNReal.coe_pos.mpr hc, ha, ?_⟩
    exact Plan.centerBound_of_le_tripleLaw c.coe_nonneg
      ((hκ i).mono fun _ ht ↦ ht.1) ha

end FlagShear

end NullSections
