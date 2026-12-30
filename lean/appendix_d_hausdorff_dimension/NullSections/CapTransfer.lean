-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.FlagShear
public import NullSections.CapQuotient
public import NullSections.Resolution

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.CapTransfer

open FlagShear CapQuotient

variable {k m q : ℕ} {Q : Chart k m} {A₀ : Mat k m} {C : Mat k q}
  {M : ℝ} {g D : E m × E q → ℝ}

/-! ### Graph coordinates with the auxiliary variable retained -/

/-- The final projection becomes a shear when we keep the auxiliary coordinate. -/
def shear (U : Mat q m) (y : E m × E q) : E m × E q := (project U y, y.2)

theorem continuous_shear (U : Mat q m) : Continuous (shear U) :=
  (continuous_project U).prodMk continuous_snd

/-- For fixed auxiliary coordinate the shear is a translation in the output. -/
theorem measurePreserving_shear (U : Mat q m) :
    MeasurePreserving (shear U) (volume.prod volume) (volume.prod volume) := by
  have hm := (continuous_shear U).measurable
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun z ↦ ?_
  have ht : Measurable (fun u : E m ↦ u - Matrix.toEuclideanLin U z) :=
    measurable_id.sub measurable_const
  exact (Measure.map_apply ht (measurable_prodMk_right hs)).symm.trans
    (congrArg (fun μ : Measure (E m) ↦ μ ((fun u ↦ (u, z)) ⁻¹' s))
      (map_sub_right_eq_self volume (Matrix.toEuclideanLin U z)))

theorem aux_lip (C : Mat k q) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x : Z k m ↦ Matrix.toEuclideanLin C x.1) :=
  ⟨_, (Matrix.toEuclideanLin C).toContinuousLinearMap.lipschitzWith.comp LipschitzWith.prod_fst⟩

theorem map_shear (Q : Chart k m) (A₀ : Mat k m) (C : Mat k q) (U : Mat q m) :
    (Q.avg.map (intermediate A₀ C)).map (shear U) =
      projectedSource Q (A₀ + U * C) (fun x ↦ Matrix.toEuclideanLin C x.1) := by
  rw [Measure.map_map (continuous_shear U).measurable (continuous_intermediate A₀ C).measurable]
  refine congrArg (fun f ↦ Q.avg.map f) (funext fun x ↦ ?_)
  exact Prod.ext (project_intermediate A₀ C U x) rfl

/-- An absolutely continuous intermediate projection admits a nonnegative real density. -/
theorem exists_density (hac : Q.avg.map (intermediate A₀ C) ≪ volume.prod volume) :
    ∃ g : E m × E q → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧
      Q.avg.map (intermediate A₀ C) =
        (volume.prod volume).withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
  let μ := Q.avg.map (intermediate A₀ C)
  let ν : Measure (E m × E q) := volume.prod volume
  refine ⟨fun y ↦ (μ.rnDeriv ν y).toReal, (μ.measurable_rnDeriv ν).ennreal_toReal,
    fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  refine (μ.withDensity_rnDeriv_eq ν hac).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [μ.rnDeriv_lt_top ν] with y hy using (ENNReal.ofReal_toReal hy.ne).symm

/-! ### Domination by the source and by volume on the compact image -/

/-- Cap in intermediate coordinates before shearing to the graph output. -/
def capped (U : Mat q m) (M : ℝ) (g D : E m × E q → ℝ) : Measure (E m × E q) :=
  ((volume.prod volume).withDensity (fun y ↦ ENNReal.ofReal (cap M g D y))).map (shear U)

theorem capped_map_fst (U : Mat q m) (M : ℝ) (g D : E m × E q → ℝ) :
    (capped U M g D).map Prod.fst =
      ((volume.prod volume).withDensity (fun y ↦ ENNReal.ofReal (cap M g D y))).map
        (project U) :=
  Measure.map_map measurable_fst (continuous_shear U).measurable

variable (hμ : Q.avg.map (intermediate A₀ C) =
    (volume.prod volume).withDensity (fun y ↦ ENNReal.ofReal (g y)))
  (hM : 0 < M) (h0 : 0 ≤ᵐ[volume.prod volume] g) (hle : g ≤ᵐ[volume.prod volume] D)

include hμ hM h0 hle in
theorem capped_le_projectedSource (U : Mat q m) :
    capped U M g D ≤ projectedSource Q (A₀ + U * C) (fun x ↦ Matrix.toEuclideanLin C x.1) := by
  rw [← map_shear, hμ]
  refine Measure.map_mono (withDensity_mono ?_) (continuous_shear U).measurable
  filter_upwards [cap_bounds_ae hM h0 hle] with y hy
  exact ENNReal.ofReal_le_ofReal (hy.2.trans (min_le_left _ _))

include hM h0 hle in
theorem capped_le_volume (U : Mat q m) :
    capped U M g D ≤ ENNReal.ofReal M • (volume.prod volume) := by
  have hp := measurePreserving_shear U
  have h : (volume.prod volume).withDensity (fun y ↦ ENNReal.ofReal (cap M g D y)) ≤
      ENNReal.ofReal M • (volume.prod volume) := by
    rw [← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [cap_bounds_ae hM h0 hle] with y hy
    exact ENNReal.ofReal_le_ofReal (hy.2.trans (min_le_right _ _))
  exact (Measure.map_mono h hp.measurable).trans_eq (by
    rw [Measure.map_smul _ hp.measurable.aemeasurable, hp.map_eq])

include hμ hM h0 hle in
/-- Source domination transfers support even if the chosen density has exceptional values
outside the intermediate image. -/
theorem capped_le_restrict (U : Mat q m) {j : ℕ} {s B N : ℝ} (hv : Q.Valid j s B N) :
    capped U M g D ≤ ENNReal.ofReal M • (volume.prod volume).restrict
      ((fun x ↦ (PA (A₀ + U * C) x, Matrix.toEuclideanLin C x.1)) '' Q.K) := by
  let f := intermediate (A₀ + U * C) C
  have hc : Continuous f := continuous_intermediate _ _
  have hmem : ∀ᵐ y ∂capped U M g D, y ∈ f '' Q.K := by
    refine (ae_mono (capped_le_projectedSource hμ hM h0 hle U)) ?_
    change ∀ᵐ y ∂Q.avg.map f, y ∈ f '' Q.K
    refine (ae_map_iff (p := fun y ↦ y ∈ f '' Q.K) hc.measurable.aemeasurable
      (hv.compact.image hc).measurableSet).mpr ?_
    exact (ae_iff.mpr hv.avg_on_K : ∀ᵐ x ∂Q.avg, x ∈ Q.K).mono fun _ hx ↦ mem_image_of_mem f hx
  rw [← Measure.restrict_smul, ← Measure.restrict_eq_self_of_ae_mem hmem]
  exact Measure.restrict_mono_measure (capped_le_volume hM h0 hle U) _

/-! ### The discarded mass -/

theorem projectedSource_univ (Q : Chart k m) (A : Mat k m) (C : Mat k q) :
    projectedSource Q A (fun x ↦ Matrix.toEuclideanLin C x.1) univ = Q.avg univ := by
  change Q.avg.map (intermediate A C) univ = _
  rw [Measure.map_apply (continuous_intermediate A C).measurable MeasurableSet.univ, preimage_univ]

include hμ in
theorem avg_univ_eq_lintegral :
    Q.avg univ = ∫⁻ y, ENNReal.ofReal (g y) ∂volume.prod volume := by
  have h := congrArg (fun μ : Measure (E m × E q) ↦ μ univ) hμ
  simpa only [Measure.map_apply (continuous_intermediate A₀ C).measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] using h

theorem capped_univ (U : Mat q m) (M : ℝ) (g D : E m × E q → ℝ) :
    capped U M g D univ = ∫⁻ y, ENNReal.ofReal (cap M g D y) ∂volume.prod volume := by
  rw [capped, Measure.map_apply (continuous_shear U).measurable MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]

include hμ hM h0 hle in
theorem mass_sub_capped_nonneg (U : Mat q m) :
    0 ≤ (projectedSource Q (A₀ + U * C) (fun x ↦ Matrix.toEuclideanLin C x.1) univ).toReal -
      (capped U M g D univ).toReal := by
  refine sub_nonneg.mpr (ENNReal.toReal_mono ?_ (capped_le_projectedSource hμ hM h0 hle U univ))
  rw [projectedSource_univ]
  exact measure_ne_top Q.avg univ

include hμ hM h0 hle in
/-- Finiteness of the chart supplies the L¹ hypothesis on the density.
The identity holds before imposing any square integrability. -/
theorem mass_sub_capped_eq (U : Mat q m) (hg : AEStronglyMeasurable g (volume.prod volume))
    (hD : AEStronglyMeasurable D (volume.prod volume)) :
    (projectedSource Q (A₀ + U * C) (fun x ↦ Matrix.toEuclideanLin C x.1) univ).toReal -
        (capped U M g D univ).toReal =
      ∫ y, g y - cap M g D y ∂volume.prod volume := by
  have hgi : Integrable g (volume.prod volume) := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hg h0, ← avg_univ_eq_lintegral hμ]
    exact measure_ne_top Q.avg univ
  have hci := integrable_cap hM hgi hD (h0.trans hle)
  have hc0 : 0 ≤ᵐ[volume.prod volume] cap M g D := (cap_bounds_ae hM h0 hle).mono fun _ h ↦ h.1
  rw [projectedSource_univ, avg_univ_eq_lintegral hμ, capped_univ, integral_sub hgi hci,
    integral_eq_lintegral_of_nonneg_ae h0 hg,
    integral_eq_lintegral_of_nonneg_ae hc0 hci.aestronglyMeasurable]

private theorem integral_loss_le_lpNorm {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f d : X → ℝ} (hM : 0 < M) (hf : MemLp f 2 ν) (hd : MemLp d 2 ν)
    (h0 : 0 ≤ᵐ[ν] f) (hle : f ≤ᵐ[ν] d) :
    (∫ x, f x - cap M f d x ∂ν) ≤ lpNorm f 2 ν * lpNorm d 2 ν / M := by
  have hi : Integrable (f - cap M f d) ν := integrable_loss hM hf hd h0 hle
  refine le_trans ?_ (lpNorm_loss_le hM hf hd h0 hle)
  rw [lpNorm_one_eq_integral_norm hi.aestronglyMeasurable]
  exact integral_mono hi hi.norm (fun _ ↦ le_abs_self _)

include hμ hM h0 hle in
theorem mass_sub_capped_le (U : Mat q m) (hg : MemLp g 2 (volume.prod volume))
    (hD : MemLp D 2 (volume.prod volume)) :
    (projectedSource Q (A₀ + U * C) (fun x ↦ Matrix.toEuclideanLin C x.1) univ).toReal -
        (capped U M g D univ).toReal ≤
      lpNorm g 2 (volume.prod volume) * lpNorm D 2 (volume.prod volume) / M := by
  rw [mass_sub_capped_eq hμ hM h0 hle U hg.aestronglyMeasurable hD.aestronglyMeasurable]
  exact integral_loss_le_lpNorm hM hg hD h0 hle

/-! ### Averaging over flags and samples -/

/-- The density representation is needed only almost everywhere in the sampling law.
The joint L² bounds give integrability of the actual difference of masses and a
single estimate after averaging, with no uniform L² bound on individual flags. -/
theorem averaged_loss {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [SFinite ρ]
    {a : Ω → Mat k m} {c : Ω → Mat k q} (u : Ω → Mat q m)
    {G H : Ω × E m × E q → ℝ}
    (hμ : ∀ᵐ w ∂ρ, Q.avg.map (intermediate (a w) (c w)) =
      (volume.prod volume).withDensity (fun y ↦ ENNReal.ofReal (G (w, y))))
    (hM : 0 < M) (hg : MemLp G 2 (ρ.prod (volume.prod volume)))
    (hD : MemLp H 2 (ρ.prod (volume.prod volume)))
    (h0 : 0 ≤ᵐ[ρ.prod (volume.prod volume)] G) (hle : G ≤ᵐ[ρ.prod (volume.prod volume)] H) :
    let lost := fun w ↦
      (projectedSource Q (a w + u w * c w) (fun x ↦ Matrix.toEuclideanLin (c w) x.1) univ).toReal -
        (capped (u w) M (fun y ↦ G (w, y)) (fun y ↦ H (w, y)) univ).toReal
    Integrable lost ρ ∧
      (∫ w, lost w ∂ρ) = (∫ p, G p - cap M G H p ∂ρ.prod (volume.prod volume)) ∧
      (∫ w, lost w ∂ρ) ≤
        lpNorm G 2 (ρ.prod (volume.prod volume)) * lpNorm H 2 (ρ.prod (volume.prod volume)) / M := by
  intro lost
  let L := fun p ↦ G p - cap M G H p
  have hi : Integrable L (ρ.prod (volume.prod volume)) := integrable_loss hM hg hD h0 hle
  have he : lost =ᵐ[ρ] fun w ↦ ∫ y, L (w, y) ∂volume.prod volume := by
    filter_upwards [hμ, hg.aestronglyMeasurable.prodMk_left, hD.aestronglyMeasurable.prodMk_left,
      Measure.ae_ae_of_ae_prod h0, Measure.ae_ae_of_ae_prod hle] with w hw hgw hDw h0w hlew
    exact mass_sub_capped_eq (g := fun y ↦ G (w, y)) (D := fun y ↦ H (w, y))
      hw hM h0w hlew (u w) hgw hDw
  have heq := (integral_congr_ae he).trans (integral_prod L hi).symm
  exact ⟨hi.integral_prod_left.congr he.symm, heq,
    heq.trans_le (integral_loss_le_lpNorm hM hg hD h0 hle)⟩

end NullSections.CapTransfer
