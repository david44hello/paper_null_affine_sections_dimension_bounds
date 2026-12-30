-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Trace

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m q : ℕ}

private theorem fd_withDensity_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : β → ℝ≥0∞) :
    ν.withDensity f = (μ.withDensity (f ∘ e)).map e := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ hs,
    withDensity_apply _ (e.measurable hs)]
  exact (he.setLIntegral_comp_preimage_emb e.measurableEmbedding f s).symm

/-- Truncating the density commutes with a measure preserving equivalence. -/
private theorem fd_trunc_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (ρ : Measure α) [IsFiniteMeasure ρ] (r : ℕ) :
    ν.withDensity (fun y => min ((ρ.map e).rnDeriv ν y) r) =
      (μ.withDensity (fun x => min (ρ.rnDeriv μ x) r)).map e := by
  rw [fd_withDensity_map e he]
  congr 1
  refine withDensity_congr_ae ?_
  have h := e.measurableEmbedding.rnDeriv_map ρ μ
  rw [he.map_eq] at h
  filter_upwards [h] with x hx
  simp only [Function.comp_apply, hx]

/-- The coordinate identification preserves volume. -/
private theorem fd_glue_preserving (m q : ℕ) :
    MeasurePreserving (glueMK m q) (volume : Measure (Z q m)) volume := by
  have hg : Measurable (glueMK m q) := (glueMK m q).continuous.measurable
  have ho := PiLp.volume_preserving_ofLp (Fin (m+q))
  have hc : Measurable (fun x : Z q m => (glueMK m q x).ofLp) := ho.measurable.comp hg
  have hpi : (volume : Measure (Z q m)).map (fun x : Z q m => (glueMK m q x).ofLp) = volume := by
    rw [volume_pi]
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hc (MeasurableSet.univ_pi hs)]
    have hset : (fun x : Z q m => (glueMK m q x).ofLp) ⁻¹' (univ.pi s) =
        ((WithLp.ofLp : E q → Fin q → ℝ) ⁻¹' univ.pi (fun i => s (Fin.natAdd m i))) ×ˢ
          ((WithLp.ofLp : E m → Fin m → ℝ) ⁻¹' univ.pi (fun i => s (Fin.castAdd q i))) := by
      ext x
      simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, mem_prod, glueMK]
      constructor
      · intro h
        exact ⟨fun i => by simpa using h (Fin.natAdd m i),
          fun i => by simpa using h (Fin.castAdd q i)⟩
      · rintro ⟨h₁, h₂⟩ i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa using h₂ j
        · simpa using h₁ j
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod,
      (PiLp.volume_preserving_ofLp (Fin q)).measure_preimage
        (MeasurableSet.univ_pi fun i => hs _).nullMeasurableSet,
      (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
        (MeasurableSet.univ_pi fun i => hs _).nullMeasurableSet,
      volume_pi_pi, volume_pi_pi, Fin.prod_univ_add, mul_comm]
  refine ⟨hg, ?_⟩
  have ht := (PiLp.volume_preserving_toLp (Fin (m+q)))
  rw [← ht.map_eq, ← hpi, Measure.map_map ht.measurable hc]
  rfl

private theorem fd_measurable_shift (F : Mat q m) :
    Measurable (fun a : E q => Matrix.toEuclideanLin F a) :=
  (Matrix.toEuclideanLin F).continuous_of_finiteDimensional.measurable

/-- The free coordinates and the output, as an invertible shear with the factors exchanged. -/
private def fd_shear (F : Mat q m) : Z q m ≃ᵐ E m × E q where
  toFun x := (PA F x, x.1)
  invFun y := (y.2, y.1 + Matrix.toEuclideanLin F y.2)
  left_inv x := by simp [PA]
  right_inv y := by simp [PA]
  measurable_toFun := by
    exact (measurable_snd.sub ((fd_measurable_shift F).comp measurable_fst)).prodMk measurable_fst
  measurable_invFun := by
    exact measurable_snd.prodMk
      (measurable_fst.add ((fd_measurable_shift F).comp measurable_snd))

private theorem fd_shear_preserving (F : Mat q m) :
    MeasurePreserving (fd_shear F) (volume : Measure (Z q m)) (volume.prod volume) := by
  have h : MeasurePreserving (fun x : E q × E m => (x.1, x.2 - Matrix.toEuclideanLin F x.1))
      (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id (volume : Measure (E q))).skew_product
      (g := fun a w => w - Matrix.toEuclideanLin F a) ?_ (ae_of_all _ fun a => ?_)
    · exact measurable_snd.sub ((fd_measurable_shift F).comp measurable_fst)
    · exact (measurePreserving_sub_right volume (Matrix.toEuclideanLin F a)).map_eq
  exact Measure.measurePreserving_swap.comp h

/-- The flag coordinates of a glued quotient point. -/
private def fd_flagEquiv (F : Mat q m) : E (m+q) ≃ᵐ E m × E q :=
  (glueMK m q).symm.toHomeomorph.toMeasurableEquiv.trans (fd_shear F)

private theorem fd_flagEquiv_apply (F : Mat q m) (v : E (m+q)) :
    fd_flagEquiv F v = (PA F ((glueMK m q).symm v), ((glueMK m q).symm v).1) := rfl

private theorem fd_flagEquiv_preserving (F : Mat q m) :
    MeasurePreserving (fd_flagEquiv F) volume (volume.prod volume) := by
  have h : MeasurePreserving (glueMK m q).symm.toHomeomorph.toMeasurableEquiv
      volume (volume : Measure (Z q m)) :=
    (fd_glue_preserving m q).symm (glueMK m q).toHomeomorph.toMeasurableEquiv
  exact (fd_shear_preserving F).comp h

private theorem fd_continuous_flagMap (hq : q ≤ k) (A : Mat k m) (U : Ortho k) :
    Continuous (flagMap hq A U) :=
  (continuous_PA.comp (continuous_const.prodMk continuous_id)).prodMk (continuous_proj hq A U).fst

private theorem fd_flag_law (P : Chart k m) (hq : q ≤ k) (A : Mat k m) (U : Ortho k) :
    P.avg.map (flagMap hq A U) =
      ((P.avg.map (proj hq A U)).map (glueMK m q)).map (fd_flagEquiv (freeColumns hq A U)) := by
  have hp := (continuous_proj hq A U).measurable
  have hg : Measurable (glueMK m q) := (glueMK m q).continuous.measurable
  rw [Measure.map_map hg hp, Measure.map_map (fd_flagEquiv _).measurable (hg.comp hp)]
  congr 1
  funext x
  simp only [Function.comp_apply, fd_flagEquiv_apply, ContinuousLinearEquiv.symm_apply_apply,
    output_proj]
  rfl

private theorem fd_measurable_law (P : Chart k m) (hq : q ≤ k) :
    Measurable (fun t : Mat k m × Ortho k => P.avg.map (flagMap hq t.1 t.2)) := by
  have hj : Measurable (fun t : (Mat k m × Ortho k) × Z k m => flagMap hq t.1.1 t.1.2 t.2) := by
    have h₁ : Measurable (fun t : (Mat k m × Ortho k) × Z k m => PA t.1.1 t.2) :=
      continuous_PA.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    exact h₁.prodMk ((measurable_proj_joint (m := m) hq).comp
      ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)).fst
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h (t : Mat k m × Ortho k) : P.avg.map (flagMap hq t.1 t.2) s =
      P.avg (Prod.mk t ⁻¹' ((fun t : (Mat k m × Ortho k) × Z k m =>
        flagMap hq t.1.1 t.1.2 t.2) ⁻¹' s)) :=
    Measure.map_apply (fd_continuous_flagMap hq _ _).measurable hs
  simp_rw [h]
  exact measurable_measure_prodMk_left (hj hs)

open ProbabilityTheory in
/-- A finite kernel has a jointly measurable version of its truncated densities. -/
private theorem fd_measurable_trunc {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    (κ : X → Measure Y) (hκ : Measurable κ) (c : ℝ≥0∞) (hc : c ≠ ∞) (hb : ∀ x, κ x univ ≤ c)
    (ν : Measure Y) [SigmaFinite ν] (r : ℕ) :
    Measurable (fun x => ν.withDensity (fun y => min ((κ x).rnDeriv ν y) r)) := by
  let K : Kernel X Y := ⟨κ, hκ⟩
  have hK : IsFiniteKernel K := ⟨c, hc.lt_top, hb⟩
  have hfin (x : X) : IsFiniteMeasure (κ x) := ⟨(hb x).trans_lt hc.lt_top⟩
  let η : Kernel X Y := Kernel.const X ν.toFinite
  let f (x : X) (y : Y) : ℝ≥0∞ := min (Kernel.rnDeriv K η x y * ν.toFinite.rnDeriv ν y) r
  have hf : Measurable (Function.uncurry f) :=
    ((Kernel.measurable_rnDeriv K η).mul
      ((Measure.measurable_rnDeriv _ _).comp measurable_snd)).min measurable_const
  have he (x : X) : ν.withDensity (fun y => min ((κ x).rnDeriv ν y) r) =
      ν.withDensity (f x) := by
    refine withDensity_congr_ae ?_
    have h₁ : Kernel.rnDeriv K η x =ᵐ[ν.toFinite] (κ x).rnDeriv ν.toFinite :=
      Kernel.rnDeriv_eq_rnDeriv_measure
    have h₂ := Measure.rnDeriv_mul_rnDeriv' (μ := κ x) (toFinite_absolutelyContinuous ν)
    have h₃ := absolutelyContinuous_toFinite ν
    filter_upwards [h₃.ae_le h₁, h₃.ae_le h₂] with y hy₁ hy₂
    simp only [f, hy₁, ← hy₂, Pi.mul_apply]
  simp_rw [he]
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [withDensity_apply _ hs]
  exact hf.lintegral_prod_right' (ν := ν.restrict s)

/-- The density of the projected average truncated at height r, as a measure. A part of the
projected average that is singular to volume is dropped. -/
def flagTrunc (P : Chart k m) (hq : q ≤ k) : FlagLaws k m q := fun r A U =>
  (volume.prod volume).withDensity (fun y =>
    min ((P.avg.map (flagMap hq A U)).rnDeriv (volume.prod volume) y) r)

/-- The truncated densities are finite measures. -/
theorem flagTrunc_finite (P : Chart k m) (hq : q ≤ k) (r : ℕ) (A : Mat k m) (U : Ortho k) :
    IsFiniteMeasure (flagTrunc P hq r A U) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top
    (measure_ne_top (P.avg.map (flagMap hq A U)) univ) ?_)
  exact (lintegral_mono fun y => min_le_left _ _).trans Measure.lintegral_rnDeriv_le

/-- If almost every projection has a density, then the truncated densities satisfy all four
conditions of Truncations. -/
theorem flagTrunc_truncations (P : Chart k m) (hq : q ≤ k) (hK : IsCompact P.K)
    (hon : P.avg P.Kᶜ = 0)
    (hac : ∀ᵐ ω ∂draws P, P.avg.map (flagMap hq ω.1.1 ω.2) ≪ volume.prod volume) :
    Truncations P hq (flagTrunc P hq) := by
  refine ⟨fun r => ?_, ae_of_all _ fun ω r => ?_, ae_of_all _ fun ω r t h => ?_, ?_⟩
  · refine fd_measurable_trunc (fun t : Mat k m × Ortho k => P.avg.map (flagMap hq t.1 t.2))
      (fd_measurable_law P hq) (P.avg univ) (measure_ne_top _ _) (fun t => ?_)
      (volume.prod volume) r
    rw [Measure.map_apply (fd_continuous_flagMap hq _ _).measurable MeasurableSet.univ,
      preimage_univ]
  · let S := flagMap hq ω.1.1 ω.2 '' P.K
    have hS : MeasurableSet S := (flag_compact hq _ _ hK).measurableSet
    have hf := (fd_continuous_flagMap hq ω.1.1 ω.2).measurable
    have hz : P.avg.map (flagMap hq ω.1.1 ω.2) Sᶜ = 0 := by
      rw [Measure.map_apply hf hS.compl]
      refine measure_mono_null ?_ hon
      intro x hx hxK
      exact hx ⟨x, hxK, rfl⟩
    have hd : ∀ᵐ y ∂(volume.prod volume).restrict Sᶜ,
        (P.avg.map (flagMap hq ω.1.1 ω.2)).rnDeriv (volume.prod volume) y = 0 := by
      refine (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp ?_
      exact nonpos_iff_eq_zero.mp ((Measure.setLIntegral_rnDeriv_le Sᶜ).trans hz.le)
    rw [ae_restrict_iff' hS.compl] at hd
    rw [flagTrunc, ← withDensity_const, ← withDensity_indicator hS]
    refine withDensity_mono ?_
    filter_upwards [hd] with y hy
    by_cases hyS : y ∈ S
    · rw [indicator_of_mem hyS]
      exact min_le_right _ _
    · rw [hy hyS]
      simp
  · refine withDensity_mono (ae_of_all _ fun y => ?_)
    exact min_le_min_left _ (Nat.cast_le.mpr h)
  · filter_upwards [hac] with ω hω
    let f := (P.avg.map (flagMap hq ω.1.1 ω.2)).rnDeriv (volume.prod volume)
    have hf : Measurable f := Measure.measurable_rnDeriv _ _
    have hfull : (volume.prod volume).withDensity f = P.avg.map (flagMap hq ω.1.1 ω.2) :=
      Measure.withDensity_rnDeriv_eq _ _ hω
    rw [← hfull]
    refine le_antisymm (iSup_le fun r => withDensity_mono (ae_of_all _ fun y => min_le_left _ _))
      (Measure.le_iff.mpr fun s hs => ?_)
    have hsup (y : E m × E q) : (⨆ r : ℕ, min (f y) (r:ℝ≥0∞)) = f y := by
      refine le_antisymm (iSup_le fun r => min_le_left _ _) ?_
      refine le_of_forall_lt fun c hc => ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hc.trans_le le_top).ne
      exact (lt_min hc hn).trans_le (le_iSup (fun r : ℕ => min (f y) (r:ℝ≥0∞)) n)
    rw [withDensity_apply _ hs]
    rw [← lintegral_congr hsup, lintegral_iSup (fun r => hf.min measurable_const)
      (fun r t h y => min_le_min_left _ (Nat.cast_le.mpr h))]
    refine iSup_le fun r => ?_
    rw [← withDensity_apply _ hs]
    exact le_iSup (fun r => flagTrunc P hq r ω.1.1 ω.2) r s

/-- The output of the truncated density is the sheared image of the truncated quotient density. -/
theorem flagTrunc_output (P : Chart k m) (hq : q ≤ k) (r : ℕ) (A : Mat k m) (U : Ortho k) :
    (flagTrunc P hq r A U).map Prod.fst =
      ((volume.withDensity (fun x => min (((P.avg.map (proj hq A U)).map (glueMK m q)).rnDeriv
        volume x) r)).map (glueMK m q).symm).map (PA (freeColumns hq A U)) := by
  have hs : Measurable (glueMK m q).symm := (glueMK m q).symm.continuous.measurable
  have hP : Measurable (PA (freeColumns hq A U)) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  rw [flagTrunc, fd_flag_law, fd_trunc_map _ (fd_flagEquiv_preserving _),
    Measure.map_map measurable_fst (fd_flagEquiv _).measurable, Measure.map_map hP hs]
  rfl

/-- The projection in flag coordinates has a density whenever the projected average on the
quotient has one. -/
theorem flag_absolutelyContinuous (P : Chart k m) (hq : q ≤ k) (A : Mat k m) (U : Ortho k)
    (h : (P.avg.map (proj hq A U)).map (glueMK m q) ≪ volume) :
    P.avg.map (flagMap hq A U) ≪ volume.prod volume := by
  have he := fd_flagEquiv_preserving (freeColumns hq A U)
  rw [fd_flag_law, ← he.map_eq]
  exact h.map he.measurable

end NullSections
