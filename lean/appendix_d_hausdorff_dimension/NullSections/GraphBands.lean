-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.CapFourier
public import NullSections.CutoffBand

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open TopologicalSpace
open scoped Real

namespace FlagShear.Plan
variable {k m q d j : ℕ} {s B D M H : ℝ} {Q : Chart k m} {U : ℝ≥0∞}

/-- Suprema at a fixed countable dense family of output offsets. -/
def bandSize (ν : Measure (E m)) (n : ℕ) : ℝ :=
  (⨆ i : ℕ, ENNReal.ofReal |dyadicBands ν n (denseSeq (E m) i)|).toReal

theorem bandSize_nonneg (ν : Measure (E m)) (n : ℕ) : 0 ≤ bandSize ν n :=
  ENNReal.toReal_nonneg

theorem bandSize_le {ν : Measure (E m)} {n : ℕ} {T : ℝ}
    (hb : ∀ x, |dyadicBands ν n x| ≤ T) : bandSize ν n ≤ T := by
  have h : 0 ≤ T := (abs_nonneg _).trans (hb 0)
  exact ENNReal.toReal_le_of_le_ofReal h (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hb _))

theorem abs_le_bandSize (ν : Measure (E m)) [IsFiniteMeasure ν] (n : ℕ) (x : E m) :
    |dyadicBands ν n x| ≤ bandSize ν n := by
  let T := ⨆ i : ℕ, ENNReal.ofReal |dyadicBands ν n (denseSeq (E m) i)|
  obtain ⟨b,hb⟩ := dyadicBands_bounded ν n
  have ht : T ≠ ∞ := ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := b))
    (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hb _))
  apply (ENNReal.ofReal_le_iff_le_toReal ht).mp
  by_contra! hx
  have hop : IsOpen {x | T < ENNReal.ofReal |dyadicBands ν n x|} :=
    isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp (continuous_dyadicBands ν n).abs)
  obtain ⟨i,hi⟩ := (denseRange_denseSeq (E m)).exists_mem_open hop ⟨x,hx⟩
  exact (not_lt_of_ge (le_iSup
    (fun r ↦ ENNReal.ofReal |dyadicBands ν n (denseSeq (E m) r)|) i)) hi

theorem measurable_amplitude {X : Type} [MeasurableSpace X] {ν : X → Measure (E m)}
    (h : Measurable (fun z : X × E m ↦ charFun (ν z.1) z.2)) (n : ℕ) :
    Measurable (fun z : X × E m ↦ bandAmplitude (ν z.1) n z.2) := by
  have hh : Measurable (fun z : X × E m ↦ charFun (ν z.1) (-z.2)) :=
    h.comp (measurable_fst.prodMk measurable_snd.neg)
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_const.mul ((continuous_dyadicCutoff n).measurable.comp measurable_snd))).mul hh

theorem measurable_dyadicBands {X : Type} [MeasurableSpace X] {ν : X → Measure (E m)}
    (h : Measurable (fun z : X × E m ↦ charFun (ν z.1) z.2)) (n : ℕ) :
    Measurable (fun z : X × E m ↦ dyadicBands (ν z.1) n z.2) := by
  have ha : Measurable (fun z : (X × E m) × E m ↦ bandAmplitude (ν z.1.1) n z.2) :=
    (measurable_amplitude h n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hc : Continuous (fun z : E m × E m ↦ Complex.exp ((inner ℝ z.1 z.2 : ℂ) * Complex.I)) :=
    by fun_prop
  have hf := ha.mul (hc.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact Complex.continuous_re.measurable.comp
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_bandSize {X : Type} [MeasurableSpace X] {ν : X → Measure (E m)}
    (h : Measurable (fun z : X × E m ↦ charFun (ν z.1) z.2)) (n : ℕ) :
    Measurable (fun x ↦ bandSize (ν x) n) := by
  apply Measurable.ennreal_toReal
  apply Measurable.iSup
  intro i
  exact ((measurable_dyadicBands h n).comp measurable_prodMk_right).abs.ennreal_ofReal

/-- The concrete graph resolution prior to summing the output bands. -/
def raw (Q : Chart k m) (a : Plan Q.ξ q) (H : ℝ) (f : Envelope k m q) :
    Resolution Q q where
  Ω := Trial k m q
  measurable := inferInstance
  law := samples Q a
  finite := inferInstance
  point := point
  point_meas := measurable_point
  marginal := a.sample_marginal
  aux w := extra w.1
  capped w := clipped Q H f w.1
  density _ _ := 0
  band w := dyadicBands (output Q H f w.1)
  size w := bandSize (output Q H f w.1)

variable {a : Plan Q.ξ q} {f : Envelope k m q}

theorem CenterBound.output_mass (ha : a.CenterBound D U)
    (hv : Q.Valid j s B M) (hM : 0 ≤ M) (hs : (m:ℝ)+q < s) (hH : 0 < H)
    (hf : Majorant Q a f) :
    ∀ᵐ t ∂a.law, output Q H f t univ ≤ Q.avg univ := by
  filter_upwards [ha.clipped_bounds hv hM hs hH hf] with t ht
  rw [output,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
  exact (ht.1 univ).trans_eq (CapTransfer.projectedSource_univ Q (direction t) t.2.1)

theorem CenterBound.output_finite (ha : a.CenterBound D U)
    (hv : Q.Valid j s B M) (hM : 0 ≤ M) (hs : (m:ℝ)+q < s) (hH : 0 < H)
    (hf : Majorant Q a f) :
    ∀ᵐ t ∂a.law, IsFiniteMeasure (output Q H f t) := by
  filter_upwards [ha.output_mass hv hM hs hH hf] with t ht
  exact ⟨ht.trans_lt (measure_lt_top _ _)⟩

theorem raw_meas (Q : Chart k m) (H : ℝ) {f : Envelope k m q}
    (hf : Measurable (Function.uncurry f)) (n : ℕ) :
    Measurable (fun z : Trial k m q × E m ↦ dyadicBands (output Q H f z.1.1) n z.2) := by
  have he : Measurable (fun z : Trial k m q × E m ↦ (z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have ht := (measurable_dyadicBands (measurable_output_charFun Q H hf) n).comp he
  dsimp only [Function.comp_def] at ht
  exact ht

theorem raw_mass_meas (Q : Chart k m) (H : ℝ) {f : Envelope k m q}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun w : Trial k m q ↦ clipped Q H f w.1 univ) := by
  have h := (clipped_measurable Q H hf).comp
    (show Measurable (fun w : Trial k m q ↦ w.1) from measurable_fst)
  dsimp only [Function.comp_def] at h
  exact h

theorem CenterBound.size_integrable (ha : a.CenterBound D U)
    (hv : Q.Valid j s B M) (hM : 0 ≤ M) (hs : (m:ℝ)+q < s) (hH : 0 < H)
    (hf : Majorant Q a f) (n : ℕ) :
    Integrable (fun w ↦ bandSize (output Q H f w.1) n) (samples Q a) := by
  have hchar := measurable_output_charFun Q H hf.measurable
  have hn := side_pos n
  have hb' := a.ae_samples (ha.output_mass hv hM hs hH hf)
  have hsize : Measurable (fun w : Trial k m q ↦ bandSize (output Q H f w.1) n) := by
    have ht := (measurable_bandSize hchar n).comp
      (show Measurable (fun w : Trial k m q ↦ w.1) from measurable_fst)
    dsimp only [Function.comp_def] at ht
    exact ht
  refine Integrable.of_bound hsize.aestronglyMeasurable
    ((((2*π)^m)⁻¹ * Q.avg.real univ * volume.real (Metric.ball (0 : E m) 2)) / side n ^ m) ?_
  filter_upwards [hb'] with w hw
  rw [Real.norm_of_nonneg (bandSize_nonneg _ _)]
  apply bandSize_le
  intro x
  rw [le_div_iff₀' (by positivity)]
  refine (scaled_abs_dyadicBands_le _ _ x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top _ _) hw) (by positivity)) measureReal_nonneg

theorem CenterBound.weak (ha : a.CenterBound D U)
    (hv : Q.Valid j s B M) (hM : 0 ≤ M) (hs : (m:ℝ)+q < s) (hH : 0 < H)
    (hf : Majorant Q a f) :
    (raw Q a H f).Weak := by
  have hb := a.ae_samples (ha.clipped_bounds hv hM hs hH hf)
  have hfin := a.ae_samples (ha.output_finite hv hM hs hH hf)
  refine ⟨ae_of_all _ (fun w ↦ CapTransfer.aux_lip w.1.2.1),hb.mono (fun w hw ↦ hw.1),
    hb.mono (fun w hw ↦ ⟨H,hH,hw.2⟩),?_,?_,?_,(raw_mass_meas Q H hf.measurable).aemeasurable,
    raw_meas Q H hf.measurable,ha.size_integrable hv hM hs hH hf⟩
  · refine hfin.mono fun w hw ↦ ?_
    have : IsFiniteMeasure (output Q H f w.1) := hw
    exact bandWeakLimit_dyadicBands (output Q H f w.1)
  · refine hfin.mono fun w hw ↦ ?_
    have : IsFiniteMeasure (output Q H f w.1) := hw
    exact continuous_dyadicBands (output Q H f w.1)
  · refine hfin.mono fun w hw ↦ ?_
    have : IsFiniteMeasure (output Q H f w.1) := hw
    exact abs_le_bandSize (output Q H f w.1)

end FlagShear.Plan

end NullSections
