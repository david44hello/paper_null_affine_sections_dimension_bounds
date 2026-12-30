-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Flag

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m q : ℕ}

private theorem continuous_dilate_flag {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) (n : ℕ) :
    Continuous (dilate m ψ (side n)) :=
  continuous_const.mul (hs.1.continuous.comp (continuous_id.const_smul (side n)⁻¹))

/-- Approximate in the output parameter by the infimum on its dyadic cell.
Each approximation uses only countably many fixed integrands, so the varying
measures need no finiteness condition, even on exceptional parameters. -/
private theorem measurable_output_integral {X : Type} [MeasurableSpace X]
    {f : E m → ℝ≥0∞} (hf : Continuous f)
    {u : X → E m} {μ : X → Measure (E m × E q)} (hu : Measurable u) (hμ : Measurable μ) :
    Measurable fun x => ∫⁻ y, f (u x - y.1) ∂μ x := by
  let g (i : ℕ) (c : Fin m → ℤ) (y : E m × E q) :=
    ⨅ v ∈ outputCube i c, f (v - y.1)
  have hg (i : ℕ) (c : Fin m → ℤ) : Measurable (g i c) := by
    refine UpperSemicontinuous.measurable ?_
    exact upperSemicontinuous_iInf fun v => upperSemicontinuous_iInf fun _ =>
      (hf.comp (continuous_const.sub continuous_fst)).upperSemicontinuous
  have hle (i : ℕ) (a : E m) (y : E m × E q) : g i (outputCell i a) y ≤ f (a - y.1) :=
    iInf₂_le a (show a ∈ outputCube i (outputCell i a) from rfl)
  have hlim : Tendsto (fun i => Real.sqrt m * side i) atTop (𝓝 0) := by
    simpa using tendsto_side.const_mul (Real.sqrt m)
  have ht (a : E m) (y : E m × E q) :
      Tendsto (fun i => g i (outputCell i a) y) atTop (𝓝 (f (a - y.1))) := by
    refine tendsto_order.mpr ⟨fun b hb => ?_,
      fun b hb => Eventually.of_forall fun i => (hle i a y).trans_lt hb⟩
    obtain ⟨d, hbd, hd⟩ := exists_between hb
    have hc : Continuous (fun v : E m => f (v - y.1)) :=
      hf.comp (continuous_id.sub continuous_const)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
      ((hc.tendsto a).eventually (lt_mem_nhds hd))
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with i hi
    refine hbd.trans_le (le_iInf₂ fun v hv => ?_)
    have ha : a ∈ outputCube i (outputCell i a) := rfl
    exact (h ((outputCube_dist_le hv ha).trans_lt hi)).le
  have heq (x : X) : (∫⁻ y, f (u x - y.1) ∂μ x) =
      ⨆ i, ∫⁻ y, g i (outputCell i (u x)) y ∂μ x := by
    refine le_antisymm ?_ (iSup_le fun i => lintegral_mono (hle i (u x)))
    have h := lintegral_liminf_le (μ := μ x) (u := atTop)
      (f := fun i => g i (outputCell i (u x))) (fun i => hg i _)
    simp_rw [fun y => (ht (u x) y).liminf_eq] at h
    refine h.trans ((liminf_le_limsup).trans ?_)
    exact limsup_le_of_le (h := Eventually.of_forall fun i =>
      le_iSup (fun j => ∫⁻ y, g j (outputCell j (u x)) y ∂μ x) i)
  simp_rw [heq]
  refine Measurable.iSup fun i => ?_
  have hm : Measurable (fun p : X × (Fin m → ℤ) => ∫⁻ y, g i p.2 y ∂μ p.1) :=
    measurable_from_prod_countable_left fun c => (Measure.measurable_lintegral (hg i c)).comp hμ
  exact hm.comp (measurable_id.prodMk ((measurable_outputCell i).comp hu))

/-- The truncated flag integral is measurable in the joint sample and frame. -/
theorem measurable_flag_sample {k m q : ℕ} {P : Chart k m} {hq : q ≤ k}
    {T : FlagLaws k m q} (ht : Truncations P hq T) {ψ : E m → ℝ}
    (hs : SmoothProbDensity m ψ) (M n : ℕ) :
    Measurable (fun ω : Draw k m =>
      flagValue ψ n (PA ω.1.1 ω.1.2) (T M ω.1.1 ω.2)) := by
  exact measurable_output_integral
    (ENNReal.continuous_ofReal.comp (continuous_dilate_flag hs n))
    (continuous_PA.measurable.comp measurable_fst)
    ((ht.measurable M).comp (measurable_fst.fst.prodMk measurable_snd))

private theorem measurable_mollified (P : Chart k m) {ψ : E m → ℝ}
    (hs : SmoothProbDensity m ψ) (n : ℕ) :
    Measurable (fun a : Mat k m × E m =>
      ENNReal.ofReal (mollifyProj ψ (side n) P.avg a.1 a.2)) := by
  have hc : Continuous (fun p : (Mat k m × E m) × Z k m =>
      dilate m ψ (side n) (p.1.2 - PA p.1.1 p.2)) :=
    (continuous_dilate_flag hs n).comp (continuous_fst.snd.sub
      (continuous_PA.comp (continuous_fst.fst.prodMk continuous_snd)))
  exact hc.stronglyMeasurable.integral_prod_right.measurable.ennreal_ofReal

/-- On the full pushforward, the first coordinate gives back the ambient mollification. -/
private theorem flagValue_map (P : Chart k m) (hq : q ≤ k) {ψ : E m → ℝ}
    (hs : SmoothProbDensity m ψ) (n : ℕ) (A : Mat k m) (U : Ortho k) (u : E m) :
    flagValue ψ n u (P.avg.map (flagMap hq A U)) =
      ENNReal.ofReal (mollifyProj ψ (side n) P.avg A u) := by
  have hA : Continuous (PA A) := continuous_PA.comp (continuous_const.prodMk continuous_id)
  have hmap : Continuous (flagMap hq A U) := hA.prodMk (continuous_proj hq A U).fst
  have hf : Continuous (fun y : E m × E q => dilate m ψ (side n) (u - y.1)) :=
    (continuous_dilate_flag hs n).comp (continuous_const.sub continuous_fst)
  rw [flagValue, lintegral_map hf.measurable.ennreal_ofReal hmap.measurable]
  have hr := side_pos n
  obtain ⟨C, hC⟩ := hs.2.1.exists_bound_of_continuous hs.1.continuous
  have hi : Integrable (fun y : Z k m => dilate m ψ (side n) (u - PA A y)) P.avg := by
    refine Integrable.of_bound (hf.comp hmap).aestronglyMeasurable
      (side n ^ (-(m : ℝ)) * C) (Eventually.of_forall fun y => ?_)
    rw [dilate, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => mul_nonneg (by positivity) (hs.2.2.1 _))).symm

private theorem pairing_eq_draws (P : Chart k m) {ψ : E m → ℝ}
    (hs : SmoothProbDensity m ψ) (n : ℕ) :
    pairing P ψ n =
      ∫⁻ ω, ENNReal.ofReal (mollifyProj ψ (side n) P.avg ω.1.1 (PA ω.1.1 ω.1.2)) ∂draws P := by
  have hout : jointOutputMeasure P.ξ P.out =
      P.joint.map (fun p : Sample k m => (p.1, PA p.1 p.2)) :=
    jointOutputMeasure_eq_map_jointSpatialMeasure P.ξ P.σ
  have hmeas : Measurable (fun p : Sample k m => (p.1, PA p.1 p.2)) :=
    measurable_fst.prodMk continuous_PA.measurable
  have hm := measurable_mollified P hs n
  have hd : (draws P).map Prod.fst = P.joint := by
    rw [draws, Measure.map_fst_prod, measure_univ, one_smul]
  rw [pairing, hout, lintegral_map hm hmeas, ← hd]
  exact lintegral_map (hm.comp hmeas) measurable_fst

/-- Monotone convergence in the measure argument. The finite supremum
bounds all the truncations, so successive differences telescope. -/
private theorem lintegral_limit_measure {Y : Type} [MeasurableSpace Y]
    {μ : ℕ → Measure Y} {ν : Measure Y} [IsFiniteMeasure ν]
    (hμ : Monotone μ) (he : (⨆ i, μ i) = ν) (f : Y → ℝ≥0∞) :
    (⨆ i, ∫⁻ y, f y ∂μ i) = ∫⁻ y, f y ∂ν := by
  have hle (i : ℕ) : μ i ≤ ν := (le_iSup μ i).trans_eq he
  let d : ℕ → Measure Y
    | 0 => μ 0
    | i + 1 => μ (i + 1) - μ i
  have hsum (i : ℕ) : ∑ j ∈ Finset.range (i + 1), d j = μ i := by
    induction i with
    | zero => simp [d]
    | succ i ih =>
      have : IsFiniteMeasure (μ i) := ⟨(hle i univ).trans_lt (measure_lt_top ν _)⟩
      rw [Finset.sum_range_succ, ih, add_comm]
      exact Measure.sub_add_cancel_of_le (hμ (Nat.le_succ i))
  have hν : ν ≤ Measure.sum d := by
    rw [← he]
    refine iSup_le fun i => Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.sum_apply _ hs, ENNReal.tsum_eq_iSup_nat]
    refine le_iSup_of_le (i + 1) ?_
    rw [← sum_apply, hsum]
  refine le_antisymm (iSup_le fun i => lintegral_mono' (hle i) le_rfl)
    ((lintegral_mono' hν (le_refl f)).trans ?_)
  rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
  simp only [← lintegral_finsetSum_measure, hsum, le_refl]

/-- Increasing the truncation height recovers the pairing at every fixed dyadic scale. -/
theorem flag_pair_full {k m q : ℕ} {P : Chart k m} {hq : q ≤ k}
    {T : FlagLaws k m q} (ht : Truncations P hq T) {ψ : E m → ℝ}
    (hs : SmoothProbDensity m ψ) (n : ℕ) :
    Tendsto (fun M => flagPair P T ψ M n) atTop (𝓝 (pairing P ψ n)) := by
  let F (M : ℕ) (ω : Draw k m) := flagValue ψ n (PA ω.1.1 ω.1.2) (T M ω.1.1 ω.2)
  have hm (M : ℕ) : Measurable (F M) := measurable_flag_sample ht hs M n
  have hmono : ∀ᵐ ω ∂draws P, Monotone (fun M => F M ω) := by
    filter_upwards [ht.monotone] with ω hω
    exact fun _ _ h => lintegral_mono' (hω h) le_rfl
  have hp : Monotone (fun M => flagPair P T ψ M n) := by
    intro M N h
    exact lintegral_mono_ae (hmono.mono fun _ hi => hi h)
  suffices heq : (⨆ M, flagPair P T ψ M n) = pairing P ψ n by
    rw [← heq]
    exact tendsto_atTop_iSup hp
  change (⨆ M, ∫⁻ ω, F M ω ∂draws P) = _
  rw [← lintegral_iSup' (fun M => (hm M).aemeasurable) hmono, pairing_eq_draws P hs n]
  refine lintegral_congr_ae ?_
  filter_upwards [ht.monotone, ht.full] with ω hω he
  refine (lintegral_limit_measure hω he (fun y =>
    ENNReal.ofReal (dilate m ψ (side n) (PA ω.1.1 ω.1.2 - y.1)))).trans ?_
  exact flagValue_map P hq hs n _ _ _

end NullSections
