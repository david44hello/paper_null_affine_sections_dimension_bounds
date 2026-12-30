-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.RatioClaims

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m j : ℕ} {s : ℝ}

namespace MeasurableFamily

variable {ι : Type} [MeasurableSpace ι] {P : ι → Chart k m}

theorem mass (hP : MeasurableFamily P) : Measurable (fun i ↦ (P i).mass) :=
  (Measure.measurable_coe MeasurableSet.univ).comp hP.1

theorem avg (hP : MeasurableFamily P) : Measurable (fun i ↦ (P i).avg) := by
  simp_rw [← Chart.snd_map]
  exact (Measure.measurable_map Prod.snd measurable_snd).comp hP.1

-- Finiteness is needed only at each parameter. The bounds may vary with the chart.
private theorem section_mass {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : α → Measure β} (hμ : Measurable μ) (hfin : ∀ a, IsFiniteMeasure (μ a))
    {T : α → Set β} (hT : MeasurableSet {p : α × β | p.2 ∈ T p.1}) :
    Measurable (fun a ↦ μ a (T a)) :=
  ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
    (κ := ⟨μ, hμ⟩) hT hfin

/-- Evaluate a jointly measurable event under the corresponding joint law. -/
theorem joint_apply (hP : MeasurableFamily P) {T : ι → Set (Sample k m)}
    (hT : MeasurableSet {p : ι × Sample k m | p.2 ∈ T p.1}) :
    Measurable (fun i ↦ (P i).joint (T i)) :=
  section_mass hP.1 (fun _ ↦ inferInstance) hT

theorem out (hP : MeasurableFamily P) :
    Measurable (fun p : ι × Mat k m ↦ (P p.1).out p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have hPA (A : Mat k m) : Measurable (PA A) :=
    continuous_PA.measurable.comp (measurable_const.prodMk measurable_id)
  change Measurable (fun p : ι × Mat k m ↦ (((P p.1).σ p.2).map (PA p.2)) S)
  simp_rw [Measure.map_apply (hPA _) hS]
  exact section_mass hP.2 (fun _ ↦ inferInstance) (T := fun p ↦ PA p.2 ⁻¹' S)
    ((continuous_PA.measurable.comp (measurable_fst.snd.prodMk measurable_snd)) hS)

-- A cell index ranges over a countable space, so fixed-cell evaluations suffice.
private theorem cell_mass {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    {μ : α → Measure β} (hμ : Measurable μ) {cell : α → γ} (hc : Measurable cell)
    {cube : γ → Set β} (hS : ∀ q, MeasurableSet (cube q)) :
    Measurable (fun x ↦ (μ x (cube (cell x))).toReal) := by
  have hm : Measurable (fun p : α × γ ↦ μ p.1 (cube p.2)) :=
    measurable_from_prod_countable_left fun q ↦ (Measure.measurable_coe (hS q)).comp hμ
  exact (hm.comp (measurable_id.prodMk hc)).ennreal_toReal

theorem q (hP : MeasurableFamily P) (l : ℕ) :
    Measurable (fun p : ι × Sample k m ↦ (P p.1).q l p.2) :=
  cell_mass (hP.avg.comp measurable_fst)
    ((measurable_spatialCell l).comp measurable_snd.snd) (measurableSet_spatialCube l)

theorem f (hP : MeasurableFamily P) (l : ℕ) :
    Measurable (fun p : ι × Sample k m ↦ (P p.1).f l p.2) :=
  cell_mass (hP.2.comp (measurable_fst.prodMk measurable_snd.fst))
    ((measurable_spatialCell l).comp measurable_snd.snd) (measurableSet_spatialCube l)

theorem pOut (hP : MeasurableFamily P) (l : ℕ) :
    Measurable (fun p : ι × Sample k m ↦ (P p.1).pOut l p.2) :=
  cell_mass (hP.out.comp (measurable_fst.prodMk measurable_snd.fst))
    ((measurable_outputCell l).comp (continuous_PA.measurable.comp measurable_snd))
    (measurableSet_outputCube l)

/-- Joint measurability of the simultaneous quotient failure, including zero denominators. -/
theorem bad_set (hP : MeasurableFamily P) (n : ℕ) (D ε s : ℝ) :
    MeasurableSet {p : ι × Sample k m | ∃ l : ℕ, side n ^ D ≤ side l ∧
      (0 ≥ (P p.1).f l p.2 ∨ side n ^ (-ε) * side l ^ s <
        ((P p.1).q l p.2 * (P p.1).pOut l p.2) / (P p.1).f l p.2)} := by
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun l ↦ ?_
  exact (MeasurableSet.const (side n ^ D ≤ side l)).inter
    ((measurableSet_le (hP.f l) measurable_const).union
      (measurableSet_lt measurable_const (((hP.q l).mul (hP.pOut l)).div (hP.f l))))

theorem bad_mass (hP : MeasurableFamily P) (n : ℕ) (D ε s : ℝ) :
    Measurable (fun i ↦ (P i).joint {p | ∃ l : ℕ, side n ^ D ≤ side l ∧
      (0 ≥ (P i).f l p ∨ side n ^ (-ε) * side l ^ s <
        ((P i).q l p * (P i).pOut l p) / (P i).f l p)}) :=
  hP.joint_apply (hP.bad_set n D ε s)

end MeasurableFamily

theorem RatioComparison.measurable (h : RatioComparison k m j s) : MeasurableRatio k m j s := by
  intro B M C D ε hB hM hC hD hε
  obtain ⟨c, hc, hcomp⟩ := h B M C D ε hB hM hC hD hε
  refine ⟨c, hc, ?_⟩
  filter_upwards [hcomp] with n hn
  intro ι inst ρ P hρ hP hmeas hmass
  refine ⟨hmeas.bad_mass n D ε s, ?_⟩
  choose Q hv hξ hK hjoint hcell using
    fun i ↦ Chart.extend_box (hP i).1 (hP i).2.1
  have hQ : ∀ i, Moving j s B M C n (Q i) := by
    intro i
    refine ⟨hv i, hξ i, ?_⟩
    rw [hK i]
    exact (hP i).2.2
  have htotal : (fun i ↦ (Q i).mass) = (fun i ↦ (P i).mass) :=
    funext fun i ↦ congrArg (fun μ : Measure (Sample k m) ↦ μ univ) (hjoint i)
  have hmeasQ : Measurable (fun i ↦ (Q i).mass) := htotal.symm ▸ hmeas.mass
  have hmassQ : (∫⁻ i, (Q i).mass ∂ρ) ≤ ENNReal.ofReal M := by
    rw [htotal]
    exact hmass
  refine le_trans ?_ (hn ρ Q hρ hQ hmeasQ hmassQ)
  unfold weighted
  refine lintegral_mono fun i ↦ ?_
  rw [hjoint i]
  refine measure_mono_ae ?_
  filter_upwards [hcell i] with p hp
  rintro ⟨l, hl, hbad⟩
  obtain ⟨hq,hf,ho⟩ := hp.1 l
  exact ⟨l, hl, by simpa only [hq, hf, ho] using hbad⟩

/-- Proposition 4.1. Assume m ≥ 1, integer 1 ≤ j < k, m+j < s < m+k and
Corollary 9.1 of the wave preprint in dimension m+1. Under the family and mass
bounds in MeasurableRatio with B,M,ε > 0 and C,D ≥ 1, the failure masses are
measurable and one weighted bound covers all dyadic r^D ≤ T ≤ 1 for small dyadic r. -/
theorem moving_measurable (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (_hn : s < (m:ℝ)+k)
    (wave : Tube.WaveKakeya (m+1)) :
    MeasurableRatio k m j s :=
  (moving_ratio hm hj hjk hs _hn wave).measurable

end NullSections
