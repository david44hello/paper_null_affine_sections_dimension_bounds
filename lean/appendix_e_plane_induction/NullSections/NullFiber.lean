-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

open Metric

variable {m k : ℕ}

/-- A cover by an open set persists for all nearby samples. -/
private theorem isOpen_fiber_subset {K U : Set (Z k m)} (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen {x : Sample k m | fiber K x ⊆ U} := by
  let G := {p : Sample k m × Z k m | PA p.1.1 p.2 ≠ PA p.1.1 p.1.2}
  have hG : IsOpen G := (isClosed_eq
    (continuous_PA.comp (continuous_fst.fst.prodMk continuous_snd))
    (continuous_PA.comp continuous_fst)).isOpen_compl
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  have hcover : {x} ×ˢ (K \ U) ⊆ G := by
    rintro ⟨p, y⟩ ⟨hp, hy, hyU⟩
    obtain rfl : p = x := hp
    exact fun h ↦ hyU (hx ⟨hy, h⟩)
  obtain ⟨A, B, hA, _, hxA, hKB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton (hK.diff hU) hG hcover
  refine ⟨A, ?_, hA, hxA rfl⟩
  intro p hp y hy
  by_contra hyU
  exact hAB (show (p, y) ∈ A ×ˢ B from ⟨hp, hKB ⟨hy.1, hyU⟩⟩) hy.2

/-- Thicken a cover member while keeping its diameter and the extra cost small. -/
private theorem exists_open_superset_ediam_rpow {s : Set (Z k m)} {d : ℝ} (hd : 0 < d)
    {r δ : ℝ≥0∞} (hs : ediam s < r) (hδ : 0 < δ) :
    ∃ U : Set (Z k m), IsOpen U ∧ s ⊆ U ∧ ediam U ≤ r ∧
      ediam U ^ d ≤ (⨆ _ : s.Nonempty, ediam s ^ d) + δ := by
  have hfinite := ENNReal.rpow_ne_top_of_nonneg hd.le (ne_top_of_lt hs)
  have hc : Continuous (fun ε : ℝ≥0 ↦ ediam s + 2 * (ε : ℝ≥0∞)) :=
    continuous_const.add ((ENNReal.continuous_const_mul (by simp)).comp ENNReal.continuous_coe)
  have ht : Tendsto (fun ε : ℝ≥0 ↦ ediam s + 2 * (ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 (ediam s)) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨ε, hε, hr, herr⟩ := (eventually_mem_nhdsWithin.and
    ((ht.eventually_lt_const hs).and ((ht.ennrpow_const d).eventually_lt_const
      (ENNReal.lt_add_right hfinite hδ.ne')))).exists
  have hb := ediam_thickening_le (s := s) ε
  refine ⟨thickening ε s, isOpen_thickening, self_subset_thickening
    (NNReal.coe_pos.mpr hε) _, hb.trans hr.le, ?_⟩
  refine (ENNReal.rpow_le_rpow hb hd.le).trans (herr.le.trans (add_le_add_left ?_ _))
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp [ENNReal.zero_rpow_of_pos hd]
  · exact le_iSup (fun _ : s.Nonempty ↦ ediam s ^ d) h

/-- Nullity can be tested by countable open covers with both mesh and cost tending to zero. -/
private theorem hausdorffMeasure_eq_zero_iff_open_covers {S : Set (Z k m)} {d : ℝ} (hd : 0 < d) :
    Measure.hausdorffMeasure d S = 0 ↔
      ∀ n : ℕ, ∃ U : ℕ → Set (Z k m), (∀ i, IsOpen (U i)) ∧
        S ⊆ ⋃ i, U i ∧ (∀ i, ediam (U i) ≤ (n : ℝ≥0∞)⁻¹) ∧
          (∑' i, ediam (U i) ^ d) ≤ (n : ℝ≥0∞)⁻¹ := by
  rw [Measure.hausdorffMeasure_apply, ← nonpos_iff_eq_zero]
  constructor
  · intro h n
    let r := (n : ℝ≥0∞)⁻¹
    have hr : 0 < r := by simp [r]
    obtain ⟨ρ, hρ, hρr⟩ := exists_between hr
    have hhalf := ENNReal.half_pos hr.ne'
    obtain ⟨t, hcov, hdiam, hsum⟩ := by
      simpa only [iInf_lt_iff] using (le_iSup₂ ρ hρ).trans_lt (h.trans_lt hhalf)
    obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hhalf.ne' ℕ
    choose U hU htU hUr hcost using fun i ↦
      exists_open_superset_ediam_rpow hd ((hdiam i).trans_lt hρr) (hδ i)
    refine ⟨U, hU, hcov.trans (iUnion_mono htU), hUr, ?_⟩
    calc
      _ ≤ ∑' i, ((⨆ _ : (t i).Nonempty, ediam (t i) ^ d) + δ i) := tsum_le_tsum hcost
      _ ≤ r / 2 + r / 2 := by rw [tsum_add]; exact add_le_add hsum.le hδsum.le
      _ = r := ENNReal.add_halves _
  · intro h
    refine iSup₂_le fun r hr ↦ ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero ?_
    filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hr] with n hn
    obtain ⟨U, _, hcov, hdiam, hsum⟩ := h n
    refine iInf_le_of_le U (iInf_le_of_le hcov (iInf_le_of_le (fun i ↦ (hdiam i).trans hn.le) ?_))
    exact le_trans (tsum_le_tsum fun i ↦ iSup_le fun _ ↦ le_rfl) hsum

/-- Samples whose affine fiber in a compact set has zero Hausdorff measure form a Borel set. -/
theorem measurable_fiber_null {m k j : ℕ} {K : Set (Z k m)} (hK : IsCompact K) (hj : 1 ≤ j) :
    MeasurableSet {x : Sample k m | Measure.hausdorffMeasure (j : ℝ≥0) (fiber K x) = 0} := by
  have hd : 0 < ((j : ℝ≥0) : ℝ) := by exact_mod_cast (show 0 < j from hj)
  simp_rw [hausdorffMeasure_eq_zero_iff_open_covers hd]
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun n ↦ IsOpen.measurableSet (isOpen_iff_forall_mem_open.mpr ?_)
  rintro x ⟨U, hU, hx, hdiam, hsum⟩
  exact ⟨_, fun y hy ↦ ⟨U, hU, hy, hdiam, hsum⟩,
    isOpen_fiber_subset hK (isOpen_iUnion hU), hx⟩

end NullSections
