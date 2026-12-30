-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.ChartExtension
public import NullSections.Claims
public import NullSections.Restoration
public import NullSections.Witness

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m j : ℕ} {s : ℝ}

/-- Proposition 4.1 in quotient form. A nonpositive denominator counts as a
failure at the comparison scale where it occurs. -/
def RatioComparison (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C D ε : ℝ, 0 < B → 0 < M → 1 ≤ C → 1 ≤ D → 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ {ι : Type} [MeasurableSpace ι] (ρ : Measure ι) (P : ι → Chart k m),
      ρ univ ≤ ENNReal.ofReal (side n ^ (-C)) →
      (∀ i, Moving j s B M C n (P i)) →
      Measurable (fun i ↦ (P i).mass) →
      (∫⁻ i, (P i).mass ∂ρ) ≤ ENNReal.ofReal M →
      weighted ρ P (fun i ↦ {p | ∃ l : ℕ, side n ^ D ≤ side l ∧
        (0 ≥ (P i).f l p ∨ side n ^ (-ε) * side l ^ s <
          ((P i).q l p * (P i).pOut l p) / (P i).f l p)}) ≤
        ENNReal.ofReal (side n ^ c)

private theorem mul_lt_of_ratio_failure {a b f : ℝ} (hf : 0 < f)
    (h : 0 ≥ f ∨ a < b / f) : a * f < b :=
  (lt_div_iff₀ hf).mp (h.resolve_left hf.not_ge)

/-- Positivity holds simultaneously at all possible witness scales, separately
for each index in the weighted integral. -/
theorem UniformComparison.ratio (h : UniformComparison k m j s) : RatioComparison k m j s := by
  intro B M C D ε hB hM hC hD hε
  obtain ⟨c, hc, hcomp⟩ := h B M C D ε hB hM hC hD hε
  refine ⟨c, hc, ?_⟩
  filter_upwards [hcomp] with n hn
  intro ι inst ρ P hρ hP hmeas hmass
  refine le_trans ?_ (hn ρ P hρ hP hmeas hmass)
  unfold weighted
  refine lintegral_mono fun i ↦ measure_mono_ae ?_
  filter_upwards [(P i).f_pos_ae_all] with p hp
  rintro ⟨l, hl, hfail⟩
  exact ⟨l, hl, mul_lt_of_ratio_failure (hp l) hfail⟩

/-- The exceptional set for the denominator is null under the original joint law. -/
theorem LabelEstimate.ratio (h : LabelEstimate k m j s) : RatioLabels k m j s := by
  intro B M C ε hB hM hC hε
  obtain ⟨c, hc, hlabels⟩ := h B M C ε hB hM hC hε
  refine ⟨c, hc, ?_⟩
  filter_upwards [hlabels] with n hn P hv hξ hK
  intro d L hfit
  obtain ⟨Q,hvQ,hξQ,hKQ,hjoint,hcell⟩ := Chart.extend_box hv hξ
  have hfitQ : L.Fits Q n C B := by
    rwa [Labels.Fits, hjoint]
  have hbound := hn Q hvQ hξQ (hKQ.symm ▸ hK) L hfitQ
  rw [hjoint] at hbound
  refine le_trans (measure_mono_ae ?_) hbound
  filter_upwards [P.f_pos_ae n, hcell] with p hp he hfail
  obtain ⟨hq,ho⟩ := he.2 L (L.label p) n
  simp only [Labels.failures, mem_ofPred_eq, Chart.product, hq, ho, (he.1 n).2.1]
  exact mul_lt_of_ratio_failure hp hfail

/-- Proposition 4.1 with explicit division by the individual spatial mass. -/
theorem moving_ratio (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (_hn : s < (m:ℝ)+k)
    (wave : Tube.WaveKakeya (m+1)) :
    RatioComparison k m j s :=
  (moving_comparison hm hj hjk hs _hn wave).ratio

/-- Corollary 4.2. Assume m ≥ 1, integer 1 ≤ j < k, m+j < s < m+k and
Corollary 9.1 of the wave preprint in dimension m+1. Under the chart and
partition bounds in RatioLabels with B,M,ε > 0 and C ≥ 1, only the numerator
masses are restricted to a label. The denominator uses the original measure. -/
theorem label_ratio (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hn : s < (m:ℝ)+k)
    (wave : Tube.WaveKakeya (m+1)) :
    RatioLabels k m j s :=
  (moving_labels hm hj hjk hs hn wave).ratio

/-- For compact K with dimH K ≤ m+2, m ≥ 1 and k ≥ 2, Corollary 9.1 of the
wave preprint in dimension m+1 gives the singleton-section bound m+1 for
almost every direction. -/
theorem singleton_sections (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hk : 1 < k) (hd : dimH K ≤ (m : ℝ≥0∞) + 2)
    (wave : Tube.WaveKakeya (m+1)) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH {x | sectionAt K V.1 x = {x}} ≤ (m : ℝ≥0∞) + 1 := by
  have h : PointEstimate (m := m) (k := k) K 1 := null_sections K hK hm le_rfl hk wave
  exact h.singleton_sections hd

end NullSections
