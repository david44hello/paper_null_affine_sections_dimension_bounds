-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Targets
public import NullSections.Bootstrap

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {s B M C : ℝ}

/-- Small individual problems can be paid for with the mass bound on the index. -/
def largeProblems (k m j : ℕ) (s B M C : ℝ) : ClassOf k m :=
  fun n P ↦ Moving j s B M C n P ∧ ENNReal.ofReal (side n ^ (C+1)) ≤ P.mass

/-- A relative estimate on all large problems implies the simultaneous weighted bound,
without a measurability assumption on the map of exceptional sets. -/
theorem weighted_from_large {D ε c : ℝ} (hc : 0 < c) (hM : 0 < M)
    (h : ∀ᶠ n in atTop, ∀ P, largeProblems k m j s B M C n P →
      P.joint (P.bad n D ε s) ≤ ENNReal.ofReal (side n ^ c) * P.mass) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      ∀ {ι : Type} [MeasurableSpace ι] (ρ : Measure ι) (P : ι → Chart k m),
      ρ univ ≤ ENNReal.ofReal (side n ^ (-C)) →
      (∀ i, Moving j s B M C n (P i)) →
      Measurable (fun i ↦ (P i).mass) →
      (∫⁻ i, (P i).mass ∂ρ) ≤ ENNReal.ofReal M →
      weighted ρ P (fun i ↦ (P i).bad n D ε s) ≤ ENNReal.ofReal (side n ^ a) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hc zero_lt_one)
  refine ⟨a,ha,?_⟩
  filter_upwards [h,absorb_constant (C := 2*M) (lt_min_iff.mp ha').1,
    absorb_constant (C := 2) (lt_min_iff.mp ha').2] with n hn hbig hsmall
  intro ι inst ρ P hρ hp hmeas hmass
  have hr := side_pos n
  have hsum : side n ^ c * M + side n ^ (C+1) * side n ^ (-C) ≤ side n ^ a := by
    rw [← Real.rpow_add hr, show C+1+-C = 1 by ring]
    nlinarith
  unfold weighted
  calc
    _ ≤ ∫⁻ i, ENNReal.ofReal (side n ^ c) * (P i).mass +
          ENNReal.ofReal (side n ^ (C+1)) ∂ρ := by
        apply lintegral_mono
        intro i
        by_cases hi : ENNReal.ofReal (side n ^ (C+1)) ≤ (P i).mass
        · exact (hn _ ⟨hp i,hi⟩).trans le_self_add
        exact (measure_mono (subset_univ _)).trans ((le_of_not_ge hi).trans le_add_self)
    _ ≤ ENNReal.ofReal (side n ^ c) * ENNReal.ofReal M +
          ENNReal.ofReal (side n ^ (C+1)) * ENNReal.ofReal (side n ^ (-C)) := by
        rw [lintegral_add_right (f := fun i : ι ↦ ENNReal.ofReal (side n ^ c) * (P i).mass) (g := fun _ : ι ↦ ENNReal.ofReal (side n ^ (C+1))) (μ := ρ) measurable_const,
          lintegral_const_mul _ hmeas, lintegral_const]
        gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsum

theorem uniform_from_large
    (h : ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
      RatioTail (largeProblems k m j s B M C) s) : UniformComparison k m j s := by
  intro B M C D ε hB hM hC hD hε
  obtain ⟨c,hc,hc'⟩ := h B M C hB hM hC D ε hD hε
  exact weighted_from_large hc hM hc'

/-- Large moving problems have the uniform bounds needed in the iteration. -/
theorem large_common (k m j : ℕ) (s B M C : ℝ) (hs : 0 ≤ s) (hM : 0 < M) :
    ∃ M' : ℝ, Common (largeProblems k m j s B M C) j s B M' := by
  let M' := max M ((matrixLaw k m B) univ).toReal
  have hm : M ≤ M' := le_max_left _ _
  refine ⟨M', hM.trans_le hm, hs, ?_, ?_⟩
  · intro n P hp
    have hv := hp.1.1
    refine ⟨hv.compact, hv.chart, hv.onK, ?_, ?_, hv.zero⟩
    · filter_upwards [hv.bounded] with A hA using hA.trans (ENNReal.ofReal_le_ofReal hm)
    filter_upwards [hv.growth] with A hA t ht ht' x
    exact (hA t ht ht' x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hm (by positivity)))
  · intro n P hp
    have hl : (P.ξ univ).toReal ≤ M' := by rw [hp.1.2.1]; exact le_max_right _ _
    exact (ENNReal.ofReal_toReal (measure_ne_top P.ξ univ)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hl)

end NullSections
