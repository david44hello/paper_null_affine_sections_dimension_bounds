-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Derivative
public import NullSections.Shading

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open TraceInduction

variable {k m j : ℕ} {s z ε : ℝ}

/-- Once the small convolution estimate holds, higher orders for the
ordinary law require no further maximal estimate. -/
theorem MatrixZero.full_gain (zero : MatrixZero k m j s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hs : 0 ≤ s) : MatrixGain k m j s := by
  intro B M C hB hM hC z hlo _
  have hzero := zero B M C hB hM hC z hlo
  rcases le_or_gt (z/2-m) 2 with hα|hα
  · exact hzero.gain hα
  obtain ⟨N,hc⟩ := large_common k m j s B M C hs hM
  have h : Setting (largeProblems k m j s B M C) j s B N 0 z := by
    refine ⟨hk,hm,hB,le_rfl,hc,hlo,by simpa using hα,?_,DeepChain.large_support⟩
    refine ⟨2^(m*k),by positivity,fun n P hp ↦ ?_⟩
    rw [hp.1.2.1,sub_zero]
    exact SliceEnergy.matrixLaw_ball_bound _ _ _
  apply gain_of_zero_and_orders hzero
  simpa only [sub_zero] using (derivativeStep k m h).positive hzero

/-- In the ordinary argument the first moment can decay with any fixed
positive power. Choose the depth after that power is known. -/
theorem params_of_power (hs : (m:ℝ)+j < s) (hj : 1 ≤ j)
    (hz : s+m ≤ z) (hε : 0 < ε) :
    ∃ p : DeepParams m j s z 0, p.kappa ≤ ε := by
  let a := (s - ((m:ℝ)+1)) / 2
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have ha : 0 < a := by unfold a; linarith
  have hgap : 0 < s - ((m:ℝ)+1) - a - (1 + ε) * 0 := by unfold a; linarith
  let κ := singularKappa s (m + 1) a ε 0
  have hκ : 0 < κ := singularKappa_pos (by positivity) hε hgap
  let d := (m:ℝ) + j
  obtain ⟨G,hG⟩ := exists_nat_gt (max 2 (((m:ℝ) + 6) / κ))
  obtain ⟨hG₂,hfine⟩ := max_lt_iff.mp hG
  obtain ⟨L,hL⟩ := exists_nat_gt (max (G:ℝ) (G * (z - d) / (s - d)))
  obtain ⟨hGL,hmatch⟩ := max_lt_iff.mp hL
  exact ⟨⟨ε,a,G,L,by linarith, hε, ha, hgap,
    by exact_mod_cast hG₂, by exact_mod_cast hGL, (div_lt_iff₀ hκ).mp hfine,
    (div_lt_iff₀ (sub_pos.mpr hs)).mp hmatch, hs, by linarith⟩,min_le_right _ _⟩

end NullSections
