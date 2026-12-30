-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GraphEnergy

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear.Plan

variable {k m q j : ℕ} {s B D M H : ℝ} {Q : Chart k m} {U : ℝ≥0∞}

theorem push_coords_density {g : E (m+q) → ℝ} (hg : Measurable g) :
    (volume.withDensity (fun x : Space m q ↦ ENNReal.ofReal (g (flagCoords x)))).map
      flagCoords = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  ext S hS
  rw [Measure.map_apply continuous_flagCoords.measurable hS, withDensity_apply _ hS,
    withDensity_apply _ (continuous_flagCoords.measurable hS)]
  exact volume_flagCoords.setLIntegral_comp_preimage hS hg.ennreal_ofReal

theorem simpleCap_map (Q : Chart k m) (H : ℝ) (p : Centers k m q) :
    (clippedCenter Q H (src Q q) p).map flagCoords = volume.withDensity
      (fun x ↦ ENNReal.ofReal (CapQuotient.cap H (flagDensityFin (flagLaw Q.avg p))
        (flagDensityFin (flagLaw Q.avg p)) x)) := by
  have hm := measurable_flagDensityFin (flagLaw Q.avg p)
  exact push_coords_density (m := m) (q := q) (CapQuotient.measurable_cap H hm hm)

theorem densityFin_good (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (p : Centers k m q) (h : flagFourierSquare (flagLaw μ p) ≠ ∞) :
    let g := flagDensityFin (flagLaw μ p)
    flagLaw μ p = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) ∧
      Integrable g ∧ MemLp g 2 := by
  intro g
  have hm := measurable_flagDensityFin (flagLaw μ p)
  obtain ⟨he,h₂,_⟩ := projectFlag_of_fourier μ p h
  have hν : flagLaw μ p = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    rw [flagLaw,he]
    exact push_coords_density (m := m) (q := q) hm
  refine ⟨hν,?_,?_⟩
  · apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).mp
    have hfin := measure_ne_top (flagLaw μ p) univ
    rw [hν,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at hfin
    exact hfin
  · have hh : MemLp g 2 ((volume : Measure (Space m q)).map flagCoords) :=
      (memLp_map_measure_iff hm.aestronglyMeasurable continuous_flagCoords.measurable.aemeasurable).mpr h₂
    rw [volume_flagCoords.map_eq] at hh
    exact hh

/-- The uniform Fourier mass and tail estimates on a class with common
Frostman and total mass bounds. -/
theorem uniform_tail (hk : 1 ≤ k) (hd : 1 ≤ m+q) (hD : 0 < D)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : ((m+q : ℕ) : ℝ)+2*δ < s)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ],
      μ univ ≤ ENNReal.ofReal M → AllScaleBallBound μ s M →
      (∀ᵐ p ∂centerLaw k m q D, flagFourierSquare (flagLaw μ p) ≠ ∞) ∧
      ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        (∫⁻ p, ENNReal.ofReal t * flagFourierSquare (flagLaw μ p) + flagFourierTail (flagLaw μ p) t
          ∂centerLaw k m q D) ≤ K * ENNReal.ofReal (t ^ δ) := by
  obtain ⟨A,B,hA,hB,hfull⟩ := projectFlag_fourier hk hd hD
    (show ((m+q : ℕ) : ℝ) < s by linarith)
  obtain ⟨L,hL,htail⟩ := projectFlag_tail hk hd hD hδ hs
  let T := ENNReal.ofReal M
  have hT : T ≠ ∞ := ENNReal.ofReal_ne_top
  let C := A * T^2 + B*T*T
  have hC : C ≠ ∞ := by unfold C; finiteness
  refine ⟨C + L*T*T, by finiteness,?_⟩
  intro μ _ hm hg
  have hh : (∫⁻ p, flagFourierSquare (flagLaw μ p) ∂centerLaw k m q D) ≤ C :=
    (hfull μ M hM hg).trans (add_le_add (mul_le_mul_right (pow_le_pow_left hm 2) _)
      (mul_le_mul_right hm _))
  have hf := ae_lt_top (measurable_flagFourierSquare μ) (ne_top_of_le_ne_top hC hh)
  refine ⟨hf.mono fun p hp ↦ hp.ne,?_⟩
  intro t ht ht1
  have htδ : ENNReal.ofReal t ≤ ENNReal.ofReal (t^δ) :=
    ENNReal.ofReal_le_ofReal (by simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1 hδ')
  have hmeas : Measurable (fun p : Centers k m q ↦ ENNReal.ofReal t * flagFourierSquare (flagLaw μ p)) :=
    measurable_const.mul (measurable_flagFourierSquare μ)
  rw [lintegral_add_left hmeas,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,add_mul]
  apply add_le_add
  · rw [mul_comm C]; exact mul_le_mul' htδ hh
  exact (htail μ M hM hg ht ht1).trans (mul_le_mul_left (mul_le_mul_right hm _) _)

end FlagShear.Plan

end NullSections
