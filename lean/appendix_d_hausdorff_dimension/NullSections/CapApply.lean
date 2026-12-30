-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SpectralAssembly
public import NullSections.CapLimit
public import NullSections.SimpleCap

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear.Plan

open CapIncrement CapSpectrum CapQuotient
variable {k m q : ℕ} {s D K H : ℝ} {Q : Chart k m} {J : ℕ}

def fullEnv (Q : Chart k m) (q l : ℕ) : Envelope k m q :=
  fun p x ↦ CapLimit.D (flagLaw Q.avg p) l (flagCoords x)

theorem fullEnv_nonneg (Q : Chart k m) (l : ℕ) (p : Centers k m q) (x : Space m q) :
    0 ≤ fullEnv Q q l p x := CapLimit.D_nonneg _ _ _

theorem measurable_fullEnv (Q : Chart k m) (q l : ℕ) :
    Measurable (Function.uncurry (fullEnv Q q l)) := by
  have h : Measurable (fun z : Centers k m q × E (m+q) ↦ CapLimit.D (flagLaw Q.avg z.1) l z.2) :=
    Measurable.tsum (measurable_major Q l)
  have h' : Measurable (fun z : Centers k m q × Space m q ↦ (z.1,flagCoords z.2)) :=
    measurable_fst.prodMk (continuous_flagCoords.measurable.comp measurable_snd)
  have hh := h.comp h'
  dsimp only [Function.comp_def,Function.uncurry,fullEnv] at hh ⊢
  exact hh

theorem cap_map (Q : Chart k m) (H : ℝ) (l : ℕ) (p : Centers k m q) :
    let ν := flagLaw Q.avg p
    (clippedCenter Q H (fullEnv Q q l) p).map flagCoords =
      volume.withDensity (fun x ↦ ENNReal.ofReal (cap H (flagDensityFin ν) (CapLimit.D ν l) x)) :=
  push_coords_density (m := m) (q := q)
    (measurable_cap H (measurable_flagDensityFin _) (CapLimit.measurable_D _ _))

/-- Integration over the intermediate projections gives one annular square
bound, uniformly in the height and in the outer radius. -/
theorem Profile.cap_square (h : Profile Q q D s K J) (hs : (m:ℝ)+q < s)
    (hfin : ∀ᵐ p ∂centerLaw k m q D, flagFourierSquare (flagLaw Q.avg p) ≠ ∞)
    (hH : 0 < H) (l n : ℕ) (r : ℝ) :
    (∫⁻ p, energyOn (region (m+q) r (side n))
        ((clippedCenter Q H (fullEnv Q q l) p).map flagCoords) ∂centerLaw k m q D) ≤
      ENNReal.ofReal ((gainFactor (m+q) l * K *
        ∑' i, capTerm s (m+(q:ℝ)) l J Q.avgBallSup n i)^2) := by
  apply h.integrated hs l n (gainFactor_pos (m+q) l).le
  filter_upwards [hfin,h.summable hs] with p hp hsum
  obtain ⟨he,hi,h₂⟩ := densityFin_good Q.avg p hp
  let ν := flagLaw Q.avg p
  let g := flagDensityFin ν
  have h0 : ∀ x, 0 ≤ g x := fun x ↦ ENNReal.toReal_nonneg
  have ht := CapLimit.hasSum_transform_increment ν l hH he (ae_of_all _ h0) hi h₂ hsum
  have hnn : ∀ x, 0 ≤ cap H g (CapLimit.D ν l) x :=
    fun x ↦ div_nonneg (h0 x) (denom_pos hH (CapLimit.D_nonneg _ _ _)).le
  have hz := CapTranslate.charFun_withDensity_eq_transform (measurable_cap H
    (measurable_flagDensityFin ν) (CapLimit.measurable_D ν l)) hnn
  rw [energyOn,cap_map,hz]
  exact annulus_series ν hH l n r _ (CapLimit.memLp_transform_limit ν l hH hi h₂) hsum ht

theorem Profile.env_dominates (h : Profile Q q D s K J) (hs : (m:ℝ)+q < s)
    (hfin : ∀ᵐ p ∂centerLaw k m q D, flagFourierSquare (flagLaw Q.avg p) ≠ ∞) (l : ℕ) :
    ∀ᵐ p ∂centerLaw k m q D, src Q q p ≤ᵐ[volume] fullEnv Q q l p := by
  filter_upwards [hfin,h.summable hs] with p hp hsum
  obtain ⟨he,_,h₂⟩ := densityFin_good Q.avg p hp
  let ν := flagLaw Q.avg p
  have h0 : 0 ≤ᵐ[volume] flagDensityFin ν := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  exact volume_flagCoords.quasiMeasurePreserving.ae
    (CapLimit.le_D_ae ν l he h0 h₂ hsum)

theorem Profile.env_square (h : Profile Q q D s K J) (hs : (m:ℝ)+q < s) (l : ℕ) :
    (∫⁻ p, eLpNorm (fullEnv Q q l p) 2 volume ^ 2 ∂centerLaw k m q D) ≤
      ENNReal.ofReal ((majorNormConst (m+q) l * K * dyadicPowerConst ((s-(m+(q:ℝ)))/2))^2) := by
  apply h.total hs (majorNormConst_pos (m+q) l).le
  filter_upwards [h.summable hs] with p hp
  let ν := flagLaw Q.avg p
  have hm := CapLimit.measurable_D ν l
  have h₂ := CapLimit.memLp_D ν l hp
  have he : eLpNorm (fullEnv Q q l p) 2 volume = eLpNorm (CapLimit.D ν l) 2 volume :=
    eLpNorm_comp_measurePreserving hm.aestronglyMeasurable volume_flagCoords
  have hl := CapLimit.lpNorm_D_le ν l hp
  have hb := ENNReal.ofReal_le_ofReal hl
  rw [← toReal_eLpNorm, ENNReal.ofReal_toReal h₂.eLpNorm_ne_top] at hb
  rw [he, ENNReal.ofReal_pow (mul_nonneg (majorNormConst_pos _ _).le
    (tsum_nonneg (fun _ ↦ bandNorm_nonneg _ _ _)))]
  exact pow_le_pow_left hb 2

end FlagShear.Plan

end NullSections
