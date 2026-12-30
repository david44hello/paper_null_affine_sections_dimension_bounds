-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.CapProfile
public import NullSections.CapTranslate

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open CapIncrement CapSpectrum

namespace FlagShear.Plan
variable {d : ℕ} {H : ℝ}

def gainFactor (d l : ℕ) := (2:ℝ)^l * spectralConst d l

theorem gainFactor_pos (d l : ℕ) : 0 < gainFactor d l :=
  mul_pos (by positivity) (spectralConst_pos _ _)

theorem cutoffWeight_le_one (L : ℝ) (n i : ℕ) : cutoffWeight L n i ≤ 1 := min_le_left _ _

theorem cutoffWeight_summable {b : ℕ → ℝ} (hs : Summable b) (hb : ∀ i, 0 ≤ b i)
    (L : ℝ) (n : ℕ) : Summable (fun i ↦ cutoffWeight L n i * b i) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (cutoffWeight_nonneg _ _ _) (hb i))
    (fun i ↦ mul_le_of_le_one_left (hb i) (cutoffWeight_le_one _ _ _)) hs

theorem region_mono_scale {n : ℕ} (hn : 0 < n) {r : ℝ} {ξ : E d}
    (hx : ξ ∈ region d r (side n)) : (side (n-1))⁻¹ ≤ ‖ξ‖ := by
  have h : side (n-1) = 2 * side n := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [Nat.succ_sub_one, side, zpow_neg, zpow_natCast, pow_succ]
    field_simp
  rw [inv_le_iff_one_le_mul₀ (side_pos _),h]
  linarith [hx.1]

theorem one_increment (ν : Measure (E d)) [IsFiniteMeasure ν] (hH : 0 < H)
    (l i n : ℕ) (r : ℝ) :
    ‖projectedRestriction volume (region d r (side n))
      ((memLp_transform_increment ν hH l i).toLp (transform (increment ν l H i)))‖ ≤
      gainFactor d l * (cutoffWeight (l:ℝ) n i * lpNorm (dyadicBands ν i) 2 volume) := by
  let u := lpNorm (dyadicBands ν i) 2 volume
  have hu : 0 ≤ u := lpNorm_nonneg
  have hspec := spectral_bounds ν hH l i
  obtain ⟨h0,hf,hint,hb,hd⟩ := hspec
  have hbase := projectedRestriction_le hf (region d r (side n)) h0 hb
  have hL : 0 ≤ (l:ℝ) := Nat.cast_nonneg _
  have hcoeff := spectralConst_pos d l
  have htwo : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  by_cases ht : 1 ≤ (side n / side i)^(l:ℝ)
  · rw [cutoffWeight,min_eq_left ht,one_mul,gainFactor,mul_assoc]
    exact hbase.trans (le_mul_of_one_le_left h0 htwo)
  have hn : 0 < n := by
    by_contra! h
    have h1 : 1 ≤ side n / side i := by
      rw [one_le_div₀ (side_pos i),show n=0 by omega,show side 0=1 by simp [side]]
      exact side_le_one _
    exact ht (Real.one_le_rpow h1 hL)
  have hband : ∀ᵐ ξ ∂(volume : Measure (E d)).restrict (region d r (side n)),
      (side (n-1))⁻¹ ≤ ‖ξ‖ :=
    (ae_restrict_mem (region_measurable d r (side n))).mono fun _ ↦ region_mono_scale hn
  refine (projectedRestriction_le_of_weighted (ω := fun ξ ↦ ‖ξ‖) hf hL h0 hband hint hd).trans_eq ?_
  have he : side (n-1) = 2 * side n := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [Nat.succ_sub_one, side, zpow_neg, zpow_natCast, pow_succ]
    field_simp
  rw [cutoffWeight,min_eq_right (le_of_not_ge ht),he,mul_div_assoc,Real.rpow_natCast,
    Real.rpow_natCast,mul_pow,gainFactor]
  ring

theorem annulus_series (ν : Measure (E d)) [IsFiniteMeasure ν] (hH : 0 < H)
    (l n : ℕ) (r : ℝ) (g : E d → ℂ) (hg : MemLp g 2 volume)
    (hs : Summable (fun i ↦ lpNorm (dyadicBands ν i) 2 volume))
    (hsum : HasSum (fun i ↦ (memLp_transform_increment ν hH l i).toLp
      (transform (increment ν l H i))) (hg.toLp g)) :
    (∫⁻ ξ in region d r (side n), ENNReal.ofReal (‖g ξ‖ ^ 2)) ≤
      ENNReal.ofReal ((gainFactor d l *
        ∑' i, cutoffWeight (l:ℝ) n i * lpNorm (dyadicBands ν i) 2 volume)^2) := by
  let S := region d r (side n)
  have h := ((cutoffWeight_summable hs (fun _ ↦ lpNorm_nonneg) (l:ℝ) n).hasSum.mul_left
    (gainFactor d l))
  have hnorm := ((projectedRestriction volume S).hasSum hsum).norm_le_of_bounded h
    (fun i ↦ one_increment ν hH l i n r)
  rw [← ofReal_integral_eq_lintegral_ofReal hg.norm.integrable_sq.restrict
    (ae_of_all _ fun _ ↦ sq_nonneg _),← projectedRestriction_sq hg]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)

end FlagShear.Plan

end NullSections
