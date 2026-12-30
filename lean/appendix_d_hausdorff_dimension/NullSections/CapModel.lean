-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.CapApply
public import NullSections.SlowSequence

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear.Plan

open CapIncrement

variable {k m q j : ℕ} {B s D K M H U : ℝ} {Q : Chart k m} {J : ℕ}
  {a : Plan Q.ξ q}
attribute [local instance] matrixLaw_isFinite

theorem center_fourier_ae (hk : 1 ≤ k) (hd : 1 ≤ m+q) (hD : 0 < D)
    (hv : Q.Valid j s B M) (hM : 0 ≤ M) (hs : (m:ℝ)+q < s) :
    ∀ᵐ p ∂centerLaw k m q D, flagFourierSquare (flagLaw Q.avg p) ≠ ∞ := by
  obtain ⟨A,B,hA,hB,h⟩ := projectFlag_fourier hk hd hD
    (show ((m+q : ℕ) : ℝ) < s by push_cast; exact hs)
  have hh := h Q.avg _ (mul_nonneg hM ENNReal.toReal_nonneg) (hv.avg_growth hM)
  have hfin := ne_top_of_le_ne_top (by finiteness) hh
  exact (ae_lt_top (measurable_flagFourierSquare Q.avg) hfin).mono fun _ hx ↦ hx.ne

theorem measurable_env_norm (Q : Chart k m) (q l : ℕ) :
    Measurable (fun p ↦ eLpNorm (fullEnv Q q l p) 2 volume ^ 2) := by
  have he (p : Centers k m q) :
      eLpNorm (fullEnv Q q l p) 2 volume ^ 2 = ∫⁻ x, ‖fullEnv Q q l p x‖ₑ ^ 2 := by
    have hp : Measurable (fullEnv Q q l p) := by
      have h := (measurable_fullEnv Q q l).comp
        (show Measurable (fun z : Space m q ↦ (p,z)) from measurable_prodMk_left)
      dsimp only [Function.uncurry, Function.comp_def] at h
      exact h
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2) (by norm_num)
      hp.aestronglyMeasurable
    norm_num [ENNReal.rpow_two] at h
    exact h
  simp_rw [he]
  have h := ((measurable_fullEnv Q q l).eNorm.pow_const 2).lintegral_prod_right'
    (ν := (volume : Measure (Space m q)))
  dsimp only [Function.uncurry] at h
  exact h

theorem Profile.majorant (h : Profile Q q D s K J) (hs : (m:ℝ)+q < s)
    (hfin : ∀ᵐ p ∂centerLaw k m q D, flagFourierSquare (flagLaw Q.avg p) ≠ ∞)
    (hv : Q.Valid j s B M) (hM : 0 ≤ M) (hU : 0 ≤ U)
    (ha : a.CenterBound D (ENNReal.ofReal U)) (l : ℕ) :
    Majorant Q a (fullEnv Q q l) ∧
      lpNorm (pull (fullEnv Q q l)) 2 (jointLaw Q a) ≤
        Real.sqrt (M*U) * (majorNormConst (m+q) l * K * dyadicPowerConst ((s-(m+(q:ℝ)))/2)) := by
  let E₀ := majorNormConst (m+q) l * K * dyadicPowerConst ((s-(m+(q:ℝ)))/2)
  have hE : 0 ≤ E₀ := mul_nonneg (mul_nonneg (majorNormConst_pos _ _).le h.1)
    (dyadicPowerConst_pos (half_pos (sub_pos.mpr hs))).le
  have hm := measurable_fullEnv Q q l
  have hh : eLpNorm (pull (fullEnv Q q l)) 2 (jointLaw Q a) ^ 2 ≤
      ENNReal.ofReal ((Real.sqrt (M*U) * E₀)^2) := by
    rw [jointLaw, joint_square _ _ (measurable_pull hm), mul_pow, Real.sq_sqrt (mul_nonneg hM hU),
      ENNReal.ofReal_mul (mul_nonneg hM hU), ENNReal.ofReal_mul hM]
    exact (ha.sample_lintegral_le hv (measurable_env_norm Q q l)).trans
      (mul_le_mul_right (h.env_square hs l) _)
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  have hsq : MemLp (pull (fullEnv Q q l)) 2 (jointLaw Q a) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (lt_top_iff_ne_top.mpr
      ((ENNReal.pow_ne_top_iff.mp hne).resolve_right (by decide)))
  refine ⟨⟨hm,ha.ae (h.env_dominates hs hfin l),hsq⟩,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hE)
  rw [← toReal_eLpNorm,← ENNReal.toReal_pow]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hh

def recordSquare (Q : Chart k m) (q : ℕ) (s K : ℝ) (l J n : ℕ) :=
  (gainFactor (m+q) l * K * ∑' i, capTerm s (m+(q:ℝ)) l J Q.avgBallSup n i)^2

theorem recordSquare_nonneg (Q : Chart k m) (q : ℕ) (s K : ℝ) (l J n : ℕ) :
    0 ≤ recordSquare Q q s K l J n := sq_nonneg _

theorem recordSquare_root (Q : Chart k m) (q : ℕ) (s : ℝ) (hK : 0 ≤ K) (l J n : ℕ) :
    √(recordSquare Q q s K l J n) =
      gainFactor (m+q) l * K * ∑' i, capTerm s (m+(q:ℝ)) l J Q.avgBallSup n i :=
  Real.sqrt_sq (mul_nonneg (mul_nonneg (gainFactor_pos _ _).le hK)
    (tsum_nonneg (capTerm_nonneg _ _ _ _ _ _)))

theorem recordSquare_le (Q : Chart k m) (q : ℕ) (hK : 0 ≤ K) (hs : (m:ℝ)+q < s) (l J n : ℕ)
    (hl : (s-(m+(q:ℝ)))/2 < l) :
    recordSquare Q q s K l J n ≤
      projectedFactor s (m+(q:ℝ)) l ^ 2 * (gainFactor (m+q) l * K)^2 *
        side n ^ (s-(m+(q:ℝ))) :=
  projected_sq_le_of_cap hs hl (mul_nonneg (gainFactor_pos _ _).le hK)
    (recordSquare_root Q q s hK l J n).le

end FlagShear.Plan

end NullSections
