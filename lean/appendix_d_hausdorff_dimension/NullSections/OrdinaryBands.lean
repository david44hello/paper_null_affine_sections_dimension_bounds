-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.CapModel
public import NullSections.GraphMiddle

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear.Plan
variable {k m q j : ℕ} {s z B D M H K U A : ℝ} {Q : Chart k m} {J l : ℕ}
  {a : Plan Q.ξ q}
attribute [local instance] matrixLaw_isFinite

def middleFactor (q m : ℕ) (M : ℝ) :=
  middleConst m M ((flagAnnulusConst q m).toReal + lowSquare m M)

theorem middleFactor_nonneg (q m : ℕ) (M : ℝ) : 0 ≤ middleFactor q m M :=
  middleConst_nonneg _ _ _

/-- The square before pairing. The addend at zero frequency absorbs the
mass bound instead of using a negative frequency weight at the origin. -/
theorem Profile.ordinary_square (h : Profile Q q D s K J) (hs : (m:ℝ)+q < s)
    (hfin : ∀ᵐ p ∂centerLaw k m q D, flagFourierSquare (flagLaw Q.avg p) ≠ ∞)
    (hH : 0 < H) (l n : ℕ) (z : ℝ) (ha : a.law ≤ boxLaw k m q D) (hD : 1 ≤ D)
    (hv : Q.Valid j s B M) (hM : 0 ≤ M) (hlaw : Q.ξ univ ≤ ENNReal.ofReal M)
    (hmass : Q.mass ≤ ENNReal.ofReal (M*M))
    (ho : ∀ᵐ t ∂a.law, output Q H (fullEnv Q q l) t univ ≤ Q.avg univ) :
    (∫⁻ t, ENNReal.ofReal (amplitudeSquare (output Q H (fullEnv Q q l) t) n) ∂a.law) ≤
      ENNReal.ofReal (((flagAnnulusConst q m).toReal + lowSquare m M) *
        (side n ^ ((q:ℝ)-0) * recordSquare Q q s K l J n + side n ^ (z-0-m))) := by
  have hL := lowSquare_nonneg m hM
  have hW := recordSquare_nonneg Q q s K l J n
  have ht := side_pos n
  rcases n.eq_zero_or_pos with rfl | hn
  · refine (zero_square hM hlaw hmass ho).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show side 0 = 1 by simp [side],Real.one_rpow,Real.one_rpow,one_mul]
    exact (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left hW))
  have hfinite := center_finite hv hM hs hH (fullEnv_nonneg Q l) D
  refine (output_square_le ha hD hfinite (measurable_fullEnv Q q l) hn).trans ?_
  have hh : annularSquare Q H D (fullEnv Q q l) n ≤ ENNReal.ofReal (recordSquare Q q s K l J n) :=
    h.cap_square hs hfin hH l n _
  refine (mul_le_mul_right hh _).trans ?_
  have he := ENNReal.ofReal_toReal (flagAnnulusConst_ne_top q m)
  rw [← he, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
    sub_zero, Real.rpow_natCast, mul_assoc, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul (le_add_of_nonneg_right hL)
    (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)

/-- Complete the bands from a bound on their fine expectation. No response
at a test point or comparison of masses is assumed in this step. -/
theorem Profile.ordinary_model {pL : ℕ} (h : Profile Q q D s K (pL * J))
    {z : ℝ} (p : DeepParams m q s z 0) (hpL : pL = p.L)
    (hp : 1 ≤ p.G * J)
    (hfin : ∀ᵐ w ∂centerLaw k m q D, flagFourierSquare (flagLaw Q.avg w) ≠ ∞)
    (ha : a.law ≤ boxLaw k m q D) (hD : 1 ≤ D) (hv : Q.Valid j s B M) (hM : 0 ≤ M)
    (hlaw : Q.ξ univ ≤ ENNReal.ofReal M) (hmass : Q.mass ≤ ENNReal.ofReal (M*M))
    (hU : 0 ≤ U) (hcenter : a.CenterBound D (ENNReal.ofReal U))
    (hg : MemLp (pull (src Q q)) 2 (jointLaw Q a))
    (hA : lpNorm (pull (src Q q)) 2 (jointLaw Q a) ≤ A)
    (l : ℕ) (V : ℝ) (hmid : middleFactor q m M ≤ V)
    (hloss : A * (Real.sqrt (M*U) * (CapIncrement.majorNormConst (m+q) l * K *
      dyadicPowerConst ((s-(m+(q:ℝ)))/2))) ≤ V)
    (hfine : ∀ n, 1 ≤ n →
      (∫⁻ w, ENNReal.ofReal (bandSize (output Q (side J ^ (-(m:ℝ)-3))
        (fullEnv Q q l) w.1) n) ∂samples Q a) ≤
      ENNReal.ofReal (V * (side J ^ (-(m:ℝ)-3) * side n ^ p.kappa))) :
    ∃ F : Resolution Q q, BandBounds F p M V J (recordSquare Q q s K l (p.L*J)) := by
  subst pL
  let H := side J ^ (-(m:ℝ)-3)
  let f := fullEnv Q q l
  let F := raw Q a H f
  have hs := p.dim_lt_s
  have hH : 0 < H := zero_lt_one.trans_le (one_le_deep_height _ _)
  obtain ⟨hmaj,henv⟩ := h.majorant hs hfin hv hM hU hcenter l
  have hw : F.Weak := hcenter.weak hv hM hs hH hmaj
  have hv0 : 0 ≤ V := (middleFactor_nonneg _ _ _).trans hmid
  have hf (n : ℕ) (hn : 1 ≤ n) :
      (∫ w, F.size w n ∂F.law) ≤ V * (H * side n ^ p.kappa) := by
    have ht := side_pos n
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hw.integrable_size n)
      (ae_of_all _ fun _ ↦ bandSize_nonneg _ _)]
    exact hfine n hn
  have hsum := hw.ae_summable (C := V*H) p.kappa_pos 1 (fun n hn ↦ by
    rw [mul_assoc]; exact hf n hn)
  refine ⟨F.completeBands,hw.represents hsum,?_,?_,?_⟩
  · have hh := hcenter.loss hv hM hs hH hg hmaj
    have heq : (∫ w, F.completeBands.lost w ∂F.completeBands.law) =
        ∫ w, (Q.avg univ).toReal - (clipped Q H f w.1 univ).toReal ∂samples Q a := by
      apply integral_congr_ae
      filter_upwards [hw.ae_source_mass] with w hw'
      change (F.source w univ).toReal - _ = _
      rw [hw']
      rfl
    rw [heq]
    exact hh.trans (div_le_div_of_nonneg_right ((mul_le_mul hA henv lpNorm_nonneg
      (lpNorm_nonneg.trans hA)).trans hloss) hH.le)
  · intro n _
    have he := h.ordinary_square hs hfin hH l n z ha hD hv hM hlaw hmass
      (hcenter.output_mass hv hM hs hH hmaj)
    have hn := recordSquare_nonneg Q q s K l (p.L*J) n
    refine (middle_of_square hv hM hmass hn (add_nonneg ENNReal.toReal_nonneg
      (lowSquare_nonneg _ hM)) hmaj.measurable (hcenter.output_finite hv hM hs hH hmaj)
      hw n J he).trans ?_
    have ht := side_pos n
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmid
      (middleWeight_nonneg _ _)) (by positivity)
  · intro n hn
    exact ⟨hw.integrable_size n,hf n (hp.trans hn)⟩
end FlagShear.Plan

end NullSections
