-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GraphEnergy

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlagShear.Plan

variable {k m q j : ℕ} {s B D M H θ z X W : ℝ} {Q : Chart k m}
  {a : Plan Q.ξ q} {f : Envelope k m q}

/-- A separate factor for the possible remainder in a singular square estimate. -/
def middleConst (m : ℕ) (M X : ℝ) := fourierBandDiffConst m 2 * √(X * (M*M) * (1+M))

theorem middleConst_nonneg (m : ℕ) (M X : ℝ) : 0 ≤ middleConst m M X :=
  mul_nonneg (fourierBandDiffConst_nonneg _ _) (Real.sqrt_nonneg _)

theorem middle_scalar {t N : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hn : N ≤ M) (hX : 0 ≤ X) (hW : 0 ≤ W) (q m : ℕ) (z θ : ℝ) :
    √(X * (t ^ ((q:ℝ)-θ) * W + t ^ (z-θ-m)) * (t ^ (-(m:ℝ)) * N * (M*M))) ≤
      √(X * (M*M) * (1+M)) *
        (√(t ^ ((q:ℝ)-θ) * W * (t ^ (-(m:ℝ)) * N)) + t ^ ((z-θ)/2-m)) := by
  let b := t ^ ((z-θ)/2-m)
  let A := t ^ ((q:ℝ)-θ) * W * (t ^ (-(m:ℝ)) * N)
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have he : t ^ (z-θ-m) * t ^ (-(m:ℝ)) = b^2 := by
    unfold b
    rw [← Real.rpow_add ht,← Real.rpow_mul_natCast ht.le]
    congr 1
    push_cast
    ring
  have h₁ : A + b^2 * N ≤ (1+M) * (√A + b)^2 := by
    have h₂ : A ≤ (√A + b)^2 := by nlinarith [Real.sq_sqrt ha,Real.sqrt_nonneg A]
    have h₃ : b^2 ≤ (√A + b)^2 := by nlinarith [Real.sqrt_nonneg A]
    rw [add_mul,one_mul,mul_comm (b^2)]
    exact add_le_add h₂ (mul_le_mul hn h₃ (sq_nonneg _) hM)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc (X * _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ X*(M*M)))
  unfold A
  rw [← he]
  exact le_of_eq (by ring)

/-- A uniform estimate on the absolute band pairing at a single frequency. -/
theorem middle_of_square (hv : Q.Valid j s B M) (hM : 0 ≤ M)
    (hmass : Q.mass ≤ ENNReal.ofReal (M*M)) (hW : 0 ≤ W) (hX : 0 ≤ X)
    (hf : Measurable (Function.uncurry f)) (hfin : ∀ᵐ t ∂a.law, IsFiniteMeasure (output Q H f t))
    (hw : (raw Q a H f).Weak) (n J : ℕ)
    (hsrc : (∫⁻ t, ENNReal.ofReal (amplitudeSquare (output Q H f t) n) ∂a.law) ≤
      ENNReal.ofReal (X * (side n ^ ((q:ℝ)-θ) * W + side n ^ (z-θ-m)))) :
    (∫ w, ‖(raw Q a H f).diff J w n‖ ∂(raw Q a H f).law) ≤
      middleConst m M X * middleWeight J n *
        (√(side n ^ ((q:ℝ)-θ) * W * (side n ^ (-(m:ℝ)) * Q.effectiveOutput M n)) +
          side n ^ ((z-θ)/2-m)) := by
  have ht := side_pos n
  have hg : Measurable (Function.uncurry (fun t ↦ dyadicBands (output Q H f t) n)) :=
    measurable_dyadicBands (measurable_output_charFun Q H hf) n
  have hh := test_average a hv hM hfin n J hg (measurable_amplitudeSquare Q H hf n)
    (by positivity : 0 ≤ X * (side n ^ ((q:ℝ)-θ) * W + side n ^ (z-θ-m)))
    (mul_self_nonneg M) hsrc hmass
  have hK := fourierBandDiffConst_nonneg m 2
  have hb := middleWeight_nonneg J n
  have hn := Q.effectiveOutput_nonneg hM n
  apply (ENNReal.ofReal_le_ofReal_iff (by unfold middleConst; positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (hw.integrable_diff J n).norm
    (ae_of_all _ fun _ ↦ norm_nonneg _)]
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left
    (middle_scalar ht hM hn (min_le_left _ _) hX hW q m z θ) (by positivity)).trans_eq ?_
  unfold middleConst
  ring

def lowSquare (m : ℕ) (M : ℝ) :=
  volume.real (Metric.closedBall (0 : E m) 2) * (M*M)^2 * M

theorem lowSquare_nonneg (m : ℕ) (hM : 0 ≤ M) : 0 ≤ lowSquare m M := by
  unfold lowSquare
  positivity

theorem zero_square (_hM : 0 ≤ M) (hlaw : Q.ξ univ ≤ ENNReal.ofReal M)
    (hmass : Q.mass ≤ ENNReal.ofReal (M*M))
    (ho : ∀ᵐ t ∂a.law, output Q H f t univ ≤ Q.avg univ) :
    (∫⁻ t, ENNReal.ofReal (amplitudeSquare (output Q H f t) 0) ∂a.law) ≤
      ENNReal.ofReal (lowSquare m M) := by
  rw [Q.mass_eq] at hmass
  refine (output_square_zero_le ho).trans ?_
  unfold lowSquare
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul measureReal_nonneg,Measure.real,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, ENNReal.ofReal_pow (mul_self_nonneg _)]
  exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left hmass 2) _) hlaw

end FlagShear.Plan

end NullSections
