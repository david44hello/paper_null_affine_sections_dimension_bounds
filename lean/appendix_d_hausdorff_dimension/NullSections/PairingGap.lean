-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Pairing

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m : ℕ}

/-- Multiplying the pairing bound by the factor in the positive charge estimate still
leaves a strict gap against the two restored numerators. -/
theorem pairing_gap {C ε a : ℝ} (hC : 0 < C) (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ l : ℕ, ∀ w : ℝ≥0∞, 0 < w → w ≠ ⊤ →
      ENNReal.ofReal (C * side l ^ m) *
        (ENNReal.ofReal (side n ^ (-(ε/4)) * side l ^ (a-m)) * w) <
      ENNReal.ofReal ((side n ^ (ε/8))^2 * (side n ^ (-ε) * side l ^ a) / 2) * w := by
  filter_upwards [absorb_constant (C := 4*C) (a := -(ε/4)) (b := -(3*ε/4))
    (by linarith)] with n hn l w hw hfin
  have hr := side_pos n
  have ht := side_pos l
  have h1 : C * side l ^ m * (side n ^ (-(ε/4)) * side l ^ (a-m)) =
      C * side n ^ (-(ε/4)) * side l ^ a := by
    have hpow : side l ^ m * side l ^ (a-m) = side l ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht, add_sub_cancel]
    calc
      _ = C * side n ^ (-(ε/4)) * (side l ^ m * side l ^ (a-m)) := by ring
      _ = _ := by rw [hpow]
  have h2 : (side n ^ (ε/8))^2 * (side n ^ (-ε) * side l ^ a) / 2 =
      side n ^ (-(3*ε/4)) * side l ^ a / 2 := by
    rw [sq, ← Real.rpow_add hr, ← mul_assoc, ← Real.rpow_add hr]
    ring_nf
  have hlt : C * side n ^ (-(ε/4)) * side l ^ a <
      side n ^ (-(3*ε/4)) * side l ^ a / 2 := by
    have hh : 0 < C * side n ^ (-(ε/4)) := by positivity
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h1, h2]
  by_contra! h
  have hr' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hr'
  exact (mul_lt_mul_of_pos_right hlt (ENNReal.toReal_pos hw.ne' hfin)).not_ge hr'

theorem Chart.charge_bound {B : ℝ} (hB : 0 < B) :
    ∃ (ψ : E m → ℝ) (C : ℝ), SmoothProbDensity m ψ ∧ (∀ v, ψ (-v) = ψ v) ∧ 0 < C ∧
    ∀ (P : Chart k m), P.ξ (matBox k m B)ᶜ = 0 →
    ∀ (S : Set (Sample k m)) (hS : MeasurableSet S) (l : ℕ),
    let Q := P.cut S hS
    (∫⁻ p, charge P Q l p ∂Q.joint) ≤ ENNReal.ofReal (C * side l ^ m) * pairing Q ψ l := by
  obtain ⟨ψ,C,hψ,hev,hC,hcmp⟩ := prodcharge (k := k) (m := m) hB
  refine ⟨ψ,C,hψ,hev,hC,?_⟩
  intro P hP S hS l Q
  have : IsFiniteMeasure (P.ξ.bind Q.σ) := inferInstanceAs (IsFiniteMeasure Q.avg)
  exact hcmp l P.ξ Q.σ P.σ hP (ae_of_all _ fun _ ↦ Measure.restrict_le_self)

theorem cross_mono {P : Chart k m} {S : Set (Sample k m)} {J : ℕ} {L L' z : ℝ}
    (h : Cross P S J L z) (hle : L ≤ L') : Cross P S J L' z := by
  intro x hx y hy i hi
  exact (h x hx y hy i hi).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (side_pos i).le _))

theorem Chart.bad_depth_mono (P : Chart k m) {D D' : ℝ} (h : D ≤ D') (n : ℕ) (ε a : ℝ) :
    P.bad n D ε a ⊆ P.bad n D' ε a := by
  rintro p ⟨l,hl,hbad⟩
  exact ⟨l,(Real.rpow_le_rpow_of_exponent_ge (side_pos n) (side_le_one n) h).trans hl,hbad⟩

end NullSections
