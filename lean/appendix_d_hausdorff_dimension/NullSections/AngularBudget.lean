-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-- Choose the order of angular decay uniformly, then choose a scale for each `t`
that controls both terms of the singular estimate for all admissible `w` and `X`. -/
theorem angular_budget (m k : ℕ) {θ u : ℝ} (hθ : 0 < θ) (hu : (m : ℝ) * k - θ < u) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ δ : ℝ, 0 < δ ∧ N * δ ≤ 1 ∧ ∀ w X : ℝ, 0 ≤ w → 0 ≤ X →
       w ≤ c * t ^ (-((k + m : ℕ) : ℝ)) * X →
       a * δ ^ (u - (m : ℝ) * k) * (t ^ (-(m : ℝ)) * X * w) +
         b * w ^ 2 * δ ^ (2 * N) * t ^ (-((m : ℝ) + 2 * N)) ≤
       D * t ^ (-(m : ℝ) - θ) * X * w := by
  have hgap : (m : ℝ) * k - u < θ := by linarith only [hu]
  let L := (θ - ((m : ℝ) * k - u)) / θ
  have hL : 0 < L := div_pos (sub_pos.mpr hgap) hθ
  have hLθ : L * θ = θ - ((m : ℝ) * k - u) := div_mul_cancel₀ _ hθ.ne'
  have hfirst : (1 + L) * ((m : ℝ) * k - u) < θ := by
    linarith only [hLθ, mul_lt_mul_of_pos_left hgap hL]
  obtain ⟨N, hN⟩ := exists_nat_gt (((k + m : ℕ) : ℝ) / (2 * L))
  have hNpos : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have hsecond := (div_lt_iff₀ (show 0 < 2 * L by positivity)).mp hN
  refine ⟨N, Nat.succ_le_of_lt (by exact_mod_cast hNpos), ?_⟩
  intro a b c ha hb hc
  refine ⟨a / (N : ℝ) ^ (u - (m : ℝ) * k) + b * c / (N : ℝ) ^ (2 * N),
    by positivity, ?_⟩
  intro t ht ht1
  let δ := t ^ (1 + L) / (N : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_, ?_⟩
  · calc
      (N : ℝ) * δ = t ^ (1 + L) := by unfold δ; field_simp
      _ ≤ 1 := Real.rpow_le_one ht.le ht1 (by positivity)
  -- The same exponent comparison applies to both powers of the angular scale.
  have hscale (p q : ℝ) (hpq : -(m : ℝ) - θ ≤ (1 + L) * p + q) :
      δ ^ p * t ^ q ≤ t ^ (-(m : ℝ) - θ) / (N : ℝ) ^ p := by
    unfold δ
    rw [Real.div_rpow (by positivity) hNpos.le, ← Real.rpow_mul ht.le,
      div_mul_eq_mul_div, ← Real.rpow_add ht]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 hpq) (by positivity)
  have h₁ := hscale (u - (m : ℝ) * k) (-(m : ℝ)) (by linarith only [hfirst])
  have h₂ := hscale ((2 * N : ℕ) : ℝ)
    (-((k + m : ℕ) : ℝ) + -((m : ℝ) + 2 * N)) (by
      push_cast at hsecond ⊢
      linarith only [hsecond, hθ])
  rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_add ht] at h₂
  intro w X hw hX hwX
  calc
    _ ≤ a * δ ^ (u - (m : ℝ) * k) * (t ^ (-(m : ℝ)) * X * w) +
        b * (c * t ^ (-((k + m : ℕ) : ℝ)) * X * w) * δ ^ (2 * N) *
          t ^ (-((m : ℝ) + 2 * N)) := by
      rw [sq]
      gcongr
    _ = a * X * w * (δ ^ (u - (m : ℝ) * k) * t ^ (-(m : ℝ))) +
        b * c * X * w * (δ ^ (2 * N) *
          (t ^ (-((k + m : ℕ) : ℝ)) * t ^ (-((m : ℝ) + 2 * N)))) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by ring

end NullSections
