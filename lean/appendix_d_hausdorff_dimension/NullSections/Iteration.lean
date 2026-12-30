-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Defs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


/-- A finite number of steps of size at least δ suffices before the endpoint b. -/
private theorem reach {A : ℝ → Prop} {a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (ha : A a)
    (step : ∀ x, a ≤ x → x < b → A x → ∃ y, min b (x+δ) ≤ y ∧ y ≤ b ∧ A y) :
    A b := by
  have run (n : ℕ) : ∃ y, min b (a + n * δ) ≤ y ∧ y ≤ b ∧ A y := by
    induction n with
    | zero => exact ⟨a, by simp, hab, ha⟩
    | succ n ih =>
      obtain ⟨x, hx, hxb, hAx⟩ := ih
      rcases hxb.eq_or_lt with rfl | hxb
      · exact ⟨x, min_le_left _ _, le_rfl, hAx⟩
      have hx' : a + n * δ ≤ x := (min_le_iff.mp hx).resolve_left (not_le.mpr hxb)
      obtain ⟨y, hy, hyb, hAy⟩ := step x
        (by nlinarith [show 0 ≤ (n:ℝ) by positivity]) hxb hAx
      refine ⟨y, le_trans (min_le_min le_rfl ?_) hy, hyb, hAy⟩
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  obtain ⟨y, hy, hyb, hAy⟩ := run n
  rw [min_eq_left (by linarith [(div_lt_iff₀ hδ).mp hn] : b ≤ a + n * δ)] at hy
  exact hyb.antisymm hy ▸ hAy

/-- The unsigned stage stops at s+m after a finite number of steps. -/
theorem unsigned_iteration {A : ℝ → Prop} {s m θ : ℝ}
    (hm : 0 ≤ m) (hs : m+θ < s) (initial : A s)
    (unsigned : ∀ x, s ≤ x → x < s+m → A x → A (s + min m ((x-θ)/2))) :
    A (s+m) := by
  refine reach (δ := (s-m-θ)/2) (by linarith) (by linarith) initial ?_
  intro x hx hb hA
  refine ⟨s + min m ((x-θ)/2), ?_, by linarith [min_le_left m ((x-θ)/2)],
    unsigned x hx hb hA⟩
  rw [← min_add_add_left]
  exact min_le_min le_rfl (by linarith)

/-- Iterate the unsigned gain, including its cap at s+m, then the signed gain.
The loss θ is charged once. The strict lower cutoff 2m+q is kept at every signed step. -/
theorem product_iteration {A : ℝ → Prop} {s m q θ : ℝ}
    (hm : 0 ≤ m) (hθ : θ < q) (hs : m+q < s)
    (initial : A s) (down : ∀ x y, x ≤ y → A y → A x)
    (unsigned : ∀ x, s ≤ x → x < s+m → A x → A (s + min m ((x-θ)/2)))
    (gain : ∀ x, s+m ≤ x → x < 2*s-θ → A x →
      ∀ z, 2*m+q < z → z < x → A (s + (z-θ)/2)) :
    ∀ b, b < 2*s-θ → A b := by
  have base := unsigned_iteration hm (show m+θ < s by linarith) initial unsigned
  intro b hb
  by_cases h : b ≤ s+m
  · exact down _ _ h base
  refine reach (δ := (2*s-θ-b)/4) (le_of_not_ge h) (by linarith) base ?_
  intro x hx hxb hA
  obtain ⟨z, hz, hzx⟩ := exists_between (show max (2*m+q) (x-(2*s-θ-b)/2) < x from
    max_lt (by linarith) (by linarith))
  obtain ⟨hz₁, hz₂⟩ := max_lt_iff.mp hz
  refine ⟨min b (x+(2*s-θ-b)/4), le_rfl, min_le_left _ _, ?_⟩
  exact down _ _ (le_trans (min_le_right _ _) (by linarith))
    (gain x hx (hxb.trans hb) hA z hz₁ hzx)

theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

theorem side_le_one (n : ℕ) : side n ≤ 1 := by
  unfold side
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem tendsto_side : Tendsto side atTop (𝓝 0) := by
  change Tendsto (fun n ↦ side n) atTop (𝓝 0)
  simpa [side, inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))

theorem side_power_small {a : ℝ} (ha : 0 < a) : Tendsto (fun n ↦ side n ^ a) atTop (𝓝 0) := by
  simpa [Real.zero_rpow ha.ne'] using tendsto_side.rpow_const (p := a) (Or.inr ha.le)

variable {k m : ℕ}

theorem Chart.Exponent.mono {P : Chart k m} {x y : ℝ} (h : P.Exponent y) (hxy : x ≤ y) :
    P.Exponent x := by
  filter_upwards [h] with p hp using fun z hz ↦ hp z (hz.trans_le hxy)

theorem Chart.exponent_limit (P : Chart k m) {x : ℝ} (h : ∀ y, y < x → P.Exponent y) :
    P.Exponent x := by
  have aux (y : ℚ) : ∀ᵐ p ∂P.joint, (y : ℝ) < x →
      ∀ᶠ n in atTop, P.product n p ≤ side n ^ (y : ℝ) := by
    by_cases hy : (y : ℝ) < x
    · obtain ⟨z, hyz, hzx⟩ := exists_between hy
      filter_upwards [h z hzx] with p hp using fun _ ↦ hp y hyz
    exact ae_of_all _ fun _ h' ↦ False.elim (hy h')
  filter_upwards [ae_all_iff.mpr aux] with p hp
  intro z hz
  obtain ⟨y, hzy, hyx⟩ := exists_rat_btwn hz
  filter_upwards [hp y hyx] with n hn
  exact hn.trans (Real.rpow_le_rpow_of_exponent_ge (side_pos n) (side_le_one n) hzy.le)

end NullSections
