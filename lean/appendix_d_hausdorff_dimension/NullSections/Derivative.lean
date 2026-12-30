-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GridEstimate
public import NullSections.BoxTrace
public import NullSections.CollectBands
public import NullSections.JetTaylor

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace TraceInduction

variable {k m j d : ℕ} {R : ClassOf k m} {s B M θ z : ℝ}
    {r : DeepChain R z} {u : ℕ → ℝ}

/-- Use a strict exponent gap for each of the three derivative orders.
One gauge then suffices for every value, gradient and Hessian estimate
used in the two-point expansion. -/
theorem Setting.row_control (H : Setting R j s B M θ z) (hu : Window r d u)
    (L : List (Fin m)) (hL : (L.length:ℝ) + 1 < (z-θ)/2-m) : RowControl r u L := by
  obtain ⟨Y,hY,hs⟩ := H.radius r
  obtain ⟨β,hβ,hlt⟩ := exists_between
    (lt_min one_pos (sub_pos.mpr hL))
  obtain ⟨hβ₁,hgap⟩ := lt_min_iff.mp hlt
  have h0 : BoxGauge r u Y L (1 + β) :=
    H.box_bound hu hY hs L (by linarith)
  have h1 (l : Fin m) : BoxGauge r u Y (l :: L) β :=
    H.box_bound hu hY hs _ (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith)
  have h2 (t l : Fin m) : BoxGauge r u Y (t :: l :: L) (β-1) :=
    H.box_bound hu hY hs _ (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith)
  obtain ⟨G,hm,hG,hcontrol⟩ := H.collect_bands hs h0 h1 h2
  obtain ⟨C,hC,he⟩ := JetRows.expansion k m hβ hβ₁
  have hcost := ((Slow.const r.tendsto_level C).mul (hY.pow 2)).mul (hY.pow 2)
  refine ⟨G,_,β,hm,hG,hcost,hβ,?_⟩
  filter_upwards [hs,hcontrol] with i hi hc
  refine ⟨by positivity,?_⟩
  intro w x y A ha ha' hx hy hd
  have hw (p) (hp : G i w p ≤ A) :
      JetRows.Control (r.Q i) w.val L (u i) (Y i) (Y i ^ 2 * A) β p := by
    obtain ⟨h₀,h₁,h₂⟩ := hc w p A ha ha' hp
    exact ⟨h₀,h₁,h₂⟩
  have he' := he (r.valid H.common i) (weight_integrable _ w) (hu.pos i) hi.1
    (mul_nonneg (sq_nonneg _) (zero_le_one.trans ha)) hd (hw x hx) (hw y hy)
  rw [← mul_assoc (C * Y i ^ 2) (Y i ^ 2) A] at he'
  exact he'

/-- The trace induction is identical for the moving and singular laws.
Within the allowed order range, the preceding gain, the row expansion
and the localized estimates give the next coordinate derivative. -/
theorem derivativeStep (k m : ℕ) : DerivativeStep k m := by
  intro R j s B M θ z H r d _ _ hd u hu L a hL prev
  have horder : ((a :: L).length:ℝ) < (z-θ)/2-m := by
    refine lt_of_le_of_lt ?_ hd
    simp only [List.length_cons]
    exact_mod_cast Nat.succ_le_of_lt hL
  have hp : (L.length:ℝ) + 1 < (z-θ)/2-m := by simpa using horder
  exact gain_of_controls hu a L H horder (H.grid_control hu a L) (H.row_control hu L hp)
    (H.slow_trace hu _ horder) prev

end TraceInduction

end NullSections
