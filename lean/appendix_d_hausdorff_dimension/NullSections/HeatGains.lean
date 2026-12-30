-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Gains
public import NullSections.GeometricTaylor

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m : ℕ} {z α : ℝ} {R : ClassOf k m}

theorem HeatGains.gain_of_smooth (h : HeatGains R z α)
    (hsmooth : ∀ (P : Chart k m) (j : ℕ) (u : ℝ), 0 < u → ContDiffAt ℝ j P.heat u) :
    DeepGain R z α := by
  intro r
  let I := {j : Fin (k+m) // 2*(j.val:ℝ) < α}
  let u (a : I) (i : ℕ) :=
    KPlane.dop a.val.val (r.Q i).gaussian (r.level i) / side (r.level i) ^ (2*a.val.val)
  have hu (a : I) : PowerSmall r.level (u a) := by
    let j := a.val.val
    obtain ⟨c,hc,hc'⟩ := h r j a.val.isLt a.property
    obtain ⟨C,hC,hTaylor⟩ := geometric_taylor j
    refine ⟨c/2,half_pos hc,?_⟩
    filter_upwards [hc',r.tendsto_level.eventually (absorb_constant (C := C) (half_lt_self hc))]
      with i hi hcost
    have ht := side_pos (r.level i)
    have hs : ContDiffOn ℝ j (r.Q i).heat (Set.Ici (side (r.level i+j)^2)) := by
      intro x hx
      have hlow := side_pos (r.level i+j)
      exact (hsmooth _ j x (lt_of_lt_of_le (by positivity) (Set.mem_Ici.mp hx))).contDiffWithinAt
    have hbound := hTaylor (r.Q i).heat (r.level i) (side (r.level i)^c)
      (by positivity) hs hi
    have he : (fun n ↦ (r.Q i).heat (side n ^ 2)) = (r.Q i).gaussian :=
      funext (r.Q i).heat_eq
    rw [he] at hbound
    change |KPlane.dop j (r.Q i).gaussian (r.level i) / side (r.level i) ^ (2*j)| ≤ _
    rw [abs_div, abs_of_pos (pow_pos ht _), div_le_iff₀ (by positivity)]
    exact hbound.trans (mul_le_mul_of_nonneg_right hcost (by positivity))
  obtain ⟨c,hc,hall⟩ := finite_gain _ _ hu
  refine ⟨c,hc,?_⟩
  filter_upwards [hall] with i hi j hj hα
  have ht := side_pos (r.level i)
  have hji := hi ⟨⟨j,hj⟩,hα⟩
  change |KPlane.dop j (r.Q i).gaussian (r.level i) / side (r.level i) ^ (2*j)| ≤ _ at hji
  rwa [abs_div, abs_of_pos (pow_pos ht _), div_le_iff₀ (by positivity)] at hji

end NullSections
