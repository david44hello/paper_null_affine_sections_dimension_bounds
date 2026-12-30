-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Transformed
public import NullSections.LabelBounds
public import NullSections.LabelReduction

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {s : ℝ}

/-- The only estimates used in addition to the change of variables are the
three exceptional mass bounds for the two numerators and the denominator. -/
def CellLosses (k m : ℕ) : Prop :=
  ∀ (N : ℝ≥0), 1 ≤ N → ∃ F : ℝ, 0 < F ∧
    ∀ {n d : ℕ} (L : Labels k m d) (P : Chart k m) (Q : Fin d → Chart k m)
      (B C η : ℝ), L.Fits P n C B → L.Controlled P n C B N →
      L.Transport P Q → L.Fibers P Q →
      P.joint (L.distortions P Q n η) ≤ ENNReal.ofReal (F * side n ^ η) * P.mass

theorem label_change_of_cell_losses (hs : 0 < s) (h : CellLosses k m) :
    LabelChange k m j s := by
  intro B M C η hB hM hC hη
  obtain ⟨N,hN,hbounds⟩ := Labels.exists_uniform_bounds k m hB
  obtain ⟨F,hF,hcell⟩ := h N hN
  let M' := max (M * (N:ℝ) ^ s) (M * (matrixLaw k m B univ).toReal)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnpos : 0 < (N:ℝ) := lt_of_lt_of_le zero_lt_one hN'
  have hM' : 0 < M' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨M', C+1, η/2, hM', by linarith, half_pos hη, ?_⟩
  filter_upwards [absorb_constant (C := (N:ℝ)) (show -(C+1) < -C by linarith),
    absorb_constant (C := F*M') (half_lt_self hη)] with n hn hn'
  intro P hP hξ hK d L hf
  have hl : L.Controlled P n C B N := by
    intro i hi
    exact ⟨hf.pos i, hbounds L hf hP i hi⟩
  obtain ⟨Q,ht,hf',hm⟩ := Labels.transformed_problems hP hξ hK hf hl
    hB hM hs hN hn (show M * (N:ℝ)^s ≤ M' from le_max_left _ _)
  have hmass : P.mass ≤ ENNReal.ofReal M' := (hP.mass_bound hM hξ).trans
    (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  refine ⟨Q,ht,hm,hmass,?_⟩
  refine (hcell L P Q B C η hf hl ht hf').trans ?_
  have hr := side_pos n
  refine le_trans (mul_le_mul_of_nonneg_left hmass zero_le) ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm]
  exact ENNReal.ofReal_le_ofReal hn'

end NullSections
