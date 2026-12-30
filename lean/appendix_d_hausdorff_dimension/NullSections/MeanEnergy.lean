-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Shading

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

namespace Shading

/-- Average the one-function estimate over the family, using the exponent gap
to absorb the energy term uniformly for all scales in `(0, 1]`. -/
theorem mean_of_energy {r κ β : ℝ} (hgap : β + 3 * κ ≤ r) {D : ℝ} (hD : 0 < D)
    (h : ∀ t M : ℝ, 0 < t → t ≤ 1 → 0 < M → ∀ f : E 3 → ℝ≥0∞, Measurable f →
      (∀ᵐ x ∂volume, f x ≤ ENNReal.ofReal M) →
      (∫⁻ v, Tube.maximal (Tube.cylinder t) f (slopeDir v) ∂matrixLaw 1 2 1) ≤
        ENNReal.ofReal (D * M * t ^ κ) +
        ENNReal.ofReal (D * t ^ (-β) / (M * (t ^ κ) ^ 2)) * ∫⁻ x, f x ^ 2 ∂volume) :
    Mean 2 r κ := by
  intro B U hB hU
  refine ⟨D * B * U + D / B, by positivity, ?_⟩
  intro Y _ μ hμ K M t hK hM ht ht1 F hF hbound henergy
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let A := B * (K * M)
  have hA : 0 < A := by unfold A; positivity
  let L := D * A * t ^ κ
  let Q := D * t ^ (-β) / (A * (t ^ κ) ^ 2)
  have hL : 0 ≤ L := by unfold L; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  calc
    _ ≤ ∫⁻ a, ENNReal.ofReal L + ENNReal.ofReal Q * (∫⁻ x, F a x ^ 2 ∂volume) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF, hbound] with a ha hb
      exact h t A ht ht1 hA (F a) ha hb
    _ ≤ ENNReal.ofReal (L * U + Q * (K * t ^ r)) := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_add (mul_nonneg hL hU) (by positivity),
        ENNReal.ofReal_mul hL, ENNReal.ofReal_mul hQ]
      exact add_le_add (mul_le_mul_of_nonneg_left hμ zero_le)
        (mul_le_mul_of_nonneg_left henergy zero_le)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [add_mul]
      refine add_le_add ?_ ?_
      · unfold L A
        exact le_of_eq (by ring)
      · have hpow : t ^ (r - β - 2 * κ) ≤ t ^ κ :=
          Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
        have hKM : 1 ≤ K * M := hK.trans (le_mul_of_one_le_right hK0.le hM)
        calc
          Q * (K * t ^ r) = D / B * (t ^ (r - β - 2 * κ) / M) := by
            unfold Q A
            rw [Real.rpow_sub ht, Real.rpow_sub ht, two_mul, Real.rpow_add ht,
              Real.rpow_neg ht.le]
            field_simp
          _ ≤ D / B * (K * M * t ^ κ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (div_le_self (by positivity) hM).trans
              (hpow.trans (le_mul_of_one_le_left (by positivity) hKM))

end Shading

end NullSections
