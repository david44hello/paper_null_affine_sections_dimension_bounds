-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Pairing

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-- The strict product bound survives both numerator comparisons. Strict division by
the original cell mass also covers zero mass, since the threshold is finite. -/
private theorem lt_charge_of_restored {k m : ℕ} (P Q : Chart k m) (l : ℕ)
    (p : Sample k m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : b * P.f l p < P.product l p)
    (hq : a * P.q l p ≤ Q.q l p) (ho : a * P.pOut l p ≤ Q.pOut l p) :
    ENNReal.ofReal (a ^ 2 * b) < charge P Q l p := by
  have hprod : a ^ 2 * b * P.f l p < Q.product l p := by
    calc
      _ = a ^ 2 * (b * P.f l p) := mul_assoc _ _ _
      _ < a ^ 2 * P.product l p := mul_lt_mul_of_pos_left hp (by positivity)
      _ = (a * P.q l p) * (a * P.pOut l p) := by rw [Chart.product, sq, mul_mul_mul_comm]
      _ ≤ Q.product l p :=
        mul_le_mul hq ho (mul_nonneg ha.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hf : P.σ p.1 (spatialCube l (spatialCell l p.2)) ≠ ∞ := measure_ne_top _ _
  have hf₀ : 0 ≤ P.f l p := ENNReal.toReal_nonneg
  rw [charge, ENNReal.lt_div_iff_mul_lt (.inr ENNReal.ofReal_ne_top) (.inl hf)]
  calc
    _ = ENNReal.ofReal (a ^ 2 * b * P.f l p) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ 2 * b), Chart.f, ENNReal.ofReal_toReal hf]
    _ < ENNReal.ofReal (Q.product l p) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hprod
    _ ≤ _ := by
      rw [Chart.product, Chart.q, Chart.pOut, ← ENNReal.toReal_mul]
      exact ENNReal.ofReal_toReal_le

private theorem ofReal_half_mul (x : ℝ) (y : ℝ≥0∞) :
    ENNReal.ofReal (x / 2) * y = ENNReal.ofReal x * y / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.mul_div_right_comm]

/-- At least half the cut mass retains both numerators and hence contributes
at least `a ^ 2 * b` per sample to the charge integral. -/
theorem lower_charge {k m : ℕ} (P : Chart k m) {S : Set (Sample k m)} (hS : MeasurableSet S)
    (l : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbS : ∀ p ∈ S, b * P.f l p < P.product l p)
    (hrestore : (P.cut S hS).joint {p | (P.cut S hS).q l p < a * P.q l p ∨
      (P.cut S hS).pOut l p < a * P.pOut l p} ≤ ENNReal.ofReal (2 * a) * P.mass)
    (hsize : ENNReal.ofReal (4 * a) * P.mass ≤ P.joint S) :
    ENNReal.ofReal (a ^ 2 * b / 2) * P.joint S ≤
      ∫⁻ p, charge P (P.cut S hS) l p ∂(P.cut S hS).joint := by
  let Q := P.cut S hS
  let G := {p | ENNReal.ofReal (a ^ 2 * b) ≤ charge P Q l p}
  have hjoint : Q.joint = P.joint.restrict S :=
    jointSpatialMeasure_restrictSpatialKernel P.ξ P.σ S hS
  have hmem : ∀ᵐ p ∂Q.joint, p ∈ S := by
    rw [hjoint]
    exact ae_restrict_mem hS
  have hbad : Q.joint Gᶜ ≤ P.joint S / 2 := by
    refine (le_trans (measure_mono_ae ?_) hrestore).trans ?_
    · filter_upwards [hmem] with p hp hnot
      refine or_iff_not_imp_left.mpr fun hq ↦ lt_of_not_ge fun ho ↦ ?_
      exact hnot (lt_charge_of_restored P Q l p ha hb (hbS p hp) (le_of_not_gt hq) ho).le
    · rw [show 2 * a = 4 * a / 2 by ring, ofReal_half_mul]
      exact ENNReal.div_le_div_right hsize 2
  have hgood : P.joint S / 2 ≤ Q.joint G := by
    rw [← ENNReal.sub_half (measure_ne_top P.joint S), tsub_le_iff_right]
    calc
      P.joint S = Q.joint univ := by rw [hjoint, Measure.restrict_apply_univ]
      _ ≤ Q.joint G + Q.joint Gᶜ := measure_univ_le_add_compl G
      _ ≤ _ := add_le_add le_rfl hbad
  have hmeas : Measurable (charge P Q l) := measurable_cell_charge l Q.avg Q.σ P.σ
  calc
    _ = ENNReal.ofReal (a ^ 2 * b) * (P.joint S / 2) := by rw [ofReal_half_mul, mul_div_assoc]
    _ ≤ ENNReal.ofReal (a ^ 2 * b) * Q.joint G := mul_le_mul' le_rfl hgood
    _ ≤ _ := mul_meas_ge_le_lintegral hmeas _

end NullSections
