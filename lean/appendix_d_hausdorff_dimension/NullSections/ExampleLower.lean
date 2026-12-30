-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.ExampleDefs

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.Example

/-- A compact set crowded at every level forces packing dimension at least five
for every set containing it. -/
theorem five_le_packing {K S : Set Space} (hc : IsCompact K) (hne : K.Nonempty)
    (hs : K ⊆ S) (h : ∀ n, Crowded K n) : 5 ≤ packingDim S := by
  unfold packingDim
  refine le_iInf fun s ↦ le_iInf fun ⟨U, hU, hB⟩ ↦ ?_
  rw [ENNReal.ofNat_eq_coe_ofNat 5, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_ofNat]
  by_contra! hlt
  -- Baire gives a ball in the subtype K contained in one cover piece.
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have : Nonempty K := hne.to_subtype
  let V : ℕ → Set K := fun i ↦ Subtype.val ⁻¹' U i
  have hclosed : ∀ i, IsClosed (V i) :=
    fun i ↦ (hB i).1.isClosed.preimage continuous_subtypeVal
  have hcover : ⋃ i, V i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hU (hs x.property))
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨C, hC⟩ := (hB i).2
  -- Choose one level that fits the ball and beats both the exponent and the bound.
  have hrad : Tendsto localRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpow : Tendsto power atTop (𝓝 5) := by
    simpa only [sub_zero] using! hrad.const_sub 5
  obtain ⟨n, hnε, hns, hnC⟩ := ((hrad.eventually_lt_const hε).and
    ((hpow.eventually_const_lt hlt).and (eventually_gt_atTop C).natCast_atTop)).exists
  obtain ⟨r, d, f, hr, hr₁, hf, hsep, hlarge⟩ := h n x x.property
  have hmem : ∀ j, f j ∈ U i := by
    intro j
    apply hball (a := ⟨f j, (hf j).1⟩)
    exact (Metric.mem_ball.mp (hf j).2).trans hnε
  exact hnC.not_ge (calc
    (n : ℝ) ≤ (d : ℝ) * r ^ power n := hlarge.le
    _ ≤ (d : ℝ) * r ^ (s : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr₁ hns.le)
        (Nat.cast_nonneg d)
    _ ≤ C := hC r hr hr₁ d f hmem hsep)

end NullSections.Example
