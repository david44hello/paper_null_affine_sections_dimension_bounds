-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Vanishing at the tests in product coordinates -/

variable {m q : ℕ} {K : Set (E m × E q)} {x : E m} {M : ℝ}

/-- An open set containing one fiber of a compact set contains all nearby fibers. -/
private theorem eventually_fiber_subset (hK : IsCompact K) {U : Set (E q)}
    (hU : IsOpen U) (hsub : {v | (x, v) ∈ K} ⊆ U) :
    ∀ᶠ y in 𝓝 x, ∀ v, (y, v) ∈ K → v ∈ U := by
  have hc : IsClosed (Prod.fst '' (K ∩ Prod.snd ⁻¹' Uᶜ)) :=
    ((hK.inter_right (hU.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have hx : x ∉ Prod.fst '' (K ∩ Prod.snd ⁻¹' Uᶜ) := by
    rintro ⟨⟨y, v⟩, ⟨hp, hv⟩, rfl⟩
    exact hv (hsub hp)
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy v hp
  by_contra hv
  exact hy ⟨(y, v), ⟨hp, hv⟩, rfl⟩

/-- A continuous density of the first projection is bounded pointwise by the
volume of the corresponding fiber of `K` times the bound on the source density. -/
theorem projectionDensity_le_mul_volume_fiber (hK : IsCompact K)
    {ν : Measure (E m × E q)} (hν : ν ≤ ENNReal.ofReal M • (volume.prod volume).restrict K)
    {ρ : E m → ℝ≥0} (hρ : Continuous ρ)
    (hproj : ν.map Prod.fst = volume.withDensity (fun y ↦ (ρ y : ℝ≥0∞))) (x : E m) :
    (ρ x : ℝ≥0∞) ≤ ENNReal.ofReal M * volume {v | (x, v) ∈ K} := by
  -- A strict violation persists after enlarging the fiber to an open set.
  apply le_of_not_gt
  intro hlt
  let μ : Measure (E q) := ENNReal.ofReal M • volume
  have : μ.OuterRegular := Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  obtain ⟨U, hsub, hU, hsmall⟩ := Set.exists_isOpen_lt_of_lt (μ := μ)
    {v | (x, v) ∈ K} (ρ x : ℝ≥0∞) hlt
  obtain ⟨c, hc, hcx⟩ := exists_between hsmall
  have hlow : ∀ᶠ y in 𝓝 x, c < (ρ y : ℝ≥0∞) :=
    (isOpen_lt continuous_const (ENNReal.continuous_coe.comp hρ)).mem_nhds hcx
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hlow.and (eventually_fiber_subset hK hU hsub))
  let B := Metric.closedBall x r
  have hB : MeasurableSet B := measurableSet_closedBall
  have hrect : Prod.fst ⁻¹' B ∩ K ⊆ B ×ˢ U :=
    fun p hp ↦ ⟨hp.1, (hball hp.1).2 p.2 hp.2⟩
  -- Compare both bounds on the same ball, whose volume is positive and finite.
  apply (ENNReal.mul_lt_mul_left (Metric.measure_closedBall_pos volume x hr).ne'
    measure_closedBall_lt_top.ne hc).not_ge
  calc
    c * volume B = ∫⁻ _ in B, c := (setLIntegral_const B c).symm
    _ ≤ ∫⁻ y in B, (ρ y : ℝ≥0∞) := setLIntegral_mono' hB fun y hy ↦ (hball hy).1.le
    _ = ν (Prod.fst ⁻¹' B) := by
      rw [← withDensity_apply _ hB, ← hproj, Measure.map_apply measurable_fst hB]
    _ ≤ (ENNReal.ofReal M • (volume.prod volume).restrict K) (Prod.fst ⁻¹' B) := hν _
    _ ≤ ENNReal.ofReal M * (volume.prod volume) (B ×ˢ U) := by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_fst hB)]
      exact mul_le_mul_of_nonneg_left (measure_mono hrect) zero_le
    _ = μ U * volume B := by
      rw [Measure.prod_prod, mul_comm (volume B), ← mul_assoc]
      rfl

/-- Vanishing at a null fiber for any measure dominated by bounded volume on `K`. -/
theorem vanishing_at_tests_of_le (hK : IsCompact K)
    {ν : Measure (E m × E q)} (hν : ν ≤ ENNReal.ofReal M • (volume.prod volume).restrict K)
    {ρ : E m → ℝ≥0} (hρ : Continuous ρ)
    (hproj : ν.map Prod.fst = volume.withDensity (fun y ↦ (ρ y : ℝ≥0∞)))
    (hfiber : volume {v | (x, v) ∈ K} = 0) : ρ x = 0 := by
  have hle := projectionDensity_le_mul_volume_fiber hK hν hρ hproj x
  simpa only [hfiber, mul_zero, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] using hle

/-- Vanishing at the tests for the projection of weighted product volume.
The weight is expressed using `ofReal`, so only its upper bound and support are needed. -/
theorem vanishing_at_tests (hK : IsCompact K) {h : E m × E q → ℝ}
    (hM : ∀ p, h p ≤ M) (hsupp : Function.support h ⊆ K)
    {ρ : E m → ℝ≥0} (hρ : Continuous ρ)
    (hproj : ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (h p))).map Prod.fst =
      volume.withDensity (fun y ↦ (ρ y : ℝ≥0∞)))
    (hfiber : volume {v | (x, v) ∈ K} = 0) : ρ x = 0 := by
  refine vanishing_at_tests_of_le (M := M) hK ?_ hρ hproj hfiber
  rw [← withDensity_const, ← withDensity_indicator hK.measurableSet]
  refine withDensity_mono (ae_of_all _ fun p ↦ ?_)
  by_cases hp : p ∈ K
  · rw [Set.indicator_of_mem hp]
    exact ENNReal.ofReal_le_ofReal (hM p)
  · have hz : h p = 0 := Function.notMem_support.mp fun hg ↦ hp (hsupp hg)
    simp [Set.indicator_of_notMem hp, hz]

end NullSections
