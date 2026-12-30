-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Frequencies

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

open ProbabilityTheory

/-- Joint measurability in the parameter and frequency. Cutting off at mass n
gives finite kernels that eventually agree with the given measure at each parameter. -/
private theorem measurable_magnitude {X : Type} [MeasurableSpace X] {m : ℕ}
    {μ : X → Measure (E m)} (hμ : Measurable μ) (hfin : ∀ x, IsFiniteMeasure (μ x)) :
    Measurable (fun p : X × E m => magnitude (μ p.1) p.2) := by
  classical
  let κ : Kernel (X × E m) (E m) := ⟨fun p => μ p.1, hμ.comp measurable_fst⟩
  let S (n : ℕ) := {p : X × E m | κ p univ ≤ n}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le (κ.measurable_coe MeasurableSet.univ) measurable_const
  let K (n : ℕ) : Kernel (X × E m) (E m) :=
    ⟨(S n).indicator κ, κ.measurable.indicator (hS n)⟩
  have (n : ℕ) : IsFiniteKernel (K n) := by
    refine ⟨n, ENNReal.natCast_lt_top n, fun p => ?_⟩
    change ((S n).indicator κ p) univ ≤ n
    by_cases hp : p ∈ S n
    · rw [indicator_of_mem hp]
      exact hp
    · rw [indicator_of_notMem hp]
      simp
  have hK (n : ℕ) : Measurable (fun p : X × E m => magnitude (K n p) p.2) := by
    have hc : Continuous (fun z : E m × E m =>
        Complex.exp (↑(inner ℝ z.2 ((2 * Real.pi) • z.1)) * Complex.I)) := by fun_prop
    have hp : Measurable (fun z : (X × E m) × E m => (z.1.2, z.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have hi := (hc.measurable.comp hp).stronglyMeasurable.integral_kernel_prod_right' (κ := K n)
    simp only [magnitude, charFun_apply]
    exact hi.measurable.norm.ennreal_ofReal
  refine measurable_of_tendsto_metrizable hK (tendsto_pi_nhds.mpr fun p => ?_)
  have := hfin p.1
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (measure_ne_top (μ p.1) univ)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with l hl
  have hp : p ∈ S l := hn.le.trans (Nat.cast_le.mpr hl)
  change magnitude (μ p.1) p.2 = magnitude ((S l).indicator κ p) p.2
  rw [indicator_of_mem hp]
  rfl

/-- The product of the two transforms, integrated over an annulus, is measurable in the matrix and
the frame. -/
theorem measurable_freq_product {k m q : ℕ} {P : Chart k m} {T : FlagLaws k m q}
    {hq : q ≤ k} (ht : Truncations P hq T) (finite : ∀ r A U, IsFiniteMeasure (T r A U))
    (M i : ℕ) :
    Measurable (fun t : Mat k m × Ortho k =>
      freqProduct ((T M t.1 t.2).map Prod.fst) (P.out t.1) i) := by
  have h₁ := measurable_magnitude
    ((Measure.measurable_map Prod.fst measurable_fst).comp (ht.measurable M))
    (fun t => by
      have := finite M t.1 t.2
      exact inferInstanceAs (IsFiniteMeasure ((T M t.1 t.2).map Prod.fst)))
  have h₂ := measurable_magnitude
    (P.out.measurable.comp (measurable_fst (β := Ortho k)))
    (fun t => inferInstanceAs (IsFiniteMeasure ((P.σ t.1).map (PA t.1))))
  exact (h₁.mul h₂).lintegral_prod_right' (ν := volume.restrict (shell m i))

end NullSections
