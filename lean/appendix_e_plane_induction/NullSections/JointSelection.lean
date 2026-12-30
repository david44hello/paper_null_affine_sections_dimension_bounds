-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Universal
public import NullSections.AnalyticEvent
public import NullSections.GraphTransport

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory

variable {m k j : ℕ} {K : Set (E (m+k))} {s C B : ℝ}

local instance : BorelSpace (Mat k m) := inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

/-- Select a probability kernel for any finite nonzero direction measure
carried by the projection of the Borel relation of witnesses. -/
theorem select_kernel (hK : IsCompact K) (hj : 1 ≤ j)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) (hs : 0 < s) (hC : 1 ≤ C)
    (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] (hξ : 0 < ξ univ)
    (hgood : ∀ᵐ A ∂ξ, ∃ μ, WitnessAt K j Q s C A μ) :
    ∃ τ : Kernel (Mat k m) (E (m+k)), IsFiniteKernel τ ∧
      ∀ᵐ A ∂ξ, IsProbabilityMeasure (τ A) ∧ AllScaleBallBound (τ A) s C ∧
      ∀ᵐ x ∂τ A, x ∈ nullSet K j (rotate Q (graphSubspace A)) := by
  let P := {μ : ProbabilityMeasure (E (m+k)) | (μ : Measure (E (m+k))) Kᶜ = 0}
  have : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_probabilities_on hK)
  let : MetricSpace P := TopologicalSpace.metrizableSpaceMetric P
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  have : PolishSpace (Mat k m) := by
    change PolishSpace (Fin m → Fin k → ℝ)
    infer_instance
  have hval : Measurable (fun μ : P ↦ μ.val) :=
    measurable_probability_of_continuous continuous_subtypeVal
  let R := {p : Mat k m × P | WitnessAt K j Q s C p.1 p.2.val}
  have hR : MeasurableSet R :=
    (measurable_fst.prodMk (hval.comp measurable_snd)) (measurableSet_witnessAt hK hj Q hs hC)
  have hpr : ∀ᵐ A ∂ξ, A ∈ Prod.fst '' R := by
    filter_upwards [hgood] with A hA
    obtain ⟨μ,hμ⟩ := hA
    have hmem : μ ∈ P := ae_iff.mp (hμ.2.mono fun _ hx ↦ hx.1)
    exact ⟨(A,⟨μ,hmem⟩),hμ,rfl⟩
  haveI : NeZero ξ := ⟨fun h ↦ hξ.ne' (by rw [h,Measure.coe_zero,Pi.zero_apply])⟩
  obtain ⟨_, p,hp,_⟩ := hpr.exists
  haveI : Nonempty P := ⟨p.2⟩
  obtain ⟨φ,hφ,hselect⟩ := jankov_von_neumann R hR.analyticSet ⟨p,hp⟩
  obtain ⟨ψ,N,hψ,_,hN,heq⟩ := exists_borel_eq_ae_of_analyticallyMeasurable ξ hφ
  let τ : Kernel (Mat k m) (E (m+k)) := ⟨fun A ↦ ((ψ A).val : Measure (E (m+k))),
    measurable_subtypeVal.comp (hval.comp hψ)⟩
  have ht (A) : IsProbabilityMeasure (τ A) := (ψ A).val.prop
  refine ⟨τ, ⟨1, ENNReal.one_lt_top, fun A ↦ (ht A).measure_univ.le⟩,?_⟩
  have hne : ∀ᵐ A ∂ξ, A ∉ N := ae_iff.mpr (by simpa using hN)
  filter_upwards [hpr,hne] with A hA hA'
  refine ⟨ht A,?_⟩
  change WitnessAt K j Q s C A (ψ A).val
  rw [heq A hA']
  exact hselect A hA

/-- If almost every matrix of a direction law lies in the box and has a witness with common
constants, there is a valid chart of positive mass with this direction law. -/
theorem select_chart (hK : IsCompact K) (hj : 1 ≤ j)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) (hs : 0 < s) (hC : 1 ≤ C) (hB : 0 < B)
    (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] (hξ : 0 < ξ univ)
    (hgood : ∀ᵐ A ∂ξ, A ∈ matBox k m B ∧ ∃ μ, WitnessAt K j Q s C A μ) :
    ∃ P : Chart k m, ∃ M : ℝ, P.ξ = ξ ∧ Selected K j s B M P := by
  obtain ⟨τ,hτ,h⟩ := select_kernel hK hj Q hs hC ξ hξ (hgood.mono fun _ h ↦ h.2)
  exact selected_of_graph_kernel hK hj hs hB Q ξ (ae_iff.mp (hgood.mono fun _ h ↦ h.1)) hξ τ h

end NullSections
