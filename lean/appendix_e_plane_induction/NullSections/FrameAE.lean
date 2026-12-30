-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Transport
public import NullSections.Hypotheses

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- A measurable event holding almost surely at each fixed frame holds on the joint draw. -/
theorem draws_ae {k m : ℕ} (P : Chart k m) (S : Set (Draw k m)) (hS : MeasurableSet S)
    (h : ∀ U : Ortho k, ∀ᵐ x ∂P.joint, (x, U) ∈ S) : ∀ᵐ ω ∂draws P, ω ∈ S := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun ω : Draw k m ↦ ω ∈ S) hS).mpr
  exact (Measure.ae_ae_comm (μ := P.joint) (ν := frameLaw k)
    (p := fun x U ↦ (x, U) ∈ S) hS).mpr (ae_of_all _ h)

/-- An event that holds almost surely after an independent refinement of the retained
coordinates already holds almost surely for the original draw. -/
theorem frame_ae {k m l : ℕ} (P : Chart k m) (hl : l ≤ k) (he : Measurable (extendOrtho hl))
    (hr : ∀ W : Ortho k, MeasurePreserving (fun U : Ortho k ↦ U * W) (frameLaw k) (frameLaw k))
    (S : Set (Draw k m)) (hS : MeasurableSet S)
    (h : ∀ᵐ ω ∂draws P, ∀ᵐ V ∂frameLaw l, (ω.1, ω.2 * extendOrtho hl V) ∈ S) :
    ∀ᵐ ω ∂draws P, ω ∈ S := by
  have : SecondCountableTopology (Ortho k) :=
    inferInstanceAs (SecondCountableTopology {M : Fin k → Fin k → ℝ | Matrix.of M ∈ Ortho k})
  have hm : Measurable (fun p : Draw k m × Ortho l ↦
      (p.1.1, p.1.2 * extendOrtho hl p.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.mul (he.comp measurable_snd))
  -- Fix one refinement that works for almost every original draw.
  obtain ⟨V, hV⟩ := ((Measure.ae_ae_comm (μ := draws P) (ν := frameLaw l)
    (p := fun ω V ↦ (ω.1, ω.2 * extendOrtho hl V) ∈ S) (hm hS)).mp h).exists
  have hrot : MeasurePreserving (fun ω : Draw k m ↦ (ω.1, ω.2 * extendOrtho hl V))
      (draws P) (draws P) :=
    (MeasurePreserving.id P.joint).prod (hr (extendOrtho hl V))
  rw [← hrot.map_eq]
  exact (ae_map_iff hrot.measurable.aemeasurable hS).mpr hV

end NullSections
