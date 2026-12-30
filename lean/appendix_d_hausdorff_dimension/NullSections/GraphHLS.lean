-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.KernelPieces
public import NullSections.SliceEnergy

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.FlagShear

open ProbabilityTheory

variable {k m q j : ℕ} {s θ B M : ℝ} {Q : Chart k m}

attribute [local instance] matrixLaw_isFinite

/-- Retain the parameter C and the fiber variable U after the shear. -/
def graphShear (w : (Mat k m × Mat q m) × Mat k q) : Params k m q :=
  (w.1.1 - w.1.2 * w.2, w.2, w.1.2)

theorem measurable_graphShear :
    Measurable (graphShear (k := k) (m := m) (q := q)) :=
  measurable_shift.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

/-! ### Recovering the fiber support and the direction marginal -/

private theorem measurable_tripleOrder :
    Measurable (fun w : Centers k m q × Mat q m ↦ (w.1.1, w.1.2, w.2)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

/-- A law carried by the half-unit U box has slices carried by that same box. -/
theorem graphShear_slice_mem {ν : Measure (Mat k m × Mat q m)} [IsFiniteMeasure ν]
    {κ : Kernel (Centers k m q) (Mat q m)} [IsSFiniteKernel κ]
    (hν : ν (matBox k m B ×ˢ matBox q m (1/2))ᶜ = 0)
    (he : (ν.prod (matrixLaw k q (1/2))).map graphShear =
      tripleLaw (centerLaw k m q (B+q)) κ) :
    ∀ᵐ t ∂centerLaw k m q (B+q), ∀ᵐ U ∂κ t, U ∈ matBox q m (1/2) := by
  have hbox : MeasurableSet (matBox q m (1/2)) :=
    (SliceEnergy.compact_matBox _ _ _).measurableSet
  have hU : ∀ᵐ x ∂ν, x.2 ∈ matBox q m (1/2) := by
    have h : ∀ᵐ x ∂ν, x ∈ matBox k m B ×ˢ matBox q m (1/2) := ae_iff.mpr hν
    exact h.mono fun _ hx ↦ hx.2
  have h : ∀ᵐ p ∂tripleLaw (centerLaw k m q (B+q)) κ, p.2.2 ∈ matBox q m (1/2) := by
    rw [← he]
    exact (ae_map_iff measurable_graphShear.aemeasurable
      (measurable_snd (measurable_snd hbox))).mpr (Measure.quasiMeasurePreserving_fst.ae hU)
  exact Measure.ae_ae_of_ae_compProd (p := fun w ↦ w.2 ∈ matBox q m (1/2))
    (ae_of_ae_map measurable_tripleOrder.aemeasurable h)

/-- The closed half-unit box also contains the topological support of almost
every slice, including slices of mass zero. -/
theorem graphShear_slice_support {ν : Measure (Mat k m × Mat q m)} [IsFiniteMeasure ν]
    {κ : Kernel (Centers k m q) (Mat q m)} [IsSFiniteKernel κ]
    (hν : ν (matBox k m B ×ˢ matBox q m (1/2))ᶜ = 0)
    (he : (ν.prod (matrixLaw k q (1/2))).map graphShear =
      tripleLaw (centerLaw k m q (B+q)) κ) :
    ∀ᵐ t ∂centerLaw k m q (B+q), (κ t).support ⊆ matBox q m (1/2) :=
  (graphShear_slice_mem hν he).mono fun _ ht ↦
    Measure.support_subset_of_isClosed (SliceEnergy.compact_matBox _ _ _).isClosed ht

/-- Adding U*C recovers A pointwise. Each auxiliary half-unit box has mass one. -/
theorem graphShear_direction (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] (q : ℕ) :
    (((ξ.prod (matrixLaw q m (1/2))).prod (matrixLaw k q (1/2))).map graphShear).map
      direction = ξ := by
  have he : direction ∘ (graphShear (k := k) (m := m) (q := q)) = Prod.fst ∘ Prod.fst := by
    funext w
    simp only [Function.comp_apply, direction, graphShear, sub_add_cancel]
  rw [Measure.map_map measurable_direction measurable_graphShear, he,
    ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    matrixLaw_univ]
  norm_num [Measure.map_fst_prod, matrixLaw_univ]

end NullSections.FlagShear
