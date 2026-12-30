-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MinorCount
public import NullSections.Heat

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.ShiftedVolume

open MinorCount

/-! ### From box means in sheared coordinates to a trace bound

The output constraint is coordinatewise. Swapping the integrals counts the
mass of the centers whose boxes contain the integration point. Only the
matrix coordinates need to be localized, since output volume is invariant
under translation on each fiber. The estimates hold for all real output
radii and arbitrary nonnegative extended-valued functions `g` because the
comparison on `S` uses only measurability of `S`.
-/

variable {k m : ℕ} {S : Set (Tests k m)} {B H t : ℝ} {D : ℝ≥0∞}
  {f g F : Tests k m → ℝ≥0∞}

/-- Closed coordinate box in the (matrix, output) variables. -/
def box (a : Tests k m) (H t : ℝ) : Set (Tests k m) :=
  {q | (∀ i l, |q.1 i l - a.1 i l| ≤ H) ∧ (∀ i, |q.2 i - a.2 i| ≤ t)}

theorem mem_box_comm (q a : Tests k m) (H t : ℝ) :
    q ∈ box a H t ↔ a ∈ box q H t := by
  simp only [box, mem_ofPred_eq]
  exact and_congr (forall_congr' fun i ↦ forall_congr' fun l ↦ by rw [abs_sub_comm])
    (forall_congr' fun i ↦ by rw [abs_sub_comm])

theorem measurableSet_boxRelation (H t : ℝ) :
    MeasurableSet {x : Tests k m × Tests k m | x.2 ∈ box x.1 H t} := by
  simp only [box, mem_ofPred_eq]
  simp only [ofPred_and, ofPred_forall]
  apply MeasurableSet.inter
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦ ?_
    have h : Measurable (fun A : Mat k m ↦ A i l) := (continuous_id.matrix_elem i l).measurable
    exact measurableSet_le (continuous_abs.measurable.comp
      ((h.comp measurable_snd.fst).sub (h.comp measurable_fst.fst))) measurable_const
  · refine MeasurableSet.iInter fun i ↦ ?_
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    exact measurableSet_le (continuous_abs.measurable.comp
      ((h.comp measurable_snd.snd).sub (h.comp measurable_fst.snd))) measurable_const

theorem measurableSet_box (a : Tests k m) (H t : ℝ) : MeasurableSet (box a H t) :=
  measurable_prodMk_left (x := a) (measurableSet_boxRelation H t)

/-- Tonelli and box symmetry give the exact multiplicity of every point. -/
theorem lintegral_box_swap (μ ν : Measure (Tests k m)) [SFinite μ] [SFinite ν]
    (S : Set (Tests k m)) (y : E k) (H t : ℝ) (hf : Measurable f) :
    ∫⁻ p in S, ∫⁻ q in box (shear y p) H t, f q ∂ν ∂μ =
      ∫⁻ q, f q * μ (S ∩ shear y ⁻¹' box q H t) ∂ν := by
  let K (p q : Tests k m) := (box (shear y p) H t).indicator f q
  have hs : Measurable (shear y : Tests k m → Tests k m) :=
    (shear_measurePreserving (0 : Measure (Mat k m)) y).measurable
  have hK : Measurable (Function.uncurry K) := by
    have hrel : MeasurableSet {x : Tests k m × Tests k m | x.2 ∈ box (shear y x.1) H t} :=
      ((hs.comp measurable_fst).prodMk measurable_snd) (measurableSet_boxRelation H t)
    exact (hf.comp measurable_snd).indicator hrel
  calc
    _ = ∫⁻ p in S, ∫⁻ q, K p q ∂ν ∂μ :=
      lintegral_congr fun p ↦ (lintegral_indicator (measurableSet_box (shear y p) H t) f).symm
    _ = ∫⁻ q, ∫⁻ p in S, K p q ∂μ ∂ν := lintegral_lintegral_swap hK.aemeasurable
    _ = _ := by
      refine lintegral_congr fun q ↦ ?_
      have heq : (fun p ↦ K p q) =
          (shear y ⁻¹' box q H t).indicator (fun _ ↦ f q) := by
        funext p
        have hiff : q ∈ box (shear y p) H t ↔ p ∈ shear y ⁻¹' box q H t :=
          mem_box_comm q (shear y p) H t
        unfold K
        by_cases h : q ∈ box (shear y p) H t
        · rw [indicator_of_mem h, indicator_of_mem (hiff.mp h)]
        · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.mpr h)]
      have hpre := hs (measurableSet_box q H t)
      rw [heq, lintegral_indicator hpre, setLIntegral_const, Measure.restrict_apply hpre,
        inter_comm]

private local instance matrixVolume_sfinite (k m : ℕ) : SFinite (matrixVolume k m) := by
  unfold matrixVolume
  infer_instance

theorem box_subset (y : E k) {p : Tests k m} (hp : p.1 ∈ matBox k m B) (hH : H ≤ 1) :
    box (shear y p) H t ⊆ matBox k m (B + 1) ×ˢ univ := by
  intro q hq
  refine ⟨?_, mem_univ _⟩
  intro i l
  have hdiff : |q.1 i l - p.1 i l| ≤ H := hq.1 i l
  calc
    _ = |p.1 i l + (q.1 i l - p.1 i l)| := by rw [add_comm, sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hp i l) (hdiff.trans hH))

/-- A uniform bound on sheared box mass transfers pointwise box means
to an integral against any s-finite test measure. -/
theorem meanValue_to_trace_measure (μ : Measure (Tests k m)) [SFinite μ] (y : E k)
    (hS : MeasurableSet S) (hB : ∀ p ∈ S, p.1 ∈ matBox k m B) (hH : H ≤ 1)
    (hmass : ∀ q, μ (S ∩ shear y ⁻¹' box q H t) ≤ D) (hf : Measurable f)
    (hmean : ∀ p ∈ S, g p ≤
      ∫⁻ q in box (shear y p) H t, f q ∂((matrixVolume k m).prod volume)) :
    ∫⁻ p in S, g p ∂μ ≤
      D * ∫⁻ A, ∫⁻ v, f (A, v) ∂volume ∂matrixLaw k m (B + 1) := by
  let ν : Measure (Tests k m) := (matrixLaw k m (B + 1)).prod volume
  have : SFinite ν := by unfold ν matrixLaw; infer_instance
  calc
    _ ≤ ∫⁻ p in S, ∫⁻ q in box (shear y p) H t, f q ∂ν ∂μ := by
      refine setLIntegral_mono' hS fun p hp ↦ ?_
      unfold ν matrixLaw
      rw [Measure.restrict_prod_eq_prod_univ,
        Measure.restrict_restrict_of_subset (box_subset y (hB p hp) hH)]
      exact hmean p hp
    _ = ∫⁻ q, f q * μ (S ∩ shear y ⁻¹' box q H t) ∂ν :=
      lintegral_box_swap μ ν S y H t hf
    _ ≤ ∫⁻ q, f q * D ∂ν := lintegral_mono fun q ↦ mul_le_mul_right (hmass q) _
    _ = _ := by
      rw [lintegral_mul_const D hf, mul_comm]
      exact congrArg (D * ·) (lintegral_prod f hf.aemeasurable)

/-- The trace bound for the test law of a chart. -/
theorem meanValue_to_trace (Q : Chart k m) (y : E k)
    (hS : MeasurableSet S) (hB : ∀ p ∈ S, p.1 ∈ matBox k m B) (hH : H ≤ 1)
    (hmass : ∀ q, Q.tests (S ∩ shear y ⁻¹' box q H t) ≤ D) (hf : Measurable f)
    (hmean : ∀ p ∈ S, g p ≤
      ∫⁻ q in box (shear y p) H t, f q ∂((matrixVolume k m).prod volume)) :
    ∫⁻ p in S, g p ∂Q.tests ≤
      D * ∫⁻ A, ∫⁻ v, f (A, v) ∂volume ∂matrixLaw k m (B + 1) :=
  meanValue_to_trace_measure Q.tests y hS hB hH hmass hf hmean

/-- Undo the shear in the box integrand. Translation invariance removes
the shift from the final integral without a loss. -/
theorem meanValue_to_trace_translated_measure (μ : Measure (Tests k m)) [SFinite μ] (y : E k)
    (hS : MeasurableSet S) (hB : ∀ p ∈ S, p.1 ∈ matBox k m B) (hH : H ≤ 1)
    (hmass : ∀ q, μ (S ∩ shear y ⁻¹' box q H t) ≤ D) (hF : Measurable F)
    (hmean : ∀ p ∈ S, g p ≤ ∫⁻ q in box (shear y p) H t,
      F (q.1, q.2 - Matrix.toEuclideanLin q.1 y) ∂((matrixVolume k m).prod volume)) :
    ∫⁻ p in S, g p ∂μ ≤
      D * ∫⁻ A, ∫⁻ v, F (A, v) ∂volume ∂matrixLaw k m (B + 1) := by
  have hc : Continuous (fun q : Tests k m ↦ PA q.1 (y, q.2)) :=
    continuous_PA.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hf : Measurable (fun q : Tests k m ↦ F (q.1, q.2 - Matrix.toEuclideanLin q.1 y)) :=
    hF.comp (measurable_fst.prodMk hc.measurable)
  refine (meanValue_to_trace_measure μ y hS hB hH hmass hf hmean).trans_eq ?_
  refine congrArg (D * ·) (lintegral_congr fun A ↦ ?_)
  exact lintegral_sub_right_eq_self (fun v ↦ F (A, v)) (Matrix.toEuclideanLin A y)

/-- The translated trace bound for the test law of a chart. -/
theorem meanValue_to_trace_translated (Q : Chart k m) (y : E k)
    (hS : MeasurableSet S) (hB : ∀ p ∈ S, p.1 ∈ matBox k m B) (hH : H ≤ 1)
    (hmass : ∀ q, Q.tests (S ∩ shear y ⁻¹' box q H t) ≤ D) (hF : Measurable F)
    (hmean : ∀ p ∈ S, g p ≤ ∫⁻ q in box (shear y p) H t,
      F (q.1, q.2 - Matrix.toEuclideanLin q.1 y) ∂((matrixVolume k m).prod volume)) :
    ∫⁻ p in S, g p ∂Q.tests ≤
      D * ∫⁻ A, ∫⁻ v, F (A, v) ∂volume ∂matrixLaw k m (B + 1) :=
  meanValue_to_trace_translated_measure Q.tests y hS hB hH hmass hF hmean

end NullSections.ShiftedVolume
