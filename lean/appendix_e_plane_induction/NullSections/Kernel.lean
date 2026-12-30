-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Transport

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

open ProbabilityTheory
variable {k m l : ℕ}

/-- Replacing the same block twice forgets the first replacement. -/
theorem replaceColumns_replaceColumns (A : Mat k m) (U : Ortho k) (C D : Mat l m) :
    replaceColumns (replaceColumns A U C) U D = replaceColumns A U D := by
  unfold replaceColumns
  rw [Matrix.mul_assoc _ (star U.val) U.val, Matrix.mem_unitaryGroup_iff'.mp U.2,
    Matrix.mul_one]
  congr 1
  ext i j
  by_cases hj : j.val < l <;> simp [hj]

/-- The replacement of columns is jointly continuous in the frame, the matrix and the new columns.
-/
theorem continuous_replaceColumns_joint :
    Continuous (fun t : (Ortho k × Mat k m) × Mat l m =>
      replaceColumns t.1.2 t.1.1 t.2) := by
  have hU : Continuous (fun t : (Ortho k × Mat k m) × Mat l m => t.1.1.val) :=
    continuous_subtypeVal.comp continuous_fst.fst
  unfold replaceColumns
  refine Continuous.matrix_mul ?_ hU.star
  refine Continuous.matrixOf (continuous_pi fun i => continuous_pi fun j => ?_)
  by_cases hj : j.val < l
  · simp only [dite_eq_left hj]
    exact continuous_snd.matrix_elem i (⟨j.val, hj⟩ : Fin l)
  · simp only [dite_eq_right hj]
    exact (continuous_fst.snd.matrix_mul hU).matrix_elem i j

private theorem kernel_secondCountableOrtho (k : ℕ) : SecondCountableTopology (Ortho k) :=
  inferInstanceAs (SecondCountableTopology {M : Fin k → Fin k → ℝ | Matrix.of M ∈ Ortho k})

private theorem kernel_secondCountableMat (k m : ℕ) : SecondCountableTopology (Mat k m) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

attribute [local instance] kernel_secondCountableOrtho kernel_secondCountableMat

/-- The replacement of columns is jointly measurable in the frame, the matrix and the new columns.
-/
theorem measurable_replaceColumns_joint :
    Measurable (fun t : (Ortho k × Mat k m) × Mat l m =>
      replaceColumns t.1.2 t.1.1 t.2) := by
  exact (continuous_replaceColumns_joint (k := k) (m := m) (l := l)).measurable

/-- At a fixed matrix and frame, the replacement of columns is measurable in the new columns. -/
theorem measurable_replaceColumns (A : Mat k m) (U : Ortho k) :
    Measurable (replaceColumns A U : Mat l m → Mat k m) := by
  have h := (measurable_replaceColumns_joint (l := l) (k := k) (m := m)).comp
    (show Measurable (fun C : Mat l m => ((U, A), C)) from measurable_prodMk_left)
  exact h

/-! Measurability with the frame and the matrix varying together. -/

/-- The free columns are jointly continuous in the frame and the matrix. -/
theorem continuous_freeColumns_joint (hl : l ≤ k) :
    Continuous (fun t : Ortho k × Mat k m => freeColumns hl t.2 t.1) :=
  (continuous_snd.matrix_mul (continuous_subtypeVal.comp continuous_fst)).matrix_submatrix
    id (Fin.castLE hl)

private theorem kernel_continuous_mat_vec {X : Type} [TopologicalSpace X]
    {A : X → Mat k m} {y : X → E k} (hA : Continuous A) (hy : Continuous y) :
    Continuous (fun t => Matrix.toEuclideanLin (A t) (y t)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  change Continuous fun t => ∑ j : Fin k, A t i j * y t j
  exact continuous_finsetSum _ fun j _ => (hA.matrix_elem i j).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hy)

/-- The quotient map is jointly continuous in the frame, the matrix and the point. -/
theorem continuous_proj_joint (hl : l ≤ k) :
    Continuous (fun t : (Ortho k × Mat k m) × Z k m => proj hl t.1.2 t.1.1 t.2) := by
  have hU : Continuous (fun t : (Ortho k × Mat k m) × Z k m => t.1.1.val) :=
    continuous_subtypeVal.comp continuous_fst.fst
  have hy : Continuous (fun t : (Ortho k × Mat k m) × Z k m => coords hl t.1.1 t.2.1) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castLE hl i)).continuous.comp
      (kernel_continuous_mat_vec hU.star continuous_snd.fst)
  exact hy.prodMk ((continuous_PA.comp (continuous_fst.snd.prodMk continuous_snd)).add
    (kernel_continuous_mat_vec ((continuous_freeColumns_joint (m := m) hl).comp continuous_fst) hy))

/-- The quotient map is jointly measurable in the frame, the matrix and the point. -/
theorem measurable_proj_joint (hl : l ≤ k) :
    Measurable (fun t : (Ortho k × Mat k m) × Z k m => proj hl t.1.2 t.1.1 t.2) := by
  exact (continuous_proj_joint (m := m) hl).measurable

/-- Integrating a section at the free matrix gives a measurable function of all parameters. -/
private theorem measurable_quotient_sections (P : Chart k m) (hl : l ≤ k)
    {S : Set (Sample l m)} (hS : MeasurableSet S) :
    Measurable (fun t : (Ortho k × Mat k m) × Mat l m =>
      (P.σ (replaceColumns t.1.2 t.1.1 t.2)).map (proj hl t.1.2 t.1.1) (Prod.mk t.2 ⁻¹' S)) := by
  let κ := P.σ.comap _ (measurable_replaceColumns_joint (k := k) (m := m) (l := l))
  have hf : Measurable (fun z : ((Ortho k × Mat k m) × Mat l m) × Z k m =>
      (z.1.1, z.2)) := measurable_fst.fst.prodMk measurable_snd
  have hT := (measurable_proj_joint (m := m) hl).comp hf
  have hC : Measurable (fun z : ((Ortho k × Mat k m) × Mat l m) × Z k m => z.1.2) :=
    measurable_fst.snd
  convert Kernel.measurable_kernel_prodMk_left (κ := κ) ((hC.prodMk hT) hS) using 1
  funext t
  rw [Measure.map_apply (continuous_proj hl _ _).measurable (measurable_prodMk_left hS)]
  rfl

/-- Individual measures on the quotient with the discarded columns held fixed. -/
def quotientKernel (P : Chart k m) (hl : l ≤ k) (A : Mat k m) (U : Ortho k) :
    Kernel (Mat l m) (Z l m) :=
  ⟨fun C => (P.σ (replaceColumns A U C)).map (proj hl A U),
    by
      refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
      have h := (measurable_quotient_sections P hl (measurable_snd hS)).comp
        (show Measurable (fun C : Mat l m => ((U, A), C)) from measurable_prodMk_left)
      exact h⟩

/-- The value of the quotient kernel at the free columns C. -/
theorem quotientKernel_apply (P : Chart k m) (hl : l ≤ k) (A : Mat k m) (U : Ortho k)
    (C : Mat l m) :
    quotientKernel P hl A U C = (P.σ (replaceColumns A U C)).map (proj hl A U) := rfl

/-- The quotient kernel is finite. -/
instance (P : Chart k m) (hl : l ≤ k) (A : Mat k m) (U : Ortho k) :
    IsFiniteKernel (quotientKernel P hl A U) := by
  obtain ⟨M, hM, hσ⟩ := P.finiteKernel.exists_univ_le
  refine ⟨M, hM, fun C => ?_⟩
  rw [quotientKernel_apply, Measure.map_apply (continuous_proj hl A U).measurable
    MeasurableSet.univ, preimage_univ]
  exact hσ _

private theorem kernel_measurableSet_matBox (k m : ℕ) (B : ℝ) :
    MeasurableSet (matBox k m B) := by
  simp only [matBox, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    (isClosed_le (continuous_id.matrix_elem i j).abs continuous_const).measurableSet

private theorem matrixLaw_isFinite (k m : ℕ) (B : ℝ) : IsFiniteMeasure (matrixLaw k m B) := by
  constructor
  have hm : Measurable (Matrix.of : (Fin m → Fin k → ℝ) → Mat k m) :=
    continuous_id.matrixOf.measurable
  rw [matrixLaw, Measure.restrict_apply_univ, matrixVolume,
    Measure.map_apply hm (kernel_measurableSet_matBox k m B)]
  refine lt_of_le_of_lt (measure_mono ?_)
    (isCompact_Icc (a := fun (_ : Fin m) (_ : Fin k) ↦ -B)
      (b := fun _ _ ↦ B)).measure_lt_top
  intro A hA
  exact ⟨fun i j ↦ (abs_le.mp (hA i j)).1, fun i j ↦ (abs_le.mp (hA i j)).2⟩

/-- The chart on the quotient at a fixed matrix and frame. It has the projected compact set, the
projected individual measures, and Lebesgue measure on a box of free matrices, not normalized. -/
def quotientChart (P : Chart k m) (hl : l ≤ k) (A : Mat k m) (U : Ortho k) (B' : ℝ) :
    Chart l m where
  K := proj hl A U '' P.K
  ξ := matrixLaw l m B'
  σ := quotientKernel P hl A U
  finiteLaw := by exact matrixLaw_isFinite l m B'
  finiteKernel := inferInstance

/-! Pointwise cell identities for the sample with free columns `C`. -/

/-- The output is unchanged even when the free columns differ from those of `A`. -/
theorem output_proj_replaceColumns (hl : l ≤ k) (A : Mat k m) (U : Ortho k) (C : Mat l m)
    (x : Z k m) : PA C (proj hl A U x) = PA (replaceColumns A U C) x := by
  simpa only [freeColumns_replaceColumns, proj_replaceColumns] using
    output_proj hl (replaceColumns A U C) U x

/-- The output measures of the quotient chart are those of the original chart. -/
theorem quotientChart_out (P : Chart k m) (hl : l ≤ k) (A : Mat k m) (U : Ortho k)
    (B' : ℝ) (C : Mat l m) :
    (quotientChart P hl A U B').out C = P.out (replaceColumns A U C) := by
  have hC : Measurable (PA C) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  change ((quotientKernel P hl A U C).map (PA C)) = _
  rw [quotientKernel_apply, Measure.map_map hC (continuous_proj hl A U).measurable,
    show PA C ∘ proj hl A U = PA (replaceColumns A U C) from
      funext (output_proj_replaceColumns hl A U C)]
  rfl

/-- The output cell masses of the quotient chart are those of the original chart. -/
theorem quotientChart_pOut (P : Chart k m) (hl : l ≤ k) (A : Mat k m) (U : Ortho k)
    (B' : ℝ) (C : Mat l m) (x : Z k m) (n : ℕ) :
    (quotientChart P hl A U B').pOut n (C, proj hl A U x) =
      P.pOut n (replaceColumns A U C, x) := by
  simp only [Chart.pOut, quotientChart_out, output_proj_replaceColumns]

/-- The preimage formula also covers `l = k`, where `Fcell` uses the identity frame. -/
theorem quotientChart_f_preimage (P : Chart k m) (hl : l ≤ k) (A : Mat k m) (U : Ortho k)
    (B' : ℝ) (C : Mat l m) (x : Z k m) (n : ℕ) :
    (quotientChart P hl A U B').f n (C, proj hl A U x) =
      (P.σ (replaceColumns A U C) (cellPre hl ((replaceColumns A U C, x), U) n)).toReal := by
  change (quotientKernel P hl A U C (spatialCube n (spatialCell n (proj hl A U x)))).toReal = _
  rw [quotientKernel_apply, Measure.map_apply (continuous_proj hl A U).measurable
    (measurableSet_spatialCube n _)]
  simp only [cellPre, proj_replaceColumns]

/-- The individual cell masses of the quotient chart are the masses Fcell of the original chart.
-/
theorem quotientChart_f (P : Chart k m) (hl : l < k) (A : Mat k m) (U : Ortho k)
    (B' : ℝ) (C : Mat l m) (x : Z k m) (n : ℕ) :
    (quotientChart P hl.le A U B').f n (C, proj hl.le A U x) =
      Fcell P ((replaceColumns A U C, x), U) l n := by
  rw [quotientChart_f_preimage, Fcell, dite_eq_left hl]

/-- Under the support hypothesis the box restriction may be removed without
changing the average. The resulting integral uses the full free matrix volume. -/
theorem quotientChart_avg_apply (P : Chart k m) (hl : l ≤ k) (A : Mat k m) (U : Ortho k)
    (B' : ℝ) (hσ : ∀ D ∉ matBox l m B', P.σ (replaceColumns A U D) = 0)
    {S : Set (Z l m)} (hS : MeasurableSet S) :
    (quotientChart P hl A U B').avg S =
      ∫⁻ D : Mat l m, P.σ (replaceColumns A U D) (proj hl A U ⁻¹' S) ∂matrixVolume l m := by
  rw [Chart.avg_apply _ hS]
  change (∫⁻ D, quotientKernel P hl A U D S ∂(matrixVolume l m).restrict (matBox l m B')) = _
  rw [← lintegral_indicator (kernel_measurableSet_matBox l m B')]
  refine lintegral_congr_ae (ae_of_all _ fun D => ?_)
  by_cases hD : D ∈ matBox l m B'
  · rw [indicator_of_mem hD, quotientKernel_apply,
      Measure.map_apply (continuous_proj hl A U).measurable hS]
  · simp [hD, hσ D hD]

/-- If the original kernel vanishes off the box, the average cell masses of the quotient chart are
the masses Qcell of the original chart. -/
theorem quotientChart_q (P : Chart k m) (hl : l < k) (A : Mat k m) (U : Ortho k)
    (B' : ℝ) (C : Mat l m) (x : Z k m) (n : ℕ)
    (hσ : ∀ D ∉ matBox l m B', P.σ (replaceColumns A U D) = 0) :
    (quotientChart P hl.le A U B').q n (C, proj hl.le A U x) =
      Qcell P ((replaceColumns A U C, x), U) l n := by
  rw [Chart.q, quotientChart_avg_apply P hl.le A U B' hσ (measurableSet_spatialCube n _),
    Qcell, dite_eq_left hl]
  simp only [cellPre, proj_replaceColumns, replaceColumns_replaceColumns]

end NullSections
