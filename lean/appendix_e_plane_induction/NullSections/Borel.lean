-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Profiles

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m l : ℕ}

private theorem continuous_mat_vec {X : Type} [TopologicalSpace X]
    {A : X → Mat k m} {y : X → E k} (hA : Continuous A) (hy : Continuous y) :
    Continuous (fun t => Matrix.toEuclideanLin (A t) (y t)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  change Continuous fun t => ∑ j : Fin k, A t i j * y t j
  exact continuous_finsetSum _ fun j _ => (hA.matrix_elem i j).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hy)

private theorem continuous_proj_draw (hl : l ≤ k) :
    Continuous (fun z : Draw k m × Z k m => proj hl z.1.1.1 z.1.2 z.2) := by
  have hA : Continuous (fun z : Draw k m × Z k m => z.1.1.1) := continuous_fst.fst.fst
  have hU : Continuous (fun z : Draw k m × Z k m => (z.1.2 : Mat k k)) :=
    continuous_subtypeVal.comp continuous_fst.snd
  have hy : Continuous (fun z : Draw k m × Z k m => coords hl z.1.2 z.2.1) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castLE hl i)).continuous.comp
      (continuous_mat_vec hU.star continuous_snd.fst)
  have hC : Continuous (fun z : Draw k m × Z k m => freeColumns hl z.1.1.1 z.1.2) :=
    (hA.matrix_mul hU).matrix_submatrix id (Fin.castLE hl)
  exact hy.prodMk ((continuous_PA.comp (hA.prodMk continuous_snd)).add
    (continuous_mat_vec hC hy))

private theorem measurable_pOut (P : Chart k m) (n : ℕ) : Measurable (P.pOut n) := by
  have hm : Measurable (fun p : Mat k m × (Fin m → ℤ) ↦ P.out p.1 (outputCube n p.2)) :=
    measurable_from_prod_countable_left fun i ↦ P.out.measurable_coe (measurableSet_outputCube n i)
  exact (hm.comp (measurable_fst.prodMk
    ((measurable_outputCell n).comp continuous_PA.measurable))).ennreal_toReal

/-- The output mass at a draw is measurable. -/
theorem measurable_Pcell (P : Chart k m) (n : ℕ) :
    Measurable (fun ω : Draw k m => Pcell P ω n) :=
  (measurable_pOut P n).comp measurable_fst

private theorem measurable_proj_draw (hl : l ≤ k) :
    Measurable (fun z : Draw k m × Z k m => proj hl z.1.1.1 z.1.2 z.2) := by
  have hMk : SecondCountableTopology (Mat k m) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))
  have hO : SecondCountableTopology (Ortho k) :=
    inferInstanceAs (SecondCountableTopology {M : Fin k → Fin k → ℝ | Matrix.of M ∈ Ortho k})
  exact (continuous_proj_draw hl).measurable

/-- The pairs of a draw and a point in its projected cell form a measurable set. -/
theorem measurableSet_cellPre (hl : l ≤ k) (n : ℕ) :
    MeasurableSet {z : Draw k m × Z k m | z.2 ∈ cellPre hl z.1 n} := by
  let c (z : Draw k m × Z k m) := spatialCell n (proj hl z.1.1.1 z.1.2 z.2)
  have hc : Measurable c := (measurable_spatialCell n).comp (measurable_proj_draw hl)
  have hd : Measurable (fun z : Draw k m × Z k m => (z.1, z.1.1.2)) :=
    measurable_fst.prodMk measurable_fst.fst.snd
  change MeasurableSet {z | c z = c (z.1, z.1.1.2)}
  exact measurableSet_eq_fun hc (hc.comp hd)

/-- The draw selects the cell, and the matrix selects the measure evaluating it. -/
private theorem measurable_cellPre_mass (P : Chart k m) (hl : l ≤ k) (n : ℕ)
    {X : Type} [MeasurableSpace X] {d : X → Draw k m} {A : X → Mat k m}
    (hd : Measurable d) (hA : Measurable A) :
    Measurable (fun t => P.σ (A t) (cellPre hl (d t) n)) := by
  let κ := P.σ.comap A hA
  have h : Measurable (fun z : X × Z k m => (d z.1, z.2)) :=
    (hd.comp measurable_fst).prodMk measurable_snd
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ)
    (h (measurableSet_cellPre hl n))

/-- The individual mass of the projected cell is measurable on draws. -/
theorem measurable_Fcell (P : Chart k m) (hl : l < k) (n : ℕ) :
    Measurable (fun ω : Draw k m => Fcell P ω l n) := by
  simp only [Fcell, dite_eq_left hl]
  have hA : Measurable (fun ω : Draw k m => ω.1.1) := measurable_fst.fst
  exact (measurable_cellPre_mass P hl.le n measurable_id hA).ennreal_toReal

/-- The averaged mass of the projected cell is measurable on draws, given that the replacement of
columns is jointly measurable. -/
theorem measurable_Qcell (P : Chart k m) (hl : l < k) [SFinite (matrixVolume l m)]
    (measurable_replaceColumns_joint : Measurable (fun t : (Ortho k × Mat k m) × Mat l m =>
      replaceColumns t.1.2 t.1.1 t.2)) (n : ℕ) :
    Measurable (fun ω : Draw k m => Qcell P ω l n) := by
  simp only [Qcell, dite_eq_left hl]
  have hargs : Measurable (fun t : Draw k m × Mat l m => ((t.1.2, t.1.1.1), t.2)) :=
    (measurable_fst.snd.prodMk measurable_fst.fst.fst).prodMk measurable_snd
  have hi := measurable_cellPre_mass P hl.le n measurable_fst
    (measurable_replaceColumns_joint.comp hargs)
  exact (hi.lintegral_prod_right' (ν := matrixVolume l m)).ennreal_toReal

-- Joint measurability of the replacement, so that measurable_frameMasses needs only l < k.
-- Each column falls under one fixed case of the definition.
private theorem measurable_replacement :
    Measurable (fun t : (Ortho k × Mat k m) × Mat l m =>
      replaceColumns t.1.2 t.1.1 t.2) := by
  have hMk : SecondCountableTopology (Mat k m) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))
  have hMl : SecondCountableTopology (Mat l m) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin l → ℝ))
  have hO : SecondCountableTopology (Ortho k) :=
    inferInstanceAs (SecondCountableTopology {M : Fin k → Fin k → ℝ | Matrix.of M ∈ Ortho k})
  have hU : Continuous (fun t : (Ortho k × Mat k m) × Mat l m => (t.1.1 : Mat k k)) :=
    continuous_subtypeVal.comp continuous_fst.fst
  have hA : Continuous (fun t : (Ortho k × Mat k m) × Mat l m => t.1.2) := continuous_fst.snd
  have hC : Continuous (fun t : (Ortho k × Mat k m) × Mat l m => t.2) := continuous_snd
  unfold replaceColumns
  refine Continuous.measurable (Continuous.matrix_mul ?_ hU.star)
  refine continuous_matrix fun i j => ?_
  simp only [Matrix.of_apply]
  by_cases hj : j.val < l
  · simp only [dite_eq_left hj]
    exact hC.matrix_elem i ⟨j.val, hj⟩
  · simp only [dite_eq_right hj]
    exact (hA.matrix_mul hU).matrix_elem i j

/-- All three sequences of sampled masses are jointly measurable on draws. -/
theorem measurable_frameMasses (P : Chart k m) {l : ℕ} (hl : l < k) :
    Measurable (frameMasses P l) := by
  have : SFinite (matrixVolume l m) := by
    unfold matrixVolume
    infer_instance
  exact (measurable_pi_iff.mpr (measurable_Qcell P hl measurable_replacement)).prodMk
    ((measurable_pi_iff.mpr (measurable_Fcell P hl)).prodMk
      (measurable_pi_iff.mpr (measurable_Pcell P)))

end NullSections
