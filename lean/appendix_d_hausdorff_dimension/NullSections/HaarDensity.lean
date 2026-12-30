-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Haar
public import NullSections.Atlas
public import NullSections.Targets
import all NullSections.SingularAtlas

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Invariant graph charts for Proposition 2.1

Average the Hausdorff measure of a finite positive patch over all rotations.
Each point of the patch has the same orbit law, while each rotated patch
contributes at most the Hausdorff measure of the test set.
-/

variable {n m k : ℕ}

private theorem grassmannian_le_of_patch (hk : k ≤ n)
    {d : ℝ} (hd : 0 ≤ d) {P : Set (Gr n k)}
    (hpos : μH[d] P ≠ 0) (hfin : μH[d] P < ⊤) :
    ∃ c : ℝ≥0, grassmannian n k hk ≤ (c : ℝ≥0∞) • μH[d] := by
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.orthogonalGroup (Fin n) ℝ))
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [← TopologicalSpace.PositiveCompacts.coe_top (α := Matrix.orthogonalGroup (Fin n) ℝ)]
    exact Measure.haarMeasure_self⟩
  let ν := (μH[d] : Measure (Gr n k)).restrict P
  have hν : ν univ = μH[d] P := Measure.restrict_apply_univ _
  have : IsFiniteMeasure ν := ⟨hν.trans_lt hfin⟩
  have : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin n → Fin n → ℝ))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have hemb : IsEmbedding (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Q.val) :=
    IsEmbedding.subtypeVal
  have : TopologicalSpace.MetrizableSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
    hemb.metrizableSpace
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
    hemb.secondCountableTopology
  refine ⟨((μH[d] P)⁻¹).toNNReal, Measure.le_iff.mpr fun S hS ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hpos),
    mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hpos) (.inl hfin.ne)]
  let T := Function.uncurry (rotate (n := n) (k := k)) ⁻¹' S
  have hT : MeasurableSet T :=
    measurable_uncurry_of_continuous_of_measurable continuous_rotate_left measurable_rotate_right hS
  have horbit (V : Gr n k) :
      μ ((fun Q ↦ (Q, V)) ⁻¹' T) = grassmannian n k hk S := by
    let V₀ := stdSubspace n k hk
    obtain ⟨U, rfl⟩ := exists_rotate_eq V₀ V
    have : IsProbabilityMeasure (μ.map (· * U)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_mul_const U).aemeasurable).mpr hμ
    have hright : μ.map (· * U) = μ := Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
    have heq : (fun Q ↦ rotate Q (rotate U V₀)) =
        (fun Q ↦ rotate Q V₀) ∘ (· * U) := funext fun Q ↦ (atlas_rotate_mul Q U V₀).symm
    change μ ((fun Q ↦ rotate Q (rotate U V₀)) ⁻¹' S) = μ.map (fun Q ↦ rotate Q V₀) S
    rw [heq, preimage_comp, ← Measure.map_apply (measurable_mul_const U)
      (measurable_rotate_left V₀ hS), hright, Measure.map_apply (measurable_rotate_left V₀) hS]
  calc
    grassmannian n k hk S * μH[d] P = ∫⁻ _ : Gr n k, grassmannian n k hk S ∂ν := by
      rw [lintegral_const, hν]
    _ = μ.prod ν T := by
      rw [Measure.prod_apply_symm hT]
      simp_rw [horbit]
    _ ≤ ∫⁻ _ : Matrix.orthogonalGroup (Fin n) ℝ, μH[d] S ∂μ := by
      rw [Measure.prod_apply hT]
      refine lintegral_mono fun Q ↦ ?_
      calc
        ν (Prod.mk Q ⁻¹' T) ≤ μH[d] (rotate Q ⁻¹' S) := Measure.restrict_le_self _
        _ ≤ μH[d] (rotate Q⁻¹ '' S) :=
          measure_mono fun V hV ↦ ⟨rotate Q V, hV, atlas_rotate_inv Q V⟩
        _ ≤ μH[d] S := by simpa using (lipschitzWith_rotate Q⁻¹).hausdorffMeasure_image_le hd S
    _ = μH[d] S := by rw [lintegral_const, measure_univ, mul_one]

attribute [local instance] atlasBorel atlasSecondCountable atlasLocallyCompact

-- The inverse graph chart on the closed unit ball gives positive patch measure.
private theorem grassmannian_le_hausdorff (m k : ℕ) :
    ∃ c : ℝ≥0, grassmannian (m + k) k (Nat.le_add_left k m) ≤
      (c : ℝ≥0∞) • μH[((m * k : ℕ) : ℝ)] := by
  let d : ℝ := (m * k : ℕ)
  have hd : 0 ≤ d := by unfold d; positivity
  have : Measure.IsAddHaarMeasure (μH[d] : Measure (Mat k m)) := atlas_hausdorff_addHaar m k
  let S := Metric.closedBall (0 : Mat k m) 1
  have hS : IsCompact S := isCompact_closedBall _ _
  refine grassmannian_le_of_patch _ hd (P := graphSubspace '' S) ?_ ?_
  · obtain ⟨C, hC⟩ := exists_dist_le_mul_dist_graphSubspace hS
    have hinj : InjOn graphSubspace S := by
      intro A hA B hB he
      have h := hC A hA B hB
      rw [he, dist_self, mul_zero] at h
      exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
    have hlip : LipschitzOnWith C (Function.invFunOn graphSubspace S) (graphSubspace '' S) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      rw [hinj.leftInvOn_invFunOn hA, hinj.leftInvOn_invFunOn hB]
      exact hC A hA B hB
    intro h0
    have h := hlip.hausdorffMeasure_image_le hd
    rw [hinj.invFunOn_image Subset.rfl, h0, mul_zero] at h
    exact (Metric.measure_closedBall_pos μH[d] (0 : Mat k m) zero_lt_one).not_ge h
  · refine ((lipschitzWith_graphSubspace m k).hausdorffMeasure_image_le hd S).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top)
      hS.measure_lt_top

/-- A single density bound works for every rotation and every matrix set,
including unbounded and nonmeasurable sets. -/
theorem grassmannian_image_rotate_graphSubspace_le (m k : ℕ) :
    ∃ C : ℝ≥0, ∀ (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ) (S : Set (Mat k m)),
      grassmannian (m + k) k (Nat.le_add_left k m) ((rotate Q ∘ graphSubspace) '' S) ≤
        (C : ℝ≥0∞) * matrixVolume k m S := by
  let d : ℝ := (m * k : ℕ)
  have hd : 0 ≤ d := by unfold d; positivity
  have : Measure.IsAddHaarMeasure (μH[d] : Measure (Mat k m)) := atlas_hausdorff_addHaar m k
  have : Measure.IsAddHaarMeasure (matrixVolume k m) := by
    let e : (Fin m → Fin k → ℝ) ≃ₗ[ℝ] Mat k m := Matrix.ofLinearEquiv ℝ
    exact e.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (μH[d] : Measure (Mat k m)) = a • matrixVolume k m :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  obtain ⟨c, hc⟩ := grassmannian_le_hausdorff m k
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L (graphSubspace (m := m) (k := k)) :=
    ⟨_, lipschitzWith_graphSubspace m k⟩
  refine ⟨c * ((L : ℝ≥0∞) ^ d).toNNReal * a, fun Q S ↦ ?_⟩
  have hlip : LipschitzWith L (rotate Q ∘ graphSubspace (m := m) (k := k)) := by
    simpa only [one_mul] using (lipschitzWith_rotate (k := k) Q).comp hL
  have h := hlip.hausdorffMeasure_image_le hd S
  rw [ha, smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  refine (hc _).trans ?_
  rw [smul_apply, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_mul,
    ENNReal.coe_toNNReal (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top).ne,
    mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h bot_le

/-- Domination by the invariant law in a rotated graph box gives the bounded
density hypothesis of Proposition 2.1. -/
theorem BoundedDensity.of_invariant (P : Chart k m) (B : ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ)
    (hξ : ∀ S, MeasurableSet S → P.ξ S ≤
      grassmannian (m + k) k (Nat.le_add_left k m)
        ((rotate Q ∘ graphSubspace) '' (S ∩ matBox k m B))) :
    BoundedDensity P B := by
  obtain ⟨C, hC⟩ := grassmannian_image_rotate_graphSubspace_le m k
  refine ⟨C, Measure.le_iff.mpr fun S hS ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, matrixLaw, Measure.restrict_apply hS]
  exact (hξ S hS).trans (hC Q _)

end NullSections
