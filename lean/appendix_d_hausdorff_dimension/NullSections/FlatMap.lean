-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.SliceCore

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

namespace FlatSlice

variable {k m q : ℕ}

/-! ### Matrix entries as Euclidean coordinates -/

private theorem flat_apply (A : Mat k m) (i : Fin m) (j : Fin k) :
    flat A (finProdFinEquiv (i, j)) = A i j := by
  change A (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = A i j
  rw [Equiv.symm_apply_apply]

@[simp] theorem flat_unflat (x : E (m*k)) : flat (unflat x) = x := by
  ext t
  change x (finProdFinEquiv (finProdFinEquiv.symm t)) = x t
  rw [Equiv.apply_symm_apply]

@[simp] theorem unflat_flat (A : Mat k m) : unflat (flat A) = A := by
  ext i j
  exact flat_apply A i j

theorem flat_sub (A B : Mat k m) : flat (A - B) = flat A - flat B := rfl

theorem flat_add (A B : Mat k m) : flat (A + B) = flat A + flat B := rfl

theorem continuous_flat : Continuous (flat (k := k) (m := m)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun t ↦ ?_)
  exact continuous_id.matrix_elem (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

theorem continuous_unflat : Continuous (unflat (k := k) (m := m)) := by
  refine continuous_matrix fun i j ↦ ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (i, j))).continuous

theorem continuous_dual :
    Continuous (fun p : Mat k q × E (m*k) ↦ dual p.1 p.2) :=
  continuous_flat.comp
    (((continuous_unflat.comp continuous_snd).matrix_mul continuous_fst.matrix_transpose).neg)

theorem norm_le_norm_flat (A : Mat k m) : ‖A‖ ≤ ‖flat A‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j ↦ ?_
  simpa only [flat_apply] using PiLp.norm_apply_le (flat A) (finProdFinEquiv (i, j))

theorem norm_flat_le (A : Mat k m) : ‖flat A‖ ≤ Real.sqrt (m*k : ℕ) * ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ : Fin (m*k), ‖A‖ ^ 2 := by
      refine Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact Matrix.norm_apply_le_norm (i := (finProdFinEquiv.symm t).1)
        (j := (finProdFinEquiv.symm t).2) A
    _ = _ := by simp

/-! ### Volume in entry coordinates -/

private theorem volume_uncurry :
    MeasurePreserving (Function.uncurry : (Fin m → Fin k → ℝ) → Fin m × Fin k → ℝ) := by
  have hm : Measurable (Function.uncurry : (Fin m → Fin k → ℝ) → Fin m × Fin k → ℝ) :=
    (continuous_pi fun p ↦ continuous_apply_apply p.1 p.2).measurable
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq (μ := fun _ : Fin m × Fin k ↦ (volume : Measure ℝ)) ?_
  intro s hs
  have hp : Function.uncurry ⁻¹' univ.pi s =
      univ.pi (fun i : Fin m ↦ univ.pi fun j : Fin k ↦ s (i, j)) := by
    ext a
    simp only [mem_preimage, mem_univ_pi, Prod.forall, Function.uncurry_apply_pair]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hp, volume_pi_pi,
    Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun _ _ ↦ volume_pi_pi _

theorem flat_measurePreserving :
    MeasurePreserving (flat (k := k) (m := m)) (matrixVolume k m) volume := by
  refine ⟨continuous_flat.measurable, ?_⟩
  have hm : Measurable (Matrix.of : (Fin m → Fin k → ℝ) → Mat k m) :=
    continuous_id.matrixOf.measurable
  rw [matrixVolume, Measure.map_map continuous_flat.measurable hm]
  have he := volume_preserving_arrowCongr' (finProdFinEquiv : Fin m × Fin k ≃ Fin (m*k))
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  exact ((PiLp.volume_preserving_toLp (Fin (m*k))).comp (he.comp volume_uncurry)).map_eq

theorem unflat_measurePreserving :
    MeasurePreserving (unflat (k := k) (m := m)) volume (matrixVolume k m) := by
  refine ⟨continuous_unflat.measurable, ?_⟩
  rw [← (flat_measurePreserving (k := k) (m := m)).map_eq,
    Measure.map_map continuous_unflat.measurable continuous_flat.measurable,
    show (unflat ∘ flat : Mat k m → Mat k m) = id from funext unflat_flat, Measure.map_id]

/-! ### Pairing with a shear -/

private theorem inner_flat (A : Mat k m) (x : E (m*k)) :
    inner ℝ (flat A) x = ∑ i, ∑ j, A i j * unflat x i j := by
  rw [PiLp.inner_apply, ← finProdFinEquiv.sum_comp (fun t ↦ inner ℝ (flat A t) (x t)),
    Fintype.sum_prod_type]
  simp only [Real.inner_apply, flat_apply, unflat, Matrix.of_apply]

theorem inner_shear (A : Mat k m) (U : Mat q m) (C : Mat k q) (x : E (m*k)) :
    inner ℝ (flat (A - U * C)) x = inner ℝ (flat A) x + inner ℝ (flat U) (dual C x) := by
  rw [flat_sub, inner_sub_left, sub_eq_add_neg, inner_flat (U * C), dual,
    inner_flat U, unflat_flat]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, Finset.sum_mul,
    mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_comm]

end FlatSlice

end NullSections
