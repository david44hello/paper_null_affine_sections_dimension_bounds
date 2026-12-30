-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Geometry

/-!
# The invariant measure and the metric on the Grassmannian `G(n, k)`

The measure `grassmannian n k hk` is invariant under `O(n)`. The map from a plane to its
orthogonal projection is an isometry, and rotations act continuously on `G(n, k)`.
-/

@[expose] public section

open MeasureTheory Set

namespace NullSections

variable {n k : ℕ}

/-- Conjugation formula for the orthogonal projection onto `rotate Q V`. -/
theorem starProjection_rotate (Q : Matrix.orthogonalGroup (Fin n) ℝ) (V : Gr n k) :
    (rotate Q V).1.starProjection =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)).comp
        (V.1.starProjection.comp
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (star (Q : Matrix (Fin n) (Fin n) ℝ)))) := by
  ext1 x
  exact Submodule.starProjection_map_apply (orthIso Q) V.1 x

private theorem continuous_clm :
    Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M :=
  LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap

/-- The map `V ↦ V.1.starProjection` is an isometric embedding into bounded linear operators. -/
theorem isometry_starProjection :
    Isometry (fun V : Gr n k ↦ V.1.starProjection) :=
  fun _ _ ↦ rfl

private theorem isInducing_starProjection :
    Topology.IsInducing (fun V : Gr n k ↦ V.1.starProjection) :=
  ⟨rfl⟩

/-- Orbit map `Q ↦ rotate Q V` is continuous. -/
theorem continuous_rotate_left (V : Gr n k) :
    Continuous fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ rotate Q V := by
  rw [(isInducing_starProjection (n := n) (k := k)).continuous_iff]
  change Continuous fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ (rotate Q V).1.starProjection
  simp only [starProjection_rotate]
  exact (continuous_clm.comp continuous_subtypeVal).clm_comp
    (continuous_const.clm_comp (continuous_clm.comp continuous_subtypeVal.star))

/-- Orbit map `Q ↦ rotate Q V` is Borel measurable. -/
theorem measurable_rotate_left (V : Gr n k) :
    Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ rotate Q V :=
  (continuous_rotate_left V).measurable

/-- Each rotation acts continuously on `G(n, k)`. -/
theorem continuous_rotate_right (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Continuous (rotate Q : Gr n k → Gr n k) := by
  rw [(isInducing_starProjection (n := n) (k := k)).continuous_iff]
  have hc : Continuous fun P : E n →L[ℝ] E n ↦
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)).comp
        (P.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (star (Q : Matrix (Fin n) (Fin n) ℝ)))) := by fun_prop
  have h := hc.comp (isInducing_starProjection (n := n) (k := k)).continuous
  convert h using 1
  ext1 V
  exact starProjection_rotate Q V

/-- Each rotation acts measurably on `G(n, k)`. -/
theorem measurable_rotate_right (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Measurable (rotate Q : Gr n k → Gr n k) :=
  (continuous_rotate_right Q).measurable

/-- `grassmannian n k hk` is invariant under every rotation `R ∈ O(n)`. -/
theorem map_rotate_grassmannian (hk : k ≤ n) (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    (grassmannian n k hk).map (rotate R) = grassmannian n k hk := by
  have hmul : (rotate R : Gr n k → Gr n k) ∘ (fun Q ↦ rotate Q (stdSubspace n k hk)) =
      (fun Q ↦ rotate Q (stdSubspace n k hk)) ∘ (fun Q ↦ R * Q) := by
    funext Q
    apply Subtype.ext
    change Submodule.map _ (Submodule.map _ _) = Submodule.map _ _
    rw [← Submodule.map_comp, ← Matrix.toLpLin_mul_same]
    rfl
  unfold grassmannian
  rw [Measure.map_map (measurable_rotate_right R) (measurable_rotate_left (stdSubspace n k hk)),
    hmul, ← Measure.map_map (measurable_rotate_left (stdSubspace n k hk)) (measurable_const_mul R),
    map_mul_left_eq_self]

end NullSections
