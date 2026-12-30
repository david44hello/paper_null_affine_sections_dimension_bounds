-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Haar
public import NullSections.Vanishing
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Vanishing at chart samples in product coordinates -/

variable {k m j q : ℕ} {s B M : ℝ} {P : Chart k m}

/-- The last coordinates above a test point are exactly the image of its chart fiber.
Only the level sets of the first coordinate matter. -/
theorem graph_image_fiber_eq (K : Set (Z k m)) (p : Sample k m)
    {π : Z k m → E m} (τ : Z k m → E q)
    (hπ : ∀ y z, π y = π z ↔ PA p.1 y = PA p.1 z) :
    {v | (π p.2, v) ∈ (fun y ↦ (π y, τ y)) '' K} = τ '' fiber K p := by
  ext v
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨y, ⟨hy, (hπ y p.2).mp (congrArg Prod.fst he)⟩, congrArg Prod.snd he⟩
  · rintro ⟨y, ⟨hy, he⟩, rfl⟩
    exact ⟨y, hy, Prod.ext ((hπ y p.2).mpr he) rfl⟩

/-- A Lipschitz image of a Hausdorff-null set is volume-null in every target
dimension at least the given Hausdorff exponent. -/
theorem volume_image_eq_zero_of_hausdorffMeasure_eq_zero (hjq : j ≤ q)
    {S : Set (Z k m)} (hS : Measure.hausdorffMeasure (j : ℝ≥0) S = 0)
    {τ : Z k m → E q} {L : ℝ≥0} (hτ : LipschitzWith L τ) :
    volume (τ '' S) = 0 := by
  apply Measure.absolutelyContinuous_isAddHaarMeasure volume
    (Measure.hausdorffMeasure (Module.finrank ℝ (E q)))
  have hd : ((j : ℝ≥0) : ℝ) ≤ (Module.finrank ℝ (E q) : ℝ) := by simpa using hjq
  refine nonpos_iff_eq_zero.mp ((Measure.hausdorffMeasure_mono hd _).trans ?_)
  exact (hτ.hausdorffMeasure_image_le (NNReal.coe_nonneg (j : ℝ≥0)) S).trans
    (by rw [hS, mul_zero])

/-- The exceptional samples do not depend on the last-coordinate map. -/
theorem Chart.Valid.ae_volume_image_fiber_eq_zero (hP : P.Valid j s B M) (hjq : j ≤ q) :
    ∀ᵐ p ∂P.joint, ∀ (τ : Z k m → E q) {L : ℝ≥0}, LipschitzWith L τ →
      volume (τ '' fiber P.K p) = 0 := by
  filter_upwards [hP.zero] with p hp τ L hτ
  exact volume_image_eq_zero_of_hausdorffMeasure_eq_zero hjq hp hτ

/-- At almost every sample the vanishing conclusion holds simultaneously for all
compatible coordinates, domination bounds, measures and continuous densities. -/
theorem Chart.Valid.ae_vanishing_at_tests (hP : P.Valid j s B M) (hjq : j ≤ q) :
    ∀ᵐ p ∂P.joint, ∀ (π : Z k m → E m) (τ : Z k m → E q) {Lπ Lτ : ℝ≥0},
      LipschitzWith Lπ π → LipschitzWith Lτ τ →
      (∀ y z, π y = π z ↔ PA p.1 y = PA p.1 z) →
      ∀ {M' : ℝ} {ν : Measure (E m × E q)},
        ν ≤ ENNReal.ofReal M' • (volume.prod volume).restrict ((fun y ↦ (π y, τ y)) '' P.K) →
      ∀ {ρ : E m → ℝ≥0}, Continuous ρ →
        ν.map Prod.fst = volume.withDensity (fun u ↦ (ρ u : ℝ≥0∞)) → ρ (π p.2) = 0 := by
  filter_upwards [hP.ae_volume_image_fiber_eq_zero hjq] with p hp π τ Lπ Lτ hπ hτ he
    M' ν hν ρ hρ hproj
  refine vanishing_at_tests_of_le (hP.compact.image (hπ.continuous.prodMk hτ.continuous))
    hν hρ hproj ?_
  rw [graph_image_fiber_eq P.K p τ he]
  exact hp τ hτ

/-! ### Orthogonal flags -/

variable {n : ℕ} {U W : Submodule ℝ (E n)}

/-- For a flag `U ≤ W`, the fiber in the projection onto `W` above the projection
of `x` onto `U` is the projection of the entire affine section through `x`. -/
theorem orthogonal_flag_fiber_eq (hUW : U ≤ W) (K : Set (E n)) (x : E n) :
    {w ∈ W.orthogonalProjectionOnto '' K |
      U.orthogonalProjectionOnto w = U.orthogonalProjectionOnto x} =
      W.orthogonalProjectionOnto '' sectionAt K Uᗮ x := by
  ext w
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, he⟩
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.orthogonalProjectionOnto_starProjection_of_le hUW] at he
    refine ⟨y, ⟨hy, y - x, ?_, add_sub_cancel _ _⟩, rfl⟩
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (by rw [map_sub, he, sub_self])
  · rintro ⟨_, ⟨hy, v, hv, rfl⟩, rfl⟩
    refine ⟨⟨_, hy, rfl⟩, ?_⟩
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.orthogonalProjectionOnto_starProjection_of_le hUW, map_add,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hv, add_zero]

/-- The orthogonal output plane and the chart map have the same fibers. -/
theorem graph_orthogonalProjection_eq_iff (A : Mat k m) (y z : Z k m) :
    (graphSubspace A).1ᗮ.orthogonalProjectionOnto (glueMK m k y) =
      (graphSubspace A).1ᗮ.orthogonalProjectionOnto (glueMK m k z) ↔
      PA A y = PA A z := by
  rw [← sub_eq_zero, ← map_sub, Submodule.orthogonalProjectionOnto_eq_zero_iff,
    Submodule.orthogonal_orthogonal, ← map_sub]
  change (∃ t : E k, glueMK m k (t, Matrix.toEuclideanLin A t) = glueMK m k (y - z)) ↔ _
  simp only [(glueMK m k).injective.eq_iff, Prod.ext_iff, exists_eq_left]
  change Matrix.toEuclideanLin A (y.1 - z.1) = y.2 - z.2 ↔ PA A y = PA A z
  rw [map_sub, eq_comm]
  exact sub_eq_sub_iff_sub_eq_sub.symm

/-- Coordinates on the two orthogonal summands of the intermediate plane. -/
def orthogonalFlagCoords (U W : Submodule ℝ (E n))
    (e : U ≃ₗᵢ[ℝ] E m) (f : ↥(Uᗮ ⊓ W : Submodule ℝ (E n)) ≃ₗᵢ[ℝ] E q)
    (w : W) : E m × E q :=
  (e (U.orthogonalProjectionOnto w), f ((Uᗮ ⊓ W).orthogonalProjectionOnto w))

/-- Adapted coordinates of the projected set can be computed directly on the source. -/
theorem orthogonalFlagCoords_image (hUW : U ≤ W)
    (e : U ≃ₗᵢ[ℝ] E m) (f : ↥(Uᗮ ⊓ W : Submodule ℝ (E n)) ≃ₗᵢ[ℝ] E q)
    (K : Set (E n)) :
    orthogonalFlagCoords U W e f '' (W.orthogonalProjectionOnto '' K) =
      (fun x ↦ (e (U.orthogonalProjectionOnto x), f ((Uᗮ ⊓ W).orthogonalProjectionOnto x))) '' K := by
  rw [Set.image_image]
  simp only [orthogonalFlagCoords, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.orthogonalProjectionOnto_starProjection_of_le hUW,
    Submodule.orthogonalProjectionOnto_starProjection_of_le (show Uᗮ ⊓ W ≤ W from inf_le_right)]

/-- Both isometric coordinate choices exist for every intermediate plane of dimension
`m + q` containing the graph's orthogonal complement. -/
theorem nonempty_graph_flag_coords (A : Mat k m) (W : Gr (m+k) (m+q))
    (hUW : (graphSubspace A).1ᗮ ≤ W.1) :
    let U := (graphSubspace A).1ᗮ
    Nonempty (U ≃ₗᵢ[ℝ] E m) ∧
      Nonempty (↥(Uᗮ ⊓ W.1 : Submodule ℝ (E (m+k))) ≃ₗᵢ[ℝ] E q) := by
  let U := (graphSubspace A).1ᗮ
  have hU : Module.finrank ℝ U = m := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [(graphSubspace A).2, finrank_euclideanSpace_fin, Nat.add_comm]
  have hT : Module.finrank ℝ (Uᗮ ⊓ W.1 : Submodule ℝ (E (m+k))) = q :=
    Submodule.finrank_add_inf_finrank_orthogonal' hUW (by rw [hU, W.2])
  exact ⟨⟨((stdOrthonormalBasis ℝ U).reindex (finCongr hU)).repr⟩,
    ⟨((stdOrthonormalBasis ℝ ↥(Uᗮ ⊓ W.1 : Submodule ℝ (E (m+k)))).reindex (finCongr hT)).repr⟩⟩

/-- Vanishing for every intermediate plane through the orthogonal output plane
and every pair of isometric coordinate identifications of its summands. The
dominating volume is restricted to the coordinates of the projection onto `W`. -/
theorem Chart.Valid.ae_vanishing_at_flag_tests (hP : P.Valid j s B M) (hjq : j ≤ q) :
    ∀ᵐ p ∂P.joint,
      let U := (graphSubspace p.1).1ᗮ
      ∀ (W : Gr (m+k) (m+q)), U ≤ W.1 →
      ∀ (e : U ≃ₗᵢ[ℝ] E m) (f : ↥(Uᗮ ⊓ W.1 : Submodule ℝ (E (m+k))) ≃ₗᵢ[ℝ] E q)
        {M' : ℝ} {ν : Measure (E m × E q)},
        ν ≤ ENNReal.ofReal M' • (volume.prod volume).restrict
          (orthogonalFlagCoords U W.1 e f '' (W.1.orthogonalProjectionOnto '' (glueMK m k '' P.K))) →
      ∀ {ρ : E m → ℝ≥0}, Continuous ρ →
        ν.map Prod.fst = volume.withDensity (fun u ↦ (ρ u : ℝ≥0∞)) →
        ρ (e (U.orthogonalProjectionOnto (glueMK m k p.2))) = 0 := by
  filter_upwards [hP.ae_vanishing_at_tests hjq] with p hp
  intro U W hUW e f M' ν hν ρ hρ hproj
  rw [orthogonalFlagCoords_image hUW, Set.image_image] at hν
  have hπ := e.lipschitzWith.comp
    (U.lipschitzWith_orthogonalProjectionOnto.comp (glueMK m k).lipschitzWith)
  have hτ := f.lipschitzWith.comp
    ((Uᗮ ⊓ W.1).lipschitzWith_orthogonalProjectionOnto.comp (glueMK m k).lipschitzWith)
  refine hp _ _ hπ hτ ?_ hν hρ hproj
  intro y z
  exact e.injective.eq_iff.trans (graph_orthogonalProjection_eq_iff p.1 y z)

end NullSections
