-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.Kernel
public import NullSections.NullFiber
public import NullSections.Size

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m j : ℕ}

/-- The normal depends continuously on the frame. -/
theorem continuous_normal (hk : 1 ≤ k) : Continuous fun V : Ortho k => normal hk V := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  change Continuous fun V : Ortho k => ((V : Matrix (Fin k) (Fin k) ℝ).mulVec
    (EuclideanSpace.single (⟨0,hk⟩ : Fin k) (1:ℝ)).ofLp) i
  unfold Matrix.mulVec dotProduct
  refine continuous_finsetSum _ fun l _ => ?_
  exact (continuous_subtype_val.matrix_elem i l).mul continuous_const

/-- The normal is a unit vector. -/
theorem norm_normal (hk : 1 ≤ k) (V : Ortho k) : ‖normal hk V‖ = 1 := by
  rw [normal, LinearIsometryEquiv.norm_map]
  exact (PiLp.norm_single _ _ _ _).trans norm_one

private lemma hm_cell (P : Chart k m) (S : Set (Z k m)) (hS : MeasurableSet S) :
    Measurable (fun p : Ortho k × Mat k m =>
      ∫⁻ C : Mat 1 m, P.σ (replaceColumns p.2 p.1 C) S ∂matrixVolume 1 m) := by
  have : SFinite (matrixVolume 1 m) := by
    unfold matrixVolume
    infer_instance
  have hi : Measurable (fun t : (Ortho k × Mat k m) × Mat 1 m =>
      P.σ (replaceColumns t.1.2 t.1.1 t.2) S) :=
    (P.σ.measurable_coe hS).comp measurable_replaceColumns_joint
  exact Measurable.lintegral_prod_right' (ν := matrixVolume 1 m) hi

private def hmF (P : Chart k m) (n : ℕ) (p : Ortho k × Mat k m) (q : (Fin k → ℤ) × (Fin m → ℤ)) : ℝ≥0∞ :=
  ∫⁻ C : Mat 1 m, P.σ (replaceColumns p.2 p.1 C) (spatialCube n q) ∂matrixVolume 1 m

private lemma hmF_measurable (P : Chart k m) (n : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    Measurable fun p => hmF P n p q := hm_cell P (spatialCube n q) (measurableSet_spatialCube n q)

private lemma hmF_joint (P : Chart k m) (n : ℕ) :
    Measurable fun t : (Ortho k × Mat k m) × ((Fin k → ℤ) × (Fin m → ℤ)) => hmF P n t.1 t.2 :=
  measurable_from_prod_countable_left (hmF_measurable P n)

/-- The conditional cell mass is measurable jointly in the frame and the sample. -/
theorem measurable_hyperMass_joint (P : Chart k m) (n : ℕ) :
    Measurable (fun p : Ortho k × Sample k m => hyperMass P p.1 n p.2) := by
  have hpair : Measurable fun p : Ortho k × Sample k m => (p.1, p.2.1) :=
    measurable_fst.prodMk measurable_snd.fst
  have hc : Measurable fun p : Ortho k × Sample k m => spatialCell n p.2.2 :=
    (measurable_spatialCell n).comp measurable_snd.snd
  have he : (fun p : Ortho k × Sample k m => hyperMass P p.1 n p.2) =
      (fun t : (Ortho k × Mat k m) × ((Fin k → ℤ) × (Fin m → ℤ)) => hmF P n t.1 t.2) ∘
      fun p : Ortho k × Sample k m => ((p.1, p.2.1), spatialCell n p.2.2) := rfl
  rw [he]
  exact (hmF_joint P n).comp (hpair.prodMk hc)

/-- The part of an affine fiber on the hyperplane through the sample. -/
def hyperFiber (hk : 1 ≤ k) (K : Set (Z k m)) (V : Ortho k) (x : Sample k m) : Set (Z k m) :=
  {y ∈ fiber K x | inner ℝ (normal hk V) (y.1-x.2.1) = 0}

/-- The extra output coordinate is zero on the original space. -/
private def hmLift (k m : ℕ) (x : Z k m) : Z k (m+1) :=
  (x.1, WithLp.toLp 2 (Fin.cons 0 fun i => x.2 i))

private lemma hmLift_isometry (k m : ℕ) : Isometry (hmLift k m) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [Prod.dist_eq, Prod.dist_eq]
  congr 1
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
  simp [hmLift]

/-- One more row holds the normal. -/
private def hmRow (hk : 1 ≤ k) (A : Mat k m) (V : Ortho k) : Mat k (m+1) :=
  Matrix.of (Fin.cons (fun l => normal hk V l) fun i => A i)

private lemma hmRow_PA (hk : 1 ≤ k) (A : Mat k m) (V : Ortho k) (x y : Z k m) :
    PA (hmRow hk A V) (hmLift k m y) = PA (hmRow hk A V) (hmLift k m x) ↔
      PA A y = PA A x ∧ inner ℝ (normal hk V) (y.1-x.1) = 0 := by
  have h0 (z : Z k m) : PA (hmRow hk A V) (hmLift k m z) 0 = -inner ℝ (normal hk V) z.1 := by
    change (0:ℝ) - ∑ l, normal hk V l * z.1 l = _
    rw [PiLp.inner_apply, zero_sub]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by simp [mul_comm]
  have hs (z : Z k m) (i : Fin m) : PA (hmRow hk A V) (hmLift k m z) i.succ = PA A z i := rfl
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      rw [← hs, ← hs, h]
    · have h1 := congrArg (fun u : E (m+1) => u 0) h
      simp only [h0] at h1
      rw [inner_sub_right]
      linarith
  · rintro ⟨h1, h2⟩
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [h0, h0]
      rw [inner_sub_right] at h2
      linarith
    · rw [hs, hs, h1]

/-- The frames and samples for which the hyperplane part of the fiber has zero j-measure form a
Borel set. -/
theorem measurable_hyperFiber_null (hk : 1 ≤ k) {K : Set (Z k m)} (hK : IsCompact K) (hj : 1 ≤ j) :
    MeasurableSet {p : Ortho k × Sample k m |
      Measure.hausdorffMeasure (j:ℝ≥0) (hyperFiber hk K p.1 p.2) = 0} := by
  have hK' : IsCompact (hmLift k m '' K) := hK.image (hmLift_isometry k m).continuous
  have hrow : Continuous fun p : Ortho k × Sample k m => hmRow hk p.2.1 p.1 := by
    refine continuous_matrix fun i l => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
        ((continuous_normal hk).comp continuous_fst)
    · exact continuous_snd.fst.matrix_elem i l
  have hmap : Continuous fun p : Ortho k × Sample k m =>
      ((hmRow hk p.2.1 p.1, hmLift k m p.2.2) : Sample k (m+1)) :=
    hrow.prodMk ((hmLift_isometry k m).continuous.comp continuous_snd.snd)
  have hO : SecondCountableTopology (Ortho k) :=
    inferInstanceAs (SecondCountableTopology {M : Fin k → Fin k → ℝ | Matrix.of M ∈ Ortho k})
  have hM : SecondCountableTopology (Mat k m) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))
  have h := hmap.measurable (measurable_fiber_null hK' hj)
  convert h using 1
  ext p
  simp only [mem_preimage, mem_setOf_eq]
  have he : fiber (hmLift k m '' K) (hmRow hk p.2.1 p.1, hmLift k m p.2.2) =
      hmLift k m '' hyperFiber hk K p.1 p.2 := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      have := (hmRow_PA hk p.2.1 p.1 p.2.2 y).mp hz
      exact ⟨y, ⟨⟨hy, this.1⟩, this.2⟩, rfl⟩
    · rintro ⟨y, ⟨⟨hy, h1⟩, h2⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, (hmRow_PA hk p.2.1 p.1 p.2.2 y).mpr ⟨h1, h2⟩⟩
  rw [he, (hmLift_isometry k m).hausdorffMeasure_image (Or.inl (by positivity))]

/-- Replacing the column in the direction of the normal does not change the graph
over the hyperplane. -/
theorem replace_apply_of_orthogonal (hk : 1 ≤ k) (A : Mat k m) (V : Ortho k) (C : Mat 1 m)
    {h : E k} (hh : inner ℝ (normal hk V) h = 0) :
    Matrix.toEuclideanLin (replaceColumns A V C) h = Matrix.toEuclideanLin A h := by
  have hc : coords hk V h = 0 := by
    rw [← norm_eq_zero, coords_one, hh, abs_zero]
  have h1 := congrFun (proj_replaceColumns hk A V C) ((h, 0) : Z k m)
  have h2 := congrArg Prod.snd h1
  simp only [proj, hc, map_zero, add_zero, PA, zero_sub] at h2
  exact neg_injective h2

/-- The hyperplane part of a fiber does not depend on the column in the direction of the normal.
-/
theorem hyperFiber_replace (hk : 1 ≤ k) (K : Set (Z k m)) (A : Mat k m) (V : Ortho k) (C : Mat 1 m)
    (x : Z k m) : hyperFiber hk K V (replaceColumns A V C, x) = hyperFiber hk K V (A, x) := by
  ext y
  simp only [hyperFiber, fiber, mem_setOf_eq, and_congr_left_iff, and_congr_right_iff]
  intro hy _
  have h := replace_apply_of_orthogonal hk A V C hy
  simp only [map_sub] at h
  simp only [PA]
  have e1 : (y.2 - Matrix.toEuclideanLin A y.1) - (x.2 - Matrix.toEuclideanLin A x.1) =
      ((y.2 - Matrix.toEuclideanLin (replaceColumns A V C) y.1) -
        (x.2 - Matrix.toEuclideanLin (replaceColumns A V C) x.1)) := by
    have e2 : (y.2 - Matrix.toEuclideanLin A y.1) - (x.2 - Matrix.toEuclideanLin A x.1) =
        ((y.2 - Matrix.toEuclideanLin (replaceColumns A V C) y.1) -
        (x.2 - Matrix.toEuclideanLin (replaceColumns A V C) x.1)) +
        ((Matrix.toEuclideanLin (replaceColumns A V C) y.1 -
          Matrix.toEuclideanLin (replaceColumns A V C) x.1) -
        (Matrix.toEuclideanLin A y.1 - Matrix.toEuclideanLin A x.1)) := by abel
    rw [e2, h, sub_self, add_zero]
  rw [← sub_eq_zero, ← e1, sub_eq_zero]

/-- The conditional cell mass does not depend on the column in the direction of the normal. -/
theorem hyperMass_replace (P : Chart k m) (A : Mat k m) (V : Ortho k) (C : Mat 1 m) (n : ℕ)
    (x : Z k m) : hyperMass P V n (replaceColumns A V C, x) = hyperMass P V n (A, x) := by
  simp only [hyperMass, replaceColumns_replaceColumns]

end NullSections
