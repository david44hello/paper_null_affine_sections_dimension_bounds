-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Points on null affine sections

The main results, their consequences and the special ranges follow
the definitions. The solution library supplies the proofs.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-- Euclidean `n`-space `ℝⁿ`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The section `K ∩ (x + V)`, a k-plane section when V has dimension k. -/
def sectionAt {n : ℕ} (K : Set (E n)) (V : Submodule ℝ (E n)) (x : E n) : Set (E n) :=
  K ∩ ((fun v ↦ x + v) '' (V : Set (E n)))

/-- The Grassmannian `G(n, k)` of `k`-dimensional linear subspaces of `ℝⁿ`. -/
def Gr (n k : ℕ) : Type := {V : Submodule ℝ (E n) // Module.finrank ℝ V = k}

/-- The standard operator-norm metric on `G(n, k)`: `dist V W = ‖P_V - P_W‖`. -/
instance instMetricSpaceGr (n k : ℕ) : MetricSpace (Gr n k) :=
  MetricSpace.induced (fun V : Gr n k ↦ V.1.starProjection) (by
      intro V W h
      dsimp only at h
      apply Subtype.ext
      apply le_antisymm
      · intro x hx
        have h1 : V.1.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
        rw [h] at h1
        rw [← h1]
        exact Submodule.starProjection_apply_mem W.1 x
      · intro x hx
        have h1 : W.1.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hx
        rw [← h] at h1
        rw [← h1]
        exact Submodule.starProjection_apply_mem V.1 x) inferInstance

/-- The Borel measurable structure on `G(n, k)` induced by its metric topology. -/
instance instMeasurableSpaceGr (n k : ℕ) : MeasurableSpace (Gr n k) := borel (Gr n k)

instance instBorelSpaceGr (n k : ℕ) : BorelSpace (Gr n k) := ⟨rfl⟩

/-- The coordinate `k`-plane spanned by the first `k` standard basis vectors of `ℝⁿ`. -/
def stdSubspace (n k : ℕ) (hk : k ≤ n) : Gr n k :=
  ⟨Submodule.span ℝ (range fun i : Fin k ↦ (EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ) : E n)),
    (congrArg (fun f : Fin k → E n ↦ Module.finrank ℝ (Submodule.span ℝ (range f)))
      (funext fun i ↦ (EuclideanSpace.basisFun_apply (Fin n) ℝ (Fin.castLE hk i)).symm)).trans
      ((finrank_span_eq_card ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent.comp
        (Fin.castLE hk) (Fin.castLE_injective hk))).trans (Fintype.card_fin k))⟩

/-- Action of the orthogonal group `O(n)` on `G(n, k)`. -/
def rotate {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) (V : Gr n k) : Gr n k :=
  ⟨V.1.map (Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ)),
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ ((WithLp.toLp_injective 2).comp
      ((Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := Q))).comp
        (WithLp.ofLp_injective 2))) V.1)).symm.trans V.2⟩

/-- The orthogonal group `O(n)` is compact. -/
instance instCompactSpaceOrthogonal (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  (inferInstance : CompactSpace (unitary (Matrix (Fin n) (Fin n) ℝ)))

/-- The invariant probability obtained by rotating the coordinate k-plane with normalized Haar measure. -/
def grassmannian (n k : ℕ) (hk : k ≤ n) : Measure (Gr n k) :=
  (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.orthogonalGroup (Fin n) ℝ))).map fun Q ↦ rotate Q (stdSubspace n k hk)
/-- Graph coordinates `ℝᵏ × ℝᵐ` with product norm. -/
abbrev Z (k m : ℕ) : Type := E k × E m

/-- Real `m × k` matrices `ℝ^{m × k}`, equipped with the entrywise sup norm. -/
abbrev Mat (k m : ℕ) : Type := Matrix (Fin m) (Fin k) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

instance instNormedAddCommGroupMat (k m : ℕ) : NormedAddCommGroup (Mat k m) :=
  Matrix.normedAddCommGroup

instance instNormedSpaceMat (k m : ℕ) : NormedSpace ℝ (Mat k m) :=
  Matrix.normedSpace

/-- Projection `P_A(y, z) = z - A y`. -/
def PA {k m : ℕ} (A : Mat k m) (x : Z k m) : E m :=
  x.2 - Matrix.toEuclideanLin A x.1

/-- Closed matrix box `[-B, B]^{m × k}`. -/
def matBox (k m : ℕ) (B : ℝ) : Set (Mat k m) :=
  {A | ∀ i j, |A i j| ≤ B}

/-- Pushforward kernel `A ↦ (P_A)_# (σ A)` from an s-finite spatial kernel `σ`. -/
def pushPAKernel {k m : ℕ} (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] :
    ProbabilityTheory.Kernel (Mat k m) (E m) :=
  have continuous_PA : Continuous (fun p : Mat k m × Z k m ↦ PA p.1 p.2) := by
      have hlin : Continuous (fun p : Mat k m × E k ↦ Matrix.toEuclideanLin p.1 p.2) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
        change Continuous fun p : Mat k m × E k ↦ ∑ j : Fin k, p.1 i j * p.2 j
        refine continuous_finsetSum _ fun j _ ↦ ?_
        exact (continuous_fst.matrix_elem i j).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd)
      exact (continuous_snd.comp continuous_snd).sub
        (hlin.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  ⟨fun A ↦ (σ A).map (PA A), by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun A ↦ ((σ A).map (PA A)) s) =
        fun A ↦ ∫⁻ x, s.indicator 1 (PA A x) ∂(σ A) := by
      funext A
      have hPA_meas : Measurable (PA A) :=
        continuous_PA.comp (continuous_const.prodMk continuous_id) |>.measurable
      rw [Measure.map_apply hPA_meas hs, ← lintegral_indicator_one (hPA_meas hs)]
      rfl
    rw [heq]
    have hf : Measurable (fun p : Mat k m × Z k m ↦ s.indicator (1 : E m → ℝ≥0∞) (PA p.1 p.2)) :=
      (measurable_const.indicator hs).comp continuous_PA.measurable
    exact hf.lintegral_kernel_prod_right'⟩

/-- Half-open dyadic spatial cell index at level `j` (side `2⁻ʲ`). -/
def spatialCell {k m : ℕ} (j : ℕ) (x : Z k m) : (Fin k → ℤ) × (Fin m → ℤ) :=
  (fun i ↦ ⌊(2 : ℝ) ^ j * x.1 i⌋, fun i ↦ ⌊(2 : ℝ) ^ j * x.2 i⌋)

/-- Half-open dyadic spatial cube at level `j` with index `q`. -/
def spatialCube {k m : ℕ} (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) : Set (Z k m) :=
  {x | spatialCell j x = q}

/-- Half-open dyadic output cell index at level `j` (side `2⁻ʲ`). -/
def outputCell {m : ℕ} (j : ℕ) (u : E m) : Fin m → ℤ :=
  fun i ↦ ⌊(2 : ℝ) ^ j * u i⌋

/-- Half-open dyadic output cube at level `j` with index `q`. -/
def outputCube {m : ℕ} (j : ℕ) (q : Fin m → ℤ) : Set (E m) :=
  {u | outputCell j u = q}

/-- For C ≥ 0 and t > 0, each closed t-ball has mass at most C t^D. -/
def BallBoundAt {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (D C t : ℝ) : Prop :=
  ∀ x : X, μ (Metric.closedBall x t) ≤ ENNReal.ofReal (C * t ^ D)

/-- For C ≥ 0, the closed-ball bound of exponent D holds at every 0 < t ≤ 1. -/
def AllScaleBallBound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (D C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → BallBoundAt μ D C t

/-- For an s-finite kernel this bind gives the joint measure `dΓ(A, x) = dξ(A) dσ_A(x)`. -/
def jointSpatialMeasure {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)) : Measure (Mat k m × Z k m) :=
  ξ.bind fun A ↦ (σ A).map (Prod.mk A)


/-- Dyadic side at level n. -/
def side (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))

/-- Points of K on sections of zero j-dimensional Hausdorff measure for integer j. -/
def nullSet {n k : ℕ} (K : Set (E n)) (j : ℕ) (V : Gr n k) : Set (E n) :=
  {x ∈ K | Measure.hausdorffMeasure (j : ℝ≥0) (sectionAt K V.1 x) = 0}

/-- Restrict a spatial kernel `σ` to a measurable event `E ⊆ Mat k m × Z k m` on each fiber. -/
def restrictSpatialKernel {k m : ℕ} (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (E : Set (Mat k m × Z k m)) (hE : MeasurableSet E) :
    ProbabilityTheory.Kernel (Mat k m) (Z k m) :=
  ⟨fun A ↦ (σ A).restrict (Prod.mk A ⁻¹' E), by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun A ↦ (σ A).restrict (Prod.mk A ⁻¹' E) s) =
        fun A ↦ ∫⁻ x, (E ∩ (univ ×ˢ s)).indicator 1 (A, x) ∂(σ A) := by
      funext A
      rw [Measure.restrict_apply hs, ← lintegral_indicator_one
        (hs.inter (measurable_prodMk_left hE))]
      congr 1; funext x
      by_cases h1 : x ∈ s <;> by_cases h2 : (A, x) ∈ E <;> simp [Set.indicator, h1, h2]
    rw [heq]
    exact (measurable_const.indicator (hE.inter (MeasurableSet.univ.prod hs))).lintegral_kernel_prod_right'⟩

end NullSections

namespace NullSections


open ProbabilityTheory
variable {m k : ℕ}

abbrev Sample (k m : ℕ) := Mat k m × Z k m

/-- Matrix Lebesgue volume is product Lebesgue measure on the entries. -/
def matrixVolume (k m : ℕ) : Measure (Mat k m) :=
  (volume : Measure (Fin m → Fin k → ℝ)).map Matrix.of

/-- Matrix Lebesgue volume restricted to the entrywise B-box, used with B > 0. -/
def matrixLaw (k m : ℕ) (B : ℝ) : Measure (Mat k m) :=
  (matrixVolume k m).restrict (matBox k m B)

/-- The part of K on the affine fiber of a sample. -/
def fiber (K : Set (Z k m)) (p : Sample k m) : Set (Z k m) :=
  {y ∈ K | PA p.1 y = PA p.1 p.2}

/-- A finite direction law and a uniformly finite spatial kernel in graph coordinates. -/
structure Chart (k m : ℕ) where
  K : Set (Z k m)
  ξ : Measure (Mat k m)
  σ : Kernel (Mat k m) (Z k m)
  finiteLaw : IsFiniteMeasure ξ
  finiteKernel : IsFiniteKernel σ

attribute [instance] Chart.finiteLaw Chart.finiteKernel

namespace Chart

def joint (P : Chart k m) := jointSpatialMeasure P.ξ P.σ
def avg (P : Chart k m) := P.ξ.bind P.σ
def out (P : Chart k m) := pushPAKernel P.σ
def mass (P : Chart k m) := P.joint univ

def q (P : Chart k m) (n : ℕ) (p : Sample k m) : ℝ :=
  (P.avg (spatialCube n (spatialCell n p.2))).toReal

def f (P : Chart k m) (n : ℕ) (p : Sample k m) : ℝ :=
  (P.σ p.1 (spatialCube n (spatialCell n p.2))).toReal

def pOut (P : Chart k m) (n : ℕ) (p : Sample k m) : ℝ :=
  (P.out p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal

def product (P : Chart k m) (n : ℕ) (p : Sample k m) : ℝ :=
  P.q n p * P.pOut n p

/-- K is compact. The law is carried by the B-box. Almost every kernel value is supported on K, with mass and s-ball constant at most M for M > 0. Almost every sample has null j-section. -/
structure Valid (P : Chart k m) (j : ℕ) (s B M : ℝ) : Prop where
  compact : IsCompact P.K
  chart : P.ξ (matBox k m B)ᶜ = 0
  onK : ∀ᵐ A ∂P.ξ, P.σ A P.Kᶜ = 0
  bounded : ∀ᵐ A ∂P.ξ, P.σ A univ ≤ ENNReal.ofReal M
  growth : ∀ᵐ A ∂P.ξ, AllScaleBallBound (P.σ A) s M
  zero : ∀ᵐ p ∂P.joint, Measure.hausdorffMeasure (j : ℝ≥0) (fiber P.K p) = 0

/-- Measurable restriction, with the individual measures and both marginals recomputed. -/
def cut (P : Chart k m) (S : Set (Sample k m)) (hS : MeasurableSet S) : Chart k m where
  K := P.K
  ξ := P.ξ
  σ := restrictSpatialKernel P.σ S hS
  finiteLaw := P.finiteLaw
  finiteKernel := by
    obtain ⟨C, hc, h⟩ := P.finiteKernel.exists_univ_le
    exact ⟨C, hc, fun A ↦ (Measure.restrict_le_self univ).trans (h A)⟩

end Chart

/-- Lower integral of the indexed sample masses, an ordinary nonnegative integral when measurable. -/
def weighted {ι : Type} [MeasurableSpace ι] (ρ : Measure ι)
    (P : ι → Chart k m) (S : ι → Set (Sample k m)) : ℝ≥0∞ :=
  ∫⁻ i, (P i).joint (S i) ∂ρ

end NullSections

namespace NullSections
variable {k m : ℕ}
namespace Chart

/-- Almost surely, J is the extended lower limit of the log quotients at positive
levels. Lean assigns zero at level zero or when the cell product vanishes. -/
def lowerLogExponent (P : Chart k m) (p : Sample k m) : EReal :=
  liminf (fun n ↦ ((Real.log (P.product n p) / Real.log (side n) : ℝ) : EReal)) atTop

end Chart

end NullSections

namespace NullSections


variable {k m : ℕ}

/-- Domination by a finite multiple of volume on the same box, including the invariant chart case. -/
def BoundedDensity (P : Chart k m) (B : ℝ) : Prop :=
  ∃ c : ℝ≥0, P.ξ ≤ (c : ℝ≥0∞) • matrixLaw k m B

/-- Row transformations for a label, invertible when all widths are positive. -/
structure Frame (k m : ℕ) where
  center : Mat k m
  orth : Matrix.orthogonalGroup (Fin m) ℝ
  width : Fin m → ℝ

def Frame.H (L : Frame k m) : ℝ := ∏ i, L.width i

def Frame.scaling (L : Frame k m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ (L.width i)⁻¹) * L.orth.val

def Frame.transform (L : Frame k m) (A : Mat k m) : Mat k m :=
  L.scaling * (A - L.center)

/-- Measurable, disjoint and exhaustive labeling by a finite set. -/
structure Labels (k m d : ℕ) where
  label : Sample k m → Fin d
  meas : Measurable label
  rows : Fin d → Frame k m

namespace Labels
variable {d : ℕ}

def part (L : Labels k m d) (P : Chart k m) (i : Fin d) :=
  P.cut {p | L.label p = i} (L.meas (measurableSet_singleton i))

/-- At side r, at most r^(−C) labels, widths in [r^C,1] and transformed
matrices in the B-box at almost every sample. -/
def Fits (L : Labels k m d) (P : Chart k m) (n : ℕ) (C B : ℝ) : Prop :=
  (d : ℝ) ≤ side n ^ (-C) ∧
  (∀ i a, side n ^ C ≤ (L.rows i).width a ∧ (L.rows i).width a ≤ 1) ∧
  ∀ᵐ p ∂P.joint, (L.rows (L.label p)).transform p.1 ∈ matBox k m B

end Labels

/-- Matrix Lebesgue volume on any measurable region inside the B-box.
The region may be the whole box or any smaller chart. -/
def Chart.MatrixRegion (P : Chart k m) (B : ℝ) : Prop :=
  ∃ U : Set (Mat k m), MeasurableSet U ∧ P.ξ = (matrixLaw k m B).restrict U

/-- Corollary 4.2 for k ≥ 2. Fix B,M,ε > 0 and C ≥ 1. For small dyadic r,
take any valid chart with matrix volume and spatial support in the B-ball.
Use any partition satisfying Labels.Fits at r. Both numerator masses use the
label. The denominator is the original individual mass. Its vanishing counts
as failure, as does any negative value. -/
def RatioLabels (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C ε : ℝ, 0 < B → 0 < M → 1 ≤ C → 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ (P : Chart k m),
      P.Valid j s B M → P.MatrixRegion B → P.K ⊆ Metric.closedBall 0 B →
      ∀ {d : ℕ} (L : Labels k m d), L.Fits P n C B →
      P.joint {p | 0 ≥ P.f n p ∨
        side n ^ (-ε) * (L.rows (L.label p)).H ^ (k-2) * side n ^ s <
          (L.part P (L.label p)).q n p * (L.part P (L.label p)).pOut n p / P.f n p} ≤
        ENNReal.ofReal (side n ^ c)

/-- The joint law is measurable in the index. The kernel is jointly measurable in index and matrix. -/
def MeasurableFamily {ι : Type} [MeasurableSpace ι] (P : ι → Chart k m) : Prop :=
  Measurable (fun i ↦ (P i).joint) ∧
  Measurable (fun p : ι × Mat k m ↦ (P p.1).σ p.2)

/-- Proposition 4.1. Fix B,M,ε > 0 and C,D ≥ 1. For small dyadic r, take any
measurable family of valid matrix-volume charts in the B-box. The spatial
radius and the total indexing mass are bounded by r^(−C). The total weighted
mass is bounded by M. The exceptional mass is measurable in the index. One
weighted bound covers all dyadic r^D ≤ T ≤ 1, counting f ≤ 0 as failure. -/
def MeasurableRatio (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C D ε : ℝ, 0 < B → 0 < M → 1 ≤ C → 1 ≤ D → 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ {ι : Type} [MeasurableSpace ι] (ρ : Measure ι) (P : ι → Chart k m),
      ρ univ ≤ ENNReal.ofReal (side n ^ (-C)) →
      (∀ i, (P i).Valid j s B M ∧ (P i).MatrixRegion B ∧
        (P i).K ⊆ Metric.closedBall 0 (side n ^ (-C))) →
      MeasurableFamily P →
      (∫⁻ i, (P i).mass ∂ρ) ≤ ENNReal.ofReal M →
      Measurable (fun i ↦ (P i).joint {p | ∃ l : ℕ, side n ^ D ≤ side l ∧
        (0 ≥ (P i).f l p ∨ side n ^ (-ε) * side l ^ s <
          ((P i).q l p * (P i).pOut l p) / (P i).f l p)}) ∧
      weighted ρ P (fun i ↦ {p | ∃ l : ℕ, side n ^ D ≤ side l ∧
        (0 ≥ (P i).f l p ∨ side n ^ (-ε) * side l ^ s <
          ((P i).q l p * (P i).pOut l p) / (P i).f l p)}) ≤
        ENNReal.ofReal (side n ^ c)

end NullSections

namespace NullSections.Tube
open scoped InnerProductSpace

/-- Oriented unit directions, with both signs included. -/
abbrev Direction (p : ℕ) := Metric.sphere (0 : E p) 1

/-- Standard surface area, from Euclidean volume in polar coordinates. -/
abbrev surface (p : ℕ) : Measure (Direction p) := (volume : Measure (E p)).toSphere

variable {p : ℕ}

/-- For t > 0, the open t-neighborhood of the centered unit segment. -/
def segmentTube (t : ℝ) (ω : Direction p) : Set (E p) :=
  {x | ∃ a : ℝ, |a| ≤ 1 / 2 ∧ ‖x - a • (ω : E p)‖ < t}

/-- For t > 0, the open flat cylinder of length one and radius t. -/
def cylinder (t : ℝ) (ω : Direction p) : Set (E p) :=
  {x | |⟪x, (ω : E p)⟫_ℝ| < 1 / 2 ∧
    ‖x - ⟪x, (ω : E p)⟫_ℝ • (ω : E p)‖ < t}

/-- Translate a centered body by an arbitrary vector. -/
def translate (c : E p) (B : Set (E p)) : Set (E p) := (fun x ↦ x - c) ⁻¹' B

/-- The denominator is the volume of every translate by `volume_translate`. -/
def maximal (B : Direction p → Set (E p)) (f : E p → ℝ≥0∞) (ω : Direction p) : ℝ≥0∞ :=
  (⨆ c : E p, ∫⁻ x in translate c (B ω), f x) / volume (B ω)

/-- For measurable data and bodies of positive finite volume, the lower integral of the pth power of the translated maximal average. -/
def moment (B : Direction p → Set (E p)) (f : E p → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, maximal B f ω ^ p ∂surface p

/-- Corollary 9.1 of *Local smoothing for the Euclidean wave equation*, October 25, 2026, Kakeya part only. For p ≥ 2, 0 < t ≤ 1 and measurable real
functions of finite pth moment, take the pth power of the norm estimate.
The logarithmic exponent changes from 4/p_c to 2(p−1) since p_c = 2p/(p−1).
The constant absorbs the same power. -/
def WaveKakeya (p : ℕ) : Prop :=
  2 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ f : E p → ℝ, Measurable f → (∫⁻ x, ENNReal.ofReal |f x| ^ p) ≠ ∞ →
      moment (segmentTube t) (fun x ↦ ENNReal.ofReal |f x|) ≤
        ENNReal.ofReal (C * Real.log (2 / t) ^ (2 * (p - 1))) *
          ∫⁻ x, ENNReal.ofReal |f x| ^ p

end NullSections.Tube

namespace NullSections

namespace Shading

open Tube

/-- Consequence of Guth, Wang and Zahl, Theorem 1.1 and Remark 1.2. For each
sufficiently small radius, require a common measurable set to occupy the
given volume fraction of a translate of each flat cylinder. The directions
are separated even after orientation reversal. The constant absorbs the
cross-sectional area factor. Each family has distinct matrix labels. -/
def SeparatedTubes : Prop :=
  ∀ β : ℝ, 0 < β → ∃ η δ c : ℝ, 0 < η ∧ 0 < δ ∧ 0 < c ∧
    ∀ t : ℝ, 0 < t → t ≤ δ → t ≤ 1 → ∀ S : Set (E 3), MeasurableSet S →
    ∀ (V : Finset (Mat 1 2)) (ω : Mat 1 2 → Direction 3),
    (∀ v ∈ V, ∀ w ∈ V, v ≠ w →
      t ≤ dist (ω v : E 3) (ω w : E 3) ∧ t ≤ dist (ω v : E 3) (-(ω w : E 3))) →
    (∀ v ∈ V, ∃ x : E 3, ENNReal.ofReal (t ^ η) * volume (cylinder t (ω v)) ≤
      volume (S ∩ translate x (cylinder t (ω v)))) →
    ENNReal.ofReal (c * t ^ β * V.card * t ^ 2) ≤ volume S

end Shading

variable {k m j : ℕ} {s B M : ℝ}

/-- Theorem 1.1. Fix compact K, m ≥ 1 and integer 1 ≤ j < k. Given Corollary 9.1
of the wave preprint in dimension m+1, the upper bound holds for almost every k-plane. -/
theorem null_sections (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (wave : Tube.WaveKakeya (m+1)) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (m+(j:ℝ)) ((m+(dimH K).toReal)/2)) := by sorry

/-- Theorem 1.2. For compact K, m ≥ 1, integer 1 ≤ j < k and m+j ≤ b < dimH K,
assume Corollary 9.1 of the wave preprint in dimension m+1. The estimate applies
to the directions where the point set has dimension strictly greater than b. -/
theorem exceptional_directions (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (wave : Tube.WaveKakeya (m+1))
    (b : ℝ) (hb : m+(j:ℝ) ≤ b) (hH : b < (dimH K).toReal) :
    dimH {V : Gr (m+k) k | ENNReal.ofReal b < dimH (nullSet K j V)} ≤
      ENNReal.ofReal ((m:ℝ)*k - max 0 (min (2*b-m-(dimH K).toReal) (b-m-1))) := by sorry

/-- Proposition 2.1. Assume m ≥ 1, integer 1 ≤ j < k, m+j < s < m+k, B,M > 0,
a valid chart with bounded density on the B-box, and Corollary 9.1 of the wave
preprint in dimension m+1. The product has lower exponent at least 2s almost
surely, also under each fixed measurable joint restriction. -/
theorem mass_product (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (_hn : s < (m:ℝ)+k)
    (P : Chart k m) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hd : BoundedDensity P B)
    (wave : Tube.WaveKakeya (m+1)) :
    (∀ᵐ p ∂P.joint, ((2*s:ℝ) : EReal) ≤ P.lowerLogExponent p) ∧
      ∀ (S : Set (Sample k m)) (hS : MeasurableSet S),
      ∀ᵐ p ∂(P.cut S hS).joint, ((2*s:ℝ) : EReal) ≤ (P.cut S hS).lowerLogExponent p := by sorry

/-- Proposition 4.1. Assume m ≥ 1, integer 1 ≤ j < k, m+j < s < m+k and
Corollary 9.1 of the wave preprint in dimension m+1. Under the family and mass
bounds in MeasurableRatio with B,M,ε > 0 and C,D ≥ 1, the failure masses are
measurable and one weighted bound covers all dyadic r^D ≤ T ≤ 1 for small dyadic r. -/
theorem moving_measurable (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (_hn : s < (m:ℝ)+k)
    (wave : Tube.WaveKakeya (m+1)) :
    MeasurableRatio k m j s := by sorry

/-- Corollary 4.2. Assume m ≥ 1, integer 1 ≤ j < k, m+j < s < m+k and
Corollary 9.1 of the wave preprint in dimension m+1. Under the chart and
partition bounds in RatioLabels with B,M,ε > 0 and C ≥ 1, only the numerator
masses are restricted to a label. The denominator uses the original measure. -/
theorem label_ratio (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hn : s < (m:ℝ)+k)
    (wave : Tube.WaveKakeya (m+1)) :
    RatioLabels k m j s := by sorry

/-- Theorem 1.1 at j = 1. For compact K with dimH K ≤ m+2, m ≥ 1 and k ≥ 2,
Corollary 9.1 of the wave preprint in dimension m+1 gives the bound m+1 for
almost every direction, regardless of packing dimension. -/
theorem zero_length (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hk : 1 < k) (hH : (dimH K).toReal ≤ (m:ℝ)+2)
    (wave : Tube.WaveKakeya (m+1)) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K 1 V) ≤ ENNReal.ofReal ((m:ℝ)+1) := by sorry

/-- For compact K with dimH K ≤ m+2, m ≥ 1 and k ≥ 2, Corollary 9.1 of the
wave preprint in dimension m+1 gives the singleton-section bound m+1 for
almost every direction. -/
theorem singleton_sections (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hk : 1 < k) (hd : dimH K ≤ (m : ℝ≥0∞) + 2)
    (wave : Tube.WaveKakeya (m+1)) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH {x | sectionAt K V.1 x = {x}} ≤ (m : ℝ≥0∞) + 1 := by sorry

/-- Theorem 1.1 in codimension two. For compact K and integer 1 ≤ j < k,
assume the separated-cylinder consequence of Guth, Wang and Zahl, Theorem 1.1
and Remark 1.2. The point bound holds for almost every direction. -/
theorem null_sections_shading {k j : ℕ} (K : Set (E (2+k))) (hK : IsCompact K)
    (hj : 1 ≤ j) (hjk : j < k) (shade : Shading.SeparatedTubes) :
    ∀ᵐ V ∂grassmannian (2+k) k (Nat.le_add_left k 2),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (2+(j:ℝ)) ((2+(dimH K).toReal)/2)) := by sorry

/-- Theorem 1.1 for compact K, m ≥ 1 and integer 1 ≤ j < k whenever the proposed
bound is at least 2m. This includes j ≥ m or dimH K ≥ 3m. No outside estimate. -/
theorem null_sections_direct (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hd : 2*(m:ℝ) ≤ max (m+(j:ℝ)) ((m+(dimH K).toReal)/2)) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (max (m+(j:ℝ)) ((m+(dimH K).toReal)/2)) := by sorry

/-- Theorem 1.2 for compact K, m ≥ 1, integer 1 ≤ j < k and m+j ≤ b < dimH K,
when m = 1 or dimH K ≥ b+m. No outside estimate. -/
theorem exceptional_exact_range (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (b : ℝ) (hb : m+(j:ℝ) ≤ b) (hH : b < (dimH K).toReal)
    (hr : m = 1 ∨ b + m ≤ (dimH K).toReal) :
    dimH {V : Gr (m+k) k | ENNReal.ofReal b < dimH (nullSet K j V)} ≤
      ENNReal.ofReal ((m:ℝ)*k - max 0 (min (2*b-m-(dimH K).toReal) (b-m-1))) := by sorry

/-- Proposition 2.1 for m ≥ 1, integer 1 ≤ j < k, s > max(m+j,2m), B,M > 0
and a valid chart with bounded density on the B-box. The bound holds almost
surely, also after each measurable restriction. No outside estimate or upper
restriction on s. -/
theorem mass_product_direct (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hd : 2*(m:ℝ) < s)
    (P : Chart k m) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hξ : BoundedDensity P B) :
    (∀ᵐ p ∂P.joint, ((2*s:ℝ) : EReal) ≤ P.lowerLogExponent p) ∧
      ∀ (S : Set (Sample k m)) (hS : MeasurableSet S),
      ∀ᵐ p ∂(P.cut S hS).joint, ((2*s:ℝ) : EReal) ≤ (P.cut S hS).lowerLogExponent p := by sorry

/-- Proposition 4.1 and Corollary 4.2 for m ≥ 1, integer 1 ≤ j < k and
s > max(m+j,2m). Keep the chart, family, mass and label conditions of
MeasurableRatio and RatioLabels with B,M,ε > 0, C ≥ 1 and, for the family,
D ≥ 1. No outside estimate or upper restriction on s. -/
theorem ratios_direct (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (hs : (m:ℝ)+j < s) (hd : 2*(m:ℝ) < s) :
    MeasurableRatio k m j s ∧ RatioLabels k m j s := by sorry

end NullSections
