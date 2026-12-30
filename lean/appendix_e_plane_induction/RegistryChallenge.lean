-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Topology.Algebra.Star.Real
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The compared statements with their definitions

The definitions are those of NullSections/Definitions.lean. The proofs of the eleven theorems at the end
are left open here. RegistrySolution.lean has the proved theorems.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Sections, planes and graph coordinates -/

section

/-- Euclidean `n`-space `ℝⁿ`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The affine `k`-plane section `K ∩ (x + V)`. -/
def sectionAt {n : ℕ} (K : Set (E n)) (V : Submodule ℝ (E n)) (x : E n) : Set (E n) :=
  K ∩ ((fun v ↦ x + v) '' (V : Set (E n)))

/-- The Grassmannian `G(n, k)` of `k`-dimensional linear subspaces of `ℝⁿ`. -/
def Gr (n k : ℕ) : Type := {V : Submodule ℝ (E n) // Module.finrank ℝ V = k}

/-- Orthogonal projections determine subspaces uniquely. -/
theorem starProjection_injective {n k : ℕ} :
    Function.Injective (fun V : Gr n k ↦ V.1.starProjection) := by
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
    exact Submodule.starProjection_apply_mem V.1 x

/-- The standard operator-norm metric on `G(n, k)`: `dist V W = ‖P_V - P_W‖`. -/
instance instMetricSpaceGr (n k : ℕ) : MetricSpace (Gr n k) :=
  MetricSpace.induced (fun V : Gr n k ↦ V.1.starProjection) starProjection_injective inferInstance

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

/-- The invariant probability on `G(n, k)`: the image of normalized Haar measure on `O(n)` under the
action on the coordinate plane. -/
def grassmannian (n k : ℕ) (hk : k ≤ n) : Measure (Gr n k) :=
  (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.orthogonalGroup (Fin n) ℝ))).map fun Q ↦ rotate Q (stdSubspace n k hk)

/-- Graph coordinates `ℝᵏ × ℝᵐ` with the maximum of the two Euclidean norms. -/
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

/-- Coordinate identification `ℝᵏ × ℝᵐ ≃L[ℝ] ℝ^{m + k}`. -/
def glueMK (m k : ℕ) : Z k m ≃L[ℝ] E (m + k) where
  toFun x := WithLp.toLp 2 (Fin.append (fun i ↦ x.2 i) (fun i ↦ x.1 i))
  invFun w := (WithLp.toLp 2 fun i ↦ w (Fin.natAdd m i), WithLp.toLp 2 fun i ↦ w (Fin.castAdd k i))
  map_add' x y := by ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  map_smul' c x := by ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  left_inv x := by ext i <;> simp
  right_inv w := by ext i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  continuous_invFun := by fun_prop

/-- Joint continuity of `(A, x) ↦ PA A x`. -/
theorem continuous_PA {k m : ℕ} : Continuous (fun p : Mat k m × Z k m ↦ PA p.1 p.2) := by
  have hlin : Continuous (fun p : Mat k m × E k ↦ Matrix.toEuclideanLin p.1 p.2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    change Continuous fun p : Mat k m × E k ↦ ∑ j : Fin k, p.1 i j * p.2 j
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact (continuous_fst.matrix_elem i j).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd)
  exact (continuous_snd.comp continuous_snd).sub
    (hlin.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))

/-- Pushforward kernel `A ↦ (P_A)_# (σ A)` from an s-finite spatial kernel `σ`. -/
def pushPAKernel {k m : ℕ} (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] :
    ProbabilityTheory.Kernel (Mat k m) (E m) :=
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

/-- Ball bound of exponent `D` and constant `C` at scale `t`. -/
def BallBoundAt {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (D C t : ℝ) : Prop :=
  ∀ x : X, μ (Metric.closedBall x t) ≤ ENNReal.ofReal (C * t ^ D)

/-- All-scale ball bound of exponent `D` and constant `C` for all `0 < t ≤ 1`. -/
def AllScaleBallBound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (D C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → BallBoundAt μ D C t

/-- Smooth (`C^∞`) compactly supported nonnegative probability density on `ℝᵐ`. -/
def SmoothProbDensity (m : ℕ) (ψ : E m → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ v, 0 ≤ ψ v) ∧ ∫ v, ψ v = 1

/-- Scale dilation `ψ_r(v) = r⁻ᵐ ψ(v / r)`. -/
def dilate (m : ℕ) (ψ : E m → ℝ) (r : ℝ) (v : E m) : ℝ :=
  r ^ (-(m : ℝ)) * ψ (r⁻¹ • v)

/-- Mollified projected density `[ψ_r * (P_A)_# μ](u) = ∫ ψ_r(u - P_A x) dμ(x)`. -/
def mollifyProj {k m : ℕ} (ψ : E m → ℝ) (r : ℝ) (μ : Measure (Z k m)) (A : Mat k m) (u : E m) : ℝ :=
  ∫ x : Z k m, dilate m ψ r (u - PA A x) ∂μ

/-- Joint output measure `dΛ(A, u) = dξ(A) dν_A(u)` formed via `Measure.bind`. -/
def jointOutputMeasure {k m : ℕ} (ξ : Measure (Mat k m))
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m)) : Measure (Mat k m × E m) :=
  ξ.bind fun A ↦ (ν A).map (Prod.mk A)

/-- Joint spatial measure `dΓ(A, x) = dξ(A) dσ_A(x)` formed via `Measure.bind`. -/
def jointSpatialMeasure {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)) : Measure (Mat k m × Z k m) :=
  ξ.bind fun A ↦ (σ A).map (Prod.mk A)

/-- Dyadic side at level n. -/
def side (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))

/-- The points of K on sections of zero j-dimensional Hausdorff measure, for a natural number j. -/
def nullSet {n k : ℕ} (K : Set (E n)) (j : ℕ) (V : Gr n k) : Set (E n) :=
  {x ∈ K | Measure.hausdorffMeasure (j : ℝ≥0) (sectionAt K V.1 x) = 0}

end

/-! ### Rotations -/

section
variable {n : ℕ}

/-- Linear isometry associated with an orthogonal matrix `Q ∈ O(n)`. -/
def orthIso (Q : Matrix.orthogonalGroup (Fin n) ℝ) : E n ≃ₗᵢ[ℝ] E n where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.toEuclideanLin (star (Q : Matrix (Fin n) (Fin n) ℝ)))
    (by
      rw [← Matrix.toLpLin_mul_same, Matrix.mem_unitaryGroup_iff.mp Q.2, Matrix.toLpLin_one])
    (by
      rw [← Matrix.toLpLin_mul_same, Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.toLpLin_one])
  norm_map' x := by
    have h1 : (Matrix.toEuclideanLin (star (Q : Matrix (Fin n) (Fin n) ℝ))) =
        (Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ)).adjoint :=
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint _
    have h2 : (Matrix.toEuclideanLin (star (Q : Matrix (Fin n) (Fin n) ℝ)))
        (Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x) = x := by
      have := Matrix.toLpLin_mul_same (p := 2) (star (Q : Matrix (Fin n) (Fin n) ℝ))
        (Q : Matrix (Fin n) (Fin n) ℝ)
      rw [Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.toLpLin_one] at this
      exact (LinearMap.congr_fun this x).symm
    change ‖Matrix.toEuclideanLin (Q : Matrix (Fin n) (Fin n) ℝ) x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← h1, h2]

end

/-! ### Charts of measures on sections -/

section
variable {m k : ℕ}

/-- A sample: a matrix A and a point x of its graph chart. -/
abbrev Sample (k m : ℕ) := Mat k m × Z k m

/-- Matrix Lebesgue volume is product Lebesgue measure on the entries. -/
def matrixVolume (k m : ℕ) : Measure (Mat k m) :=
  (volume : Measure (Fin m → Fin k → ℝ)).map Matrix.of

/-- Lebesgue measure on the matrices with all entries at most B in absolute value. -/
def matrixLaw (k m : ℕ) (B : ℝ) : Measure (Mat k m) :=
  (matrixVolume k m).restrict (matBox k m B)

/-- The part of the compact set on the affine fiber of a sample. -/
def fiber (K : Set (Z k m)) (p : Sample k m) : Set (Z k m) :=
  {y ∈ K | PA p.1 y = PA p.1 p.2}

/-- A finite measure ξ on matrices A and for each A a finite measure σ A in graph coordinates,
measurable in A, together with a set K. The graph of A stands for a k-plane. -/
structure Chart (k m : ℕ) where
  K : Set (Z k m)
  ξ : Measure (Mat k m)
  σ : ProbabilityTheory.Kernel (Mat k m) (Z k m)
  finiteLaw : IsFiniteMeasure ξ
  finiteKernel : ProbabilityTheory.IsFiniteKernel σ

attribute [instance] Chart.finiteLaw Chart.finiteKernel

namespace Chart

/-- The law of the pair (A, x), that is dξ(A) dσ_A(x). -/
def joint (P : Chart k m) := jointSpatialMeasure P.ξ P.σ

/-- The integral ∫ σ_A dξ(A) of the measures σ A, not divided by the mass of ξ. -/
def avg (P : Chart k m) := P.ξ.bind P.σ

/-- The image of σ A under the projection P_A along the plane. -/
def out (P : Chart k m) := pushPAKernel P.σ

/-- The total mass of the pairs (A, x). -/
def mass (P : Chart k m) := P.joint univ

/-- Mass that this integral of measures gives to the dyadic cell of side 2^(-n) around the sampled point. -/
def q (P : Chart k m) (n : ℕ) (p : Sample k m) : ℝ :=
  (P.avg (spatialCube n (spatialCell n p.2))).toReal

/-- Mass that the individual measure σ A gives to the same cell. -/
def f (P : Chart k m) (n : ℕ) (p : Sample k m) : ℝ :=
  (P.σ p.1 (spatialCube n (spatialCell n p.2))).toReal

/-- Mass that the projected measure gives to the dyadic cell around the projected point. -/
def pOut (P : Chart k m) (n : ℕ) (p : Sample k m) : ℝ :=
  (P.out p.1 (outputCube n (outputCell n (PA p.1 p.2)))).toReal

/-- The product of the integrated and the projected cell mass. -/
def product (P : Chart k m) (n : ℕ) (p : Sample k m) : ℝ :=
  P.q n p * P.pOut n p

/-- K is compact and carries almost every σ A, the matrices lie in the box of radius B, the masses
and the constants of the ball bound with exponent s are at most M, and almost every sampled point
lies on a section of K of zero j-dimensional measure. -/
structure Valid (P : Chart k m) (j : ℕ) (s B M : ℝ) : Prop where
  compact : IsCompact P.K
  chart : P.ξ (matBox k m B)ᶜ = 0
  onK : ∀ᵐ A ∂P.ξ, P.σ A P.Kᶜ = 0
  bounded : ∀ᵐ A ∂P.ξ, P.σ A univ ≤ ENNReal.ofReal M
  growth : ∀ᵐ A ∂P.ξ, AllScaleBallBound (P.σ A) s M
  zero : ∀ᵐ p ∂P.joint, Measure.hausdorffMeasure (j : ℝ≥0) (fiber P.K p) = 0

/-- The samples where at some dyadic side T with side n^D <= T <= 1 the product of the two cell
masses is larger than side n^(-ε) T^t times the individual cell mass. -/
def bad (P : Chart k m) (n : ℕ) (D ε t : ℝ) : Set (Sample k m) :=
  {p | ∃ l : ℕ, side n ^ D ≤ side l ∧
    side n ^ (-ε) * side l ^ t * P.f l p < P.product l p}

end Chart

/-- One problem of a family at side r = 2^(-n): valid with the constants s, B, M, Lebesgue measure
on the matrix box, and K in the ball of radius r^(-C). -/
def Moving (j : ℕ) (s B M C : ℝ) (n : ℕ) (P : Chart k m) : Prop :=
  P.Valid j s B M ∧ P.ξ = matrixLaw k m B ∧ P.K ⊆ Metric.closedBall 0 (side n ^ (-C))

/-- The sample mass of the sets S i, integrated over the index i. -/
def weighted {ι : Type} [MeasurableSpace ι] (ρ : Measure ι)
    (P : ι → Chart k m) (S : ι → Set (Sample k m)) : ℝ≥0∞ :=
  ∫⁻ i, (P i).joint (S i) ∂ρ

end

/-! ### Uniform frames and free columns -/

section
variable {m k l : ℕ}

/-- Orthonormal frames of ℝᵏ, written as orthogonal matrices. -/
abbrev Ortho (k : ℕ) := Matrix.orthogonalGroup (Fin k) ℝ

/-- Haar probability on the orthogonal group. -/
def frameLaw (k : ℕ) : Measure (Ortho k) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Ortho k))

/-- A sample together with a frame. -/
abbrev Draw (k m : ℕ) := Sample k m × Ortho k

/-- The law of a sample and an independent uniform frame. -/
def draws (P : Chart k m) := P.joint.prod (frameLaw k)

/-- The matrix whose values on the first l columns of the frame U are the columns of C and which
agrees with A on the other columns of U. -/
def replaceColumns (A : Mat k m) (U : Ortho k) (C : Mat l m) : Mat k m :=
  (Matrix.of fun i (j : Fin k) => if hj : j.val < l then C i ⟨j.val,hj⟩
    else (A * (U : Matrix (Fin k) (Fin k) ℝ)) i j) * star (U : Matrix (Fin k) (Fin k) ℝ)

end

/-! ### The bounds of the paper -/

section

/-- Statements about codimension m, plane dimension k, order j and a real bound. -/
abbrev Bounds := ℕ → ℕ → ℕ → ℝ → Prop

/-- The number α = (3-√5)/2 of Theorem 1.1. -/
def alpha : ℝ := (3 - Real.sqrt 5)/2

/-- The number φ = (1+√5)/2 of Theorem 1.1. -/
def phi : ℝ := (1 + Real.sqrt 5)/2

/-- Bound m k j s: for every compact K in ℝ^(m+k) and almost every k-plane V, the points of K whose
section parallel to V has zero j-dimensional measure form a set of dimension at most s.
The exceptional set of planes may depend on K. -/
def Bound : Bounds := fun m k j s =>
  ∀ K : Set (E (m+k)), IsCompact K →
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal s

/-- The number t of Theorem 1.2. -/
def tval (a : ℝ) : ℝ := (1+a^2/2)/(3-a+a^2)

/-- The number J₀ of Theorem 1.2. -/
def J0 (a : ℝ) : ℝ := 1+2*a-4*tval a

end

/-! ### The families of Section 2 -/

section
variable {m k l : ℕ}

/-- The number k-2d. The projected measures of a family have ball exponent m-(k-2d). -/
def loss (k : ℕ) (d : ℝ) : ℝ := k - 2*d

/-- The coordinates of y along the first l vectors of the frame U. -/
def coords (hl : l ≤ k) (U : Ortho k) (y : E k) : E l :=
  WithLp.toLp 2 fun i => (orthIso U).symm y (Fin.castLE hl i)

/-- The images of the first l vectors of the frame U under the matrix A. -/
def freeColumns (hl : l ≤ k) (A : Mat k m) (U : Ortho k) : Mat l m :=
  Matrix.of fun i j => (A * (U : Matrix (Fin k) (Fin k) ℝ)) i (Fin.castLE hl j)

/-- The projection T of equation (2.1) with l = b. It keeps the first l coordinates of y in the frame
and subtracts from z the values of A on the other k-l vectors of the frame. -/
def proj (hl : l ≤ k) (A : Mat k m) (U : Ortho k) (x : Z k m) : Z l m :=
  let y := coords hl U x.1
  (y, PA A x + Matrix.toEuclideanLin (freeColumns hl A U) y)

/-- The family of Section 2 with s = m+d. The mass is positive, the matrices have Lebesgue measure on
a box and the individual measures vanish outside it. On sections of zero j-dimensional measure they
have ball exponent s, their integral over the matrices has ball exponent m+2d, and almost every projected measure has
ball exponent m+2d-k. -/
structure SourceFamily (P : Chart k m) (j : ℕ) (d : ℝ) : Prop where
  positive : 0 < P.mass
  chart : ∃ B M : ℝ, 0 < B ∧ 0 < M ∧ P.Valid j ((m:ℝ)+d) B M ∧ P.ξ = matrixLaw k m B ∧
    (∀ A ∉ matBox k m B, P.σ A = 0) ∧
    AllScaleBallBound P.avg ((m:ℝ)+2*d) M ∧
    (∀ᵐ A ∂P.ξ, AllScaleBallBound (P.out A) ((m:ℝ)-loss k d) M)

/-- Equation (2.1) with exponent H: for each η > 0, almost every sample and frame, and all small
dyadic r, the individual mass of the points within Cr of the sample after the projection is at
least r^(H+η). The constant C is fixed. -/
def Tube (P : Chart k m) (hl : l ≤ k) (H : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∀ᵐ ω ∂draws P, ∀ᶠ n in atTop,
    ENNReal.ofReal (side n ^ (H+η)) ≤
      P.σ ω.1.1 {x | dist (proj hl ω.1.1 ω.2 x) (proj hl ω.1.1 ω.2 ω.1.2) ≤ C * side n}

/-- The bound U for the compact set of this chart alone, for almost every plane of dimension k-1
and sections of zero measure of order max(1, j-1). -/
def Previous (P : Chart k m) (j : ℕ) (U : ℝ) : Prop :=
  ∀ᵐ V ∂grassmannian (m+k) (k-1) ((Nat.sub_le k 1).trans (Nat.le_add_left k m)),
    dimH (nullSet (glueMK m k '' P.K) (max 1 (j-1)) V) ≤ ENNReal.ofReal U

end

/-! ### First cited result: the uniform comparison -/

section
variable {k m b l j : ℕ}

/-- Proposition 4.1 of the paper "A Hausdorff dimension bound for points on null affine sections"
at fixed dimensions and individual exponent s. At level n it holds for every measurable family of
problems, with constants uniform over the families: a finite positive indexing measure of mass
at most side n^(-C), compact sets in the ball of radius side n^(-C), individual measures with
masses and s-ball constants at most M on null sections, and integrated sample mass at most M.
The samples where the product of the two cell masses exceeds side n^(-ε) T^s times the
individual cell mass at some dyadic T >= side n^D have small weighted mass. -/
def PrintedComparison (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C D ε : ℝ, 0 < B → 0 < M → 1 ≤ C → 1 ≤ D → 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ {ι : Type} [MeasurableSpace ι] (ρ : Measure ι) (P : ι → Chart k m),
      ρ univ ≤ ENNReal.ofReal (side n ^ (-C)) →
      (∀ i, Moving j s B M C n (P i)) →
      Measurable (fun i ↦ (P i).joint) →
      Measurable (fun x : ι × Mat k m ↦ (P x.1).σ x.2) →
      MeasurableSet {x : ι × Z k m | x.2 ∈ (P x.1).K} →
      (∫⁻ i, (P i).mass ∂ρ) ≤ ENNReal.ofReal M →
      weighted ρ P (fun i ↦ (P i).bad n D ε s) ≤ ENNReal.ofReal (side n ^ c)

/-- The first cited result. Proposition 4.1 of "A Hausdorff dimension bound for points on null affine
sections" for all m >= 1, 1 <= j < k and m+j < s < m+k. It is assumed here, not proved. -/
def ComparisonInput : Prop :=
  ∀ (m k j : ℕ) (s : ℝ), 1 ≤ m → 1 ≤ j → j < k → (m:ℝ)+j < s → s < (m:ℝ)+k →
    PrintedComparison k m j s

end

/-! ### Second cited result: the projection along a line -/

section

/-- The line W spanned by (u, A u), where u is the last column of the frame U. -/
def graphLine {l m : ℕ} (hl : 1 ≤ l) (A : Mat l m) (U : Ortho l) : Submodule ℝ (E (m+l)) :=
  Submodule.span ℝ {glueMK m l (orthIso U (EuclideanSpace.single ⟨l-1,Nat.sub_lt hl Nat.one_pos⟩ (1:ℝ)),
    Matrix.toEuclideanLin A (orthIso U (EuclideanSpace.single ⟨l-1,Nat.sub_lt hl Nat.one_pos⟩ (1:ℝ))))}

/-- Mass of the ball of radius r about the projected sample, for the average over all
matrices with the same value on u, projected orthogonally off the line W. -/
def lineMass {l m : ℕ} (hl : 1 ≤ l) (R : Chart l m) (ω : Draw l m) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ C : Mat (l-1) m, R.σ (replaceColumns ω.1.1 ω.2 C)
    {x | dist ((graphLine hl ω.1.1 ω.2)ᗮ.starProjection (glueMK m l x))
      ((graphLine hl ω.1.1 ω.2)ᗮ.starProjection (glueMK m l ω.1.2)) ≤ r} ∂matrixVolume (l-1) m

/-- The second cited result, Theorem 7.1 of "The n-k+1 Dimension Bound for Singleton k-Plane Sections
Holds for Every Compact Set of Packing Dimension at Most n-k+2", with the orthogonal projection
off the line W, for l >= 3 and 0 < s <= D. It is assumed here, not proved. The sample gives a uniform direction u, the value v = A u in Lebesgue measure and
then a point of the projected average. -/
def LineInput : Prop :=
  ∀ (m l : ℕ) (hl : 1 ≤ l) (R : Chart l m) (s D B M : ℝ), 1 ≤ m → 3 ≤ l → 0 < s → s ≤ D →
    0 < B → 0 < M → IsCompact R.K → R.ξ = matrixLaw l m B → (∀ A ∉ matBox l m B, R.σ A = 0) →
    (∀ᵐ A ∂R.ξ, R.σ A R.Kᶜ = 0) → (∀ᵐ A ∂R.ξ, R.σ A univ ≤ ENNReal.ofReal M) →
    (∀ᵐ A ∂R.ξ, AllScaleBallBound (R.σ A) s M) → AllScaleBallBound R.avg D M →
    ∀ᵐ ω ∂draws R, ∀ a : ℝ, a < min ((m:ℝ)+l-1) (s+((l:ℝ)-2)*((D-s)/l)) →
      ∀ᶠ r in 𝓝[>] (0:ℝ), lineMass hl R ω r ≤ ENNReal.ofReal (r ^ a)

end

/-! ### Third cited result: the cutoff for a zero trace -/

section
variable {k m b : ℕ}

/-- The mollified pairing of the source and tests of one chart. -/
def pairing (Q : Chart k m) (ψ : E m → ℝ) (l : ℕ) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal (mollifyProj ψ (side l) Q.avg a.1 a.2) ∂jointOutputMeasure Q.ξ Q.out

/-- T is the trace of the measure R.avg on the projected measures: the limit in L² of the joint
output law under every smooth compactly supported probability mollification. -/
def IsTrace (R : Chart b m) (T : Mat b m × E m → ℝ) : Prop :=
  AEStronglyMeasurable T (jointOutputMeasure R.ξ R.out) ∧
    (∀ᵐ a ∂jointOutputMeasure R.ξ R.out, 0 ≤ T a) ∧
    ∀ ψ : E m → ℝ, SmoothProbDensity m ψ → Tendsto (fun n =>
      eLpNorm (fun a => mollifyProj ψ (side n) R.avg a.1 a.2 - T a) 2
        (jointOutputMeasure R.ξ R.out)) atTop (𝓝 0)

/-- The third cited result, Lemma 2.1 of "Affine sections of small lower box dimension and covers at
sparse scales", for one fixed chart with Lebesgue measure on the matrix box and the same exponents
D = m+g and B = m-h at all sides, where 0 <= h < g <= b. It is assumed here, not proved.
The trace exists by Lemma 3.1 of "Affine sections of small Hausdorff or packing dimension".
When its integral vanishes, there is for every 0 < β < (D+B)/2-m = (g-h)/2 a number a > 0 such that
for every ε > 0 and all small dyadic δ the pairing at side r is at most δ^(-ε) r^β for all
dyadic r with δ^a <= r <= 1. -/
def CutoffPrinted : Prop :=
  ∀ (b m : ℕ) (R : Chart b m) (g h B M : ℝ), 1 ≤ m → 1 ≤ b → 0 < B → 0 < M → 0 ≤ h →
    g ≤ b → h < g → IsCompact R.K → R.ξ = matrixLaw b m B → (∀ᵐ A ∂R.ξ, R.σ A R.Kᶜ = 0) →
    (∀ᵐ A ∂R.ξ, R.σ A univ ≤ ENNReal.ofReal M) → AllScaleBallBound R.avg ((m:ℝ)+g) M →
    (∀ᵐ A ∂R.ξ, AllScaleBallBound (R.out A) ((m:ℝ)-h) M) →
    ∃ T : Mat b m × E m → ℝ, IsTrace R T ∧
      (∫⁻ a, ENNReal.ofReal (T a) ∂jointOutputMeasure R.ξ R.out = 0 →
        ∀ ψ : E m → ℝ, SmoothProbDensity m ψ → ∀ β : ℝ, 0 < β → β < (g-h)/2 →
          ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ n : ℕ, side l ^ a ≤ side n →
            pairing R ψ n ≤ ENNReal.ofReal (side l ^ (-ε) * side n ^ β))

end

/-! ### The statements of the paper -/

/-- Theorem 1.1, given ComparisonInput. Let m >= 1 and k >= 2 be integers and K compact in ℝ^(m+k). For almost every
k-plane V the points of K on sections of zero length form a set of dimension at most
min(m+αk+2/3, φm+8φ/3-3). For an integer 2 <= j < k and zero j-dimensional measure the bound is m+max(j, αk+j/2). -/
theorem theorem_1_1 (cmp : ComparisonInput) (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (K : Set (E (m+k))) (hK : IsCompact K) :
    (∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K 1 V) ≤ ENNReal.ofReal (min (m+alpha*k+2/3) (phi*m+8*phi/3-3))) ∧
    ∀ j : ℕ, 2 ≤ j → j < k → ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (m+max (j:ℝ) (alpha*k+(j:ℝ)/2)) := by
  sorry

/-- Theorem 1.2, given ComparisonInput, LineInput and CutoffPrinted. Let 0.39 <= a <= 0.55, let m >= 1
and 1 <= j < k be integers, and j <= J₀k or t <= J₀. Then the bound is m+max(j, tk+0.7) for every compact K and
almost every k-plane V. -/
theorem theorem_1_2 (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted) (a : ℝ) (ha : 0.39 ≤ a) (ha' : a ≤ 0.55)
    (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (h : (j:ℝ) ≤ J0 a*k ∨ tval a ≤ J0 a) (K : Set (E (m+k))) (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (m+max (j:ℝ) (tval a*k+0.7)) := by
  sorry

/-- The bound m+max(j, 0.417k+0.7) of the abstract for integers m >= 1 and 1 <= j < k, every compact K
and almost every k-plane V, given ComparisonInput, LineInput and CutoffPrinted. -/
theorem all_orders_bound (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted) (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) :
    Bound m k j (m+max (j:ℝ) (0.417*k+0.7)) := by
  sorry

/-- The bound m+j for integers m >= 1 and 1 <= j < k with j >= min(k/2, 0.417k+0.7), every compact K
and almost every k-plane V, as in the abstract, given ComparisonInput, LineInput and CutoffPrinted. -/
theorem sharp_range (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted) (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (h : min ((k:ℝ)/2) (0.417*k+0.7) ≤ j) : Bound m k j ((m:ℝ)+j) := by
  sorry

/-- The bound m+j cannot be lowered. For integers m >= 1 and 1 <= j < k there is a compact set of dimension m+j
such that for almost every k-plane V all its points lie on sections of zero j-dimensional measure.
No cited result is used. -/
theorem sharp_example (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) :
    ∃ K : Set (E (m+k)), IsCompact K ∧ dimH K = (m:ℝ≥0∞)+j ∧
      ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m), nullSet K j V = K := by
  sorry

/-- Proposition 2.1. Let k >= 3, m >= 1, 1 <= j <= d and 1 <= b < k with integers k, m, j, b, and let
s = m+d <= U, for a family as in
Section 2 with equation (2.1) for the exponent H. If U bounds the dimension of the null sections of
order max(1, j-1) by almost every (k-1)-plane, for the compact set of this family alone, then
H >= min(s, m+b) + 2(s-U). No cited result is used. -/
theorem proposition_2_1 {k m b j : ℕ} {d U H : ℝ} (P : Chart k m) (hm : 1 ≤ m) (hk : 3 ≤ k)
    (hj : 1 ≤ j) (hjd : (j:ℝ) ≤ d) (hb : 1 ≤ b) (hbk : b < k) (family : SourceFamily P j d)
    (hU : (m:ℝ)+d ≤ U) (prev : Previous P j U) (tube : Tube P hbk.le H) :
    min ((m:ℝ)+d) ((m:ℝ)+b) + 2*((m:ℝ)+d-U) ≤ H := by
  sorry

/-- Corollary 6.1, given ComparisonInput, LineInput and CutoffPrinted. For integers m >= 1 and 1 <= j < k,
compact K and almost every k-plane V the bound is m+j if 583j >= 417m+700 and (m+0.7)/0.583+0.204 otherwise. -/
theorem corollary_6_1 (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted) (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (K : Set (E (m+k))) (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal
        (if 417*m+700 ≤ 583*j then (m:ℝ)+j else (m+0.7)/0.583+0.204) := by
  sorry

/-- Points of K whose section parallel to V is the point alone lie on sections of zero length.
No cited result is used. -/
theorem singleton_sections {n k : ℕ} (K : Set (E n)) (V : Gr n k) :
    {x ∈ K | sectionAt K V.1 x = {x}} ⊆ nullSet K 1 V := by
  sorry

/-- Theorem 1.2 with a = 1/2: the bound m+max(j, 9k/22+0.7) for j <= 4k/11 and integers m >= 1 and
1 <= j < k, every compact K and almost every k-plane V, given the three cited results. -/
theorem half_parameter (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted)
    (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (h : (j:ℝ) ≤ 4*k/11) :
    Bound m k j (m+max (j:ℝ) (9/22*k+0.7)) := by
  sorry

/-- Theorem 1.2 with a = 0.39: the bound m+max(j, 0.390k+0.7) for j <= 0.22k and integers m >= 1
and 1 <= j < k, every compact K and almost every k-plane V, given the three cited results. -/
theorem low_parameter (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted)
    (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (h : (j:ℝ) ≤ 0.22*k) :
    Bound m k j (m+max (j:ℝ) (0.390*k+0.7)) := by
  sorry

/-- The example after Theorem 1.2: for k = 19 and j = 9 the bound is m+9 for every integer m >= 1,
every compact K and almost every 19-plane V, given the three cited results. -/
theorem example_nineteen (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted)
    (m : ℕ) (hm : 1 ≤ m) : Bound m 19 9 ((m:ℝ)+9) := by
  sorry

end NullSections
