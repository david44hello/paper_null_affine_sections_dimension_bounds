-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# Core definitions for this paper

Euclidean space `ℝⁿ`, affine sections `K ∩ (x + V)`, the Grassmannian `G(n, k)` with its
operator-norm metric and rotation-invariant Haar probability measure, packing dimension `dim_P`,
lower box dimension via open-ball covering numbers `N(F, r)`, recurring-list covers (`§3`),
probability partial covers with averaging sequences (`§4`), graph coordinates `P_A(y, z) = z - A y`,
smooth compactly supported mollifiers, radial dyadic frequency bands, and the explicit typed
inputs (cited and adapted results from companion papers and Hong--Liang--Shen, together with the
own-paper arguments documented in `WHAT_TO_READ.md`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

/-! ### Euclidean space, sections, packing dimension, and lower box dimension -/

/-- Euclidean `n`-space `ℝⁿ`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The affine `k`-plane section `K ∩ (x + V)`. -/
def sectionAt {n : ℕ} (K : Set (E n)) (V : Submodule ℝ (E n)) (x : E n) : Set (E n) :=
  K ∩ ((fun v ↦ x + v) '' (V : Set (E n)))

/-- A finite packing of `A` at scale `δ`: pairwise disjoint closed balls with centers in `A`
and radii in `(0, δ]`. -/
def IsPacking {n N : ℕ} (A : Set (E n)) (δ : ℝ) (x : Fin N → E n) (r : Fin N → ℝ) : Prop :=
  (∀ i, x i ∈ A ∧ 0 < r i ∧ r i ≤ δ) ∧
    ∀ i j, i ≠ j → Disjoint (Metric.closedBall (x i) (r i)) (Metric.closedBall (x j) (r j))

/-- The `s`-dimensional packing premeasure `P₀ˢ(A)`. -/
def packingPre {n : ℕ} (s : ℝ) (A : Set (E n)) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ), ⨆ (N : ℕ) (x : Fin N → E n) (r : Fin N → ℝ) (_ : IsPacking A δ x r),
    ∑ i, ENNReal.ofReal (2 * r i) ^ s

/-- The `s`-dimensional packing measure `Pˢ(A)`. -/
def packingMeasure {n : ℕ} (s : ℝ) (A : Set (E n)) : ℝ≥0∞ :=
  ⨅ (B : ℕ → Set (E n)) (_ : A ⊆ ⋃ i, B i), ∑' i, packingPre s (B i)

/-- The packing dimension `dim_P A`: the infimum of `s ≥ 0` with `Pˢ(A) = 0`. -/
def packingDim {n : ℕ} (A : Set (E n)) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : packingMeasure (s : ℝ) A = 0), (s : ℝ≥0∞)

/-- The least number `N(F, r)` of open balls of diameter `r` (radius `r / 2`) covering `F`. -/
def openBallCoverNumber {n : ℕ} (F : Set (E n)) (r : ℝ) : ℕ∞ :=
  ⨅ (s : Finset (E n)) (_ : F ⊆ ⋃ c ∈ s, Metric.ball c (r / 2)), (s.card : ℕ∞)

/-- The lower box dimension of `F`:
`liminf_{r ↓ 0} (log N(F, r) / log (1 / r))` (matching §1 of the paper). -/
def lowerBoxDim {n : ℕ} (F : Set (E n)) : ℝ≥0∞ :=
  Filter.liminf
    (fun r : ℝ ↦ ENNReal.ofReal (Real.log ((openBallCoverNumber F r).toNat : ℝ) / Real.log (1 / r)))
    (𝓝[>] (0 : ℝ))

/-- Points `x ∈ K` whose affine section `K ∩ (x + V)` has lower box dimension at most `τ`. -/
def lowerBoxSectionSet {n : ℕ} (K : Set (E n)) (τ : ℝ) (V : Submodule ℝ (E n)) : Set (E n) :=
  {x ∈ K | lowerBoxDim (sectionAt K V x) ≤ ENNReal.ofReal τ}

/-! ### The Grassmannian `G(n, k)` with its operator-norm metric and invariant probability -/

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

/-- The unique `O(n)`-invariant Haar probability measure on `G(n, k)`. -/
def grassmannian (n k : ℕ) (hk : k ≤ n) : Measure (Gr n k) :=
  (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.orthogonalGroup (Fin n) ℝ))).map fun Q ↦ rotate Q (stdSubspace n k hk)

/-! ### Section 3: Recurring-list covers -/

/-- A closed interval `[a, b]` of integer dyadic depths. -/
structure DepthInterval where
  a : ℕ
  b : ℕ
deriving DecidableEq

/-- Cost condition `(3.1)` for a finite list of depth intervals at depth `N` and precision `i`:
every `[a, b]` has `N ≤ a ≤ b` and `∑ (1 + log₂(b / a)) ≤ N / i`. -/
def ValidDepthList (N i : ℕ) (L : List DepthInterval) : Prop :=
  (∀ iv ∈ L, N ≤ iv.a ∧ iv.a ≤ iv.b) ∧
    (L.map fun iv ↦ 1 + Real.logb 2 ((iv.b : ℝ) / (iv.a : ℝ))).sum ≤ (N : ℝ) / (i : ℝ)

/-- A prescription at precision `i ≥ 1`: for every `N ≥ N₀` (with `N₀ ≥ 1`), specifies at most
`2^{N / i}` valid depth lists satisfying `(3.1)`. -/
structure Prescription (i : ℕ) where
  N₀ : ℕ
  hN₀ : 1 ≤ N₀
  lists : ℕ → Finset (List DepthInterval)
  card_le : ∀ N ≥ N₀, ((lists N).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) / (i : ℝ))
  valid : ∀ N ≥ N₀, ∀ L ∈ lists N, ValidDepthList N i L

/-- Existence of a finite open-ball cover of `F` with `σ`-cost at most `1` and all diameters in
`⋃_{[a, b] ∈ L} [2⁻ᵇ, 2⁻ᵃ]`. -/
def HasOpenBallCover {n : ℕ} (F : Set (E n)) (σ : ℝ) (L : List DepthInterval) : Prop :=
  ∃ (m : ℕ) (c : Fin m → E n) (d : Fin m → ℝ),
    (∀ j, 0 < d j ∧ ∃ iv ∈ L, (2 : ℝ) ^ (-(iv.b : ℤ)) ≤ d j ∧ d j ≤ (2 : ℝ) ^ (-(iv.a : ℤ))) ∧
    F ⊆ ⋃ j, Metric.ball (c j) (d j / 2) ∧
    (∑ j, (d j) ^ σ) ≤ 1

/-- Countable (possibly empty) collections of prescriptions indexed by rational `σ > τ`
and integer `i ≥ 1`. -/
abbrev RecurrenceCollection (τ : ℝ) : Type :=
  (σ : ℚ) → τ < (σ : ℝ) → (i : ℕ) → 1 ≤ i → {S : Set (Prescription i) // S.Countable}

/-- The recurring-cover section set `X_V(τ)` of §3. -/
def recurrenceSectionSet {n : ℕ} (K : Set (E n)) (τ : ℝ)
    (coll : RecurrenceCollection τ) (V : Submodule ℝ (E n)) : Set (E n) :=
  {x ∈ K | ∀ (σ : ℚ) (hσ : τ < (σ : ℝ)) (i : ℕ) (hi : 1 ≤ i),
    ∃ pres ∈ (coll σ hσ i hi).1, ∀ M : ℕ, ∃ N ≥ max M pres.N₀,
      ∃ L ∈ pres.lists N,
        HasOpenBallCover (sectionAt K V x) (σ : ℝ) L}

/-! ### Section 4: Probability partial covers at sparse scales -/

/-- A sequence `(λ_d)_{d ≥ 1}` of finitely supported probabilities on positive integers with
`λ_d([1, L]) → 0` for every fixed `L`. -/
structure AvgSeq where
  lam : ℕ → Measure ℕ
  isProb : ∀ d, IsProbabilityMeasure (lam d)
  pos_supp : ∀ d, lam d {0} = 0
  fin_supp : ∀ d, ∃ S : Finset ℕ, lam d (S : Set ℕ)ᶜ = 0
  vanish : ∀ L : ℕ, Filter.Tendsto (fun d ↦ lam d (Set.Icc 1 L)) Filter.atTop (𝓝 0)

/-- The infimum missed `ρ`-probability `e_N(ρ)` over finite collections of open balls with
diameters in `[2^{-C N}, 2^{-N}]` and `σ`-cost at most `1` (empty collection allowed). -/
def missedProb {n : ℕ} (F : Set (E n)) (ρ : Measure (E n)) (σ : ℝ) (C N : ℕ) : ℝ≥0∞ :=
  ⨅ (m : ℕ) (c : Fin m → E n) (d : Fin m → ℝ)
    (_ : (∀ j, (2 : ℝ) ^ (-(C * N : ℤ)) ≤ d j ∧ d j ≤ (2 : ℝ) ^ (-(N : ℤ))) ∧
      (∑ j, (d j) ^ σ) ≤ 1),
    ρ (F \ ⋃ j, Metric.ball (c j) (d j / 2))

/-- The probability-partial-cover section set `Y_V(τ)` of §4 (`(4.1)`), for any countable
(possibly empty) collection `seqs` of averaging sequences. -/
def freqSectionSet {n : ℕ} (K : Set (E n)) (τ : ℝ)
    (seqs : Set AvgSeq) (V : Submodule ℝ (E n)) : Set (E n) :=
  {x ∈ K | ∀ (σ : ℚ), τ < (σ : ℝ) →
    ∃ (C : ℕ), ∃ seq ∈ seqs, 2 ≤ C ∧
      ∀ (ρ : Measure (E n)), IsProbabilityMeasure ρ → ρ (sectionAt K V x)ᶜ = 0 →
        ∀ (a : ℝ), (1 : ℝ) / 4 < a →
          ∃ j₀ : ℕ, ∀ j ≥ j₀,
            ENNReal.ofReal (((2 : ℝ) ^ (-(j : ℤ))) ^ a) ≤
              Filter.liminf
                (fun d ↦ seq.lam d
                  {N : ℕ | 1 ≤ N ∧ missedProb (sectionAt K V x) ρ (σ : ℝ) C N <
                    ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ)))})
                Filter.atTop}

/-! ### Section 2 & Graph chart objects -/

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

/-- The graph `k`-plane `ker P_A = {(y, A y) : y ∈ ℝᵏ}` inside `ℝ^{m + k}` via `glueMK`. -/
def graphSubspace {m k : ℕ} (A : Mat k m) : Gr (m + k) k :=
  let γ : E k →ₗ[ℝ] E (m + k) :=
    (glueMK m k).toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.prod LinearMap.id (Matrix.toEuclideanLin A)
  have hinj : Function.Injective γ := fun u v h ↦
    congrArg Prod.fst ((glueMK m k).injective h)
  ⟨LinearMap.range γ, by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp⟩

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

/-- `K` meets at most `C 2^{j D}` dyadic spatial cubes of side `2⁻ʲ` for every `j`. -/
def BoxCount {k m : ℕ} (K : Set (Z k m)) (D : ℝ) : Prop :=
  ∃ C : ℝ, ∀ j : ℕ, (spatialCell j '' K).Finite ∧
    ((spatialCell j '' K).ncard : ℝ) ≤ C * (2 : ℝ) ^ ((j : ℝ) * D)

/-- Half-open dyadic output cell index at level `j` (side `2⁻ʲ`). -/
def outputCell {m : ℕ} (j : ℕ) (u : E m) : Fin m → ℤ :=
  fun i ↦ ⌊(2 : ℝ) ^ j * u i⌋

/-- Half-open dyadic output cube at level `j` with index `q`. -/
def outputCube {m : ℕ} (j : ℕ) (q : Fin m → ℤ) : Set (E m) :=
  {u | outputCell j u = q}

/-- Half-open dyadic horizontal `k`-cube index at level `j`. -/
def horizCell {k : ℕ} (j : ℕ) (y : E k) : Fin k → ℤ :=
  fun i ↦ ⌊(2 : ℝ) ^ j * y i⌋

/-- Half-open dyadic horizontal `k`-cube at level `j` with index `q`. -/
def horizCube {k : ℕ} (j : ℕ) (q : Fin k → ℤ) : Set (E k) :=
  {y | horizCell j y = q}

/-- Center of a horizontal dyadic cube of side `2⁻ʲ`. -/
def horizCenter {k : ℕ} (j : ℕ) (q : Fin k → ℤ) : E k :=
  WithLp.toLp 2 fun i ↦ ((q i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(j : ℤ))

/-- Dyadic scale `t = 2⁻ʲ` (`j ∈ ℕ`). -/
def IsDyadicScale (t : ℝ) : Prop :=
  ∃ j : ℕ, t = (2 : ℝ) ^ (-(j : ℤ))

/-- Ball bound of exponent `D` and constant `C` at scale `t`. -/
def BallBoundAt {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (D C t : ℝ) : Prop :=
  ∀ x : X, μ (Metric.closedBall x t) ≤ ENNReal.ofReal (C * t ^ D)

/-- All-scale ball bound of exponent `D` and constant `C` for all `0 < t ≤ 1`. -/
def AllScaleBallBound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (D C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → BallBoundAt μ D C t

/-- Finite `s`-dimensional Riesz energy `∬ dist(x, y)^{-s} dμ(x) dμ(y) < ∞`. -/
def FiniteEnergy {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) : Prop :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((dist x y) ^ (-s)) ∂μ ∂μ < ⊤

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

/-- Subpower upper bound `f(q) ≤ ℓ(q)^{-o(1)}` along `ℓ → 0⁺`. -/
def IsSubpower (ℓ : ℕ → ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, f q ≤ (ℓ q) ^ (-ε)

/-- Subpower lower bound `f(q) ≥ ℓ(q)^{o(1)}` along `ℓ → 0⁺`. -/
def IsInvSubpower (ℓ : ℕ → ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, (ℓ q) ^ ε ≤ f q

/-- A family of real smooth kernels `kernel j` on `ℝᵐ` with dyadic Schwartz decay, mass
normalization `∫ kernel 0 = 1`, `∫ kernel j = 0` (`j ≥ 1`), and partition-of-unity reproduction
`∑_j (ψ_r * kernel j) = ψ_r` on smooth probability mollifiers (modeling the radial dyadic
partition in *Affine sections of small Hausdorff or packing dimension*, `§3`; radial symmetry and
annular frequency support are not required by this structure, and the band estimates are explicit
assumptions on the chosen family). -/
structure RadialDyadicPartition (m : ℕ) where
  kernel : ℕ → E m → ℝ
  smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (kernel j)
  integral_zero : ∫ v : E m, kernel 0 v = 1
  integral_pos : ∀ j : ℕ, 1 ≤ j → ∫ v : E m, kernel j v = 0
  mollify_reproduce : ∀ (ψ : E m → ℝ), SmoothProbDensity m ψ → ∀ (r : ℝ), 0 < r →
    ∀ (u : E m), HasSum (fun j : ℕ ↦ ∫ v : E m, dilate m ψ r v * kernel j (u - v)) (dilate m ψ r u)
  decay : ∀ (d M : ℕ), ∃ C > 0, ∀ (j : ℕ) (v : E m),
    ‖iteratedFDeriv ℝ d (kernel j) v‖ ≤
      C * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-((m : ℝ)) - (d : ℝ)) *
        (1 + ‖v‖ / (2 : ℝ) ^ (-(j : ℤ))) ^ (-((M : ℝ)))

/-- The dyadic output frequency band `g_{2⁻ʲ, φ}(A, u)` of `(P_A)_#(φ μ)`. -/
def dyadicBand {k m : ℕ} (part : RadialDyadicPartition m) (j : ℕ)
    (μ : Measure (Z k m)) (φ : E k → ℝ) (p : Mat k m × E m) : ℝ :=
  ∫ x : Z k m, φ x.1 * part.kernel j (p.2 - PA p.1 x) ∂μ

/-- An output multi-index of length `d` is a list of `d` coordinate indices in `Fin m`, representing
iterated partial derivatives `∂_{u_{b₁}} ⋯ ∂_{u_{b_d}}`. -/
abbrev OutputMultiIndex (m : ℕ) : Type := List (Fin m)

/-- Directional derivative along coordinate `e_j` in `E m`. -/
def partialU {k m : ℕ} (coord : Fin m) (f : Mat k m × E m → ℝ) (p : Mat k m × E m) : ℝ :=
  fderiv ℝ (fun u : E m ↦ f (p.1, u)) p.2 (EuclideanSpace.single coord (1 : ℝ))

/-- Iterated output partial derivative `∂_u^b f`. -/
def iterPartialU {k m : ℕ} : OutputMultiIndex m → (Mat k m × E m → ℝ) → Mat k m × E m → ℝ
  | [], f => f
  | coord :: rest, f => partialU coord (iterPartialU rest f)

/-- Truncated derivative sum `J_b(φ) = ∑_{2⁻ʲ ≥ ℓᵃ} ∂_u^b g_{2⁻ʲ, φ}`. -/
def truncSum {k m : ℕ} (part : RadialDyadicPartition m) (jMax : ℕ)
    (μ : Measure (Z k m)) (b : OutputMultiIndex m) (φ : E k → ℝ) (p : Mat k m × E m) : ℝ :=
  ∑ j ∈ Finset.range (jMax + 1), iterPartialU b (dyadicBand part j μ φ) p

/-! ### Explicit typed inputs (cited/adapted companion results and own-paper arguments; see `WHAT_TO_READ.md`)

Every estimate below preserves the exact homogeneous scaling in the source measure `μ` (quadratic
for `L²` band/trace norms, linear for pairings) and in the direction and output test measures `ξ, ν`
(linear in each).
-/

/-- Explicit typed Fourier band, shear, and pairing inputs (including the single-scale band
estimate `(2.2)` and analytic shear estimate `(2.6)` in Section 2 and the two-mass even-mollifier
pairing in Section 4, adapting *Packing dimension and affine sections of zero Hausdorff measure*
`(5.2)`, `(5.7)`, `Lemma 5.2`, `(6.1)` and *Affine sections of small Hausdorff or packing
dimension* `§2`, `§3`, `(4.3)`; see `WHAT_TO_READ.md`). -/
structure HigherBandInputs (k m : ℕ) (part : RadialDyadicPartition m) : Prop where
  /-- Band supremum `L²(Λ)` bound (*Packing dimension and affine sections of zero Hausdorff measure* `(5.2), (5.7)` and *Affine sections of small Hausdorff or packing dimension* `(4.3)`).
  Homogeneous scaling: quadratic in `μ`, linear in `ν` and `ξ`. -/
  band_sup_sq :
    ∀ (B R_s R_o L : ℝ), 0 < B → 0 < R_s → 0 < R_o → 0 < L →
    ∀ (d : ℕ) (θ D B_out : ℝ), 0 ≤ θ → θ < k →
    ∃ C > 0, ∀ (j : ℕ) (μ : Measure (Z k m)) (ξ : Measure (Mat k m))
      (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
      (M_μ C_μ M_ξ C_ξ M_ν C_ν : ℝ) (φ : E k → ℝ),
      0 ≤ M_μ → 0 ≤ C_μ → 0 ≤ M_ξ → 0 ≤ C_ξ → 0 ≤ M_ν → 0 ≤ C_ν →
      μ (Metric.closedBall 0 R_s)ᶜ = 0 → μ univ ≤ ENNReal.ofReal M_μ →
      BallBoundAt μ D C_μ ((2 : ℝ) ^ (-(j : ℤ))) →
      ξ (matBox k m B)ᶜ = 0 → ξ univ ≤ ENNReal.ofReal M_ξ →
      BallBoundAt ξ ((m * k : ℝ) - θ) C_ξ ((2 : ℝ) ^ (-(j : ℤ))) →
      (∀ᵐ A ∂ξ, ν A (Metric.closedBall 0 R_o)ᶜ = 0 ∧ ν A univ ≤ ENNReal.ofReal M_ν ∧
        BallBoundAt (ν A) B_out C_ν ((2 : ℝ) ^ (-(j : ℤ)))) →
      Measurable φ → (∀ y, |φ y| ≤ 1) →
      ∫⁻ p, (⨆ (p' : Mat k m × E m) (_ : dist p' p ≤ L * ((2 : ℝ) ^ (-(j : ℤ)))),
        ENNReal.ofReal (‖iteratedFDeriv ℝ d (dyadicBand part j μ φ) p'‖ ^ 2))
        ∂(jointOutputMeasure ξ ν)
        ≤ ENNReal.ofReal (C * (C_μ + M_μ) ^ 2 * (C_ν + M_ν) * (C_ξ + M_ξ) *
          ((2 : ℝ) ^ (-(j : ℤ))) ^ (2 * ((D + B_out - θ) / 2 - (m : ℝ) - (d : ℝ))))
  /-- Disjoint horizontal cubes sum of squares (*Packing dimension and affine sections of zero Hausdorff measure* `(5.7)` and *Affine sections of small Hausdorff or packing dimension* `(4.3)`).
  Homogeneous scaling: quadratic in `μ`, linear in `ν` and `ξ`. -/
  band_disjoint_cubes_sq :
    ∀ (B R_s R_o : ℝ), 0 < B → 0 < R_s → 0 < R_o →
    ∀ (d : ℕ) (θ D B_out : ℝ), 0 ≤ θ → θ < k →
    ∃ C > 0, ∀ (j jR : ℕ) (Qs : Finset (Fin k → ℤ)) (wt : (Fin k → ℤ) → E k → ℝ)
      (μ : Measure (Z k m)) (ξ : Measure (Mat k m))
      (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
      (M_μ C_μ M_ξ C_ξ M_ν C_ν : ℝ),
      0 ≤ M_μ → 0 ≤ C_μ → 0 ≤ M_ξ → 0 ≤ C_ξ → 0 ≤ M_ν → 0 ≤ C_ν →
      μ (Metric.closedBall 0 R_s)ᶜ = 0 → μ univ ≤ ENNReal.ofReal M_μ →
      BallBoundAt μ D C_μ ((2 : ℝ) ^ (-(j : ℤ))) →
      ξ (matBox k m B)ᶜ = 0 → ξ univ ≤ ENNReal.ofReal M_ξ →
      BallBoundAt ξ ((m * k : ℝ) - θ) C_ξ ((2 : ℝ) ^ (-(j : ℤ))) →
      (∀ᵐ A ∂ξ, ν A (Metric.closedBall 0 R_o)ᶜ = 0 ∧ ν A univ ≤ ENNReal.ofReal M_ν ∧
        BallBoundAt (ν A) B_out C_ν ((2 : ℝ) ^ (-(j : ℤ)))) →
      (∀ q ∈ Qs, Measurable (wt q) ∧ ∀ y, |wt q y| ≤ 1) →
      ∫⁻ p, (∑ q ∈ Qs,
        ENNReal.ofReal (‖iteratedFDeriv ℝ d
          (dyadicBand part j μ (Set.indicator (horizCube jR q) (wt q))) p‖ ^ 2))
        ∂(jointOutputMeasure ξ ν)
        ≤ ENNReal.ofReal (C * (C_μ + M_μ) ^ 2 * (C_ν + M_ν) * (C_ξ + M_ξ) *
          ((2 : ℝ) ^ (-(j : ℤ))) ^ (2 * ((D + B_out - θ) / 2 - (m : ℝ) - (d : ℝ))))
  /-- Band decomposition and multiplier bound for smooth mollification (*Affine sections of small Hausdorff or packing dimension* `§3`, `(4.3)`).
  Homogeneous scaling: quadratic in `μ`, linear in `ν` and `ξ`. -/
  band_mollify :
    ∀ (B R_s R_o : ℝ), 0 < B → 0 < R_s → 0 < R_o →
    ∀ (ψ : E m → ℝ), SmoothProbDensity m ψ →
    ∀ (θ D B_out : ℝ), 0 ≤ θ → θ < k →
    ∃ C > 0, ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (μ : Measure (Z k m)) (ξ : Measure (Mat k m))
        (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
        (M_μ C_μ M_ξ C_ξ M_ν C_ν : ℝ),
        0 ≤ M_μ → 0 ≤ C_μ → 0 ≤ M_ξ → 0 ≤ C_ξ → 0 ≤ M_ν → 0 ≤ C_ν →
        μ (Metric.closedBall 0 R_s)ᶜ = 0 → μ univ ≤ ENNReal.ofReal M_μ →
        ξ (matBox k m B)ᶜ = 0 → ξ univ ≤ ENNReal.ofReal M_ξ →
        (∀ᵐ A ∂ξ, ν A (Metric.closedBall 0 R_o)ᶜ = 0 ∧ ν A univ ≤ ENNReal.ofReal M_ν) →
        (∀ (j : ℕ), BallBoundAt μ D C_μ ((2 : ℝ) ^ (-(j : ℤ))) →
          BallBoundAt ξ ((m * k : ℝ) - θ) C_ξ ((2 : ℝ) ^ (-(j : ℤ))) →
          (∀ᵐ A ∂ξ, BallBoundAt (ν A) B_out C_ν ((2 : ℝ) ^ (-(j : ℤ)))) →
          ∫⁻ p, ENNReal.ofReal ((∫ v : E m, dilate m ψ r v *
            dyadicBand part j μ (fun _ ↦ 1) (p.1, p.2 - v)) ^ 2)
            ∂(jointOutputMeasure ξ ν)
            ≤ ENNReal.ofReal (C * (C_μ + M_μ) ^ 2 * (C_ν + M_ν) * (C_ξ + M_ξ) *
              ((2 : ℝ) ^ (-(j : ℤ))) ^ (2 * ((D + B_out - θ) / 2 - (m : ℝ))))) ∧
        ((0 < (D + B_out - θ) / 2 - (m : ℝ)) →
          AllScaleBallBound μ D C_μ →
          AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ →
          (∀ᵐ A ∂ξ, AllScaleBallBound (ν A) B_out C_ν) →
          ∀ᵐ p ∂(jointOutputMeasure ξ ν),
            mollifyProj ψ r μ p.1 p.2 =
              ∑' j : ℕ, ∫ v : E m, dilate m ψ r v *
                dyadicBand part j μ (fun _ ↦ 1) (p.1, p.2 - v))
  /-- Sheared volume `L²` and rescaled `H¹` box-supremum estimate (*Packing dimension and affine sections of zero Hausdorff measure* `Lemma 5.2`, `(5.7)`).
  Homogeneous scaling: quadratic in `μ`, linear in `Λ` (via `M_box`). -/
  sheared_box_sq :
    ∀ (B R_s R_o : ℝ), 0 < B → 0 < R_s → 0 < R_o →
    ∀ (b : OutputMultiIndex m) (D : ℝ),
    ∃ C > 0, ∀ (jR j : ℕ), jR ≤ j →
      ∀ (Qs : Finset (Fin k → ℤ)) (wt : (Fin k → ℤ) → E k → ℝ)
        (μ : Measure (Z k m)) (ξ : Measure (Mat k m))
        (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
        (M_μ C_μ M_box : ℝ) (S : Set (Mat k m × E m)),
        0 ≤ M_μ → 0 ≤ C_μ → 0 ≤ M_box →
        MeasurableSet S → S ⊆ matBox k m B ×ˢ Metric.closedBall 0 R_o →
        μ (Metric.closedBall 0 R_s)ᶜ = 0 → μ univ ≤ ENNReal.ofReal M_μ →
        BallBoundAt μ D C_μ ((2 : ℝ) ^ (-(j : ℤ))) →
        (∀ q ∈ Qs, Measurable (wt q) ∧ ∀ y, |wt q y| ≤ 1) →
        (∀ q ∈ Qs, ∀ (A₀ : Mat k m) (v₀ : E m),
          jointOutputMeasure ξ ν
            (S ∩ {p | ‖p.1 - A₀‖ ≤ ((2 : ℝ) ^ (-(j : ℤ))) / ((2 : ℝ) ^ (-(jR : ℤ))) ∧
              ‖p.2 + Matrix.toEuclideanLin p.1 (horizCenter jR q) - v₀‖ ≤
                (2 : ℝ) ^ (-(j : ℤ))}) ≤ ENNReal.ofReal M_box) →
        ∫⁻ p in S, (∑ q ∈ Qs,
          ENNReal.ofReal ((iterPartialU b
            (dyadicBand part j μ (Set.indicator (horizCube jR q) (wt q))) p) ^ 2))
          ∂(jointOutputMeasure ξ ν)
          ≤ ENNReal.ofReal (C *
            (M_box / ((((2 : ℝ) ^ (-(j : ℤ))) / ((2 : ℝ) ^ (-(jR : ℤ)))) ^ (m * k) *
              ((2 : ℝ) ^ (-(j : ℤ))) ^ m)) *
            (C_μ + M_μ) ^ 2 * ((2 : ℝ) ^ (-(j : ℤ))) ^ (D - (m : ℝ) - 2 * (b.length : ℝ)))
  /-- Even mollifier Fourier pairing estimate (*Packing dimension and affine sections of zero Hausdorff measure* `(6.1)` and *Affine sections of small Hausdorff or packing dimension* `§2`).
  Here `w_i` bounds the total output test mass `Λ(univ) = ∫ ν_A(univ) dξ(A)`.
  Homogeneous scaling: linear in `μ` (`√(w * Q_l)`), linear in `ν` (`√(w_i * P_l)`),
  and linear in `ξ` (`√(C_ξ * w_i)`). -/
  even_mollifier_pairing :
    ∀ (B R_s R_o : ℝ), 0 < B → 0 < R_s → 0 < R_o →
    ∀ (ψ : E m → ℝ), SmoothProbDensity m ψ → (∀ v, ψ (-v) = ψ v) →
    ∀ (θ : ℝ), 0 ≤ θ → θ < k →
    ∃ C > 0, ∀ (μ : Measure (Z k m)) (ξ : Measure (Mat k m))
      (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
      (w w_i C_ξ : ℝ) (Q_l P_l : ℕ → ℝ) (T : Mat k m × E m → ℝ),
      0 ≤ w → 0 ≤ w_i → 0 ≤ C_ξ →
      (∀ j, 0 ≤ Q_l j ∧ 0 ≤ P_l j) →
      μ (Metric.closedBall 0 R_s)ᶜ = 0 → μ univ ≤ ENNReal.ofReal w →
      (∀ (j : ℕ), ∀ x, μ (Metric.closedBall x ((2 : ℝ) ^ (-(j : ℤ)))) ≤ ENNReal.ofReal (Q_l j)) →
      ξ (matBox k m B)ᶜ = 0 → AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ →
      jointOutputMeasure ξ ν univ ≤ ENNReal.ofReal w_i →
      (∀ᵐ A ∂ξ, ν A (Metric.closedBall 0 R_o)ᶜ = 0 ∧
        ∀ (j : ℕ) u, ν A (Metric.closedBall u ((2 : ℝ) ^ (-(j : ℤ)))) ≤ ENNReal.ofReal (P_l j)) →
      ∀ (j_t : ℕ),
        let t := (2 : ℝ) ^ (-(j_t : ℤ))
        (ENNReal.ofReal (∫ p, mollifyProj ψ t μ p.1 p.2 ∂(jointOutputMeasure ξ ν)) ≤
          ∑' j : ℕ, ENNReal.ofReal (C * Real.sqrt (C_ξ * w * w_i) *
            ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ) - θ / 2) * Real.sqrt (Q_l j * P_l j))) ∧
        ((∀ᵐ p ∂(jointOutputMeasure ξ ν),
            HasSum (fun j ↦ dyadicBand part j μ (fun _ ↦ 1) p) (T p)) →
          ENNReal.ofReal |∫ p, mollifyProj ψ t μ p.1 p.2 ∂(jointOutputMeasure ξ ν) -
            ∫ p, T p ∂(jointOutputMeasure ξ ν)| ≤
          ∑' j : ℕ, ENNReal.ofReal (C * min 1 ((t / (2 : ℝ) ^ (-(j : ℤ))) ^ 2) *
            Real.sqrt (C_ξ * w * w_i) *
            ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ) - θ / 2) * Real.sqrt (Q_l j * P_l j)))

/-- A triple `(μ, ξ, ν)` lies in the trace domain of *Affine sections of small Hausdorff or packing dimension* Lemma 3.1 when all measures
are finite, supported in bounded sets, and satisfy all-scale ball bounds with
`α = (D + B_out - θ) / 2 - m > 0`. -/
def InTraceDomain {k m : ℕ} (μ : Measure (Z k m)) (ξ : Measure (Mat k m))
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m)) : Prop :=
  ∃ (B R_s R_o θ D B_out M_μ C_μ M_ξ C_ξ M_ν C_ν : ℝ),
    0 < B ∧ 0 < R_s ∧ 0 < R_o ∧ 0 ≤ θ ∧ θ < k ∧ 0 < (D + B_out - θ) / 2 - (m : ℝ) ∧
    0 ≤ M_μ ∧ 0 ≤ C_μ ∧ 0 ≤ M_ξ ∧ 0 ≤ C_ξ ∧ 0 ≤ M_ν ∧ 0 ≤ C_ν ∧
    μ (Metric.closedBall 0 R_s)ᶜ = 0 ∧ μ univ ≤ ENNReal.ofReal M_μ ∧ AllScaleBallBound μ D C_μ ∧
    ξ (matBox k m B)ᶜ = 0 ∧ ξ univ ≤ ENNReal.ofReal M_ξ ∧
      AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ ∧
    (∀ᵐ A ∂ξ, ν A (Metric.closedBall 0 R_o)ᶜ = 0 ∧ ν A univ ≤ ENNReal.ofReal M_ν ∧
      AllScaleBallBound (ν A) B_out C_ν)

/-- Cited positive trace, path measure, cube square bound, and zero-trace contradiction from
*Affine sections of small Hausdorff or packing dimension* (`Lemma 3.1`, `Lemma 3.2`, `(4.3)`, `(5.3)`). -/
structure FractionalTraceInputs (k m : ℕ) (part : RadialDyadicPartition m) where
  /-- Nonnegative trace `T_0(μ)` on `Λ = ξ ⊗ ν` (*Affine sections of small Hausdorff or packing dimension* `Lemma 3.1`). -/
  trace : Measure (Z k m) → Measure (Mat k m) →
    ProbabilityTheory.Kernel (Mat k m) (E m) → Mat k m × E m → ℝ
  /-- Cube trace `T_Q(μ)` on a dyadic spatial cube `Q` (*Affine sections of small Hausdorff or packing dimension* `Lemma 3.1`). -/
  cubeTrace : Measure (Z k m) → Measure (Mat k m) →
    ProbabilityTheory.Kernel (Mat k m) (E m) →
    ℕ → ((Fin k → ℤ) × (Fin m → ℤ)) → Mat k m × E m → ℝ
  trace_nonneg : ∀ μ ξ ν p, 0 ≤ trace μ ξ ν p
  cubeTrace_nonneg : ∀ μ ξ ν j q p, 0 ≤ cubeTrace μ ξ ν j q p
  trace_measurable : ∀ μ ξ ν, Measurable (trace μ ξ ν)
  cubeTrace_measurable : ∀ μ ξ ν j q, Measurable (cubeTrace μ ξ ν j q)
  /-- `L²(Λ)` bound and convergence of weighted dyadic band sums (*Affine sections of small Hausdorff or packing dimension* `Lemma 3.1`).
  Homogeneous scaling: quadratic in `μ`, linear in `ν` and `ξ`. -/
  trace_l2_and_weighted :
    ∀ (B R_s R_o : ℝ), 0 < B → 0 < R_s → 0 < R_o →
    ∀ (θ D B_out : ℝ), 0 ≤ θ → θ < k → 0 < (D + B_out - θ) / 2 - (m : ℝ) →
    ∃ C > 0, ∀ (μ : Measure (Z k m)) (ξ : Measure (Mat k m))
      (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
      (M_μ C_μ M_ξ C_ξ M_ν C_ν : ℝ),
      0 ≤ M_μ → 0 ≤ C_μ → 0 ≤ M_ξ → 0 ≤ C_ξ → 0 ≤ M_ν → 0 ≤ C_ν →
      μ (Metric.closedBall 0 R_s)ᶜ = 0 → μ univ ≤ ENNReal.ofReal M_μ →
      AllScaleBallBound μ D C_μ →
      ξ (matBox k m B)ᶜ = 0 → ξ univ ≤ ENNReal.ofReal M_ξ →
      AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ →
      (∀ᵐ A ∂ξ, ν A (Metric.closedBall 0 R_o)ᶜ = 0 ∧ ν A univ ≤ ENNReal.ofReal M_ν ∧
        AllScaleBallBound (ν A) B_out C_ν) →
      (∫⁻ p, ENNReal.ofReal ((trace μ ξ ν p) ^ 2) ∂(jointOutputMeasure ξ ν) ≤
        ENNReal.ofReal (C * (C_μ + M_μ) ^ 2 * (C_ν + M_ν) * (C_ξ + M_ξ))) ∧
      (∀ φ : E k → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
        ∀ᵐ p ∂(jointOutputMeasure ξ ν),
          ∃ s : ℝ, HasSum (fun j ↦ dyadicBand part j μ φ p) s ∧ |s| ≤ trace μ ξ ν p) ∧
      (∀ᵐ p ∂(jointOutputMeasure ξ ν),
        HasSum (fun j ↦ dyadicBand part j μ (fun _ ↦ 1) p) (trace μ ξ ν p) ∧
        ∀ j q, HasSum (fun j' ↦ dyadicBand part j' (μ.restrict (spatialCube j q)) (fun _ ↦ 1) p)
          (cubeTrace μ ξ ν j q p))
  /-- Domination of traces under measure domination on the trace domain (*Affine sections of small Hausdorff or packing dimension* §3). -/
  trace_mono :
    ∀ (μ' μ : Measure (Z k m)) (ξ : Measure (Mat k m))
      (ν' ν : ProbabilityTheory.Kernel (Mat k m) (E m)),
      InTraceDomain μ' ξ ν' → InTraceDomain μ ξ ν →
      μ' ≤ μ → (∀ A, ν' A ≤ ν A) →
      ∀ᵐ p ∂(jointOutputMeasure ξ ν'),
        trace μ' ξ ν' p ≤ trace μ ξ ν p ∧
        ∀ j q, cubeTrace μ' ξ ν' j q p ≤ cubeTrace μ ξ ν j q p
  /-- Finite additivity and positive scaling of traces on the trace domain (*Affine sections of small Hausdorff or packing dimension* §3). -/
  trace_sum_smul :
    ∀ {ι : Type} (s : Finset ι) (c : ℝ), 0 ≤ c → ∀ (μ : ι → Measure (Z k m))
      (ξ : Measure (Mat k m)) (ν : ProbabilityTheory.Kernel (Mat k m) (E m)),
      (∀ i ∈ s, InTraceDomain (μ i) ξ ν) →
      InTraceDomain (ENNReal.ofReal c • ∑ i ∈ s, μ i) ξ ν →
      ∀ᵐ p ∂(jointOutputMeasure ξ ν),
        trace (ENNReal.ofReal c • ∑ i ∈ s, μ i) ξ ν p =
          c * ∑ i ∈ s, trace (μ i) ξ ν p ∧
        ∀ j q, cubeTrace (ENNReal.ofReal c • ∑ i ∈ s, μ i) ξ ν j q p =
          c * ∑ i ∈ s, cubeTrace (μ i) ξ ν j q p
  /-- Path measure on the fiber `K ∩ P_A⁻¹(u)` (*Affine sections of small Hausdorff or packing dimension* `Lemma 3.1`). -/
  path_measure_on_fiber :
    ∀ (B R_s R_o : ℝ), 0 < B → 0 < R_s → 0 < R_o →
    ∀ (θ D B_out : ℝ), 0 ≤ θ → θ < k → 0 < (D + B_out - θ) / 2 - (m : ℝ) →
    ∀ (K : Set (Z k m)), IsCompact K → K ⊆ Metric.closedBall 0 R_s →
    ∀ (μ : Measure (Z k m)) (ξ : Measure (Mat k m))
      (ν : ProbabilityTheory.Kernel (Mat k m) (E m)) (C_μ C_ξ C_ν : ℝ),
      μ Kᶜ = 0 → AllScaleBallBound μ D C_μ →
      ξ (matBox k m B)ᶜ = 0 → AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ →
      (∀ᵐ A ∂ξ, ν A (Metric.closedBall 0 R_o)ᶜ = 0 ∧ AllScaleBallBound (ν A) B_out C_ν) →
      ∀ᵐ p ∂(jointOutputMeasure ξ ν),
        (∀ j q, p.2 ∉ PA p.1 '' (K ∩ closure (spatialCube j q)) →
          cubeTrace μ ξ ν j q p = 0) ∧
        (∀ j, ∑' q, cubeTrace μ ξ ν j q p = trace μ ξ ν p) ∧
        ∃ π : Measure (Z k m),
          π {x ∈ K | PA p.1 x = p.2}ᶜ = 0 ∧
          π univ = ENNReal.ofReal (trace μ ξ ν p) ∧
          (∀ (C : Finset (ℕ × ((Fin k → ℤ) × (Fin m → ℤ)))) (U : Set (Z k m)),
            U ⊆ {x ∈ K | PA p.1 x = p.2} →
            (∀ x ∈ U, ∃ j : ℕ, ∀ q, x ∈ closure (spatialCube j q) →
              ∃ c ∈ C, spatialCube j q ⊆ spatialCube c.1 c.2) →
            π U ≤ ENNReal.ofReal (∑ c ∈ C, cubeTrace μ ξ ν c.1 c.2 p) ∧
            ((∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
              Disjoint (spatialCube c₁.1 c₁.2) (spatialCube c₂.1 c₂.2)) →
              ∑ c ∈ C, cubeTrace μ ξ ν c.1 c.2 p ≤ trace μ ξ ν p ∧
              ENNReal.ofReal (trace μ ξ ν p - ∑ c ∈ C, cubeTrace μ ξ ν c.1 c.2 p) ≤
                π ({x ∈ K | PA p.1 x = p.2} \ U)))
  /-- Cube trace square bound (*Affine sections of small Hausdorff or packing dimension* `(4.3)` and `(5.3)`).
  Homogeneous scaling: quadratic in `μ` (`M_μ * K_0` and `(C_μ0 + M_μ)^2`),
  linear in `ν` (`K_0` and `C_ν0 + M_ν`), linear in `ξ` (`C_ξ + M_ξ`). -/
  cube_square_bound :
    ∀ (B R_s R_o : ℝ), 0 < B → 0 < R_s → 0 < R_o →
    ∀ (θ D_0 B_0 s ε : ℝ) (L : ℕ),
      0 ≤ θ → θ < k → 0 < (D_0 + B_0 - θ) / 2 - (m : ℝ) →
      0 < ε → 0 < s - (m : ℝ) - θ - ε → 1 ≤ L →
    ∃ C > 0, ∀ (jT jv : ℕ), jT ≤ jv → jv ≤ L * jT →
      ∀ (μ : Measure (Z k m)) (ξ : Measure (Mat k m))
        (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
        (M_μ C_μ0 M_ξ C_ξ M_ν C_ν0 K_0 : ℝ) (M_b N_b : ℕ → ℝ),
        0 ≤ M_μ → 0 ≤ C_μ0 → 0 ≤ M_ξ → 0 ≤ C_ξ → 0 ≤ M_ν → 0 ≤ C_ν0 → 0 ≤ K_0 →
        μ (Metric.closedBall 0 R_s)ᶜ = 0 → μ univ ≤ ENNReal.ofReal M_μ →
        AllScaleBallBound μ D_0 C_μ0 →
        ξ (matBox k m B)ᶜ = 0 → ξ univ ≤ ENNReal.ofReal M_ξ →
        AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ →
        (∀ᵐ A ∂ξ, ν A (Metric.closedBall 0 R_o)ᶜ = 0 ∧ ν A univ ≤ ENNReal.ofReal M_ν ∧
          AllScaleBallBound (ν A) B_0 C_ν0) →
        (∀ jt, jT ≤ jt → jt ≤ L * jT →
          0 ≤ M_b jt ∧ 0 ≤ N_b jt ∧
          (∀ x, μ (Metric.closedBall x ((2 : ℝ) ^ (-(jt : ℤ)))) ≤ ENNReal.ofReal (M_b jt)) ∧
          (∀ᵐ A ∂ξ, ∀ u, ν A (Metric.closedBall u ((2 : ℝ) ^ (-(jt : ℤ)))) ≤
            ENNReal.ofReal (N_b jt)) ∧
          M_b jt * N_b jt ≤ K_0 * ((2 : ℝ) ^ (-(jt : ℤ))) ^ (s + (m : ℝ) - ε)) →
        ∫⁻ p, (∑' q, ENNReal.ofReal ((cubeTrace μ ξ ν jv q p) ^ 2))
          ∂(jointOutputMeasure ξ ν)
          ≤ ENNReal.ofReal (C * (M_μ * (C_ξ + M_ξ) * K_0 *
              ((2 : ℝ) ^ (-(jv : ℤ))) ^ (s - (m : ℝ) - ε) +
            (C_μ0 + M_μ) ^ 2 * (C_ν0 + M_ν) * (C_ξ + M_ξ) *
              ((2 : ℝ) ^ (-(jT : ℤ))) ^ (2 * (L : ℝ) * ((D_0 + B_0 - θ) / 2 - (m : ℝ)))))
  /-- Zero trace contradicts positive mass (*Affine sections of small Hausdorff or packing dimension* `Lemma 3.2`). -/
  zero_trace_contradiction :
    ∀ (B : ℝ), 0 < B →
    ∀ (K : Set (Z k m)), IsCompact K →
    ∀ (θ s d_0 d_plus x_0 : ℝ),
      0 ≤ θ → θ < k → d_0 < d_plus → d_plus < 2 * s - (m : ℝ) - θ → 0 ≤ x_0 →
      BoxCount K d_0 →
    ∀ (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
      [ProbabilityTheory.IsSFiniteKernel σ] (C_ξ C_σ C_μ C_ν : ℝ),
      ξ (matBox k m B)ᶜ = 0 → AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ →
      (∀ᵐ A ∂ξ, σ A Kᶜ = 0 ∧ AllScaleBallBound (σ A) s C_σ) →
      AllScaleBallBound (ξ.bind σ) (s + x_0) C_μ →
      (∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) (s + (m : ℝ) - d_plus + x_0) C_ν) →
      (∀ᵐ p ∂(jointOutputMeasure ξ (pushPAKernel σ)), trace (ξ.bind σ) ξ (pushPAKernel σ) p = 0) →
      jointSpatialMeasure ξ σ univ = 0

/-- Cited and adapted reduction, Borel selection, and unsigned comparison from *Affine sections of
small Hausdorff or packing dimension* (`§2`, `Lemma 2.1`, `§6`, `§7`). -/
structure FractionalSelectionInputs (k m : ℕ) : Prop where
  /-- Reduction from a dimension violation strictly above `s` (`θ = 0` a.e. or `θ > 0` exceptional
  directions) to a compact piece of box count `d_0` and bounded graph chart on which every Borel
  superset admits the selected family of *Affine sections of small Hausdorff or packing dimension* `Lemma 2.1`. -/
  select_on_borel_superset :
    ∀ (K : Set (E (m + k))), IsCompact K →
    ∀ (R : Gr (m + k) k → Set (E (m + k))), (∀ V, R V ⊆ K) →
    ∀ (θ s d_0 d_plus : ℝ),
      0 ≤ θ → θ < k →
      0 < s → ENNReal.ofReal s < packingDim K →
      packingDim K < ENNReal.ofReal d_0 →
      d_0 < d_plus → d_plus < 2 * s - (m : ℝ) - θ →
      ((θ = 0 ∧ ¬ ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
          dimH (R V) ≤ ENNReal.ofReal s) ∨
        (0 < θ ∧ ENNReal.ofReal ((m * k : ℝ) - θ) <
          dimH {V : Gr (m + k) k | ENNReal.ofReal s < dimH (R V)})) →
      ∃ (K' : Set (Z k m)) (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ) (B_chart : ℝ),
        IsCompact K' ∧ BoxCount K' d_0 ∧ 0 < B_chart ∧
        let R_chart : Set (Mat k m × Z k m) :=
          {p | p.1 ∈ matBox k m B_chart ∧ p.2 ∈ K' ∧
            (Matrix.toEuclideanLin (Q : Matrix (Fin (m + k)) (Fin (m + k)) ℝ)) (glueMK m k p.2) ∈
              R (rotate Q (graphSubspace p.1))}
        ∀ (U : Set (Mat k m × Z k m)), MeasurableSet U → R_chart ⊆ U →
          ∃ (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
            (_ : ProbabilityTheory.IsSFiniteKernel σ) (C_ξ C_σ C_μ C_ν : ℝ),
            0 < jointSpatialMeasure ξ σ univ ∧ jointSpatialMeasure ξ σ univ < ⊤ ∧
            jointSpatialMeasure ξ σ Uᶜ = 0 ∧
            ξ (matBox k m B_chart)ᶜ = 0 ∧
            AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ ∧
            (0 < θ → FiniteEnergy ξ ((m * k : ℝ) - θ)) ∧
            (∀ᵐ A ∂ξ, σ A K'ᶜ = 0 ∧ AllScaleBallBound (σ A) s C_σ) ∧
            AllScaleBallBound (ξ.bind σ) s C_μ ∧
            (∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) (s + (m : ℝ) - d_plus) C_ν) ∧
            (∀ ε > 0, ∀ᵐ p ∂(jointSpatialMeasure ξ σ), ∀ᶠ j in atTop,
              ((ξ.bind σ) (spatialCube j (spatialCell j p.2))).toReal *
                ((pushPAKernel σ p.1) (outputCube j (outputCell j (PA p.1 p.2)))).toReal ≤
                  ((2 : ℝ) ^ (-(j : ℤ))) ^ (s + (m : ℝ) - ε))

/-- Cited zero-trace stopping criteria from *Packing dimension and affine sections of zero Hausdorff measure* (`Lemma 3.1`, `§6`) and
*Affine sections of small Hausdorff or packing dimension* (`§8`, `Prop 4.1`, using the zero-measure companion paper `§4` and Hong--Liang--Shen `(3.7)`). -/
structure StoppingProjectionInputs (k m : ℕ) (part : RadialDyadicPartition m)
    (hTr : FractionalTraceInputs k m part) : Prop where
  /-- High-dimension zero-trace criterion (*Packing dimension and affine sections of zero Hausdorff measure* `Lemma 3.1` & `§6`): `D' - m > q`. -/
  zero_trace_high_dim :
    ∀ (B : ℝ), 0 < B →
    ∀ (K' : Set (Z k m)), IsCompact K' →
    ∀ (θ τ D' B' : ℝ) (q : ℕ),
      0 ≤ θ → θ < k → 0 ≤ τ → τ < k →
      q = ⌊τ⌋₊ + 1 → q < k →
      (q : ℝ) < D' - (m : ℝ) → 2 * (m : ℝ) + θ < D' + B' →
      (θ = 0 ∨ ¬ ∃ z : ℤ, θ = (z : ℝ)) →
    ∀ (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
      [ProbabilityTheory.IsSFiniteKernel σ] (C_ξ C_μ C_ν : ℝ),
      ξ (matBox k m B)ᶜ = 0 → AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ →
      (0 < θ → FiniteEnergy ξ ((m * k : ℝ) - θ)) →
      (∀ᵐ A ∂ξ, σ A K'ᶜ = 0) →
      AllScaleBallBound (ξ.bind σ) D' C_μ →
      (∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) B' C_ν) →
      (∀ᵐ p ∂(jointSpatialMeasure ξ σ),
        dimH {x' ∈ K' | PA p.1 x' = PA p.1 p.2} ≤ ENNReal.ofReal τ) →
      ∀ᵐ p ∂(jointOutputMeasure ξ (pushPAKernel σ)),
        hTr.trace (ξ.bind σ) ξ (pushPAKernel σ) p = 0
  /-- Stopping projection zero-trace criterion (*Affine sections of small Hausdorff or packing dimension* `§8`, `Prop 4.1`, the zero-measure companion paper `§4`,
  Hong--Liang--Shen `(3.7)`): `θ ≤ c_0 < d ≤ q` and `(q - θ)(d - τ) > (q - τ)(c_0 - θ)`. -/
  zero_trace_projection :
    ∀ (B : ℝ), 0 < B →
    ∀ (K' : Set (Z k m)), IsCompact K' →
    ∀ (θ τ D' B' : ℝ) (q : ℕ),
      0 ≤ θ → θ < k → 0 ≤ τ → τ < k →
      q = ⌊τ⌋₊ + 1 → q ≤ k →
      let d := D' - (m : ℝ)
      let c_0 := (m : ℝ) + θ - B'
      θ ≤ c_0 → c_0 < d → d ≤ (q : ℝ) →
      ((q : ℝ) - τ) * (c_0 - θ) < ((q : ℝ) - θ) * (d - τ) →
      (θ = 0 ∨ ¬ ∃ z : ℤ, θ = (z : ℝ)) →
    ∀ (ξ : Measure (Mat k m)) (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
      [ProbabilityTheory.IsSFiniteKernel σ] (C_ξ C_μ C_ν : ℝ),
      ξ (matBox k m B)ᶜ = 0 → AllScaleBallBound ξ ((m * k : ℝ) - θ) C_ξ →
      (0 < θ → FiniteEnergy ξ ((m * k : ℝ) - θ)) →
      (∀ᵐ A ∂ξ, σ A K'ᶜ = 0) →
      AllScaleBallBound (ξ.bind σ) D' C_μ →
      (∀ᵐ A ∂ξ, AllScaleBallBound (pushPAKernel σ A) B' C_ν) →
      (∀ᵐ p ∂(jointSpatialMeasure ξ σ),
        dimH {x' ∈ K' | PA p.1 x' = PA p.1 p.2} ≤ ENNReal.ofReal τ) →
      ∀ᵐ p ∂(jointOutputMeasure ξ (pushPAKernel σ)),
        hTr.trace (ξ.bind σ) ξ (pushPAKernel σ) p = 0

/-! ### Main theorem statements (comparison challenge) -/

/-- **Lemma 2.1 (Derivatives down to a finite scale).**
For varying measures `μ_q`, `dΛ_q = dξ_q dν_{q, A}` on a fixed bounded graph chart with subpower
masses and ball constants, all-scale ball exponents `(D_0, B_0)` (`α_0 > 0`), finite-scale dyadic
ball exponents `(D, B_out)` down to `ℓ_q^a` (`α > 0`), and trace integral `O(ℓ_q^δ)` (`δ > 0`),
for every smooth compactly supported probability density `ψ` on `ℝᵐ` and every `0 < β < α`,
there exists a fixed `0 < a' < a` such that simultaneously at all dyadic `ℓ_q^{a'} ≤ r ≤ 1`,
`∫ [ψ_r * (P_A)_# μ_q](u) dΛ_q(A, u) ≤ ℓ_q^{-o(1)} r^β`. -/
theorem lemma_2_1 {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    {B_chart R_s R_o : ℝ} (hB_chart : 0 < B_chart) (hR_s : 0 < R_s) (hR_o : 0 < R_o)
    {ℓ : ℕ → ℝ} (hℓ_pos : ∀ q, 0 < ℓ q ∧ ℓ q ≤ 1) (hℓ_zero : Tendsto ℓ atTop (𝓝 0))
    {μ : ℕ → Measure (Z k m)} {ξ : ℕ → Measure (Mat k m)}
    {ν : ℕ → ProbabilityTheory.Kernel (Mat k m) (E m)}
    {M_μ C_μ0 C_μ M_ξ C_ξ M_ν C_ν0 C_ν : ℕ → ℝ}
    (h_nn : ∀ q, 0 ≤ M_μ q ∧ 0 ≤ C_μ0 q ∧ 0 ≤ C_μ q ∧ 0 ≤ M_ξ q ∧ 0 ≤ C_ξ q ∧
      0 ≤ M_ν q ∧ 0 ≤ C_ν0 q ∧ 0 ≤ C_ν q)
    (h_sub : IsSubpower ℓ M_μ ∧ IsSubpower ℓ C_μ0 ∧ IsSubpower ℓ C_μ ∧ IsSubpower ℓ M_ξ ∧
      IsSubpower ℓ C_ξ ∧ IsSubpower ℓ M_ν ∧ IsSubpower ℓ C_ν0 ∧ IsSubpower ℓ C_ν)
    {θ D_0 B_0 D B_out a δ : ℝ} (hθ0 : 0 ≤ θ) (hθk : θ < k)
    (ha : 0 < a) (hδ : 0 < δ)
    (hα0 : 0 < (D_0 + B_0 - θ) / 2 - (m : ℝ))
    (hα : 0 < (D + B_out - θ) / 2 - (m : ℝ))
    (h_supp : ∀ q, μ q (Metric.closedBall 0 R_s)ᶜ = 0 ∧ μ q univ ≤ ENNReal.ofReal (M_μ q) ∧
      ξ q (matBox k m B_chart)ᶜ = 0 ∧ ξ q univ ≤ ENNReal.ofReal (M_ξ q) ∧
      AllScaleBallBound (ξ q) ((m * k : ℝ) - θ) (C_ξ q) ∧
      (∀ᵐ A ∂(ξ q), ν q A (Metric.closedBall 0 R_o)ᶜ = 0 ∧
        ν q A univ ≤ ENNReal.ofReal (M_ν q)))
    (h_all : ∀ q, AllScaleBallBound (μ q) D_0 (C_μ0 q) ∧
      ∀ᵐ A ∂(ξ q), AllScaleBallBound (ν q A) B_0 (C_ν0 q))
    (h_fin : ∀ q (j : ℕ), (ℓ q) ^ a ≤ (2 : ℝ) ^ (-(j : ℤ)) →
      BallBoundAt (μ q) D (C_μ q) ((2 : ℝ) ^ (-(j : ℤ))) ∧
      ∀ᵐ A ∂(ξ q), BallBoundAt (ν q A) B_out (C_ν q) ((2 : ℝ) ^ (-(j : ℤ))))
    (h_trace : ∃ C_tr > 0, ∀ᶠ q in atTop,
      ∫ p, hTr.trace (μ q) (ξ q) (ν q) p ∂(jointOutputMeasure (ξ q) (ν q)) ≤
        C_tr * (ℓ q) ^ δ)
    {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    {β : ℝ} (hβ0 : 0 < β) (hβα : β < (D + B_out - θ) / 2 - (m : ℝ)) :
    ∃ a' : ℝ, 0 < a' ∧ a' < a ∧
      ∃ C_out : ℕ → ℝ, IsSubpower ℓ C_out ∧
        ∀ᶠ q in atTop, ∀ (j : ℕ), (ℓ q) ^ a' ≤ (2 : ℝ) ^ (-(j : ℤ)) →
          ∫ p, mollifyProj ψ ((2 : ℝ) ^ (-(j : ℤ))) (μ q) p.1 p.2
            ∂(jointOutputMeasure (ξ q) (ν q))
            ≤ C_out q * ((2 : ℝ) ^ (-(j : ℤ))) ^ β :=
  sorry

/-- **Theorem 3.1 (a.e. direction bound for recurring-list covers).** -/
theorem theorem_3_1_ae {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (coll : RecurrenceCollection τ) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (recurrenceSectionSet K τ coll V.1) ≤
        max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2) :=
  sorry

/-- **Theorem 3.1 (exceptional direction bound for recurring-list covers).** -/
theorem theorem_3_1_exceptional {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (hmb : (m : ℝ) + τ ≤ b) (hbP : ENNReal.ofReal b < packingDim K)
    (coll : RecurrenceCollection τ) :
    dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (recurrenceSectionSet K τ coll V.1)} ≤
      ENNReal.ofReal ((m * k : ℝ) - max 0 (2 * b - (m : ℝ) - (packingDim K).toReal)) :=
  sorry

/-- **Corollary 1.1 (a.e. direction bound for sections of lower box dimension at most `τ`).** -/
theorem corollary_1_1_ae {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (lowerBoxSectionSet K τ V.1) ≤
        max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2) :=
  sorry

/-- **Corollary 1.1 (exceptional direction bound for sections of lower box dimension at most `τ`).** -/
theorem corollary_1_1_exceptional {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (hmb : (m : ℝ) + τ ≤ b) (hbP : ENNReal.ofReal b < packingDim K) :
    dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (lowerBoxSectionSet K τ V.1)} ≤
      ENNReal.ofReal ((m * k : ℝ) - max 0 (2 * b - (m : ℝ) - (packingDim K).toReal)) :=
  sorry

/-- **Theorem 4.1 (a.e. direction bound for probability partial covers at sparse scales).** -/
theorem theorem_4_1_ae {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    (hStop : StoppingProjectionInputs k m part hTr)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (seqs : Set AvgSeq) (hseqs : seqs.Countable) :
    ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m),
      dimH (freqSectionSet K τ seqs V.1) ≤
        max (ENNReal.ofReal ((m : ℝ) + τ)) (((m : ℝ≥0∞) + packingDim K) / 2) :=
  sorry

/-- **Theorem 4.1 (exceptional direction bound for probability partial covers at sparse scales).** -/
theorem theorem_4_1_exceptional {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (part : RadialDyadicPartition m)
    (hBand : HigherBandInputs k m part)
    (hTr : FractionalTraceInputs k m part)
    (hSel : FractionalSelectionInputs k m)
    (hStop : StoppingProjectionInputs k m part hTr)
    {K : Set (E (m + k))} (hK : IsCompact K) {τ b : ℝ} (hτ0 : 0 ≤ τ) (hτk : τ < k)
    (hmb : (m : ℝ) + τ ≤ b) (hbP : ENNReal.ofReal b < packingDim K)
    (seqs : Set AvgSeq) (hseqs : seqs.Countable) :
    dimH {V : Gr (m + k) k | ENNReal.ofReal b < dimH (freqSectionSet K τ seqs V.1)} ≤
      ENNReal.ofReal ((m * k : ℝ) - max 0 (2 * b - (m : ℝ) - (packingDim K).toReal)) :=
  sorry

end SparseCovers
