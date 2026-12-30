-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Objects
@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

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

/-- Half-open dyadic horizontal `k`-cube index at level `j`. -/
def horizCell {k : ℕ} (j : ℕ) (y : E k) : Fin k → ℤ :=
  fun i ↦ ⌊(2 : ℝ) ^ j * y i⌋

/-- Half-open dyadic horizontal `k`-cube at level `j` with index `q`. -/
def horizCube {k : ℕ} (j : ℕ) (q : Fin k → ℤ) : Set (E k) :=
  {y | horizCell j y = q}

/-- Center of a horizontal dyadic cube of side `2⁻ʲ`. -/
def horizCenter {k : ℕ} (j : ℕ) (q : Fin k → ℤ) : E k :=
  WithLp.toLp 2 fun i ↦ ((q i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(j : ℤ))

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

end NullSections
