-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Heat
public import NullSections.VanishGraph

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m q : ℕ}

/-- Gaussian output convolution at an individual test. -/
def gaussianAt (Q : Chart k m) (J : ℕ) (p : Sample k m) : ℝ :=
  ∫ y, gaussianWeight (side J) (PA p.1 p.2 - PA p.1 y) ∂Q.avg

/-- The difference between the mollified band and its value at the test,
with the same normalization on both terms. -/
def bandDifference (J : ℕ) (x : E m) (f : E m → ℝ) : ℝ :=
  ∫ u, gaussianWeight (side J) (x-u) * (f u - f x)

/-- A source projected to coordinates with the graph output first. -/
def projectedSource (Q : Chart k m) (A : Mat k m) (τ : Z k m → E q) :
    Measure (E m × E q) :=
  Q.avg.map (fun y ↦ (PA A y, τ y))

/-- A flag sample over a chart. Its sample marginal is exactly the original law.
Coordinates in the auxiliary projection are allowed to depend on the flag. -/
structure Resolution (Q : Chart k m) (q : ℕ) where
  Ω : Type
  measurable : MeasurableSpace Ω
  law : Measure Ω
  finite : IsFiniteMeasure law
  point : Ω → Sample k m
  point_meas : Measurable point
  marginal : law.map point = Q.joint
  aux : Ω → Z k m → E q
  capped : Ω → Measure (E m × E q)
  density : Ω → E m → ℝ≥0
  band : Ω → ℕ → E m → ℝ
  size : Ω → ℕ → ℝ

attribute [instance] Resolution.measurable Resolution.finite

namespace Resolution
variable {Q : Chart k m}

def loc (F : Resolution Q q) (ω : F.Ω) := PA (F.point ω).1 (F.point ω).2
def source (F : Resolution Q q) (ω : F.Ω) :=
  projectedSource Q (F.point ω).1 (F.aux ω)
def lost (F : Resolution Q q) (ω : F.Ω) : ℝ :=
  (F.source ω univ).toReal - (F.capped ω univ).toReal
def diff (F : Resolution Q q) (J : ℕ) (ω : F.Ω) (n : ℕ) :=
  bandDifference J (F.loc ω) (F.band ω n)

/-- Structural conditions before estimating the bands. The domination by
volume includes support on the actual compact projected set. -/
structure Represents (F : Resolution Q q) : Prop where
  aux_lip : ∀ᵐ w ∂F.law, ∃ C : ℝ≥0, LipschitzWith C (F.aux w)
  dominated : ∀ᵐ w ∂F.law, F.capped w ≤ F.source w
  bounded : ∀ᵐ w ∂F.law, ∃ M : ℝ, 0 < M ∧ F.capped w ≤
    ENNReal.ofReal M • (volume.prod volume).restrict
      ((fun y ↦ (PA (F.point w).1 y,F.aux w y)) '' Q.K)
  continuous : ∀ᵐ w ∂F.law, Continuous (F.density w)
  projection : ∀ᵐ w ∂F.law,
    (F.capped w).map Prod.fst = volume.withDensity (fun y ↦ (F.density w y : ℝ≥0∞))
  series : ∀ᵐ w ∂F.law, ∀ x, HasSum (fun n ↦ F.band w n x) (F.density w x : ℝ)
  smooth : ∀ᵐ w ∂F.law, ∀ n, Continuous (F.band w n)
  bounded_band : ∀ᵐ w ∂F.law, ∀ n x, |F.band w n x| ≤ F.size w n
  summable : ∀ᵐ w ∂F.law, Summable (F.size w)
  loss_integrable : Integrable F.lost F.law
  diff_integrable : ∀ J n, Integrable (fun w ↦ F.diff J w n) F.law

theorem Represents.vanishes {F : Resolution Q q} (h : F.Represents)
    {j : ℕ} {s B M : ℝ} (hv : Q.Valid j s B M) (hjq : j ≤ q) :
    ∀ᵐ w ∂F.law, F.density w (F.loc w) = 0 := by
  have hz := hv.ae_vanishing_at_tests hjq
  rw [← F.marginal] at hz
  filter_upwards [ae_of_ae_map F.point_meas.aemeasurable hz, h.aux_lip, h.bounded,
    h.continuous, h.projection] with w hw haux hbound hc hp
  obtain ⟨C,hC⟩ := haux
  obtain ⟨b,_,hb⟩ := hbound
  let A := (F.point w).1
  let : ContinuousSMul ℝ (Z k m) := Prod.continuousSMul
  let f : Z k m →ₗ[ℝ] E m := LinearMap.snd ℝ (E k) (E m) -
    (Matrix.toEuclideanLin A).comp (LinearMap.fst ℝ (E k) (E m))
  have hlip : LipschitzWith ‖f.toContinuousLinearMap‖₊ (PA A) :=
    f.toContinuousLinearMap.lipschitzWith
  exact hw (PA A) (F.aux w) hlip hC (fun _ _ ↦ Iff.rfl) hb hc hp

end Resolution

end NullSections
