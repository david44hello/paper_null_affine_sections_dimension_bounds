-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.LineInput
public import NullSections.ProjectedBounds
public import NullSections.DeepComparison

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory
variable {k m q : ℕ} {s z θ M : ℝ} {R : ClassOf k m}

/-- Fixed sampling spaces for the translated line estimate. -/
structure LineFamily (m q : ℕ) (θ : ℝ) where
  A : Type
  Ω : Type
  W : Type
  mA : MeasurableSpace A
  mΩ : MeasurableSpace Ω
  mW : MeasurableSpace W
  μ : Measure A
  ω : Measure W
  β : Kernel W (FiberDir m q)
  prob : IsProbabilityMeasure μ
  finite : IsFiniteMeasure ω
  kernel : IsFiniteKernel β
  N : ℕ
  C : ℝ
  B : ℝ
  L : ℝ
  R : ℝ
  H : ℝ
  hC : 0 ≤ C
  hB : 0 < B
  hL : 0 < L
  hR : 0 < R
  hH : 0 ≤ H
  balls : ∀ᵐ w ∂ω, AllScaleBallBound (β w) ((m:ℝ)*q-θ) C

attribute [instance] LineFamily.mA LineFamily.mΩ LineFamily.mW
  LineFamily.prob LineFamily.finite LineFamily.kernel

/-- L² estimates on the successive differences before summing the cap.
The nonzero frequency bands use the derivative estimate. -/
def SpectralPieces (d s l : ℝ) (J : ℕ) (Q : ℕ → ℝ) (K : ℝ) (B : ℕ → ℝ) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (f : ℕ → X → ℂ) (g : X → ℂ)
    (ω : X → ℝ) (S : ℕ → Set X) (a : ℕ → ℝ),
    ∃ hf : ∀ i, MemLp (f i) 2 μ, ∃ hg : MemLp g 2 μ,
    HasSum (fun i ↦ (hf i).toLp (f i)) (hg.toLp g) ∧
    (∀ n, B n = ∫ x in S n, ‖g x‖ ^ 2 ∂μ) ∧
    (∀ n, 0 < n → ∀ᵐ x ∂μ.restrict (S n), (side n)⁻¹ ≤ ω x) ∧
    (∀ i, Integrable (fun x ↦ (ω x ^ l * ‖f i x‖)^2) μ) ∧
    (∀ i, (∫ x, ‖f i x‖ ^ 2 ∂μ) ≤ a i ^ 2) ∧
    (∀ i, (∫ x, (ω x ^ l * ‖f i x‖)^2 ∂μ) ≤ (side i ^ (-l) * a i)^2) ∧
    (∀ i, 0 ≤ a i) ∧
    ∀ i, a i ≤ K * side i ^ (-d/2) * √(if i ≤ J then min (side i ^ s) (Q i) else side i ^ s)

theorem SpectralPieces.cap {d l K : ℝ} {J : ℕ} {Q B : ℕ → ℝ}
    (h : SpectralPieces d s l J Q K B) (hd : d < s) (hl : 0 ≤ l) (n : ℕ) :
    √(B n) ≤ K * ∑' i, capTerm s d l J Q n i := by
  obtain ⟨X,inst,μ,f,g,w,S,a,hf,hg,hs,hB,hband,hi,hb,hw,ha,ha'⟩ := h
  rw [hB]
  exact projected_integral_sqrt_le_cap hd hl hf hg hs (hband n) hi hb hw ha ha'

/-- Inputs still needed to construct the projection estimates. The measure
conditions, middle-frequency bound and the actual line representation are
separate. A single factor K absorbs dependence on the radius of the support. -/
structure FlagBands {Q : Chart k m} (F : Resolution Q q) (p : DeepParams m q s z θ)
    (I : LineFamily m q θ) (M K l : ℝ) (J : ℕ) (W : ℕ → ℝ) : Prop where
  represents : F.Represents
  spectrum : SpectralPieces (m+(q:ℝ)) s l (p.L * J) Q.avgBallSup K W
  discarded : (∫ w, F.lost w ∂F.law) ≤ K / side J ^ (-(m:ℝ)-3)
  middle : ∀ i < p.G * J,
    (∫ w, ‖F.diff J w i‖ ∂F.law) ≤
      K * middleWeight J i *
        (Real.sqrt (side i ^ ((q:ℝ)-θ) * W i *
          (side i ^ (-(m:ℝ)) * Q.effectiveOutput M i)) + side i ^ ((z-θ)/2-m))
  lines : ∀ i, p.G * J ≤ i →
    LineInput (Ω := I.Ω) F p I.μ I.ω I.β I.N I.C I.B I.L I.R I.H
      (side J ^ (-(m:ℝ)-3)) K i

/-- The geometric, function and energy data before invoking the translated
maximal estimate. No bound for the final mass ratio is assumed here. -/
def FlagConstruction (R : ClassOf k m) (M : ℝ) (p : DeepParams m q s z θ) : Prop :=
  ∀ r : DeepChain R z, ∃ (l : ℝ) (K : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (I : LineFamily m q θ),
    (z-(m+(q:ℝ)))/2 < l ∧ Slow r.level K ∧
    ∀ᶠ i in atTop, ∃ F : Resolution (r.Q i) q, FlagBands F p I M |K i| l (r.level i) (W i)

end NullSections
