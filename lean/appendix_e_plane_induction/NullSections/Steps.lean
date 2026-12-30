-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Profiles
public import NullSections.Spatial
public import NullSections.Projection
public import NullSections.Rates
public import NullSections.Dimension
public import NullSections.Tube
public import NullSections.Exhaust
public import NullSections.Pairing
public import NullSections.PairingGap
public import NullSections.Restoration
public import NullSections.Cells
public import NullSections.Iteration
public import NullSections.TailGain
public import NullSections.Library
public import NullSections.Derivative
public import NullSections.Domination
public import NullSections.Tails
public import NullSections.Hypotheses
public import NullSections.Point
public import NullSections.Numerics
public import NullSections.Golden

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m b j : ℕ} {d U : ℝ} {P : Chart k m}

/-- The parameters of Section 2 together with a nonzero restricted family. -/
def Setup (P : Chart k m) (j : ℕ) (d : ℝ) : Prop :=
  1 ≤ m ∧ 3 ≤ k ∧ 1 ≤ j ∧ (j:ℝ) ≤ d ∧ d < (k:ℝ)/2 ∧ Family P j d

/-- SliceTransfer for every family of Section 2 and every number 2 ≤ b < k of free columns. Proved
in Disintegration.lean, theorem slice_transfer. -/
def SliceInput : Prop :=
  ∀ {m k j : ℕ} {d : ℝ} {P : Chart k m}, Setup P j d →
    ∀ b : ℕ, 2 ≤ b → b < k → SliceTransfer P b j (loss k d)

/-- A bound U for every compact set gives Previous for the compact set of the family. -/
theorem previous_of_bound (setup : Setup P j d)
    (hu : Bound (m+1) (k-1) (max 1 (j-1)) U) : Previous P j U := by
  have hk := setup.2.1
  have haux : ∀ n : ℕ, n = (m+1)+(k-1) → ∀ (hkn : k-1 ≤ n) (K : Set (E n)),
      IsCompact K → ∀ᵐ V ∂grassmannian n (k-1) hkn,
        dimH (nullSet K (max 1 (j-1)) V) ≤ ENNReal.ofReal U := by
    rintro _ rfl _ K hK
    exact hu K hK
  obtain ⟨_,_,_,_,_,_,_,hv,_⟩ := setup.2.2.2.2.2.chart
  exact haux (m+k) (by omega) (by omega) _ (hv.compact.image (glueMK m k).continuous)

end NullSections
