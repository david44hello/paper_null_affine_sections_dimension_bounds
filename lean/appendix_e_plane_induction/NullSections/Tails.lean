-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m j : ℕ} {s B M : ℝ}

/-- A class of charts at every level n. -/
abbrev ClassOf (k m : ℕ) := ℕ → Chart k m → Prop

/-- Every chart of the class has the same individual constants and a uniform bound on the total
mass of the direction law. No bound on the size of the compact sets is needed. -/
structure Common (R : ClassOf k m) (j : ℕ) (s B M : ℝ) : Prop where
  pos : 0 < M
  s_nonneg : 0 ≤ s
  valid : ∀ n P, R n P → P.Valid j s B M
  law : ∀ n P, R n P → P.ξ univ ≤ ENNReal.ofReal M

variable {R : ClassOf k m}

end NullSections
