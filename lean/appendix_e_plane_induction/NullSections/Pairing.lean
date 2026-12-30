-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Tails
public import NullSections.Charge

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m : ℕ}

/-- The average cell mass of Q times the output cell mass of Q, divided by the individual cell
mass of P. It is used with Q a restriction of P. -/
def charge (P Q : Chart k m) (l : ℕ) (p : Sample k m) : ℝ≥0∞ :=
  Q.avg (spatialCube l (spatialCell l p.2)) *
    Q.out p.1 (outputCube l (outputCell l (PA p.1 p.2))) /
      P.σ p.1 (spatialCube l (spatialCell l p.2))

end NullSections
