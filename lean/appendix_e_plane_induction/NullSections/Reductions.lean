-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.TailGain
public import NullSections.Dimension
public import NullSections.Thresholds
public import NullSections.Density
public import NullSections.Targets
public import NullSections.Tails

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m j : ℕ} {s B M : ℝ} {P : Chart k m}

/-- The output of the selection of a chart: a valid chart of positive mass whose compact set has
at most the dimension of K. -/
structure Selected (K : Set (E (m+k))) (j : ℕ) (s B M : ℝ) (P : Chart k m) : Prop where
  bpos : 0 < B
  mpos : 0 < M
  valid : P.Valid j s B M
  nonzero : 0 < P.mass
  dim : dimH P.K ≤ dimH K

/-- Selection of a chart for one compact set K. If s between m + j and the dimension of K is not a
bound for almost every plane, there is a chart with individual ball exponent s whose direction law
has a bounded density. Proved for compact K and 1 ≤ j in Selection.lean, theorem
invariant_selection. -/
def InvariantSelection (m k : ℕ) (K : Set (E (m+k))) (j : ℕ) : Prop :=
  ∀ s : ℝ, m + (j:ℝ) < s → s < (dimH K).toReal →
    (¬ ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal s) →
    ∃ (P : Chart k m) (B M : ℝ), Selected K j s B M P ∧ BoundedDensity P B

/-- If a selected chart has product exponent a, then K has dimension at least a - m. -/
theorem Selected.forces (K : Set (E (m+k))) (h : Selected K j s B M P) {a : ℝ}
    (hp : P.Exponent a) : a-m ≤ (dimH K).toReal := by
  by_contra! hbad
  have hpos : 0 < a - m := ENNReal.toReal_nonneg.trans_lt hbad
  have hd := (h.valid.dimension h.bpos.le h.nonzero hp).trans h.dim
  exact ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hbad).not_ge
    (hd.trans_eq (ENNReal.ofReal_toReal (dimH_finite_E K)).symm)

end NullSections
