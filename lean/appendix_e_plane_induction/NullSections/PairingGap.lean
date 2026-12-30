-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Pairing

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m : ℕ}

/-- For a restriction Q of a chart, the charge integrated over the samples of Q is at most a
constant times side l ^ m times the pairing of Q. The density and the constant depend only on k, m
and B. -/
theorem Chart.charge_bound {B : ℝ} (hB : 0 < B) :
    ∃ (ψ : E m → ℝ) (C : ℝ), SmoothProbDensity m ψ ∧ (∀ v, ψ (-v) = ψ v) ∧ 0 < C ∧
    ∀ (P : Chart k m), P.ξ (matBox k m B)ᶜ = 0 →
    ∀ (S : Set (Sample k m)) (hS : MeasurableSet S) (l : ℕ),
    let Q := P.cut S hS
    (∫⁻ p, charge P Q l p ∂Q.joint) ≤ ENNReal.ofReal (C * side l ^ m) * pairing Q ψ l := by
  obtain ⟨ψ,C,hψ,hev,hC,hcmp⟩ := prodcharge (k := k) (m := m) hB
  refine ⟨ψ,C,hψ,hev,hC,?_⟩
  intro P hP S hS l Q
  haveI : IsFiniteMeasure (P.ξ.bind Q.σ) := inferInstanceAs (IsFiniteMeasure Q.avg)
  exact hcmp l P.ξ Q.σ P.σ hP (ae_of_all _ fun _ ↦ Measure.restrict_le_self)

end NullSections
