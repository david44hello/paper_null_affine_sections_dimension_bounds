-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Numerics

@[expose] public noncomputable section
open Filter Topology
namespace NullSections

namespace Golden

/-- The correction h_k of Section 4, zero length. It is 16/25 if k ≥ 9 and the rounding loss at k
+ 1 for the constant 2/3 exceeds 1/5, and it is 2/3 otherwise. -/
protected def h (k : ℕ) : ℝ :=
  let d := alpha * ((k : ℝ) + 1) + 2/3
  let v := d / ((k : ℝ) + 1)
  let f := Int.fract d
  if 9 ≤ k ∧ 1/5 < min ((1 - v)*f) (v*(1 - f)) then 16/25 else 2/3

/-- The number b of retained columns chosen in Section 4, zero length. It is d rounded down if the
fractional part of d is at most d/k, and d rounded up otherwise. -/
protected def columns (k : ℕ) : ℕ :=
  let d := alpha * k + Golden.h k
  if Int.fract d ≤ d / k then ⌊d⌋₊ else ⌈d⌉₊

open Golden (h columns)

/-- The bound m + alpha k + h_k of Section 4 for sections of zero length. Proved in
GoldenSteps.lean, theorem golden_corrected, from MonoBound, HalfBound and SimpleStep. -/
def Corrected (B : Bounds) : Prop :=
  ∀ m k : ℕ, 1 ≤ m → 2 ≤ k → B m k 1 (m + alpha*k + h k)

/-- The second inequality of (4.1) for the chosen b and every k ≥ 6. This is only the numerical
comparison. Proved in GoldenSteps.lean, theorem golden_comparison. -/
def Comparison : Prop :=
  ∀ m k : ℕ, 1 ≤ m → 6 ≤ k →
    let d := alpha * k + h k
    let b := columns k
    let s := (m : ℝ) + d
    let U := ((m + 1 : ℕ) : ℝ) + alpha * (k - 1 : ℕ) + h (k - 1)
    let D := 2*d - k + b*(1 - d/k)
    D - max ((b : ℝ) - d) 0 > 2*(U - s)

end Golden

end NullSections
