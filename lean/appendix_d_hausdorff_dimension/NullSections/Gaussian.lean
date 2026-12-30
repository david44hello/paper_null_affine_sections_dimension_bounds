-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace KPlane

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- `ℝᵏ × ℝᵐ` with the maximum of the two Euclidean norms. -/
abbrev Z (k m : ℕ) : Type := E k × E m

/-- Real `m × k` matrices. -/
abbrev Mat (k m : ℕ) : Type := Matrix (Fin m) (Fin k) ℝ

/-- Lebesgue measure on matrices, as a product over the entries. -/
noncomputable instance instMeasureSpaceMat (k m : ℕ) : MeasureSpace (Mat k m) where
  volume := (volume : Measure (Fin m → Fin k → ℝ))

instance instSigmaFiniteMat (k m : ℕ) : SigmaFinite (volume : Measure (Mat k m)) :=
  inferInstanceAs (SigmaFinite (volume : Measure (Fin m → Fin k → ℝ)))

instance instBorelSpaceMat (k m : ℕ) : BorelSpace (Mat k m) :=
  inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

variable {k m : ℕ}

/-- `P_A (u, v) = v - A u`. -/
noncomputable def PA (A : Mat k m) (z : Z k m) : E m := z.2 - Matrix.toEuclideanLin A z.1

/-- Matrices with all entries in `[-b, b]`. -/
def box (k m : ℕ) (b : ℝ) : Set (Mat k m) := {A | ∀ i j, |A i j| ≤ b}
/-- The Gaussian pairing `∬ exp(-|x-y|²/(2t²)) dβ(y) dα(x)` of two measures on `ℝᵐ`. -/
noncomputable def gE (t : ℝ) (α β : Measure (E m)) : ℝ :=
  ∫ x, ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β ∂α

/-- The normalized Gaussian pairing at scale `t`. -/
noncomputable def J (t : ℝ) (α β : Measure (E m)) : ℝ := t ^ (-(m : ℝ)) * gE t α β

/-- The Gaussian pair energy of a measure on `ℝᵏ × ℝᵐ` at scale `t`. -/
noncomputable def gZ (c t : ℝ) (μ : Measure (Z k m)) : ℝ :=
  ∫ z, ∫ w, Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2) ∂μ ∂μ

/-- Weighted Fourier energy of `α` near frequency `1/t`, with a zero of order `4M` at the origin. -/
noncomputable def SE (M : ℕ) (t : ℝ) (α : Measure (E m)) : ℝ :=
  ∫ ξ : E m, ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
    Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)

/-- Finite differences over dyadic scales. `dop M` kills the sequences `i ↦ 4^{-ji}`, `j < M`. -/
noncomputable def dop : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, a => a
  | j + 1, a => fun i ↦ dop j a (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j a i

end KPlane
