-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.BandTrace
public import NullSections.LocalTrace
public import NullSections.BandTaylor
public import NullSections.ActualRank

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Coordinate derivatives of trace bands and their moment rows -/

variable {k m : ℕ} {w v : Z k m → ℝ}

theorem Chart.traceBand_congr (Q : Chart k m) (h : w =ᵐ[Q.avg] v)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) (x : E m) :
    Q.traceBand w L u n A x = Q.traceBand v L u n A x := by
  have he (ξ : E m) : weightedChar Q.avg w A ξ = weightedChar Q.avg v A ξ := by
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]
  simp only [traceBand, he]

theorem Chart.traceBand_const_mul (Q : Chart k m) (w : Z k m → ℝ) (c : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (A : Mat k m) (x : E m) :
    Q.traceBand (fun y ↦ c * w y) L u n A x = c * Q.traceBand w L u n A x := by
  have he (ξ : E m) : weightedChar Q.avg (fun y ↦ c * w y) A ξ =
      (c : ℂ) * weightedChar Q.avg w A ξ := by
    simp only [weightedChar, Complex.ofReal_mul, mul_assoc, integral_const_mul]
  unfold traceBand
  simp_rw [he, mul_left_comm (traceBandMultiplier L n u _) (c : ℂ), mul_assoc (c : ℂ)]
  rw [integral_const_mul, Complex.re_ofReal_mul, mul_left_comm]

namespace JetRows

open LocalTrace

variable {Q : Chart k m} {j : ℕ} {s B M : ℝ}

/-- A matrix derivative inserts a horizontal coordinate. An output derivative
leaves the source weight unchanged. -/
def shift (i : Axis k m) (w : Z k m → ℝ) (y : Z k m) : ℝ :=
  (match i with
   | .inl (_, l) => y.1 l
   | .inr _ => 1) * w y

@[simp] theorem shift_inl (a : Fin m) (l : Fin k) (w : Z k m → ℝ) :
    shift (.inl (a, l)) w = fun y ↦ y.1 l * w y := rfl

@[simp] theorem shift_inr (a : Fin m) (w : Z k m → ℝ) : shift (.inr a) w = w := by
  funext y
  simp [shift]

theorem integrable_shift (hv : Q.Valid j s B M) (hw : Integrable w Q.avg) (i : Axis k m) :
    Integrable (shift i w) Q.avg := by
  rcases i with ⟨a, l⟩ | a
  · exact hv.integrable_coord_mul hw l
  · rwa [shift_inr]

theorem measurable_shift (hw : Measurable w) (i : Axis k m) :
    Measurable (shift i w) := by
  rcases i with ⟨a, l⟩ | a
  · have hc : Continuous (fun y : Z k m ↦ y.1 l) :=
      (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp continuous_fst
    exact hc.measurable.mul hw
  · rwa [shift_inr]

/-- Both types of axis prepend the corresponding output row. -/
theorem hasDerivAt_axis (hv : Q.Valid j s B M) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) (i : Axis k m) :
    HasDerivAt (fun t : ℝ ↦ Q.traceBand w L u n
      (p + t • BandTaylor.axis i).1 (p + t • BandTaylor.axis i).2)
      (Q.traceBand (shift i w) (row i :: L) u n p.1 p.2) 0 := by
  rcases i with ⟨a, l⟩ | a
  · simpa [BandTaylor.axis, row] using
      Q.hasDerivAt_traceBand_matrix_zero hw L u n p.1 p.2 a l (hv.integrable_coord_mul hw l)
  · have hs (t : ℝ) : t • EuclideanSpace.single a (1 : ℝ) = EuclideanSpace.single a t := by
      ext b
      simp [EuclideanSpace.single, mul_ite]
    simpa [BandTaylor.axis, row, hs] using Q.hasDerivAt_traceBand_zero hw L u n p.1 p.2 a

/-- Differentiating the first band coefficient allows the same axis twice. -/
theorem hasDerivAt_axis_shift (hv : Q.Valid j s B M) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) (i i' : Axis k m) :
    HasDerivAt (fun t : ℝ ↦ Q.traceBand (shift i w) (row i :: L) u n
      (p + t • BandTaylor.axis i').1 (p + t • BandTaylor.axis i').2)
      (Q.traceBand (shift i' (shift i w)) (row i' :: row i :: L) u n p.1 p.2) 0 :=
  hasDerivAt_axis hv (integrable_shift hv hw i) (row i :: L) u n p i'

/-- The iterated derivative in axes `i` then `i'`, written on the original band. -/
theorem hasDerivAt_axis_axis (hv : Q.Valid j s B M) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) (i i' : Axis k m) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun r : ℝ ↦ Q.traceBand w L u n
      (p + t • BandTaylor.axis i' + r • BandTaylor.axis i).1
      (p + t • BandTaylor.axis i' + r • BandTaylor.axis i).2) 0)
      (Q.traceBand (shift i' (shift i w)) (row i' :: row i :: L) u n p.1 p.2) 0 := by
  simp_rw [fun q : Tests k m ↦ (hasDerivAt_axis hv hw L u n q i).deriv]
  exact hasDerivAt_axis_shift hv hw L u n p i i'

/-- The full weighted trace associated to one derivative of each band. -/
def coeff (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m)) (u : ℝ)
    (p : Tests k m) (i : Axis k m) : ℝ :=
  Q.weightedTrace (shift i w) (row i :: L) u p.1 p.2

theorem hasSum_coeff (hv : Q.Valid j s B M) (hw : Integrable w Q.avg)
    (L : List (Fin m)) {u : ℝ} (hu : 0 < u) (p : Tests k m) (i : Axis k m) :
    HasSum (fun n ↦ Q.traceBand (shift i w) (row i :: L) u n p.1 p.2)
      (coeff Q w L u p i) :=
  Q.hasSum_traceBand (integrable_shift hv hw i) (row i :: L) hu p.1 p.2

open TraceInduction

variable {d : ℕ} {θ z : ℝ} {R : ClassOf k m} {r : DeepChain R z} {u : ℕ → ℝ}
  (hu : Window r d u) (a : Fin m) (L : List (Fin m))

theorem coeff_inr (i : ℕ) (w : Weight k m) (p : Tests k m) :
    coeff (r.Q i) w.val L (u i) p (.inr a) = ActualRank.V hu a L i w p none := by
  rw [coeff, shift_inr]
  exact (ActualRank.V_none hu a L i w p).symm

theorem coeff_inl_of_valid (i : ℕ) (hv : (r.Q i).Valid j s B M) (w : Weight k m)
    (l : Fin k) (p : Tests k m) :
    coeff (r.Q i) w.val L (u i) p (.inl (a, l)) = ActualRank.V hu a L i w p (some l) :=
  (ActualRank.T_apply hu a L i p (hv.integrable_coord_mul (weight_integrable _ w) l)).symm

theorem coeff_inl (h : Setting R j s B M θ z) (i : ℕ) (w : Weight k m)
    (l : Fin k) (p : Tests k m) :
    coeff (r.Q i) w.val L (u i) p (.inl (a, l)) = ActualRank.V hu a L i w p (some l) :=
  coeff_inl_of_valid hu a L i (r.valid h.common i) w l p

end JetRows

end NullSections
