-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.JetRows
public import NullSections.TaylorBox
public import NullSections.MinorCount
public import NullSections.TaylorBand

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.JetRows

/-! ### First-order expansion of a weighted trace on controlled test points -/

open LocalTrace (Axis row testBox)
open MinorCount (coord)

variable {k m j : ℕ} {Q : Chart k m} {w : Z k m → ℝ} {L : List (Fin m)}
    {s B M u Y K β : ℝ} {p q : Tests k m}

/-- At each scale the value and first derivatives are controlled at the center.
The second derivatives are controlled throughout its test box. -/
structure Control (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m))
    (u Y K β : ℝ) (x : Tests k m) : Prop where
  value : ∀ n, |Q.traceBand w L u n x.1 x.2| ≤ K * side n ^ (1 + β)
  first : ∀ n i, |Q.traceBand (shift i w) (row i :: L) u n x.1 x.2| ≤ K * side n ^ β
  second : ∀ n, ∀ y ∈ testBox Y n x, ∀ i l,
    |Q.traceBand (shift l (shift i w)) (row l :: row i :: L) u n y.1 y.2| ≤
      K * side n ^ (β - 1)

/-- A single coefficient only costs the geometric series of first derivatives. -/
theorem Control.coeff_le (hp : Control Q w L u Y K β p) (hv : Q.Valid j s B M)
    (hw : Integrable w Q.avg) (hu : 0 < u) (hβ : 0 < β) (i : Axis k m) :
    |coeff Q w L u p i| ≤ BandTaylor.geom β * K := by
  rw [← Real.norm_eq_abs, mul_comm]
  refine (hasSum_coeff hv hw L hu p i).norm_le_of_bounded
    ((hasSum_side_rpow hβ).mul_left K) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  exact hp.first n i

private def bandError (Q : Chart k m) (w : Z k m → ℝ) (L : List (Fin m)) (u : ℝ)
    (p q : Tests k m) (n : ℕ) : ℝ :=
  Q.traceBand w L u n q.1 q.2 - Q.traceBand w L u n p.1 p.2 -
    ∑ i, Q.traceBand (shift i w) (row i :: L) u n p.1 p.2 * (coord q i - coord p i)

private theorem hasSum_bandError (hv : Q.Valid j s B M) (hw : Integrable w Q.avg)
    (L : List (Fin m)) (hu : 0 < u) (p q : Tests k m) :
    HasSum (bandError Q w L u p q)
      (Q.weightedTrace w L u q.1 q.2 - Q.weightedTrace w L u p.1 p.2 -
        ∑ i, coeff Q w L u p i * (coord q i - coord p i)) := by
  have hlin : HasSum (fun n ↦ ∑ i, Q.traceBand (shift i w) (row i :: L) u n p.1 p.2 *
      (coord q i - coord p i)) (∑ i, coeff Q w L u p i * (coord q i - coord p i)) :=
    hasSum_sum fun i _ ↦ (hasSum_coeff hv hw L hu p i).mul_right (coord q i - coord p i)
  exact ((Q.hasSum_traceBand hw L hu q.1 q.2).sub
    (Q.hasSum_traceBand hw L hu p.1 p.2)).sub hlin

/-- The endpoint estimate applies with either the side or the distance as radius,
whichever is larger. There are two value terms and one term per axis. -/
private theorem endpoints_le (hp : Control Q w L u Y K β p) (hq : Control Q w L u Y K β q)
    (hK : 0 ≤ K) (n : ℕ) {R : ℝ} (hs : side n ≤ R) (hd : dist p q ≤ R) :
    |bandError Q w L u p q n| ≤ (2 + ((m * k + m : ℕ) : ℝ)) * K * R * side n ^ β := by
  have hn := side_pos n
  have hv : K * side n ^ (1 + β) ≤ K * R * side n ^ β := by
    rw [Real.rpow_add hn, Real.rpow_one, ← mul_assoc]
    gcongr
  have hlin : |∑ i, Q.traceBand (shift i w) (row i :: L) u n p.1 p.2 *
      (coord q i - coord p i)| ≤ ((m * k + m : ℕ) : ℝ) * (K * R * side n ^ β) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Axis k m, K * R * side n ^ β := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hc : |coord q i - coord p i| ≤ R := by
          rw [abs_sub_comm]
          exact (MinorCount.coord_le_dist p q i).trans hd
        rw [abs_mul, mul_right_comm K]
        exact mul_le_mul (hp.first n i) hc (abs_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, LocalTrace.card_axis, nsmul_eq_mul]
  unfold bandError
  refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl |>.trans ?_)
  exact (add_le_add (add_le_add ((hq.value n).trans hv) ((hp.value n).trans hv))
    hlin).trans_eq (by ring)

/-- On the smaller range of distances, both axis derivatives come directly
from the shifted rows of the band. -/
private theorem box_le (hv : Q.Valid j s B M) (hw : Integrable w Q.avg)
    (hY : 1 ≤ Y) (hK : 0 ≤ K) (hp : Control Q w L u Y K β p)
    (n : ℕ) (hd : dist p q ≤ side n / Y) :
    |bandError Q w L u p q n| ≤
      ((m * k + m : ℕ) : ℝ) ^ 2 * (K * side n ^ (β - 1)) * dist p q ^ 2 := by
  exact taylorBox_remainder_le
    (f := fun x ↦ Q.traceBand w L u n x.1 x.2)
    (g := fun x i ↦ Q.traceBand (shift i w) (row i :: L) u n x.1 x.2)
    (h := fun x i l ↦ Q.traceBand (shift l (shift i w)) (row l :: row i :: L) u n x.1 x.2)
    (hasDerivAt_axis hv hw L u n) (hasDerivAt_axis_shift hv hw L u n)
    hY hd (mul_nonneg hK (Real.rpow_nonneg (side_pos n).le _)) (hp.second n)

/-- The same constant bounds all the coefficients and the Taylor remainder.
It is uniform in the chart, weight, row list, time and box parameters. -/
theorem expansion (k m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : Chart k m} {j : ℕ} {s B M : ℝ} {w : Z k m → ℝ}
      {L : List (Fin m)} {u Y K : ℝ} {p q : Tests k m},
      Q.Valid j s B M → Integrable w Q.avg → 0 < u → 1 ≤ Y → 0 ≤ K → dist p q ≤ 1 →
      Control Q w L u Y K β p → Control Q w L u Y K β q →
      (∀ i, |coeff Q w L u p i| ≤ C * Y ^ 2 * K) ∧
      |Q.weightedTrace w L u q.1 q.2 - Q.weightedTrace w L u p.1 p.2 -
        ∑ i, coeff Q w L u p i * (coord q i - coord p i)| ≤
        C * Y ^ 2 * K * dist p q ^ (1 + β) := by
  let D : ℝ := ((m * k + m : ℕ) : ℝ)
  let A := max (D ^ 2) (2 + D)
  have hD : 0 ≤ D := by positivity
  have hE : 2 + D ≤ A := le_max_right _ _
  have hA : 1 ≤ A := by linarith
  have hA₀ := zero_lt_one.trans_le hA
  have hC := BandTaylor.constant_pos hβ hβ₁
  refine ⟨BandTaylor.constant β * A, mul_pos hC hA₀, ?_⟩
  intro Q j s B M w L u Y K p q hv hw hu hY hK hd hp hq
  have hY₀ := zero_lt_one.trans_le hY
  have hAY : A ≤ A * Y ^ 2 := le_mul_of_one_le_right hA₀.le (one_le_pow₀ hY)
  constructor
  · intro i
    refine (hp.coeff_le hv hw hu hβ i).trans (mul_le_mul_of_nonneg_right ?_ hK)
    rw [mul_assoc]
    exact (BandTaylor.geom_le_constant hβ hβ₁).trans
      (le_mul_of_one_le_right hC.le (hA.trans hAY))
  refine (BandTaylor.sum_remainder_le hβ hβ₁ (K := A * Y ^ 2 * K) (by positivity)
    dist_nonneg hd (hasSum_bandError hv hw L hu p q) ?_ ?_).trans_eq (by ring)
  · intro n hn
    have ht := side_pos n
    rcases le_or_gt (dist p q) (side n / Y) with hbox | hout
    · have hdim : D ^ 2 ≤ A * Y ^ 2 := (le_max_left _ _).trans hAY
      refine (box_le hv hw hY hK hp n hbox).trans ?_
      calc
        _ ≤ A * Y ^ 2 * (K * side n ^ (β - 1)) * dist p q ^ 2 := by gcongr
        _ = _ := by ring
    · -- Off the test box, each of the two side factors costs at most Y times the distance.
      have hs : side n ≤ dist p q * Y := ((div_lt_iff₀ hY₀).mp hout).le
      have hpow : side n ^ β = side n ^ (β - 1) * side n := by
        rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
      refine (endpoints_le hp hq hK n le_rfl hn).trans ?_
      calc
        _ = (2 + D) * K * side n ^ 2 * side n ^ (β - 1) := by rw [hpow]; ring
        _ ≤ A * K * (dist p q * Y) ^ 2 * side n ^ (β - 1) := by gcongr
        _ = _ := by ring
  · intro n hn
    have ht := side_pos n
    have hf : 2 + D ≤ 3 * (A * Y ^ 2) :=
      (hE.trans hAY).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    refine (endpoints_le hp hq hK n hn.le le_rfl).trans ?_
    rw [← mul_assoc 3 (A * Y ^ 2) K]
    gcongr

end NullSections.JetRows
