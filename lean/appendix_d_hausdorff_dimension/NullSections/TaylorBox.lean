-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LocalTrace
public import NullSections.BandTaylor

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Coordinate Taylor estimate on a test box

Telescope on the coordinate cube of
radius `dist p q` twice, first for each partial derivative and then for the error.
-/

open LocalTrace (Axis coord point coord_point point_coord testBox)
open BandTaylor (axis coordinates)

variable {k m n : ℕ} {p q : Tests k m} {R K d B : ℝ}
    {f : Tests k m → ℝ} {g : Tests k m → Axis k m → ℝ}

private lemma coord_axis (i j : Axis k m) :
    coord (axis i) j = if j = i then 1 else 0 := by
  rcases i with ⟨a, l⟩ | a <;> rcases j with ⟨b, t⟩ | b <;>
    simp [coord, axis, Matrix.single, EuclideanSpace.basisFun_apply, EuclideanSpace.single, eq_comm]

private lemma coord_sub_le_dist (p q : Tests k m) (i : Axis k m) :
    |coord q i - coord p i| ≤ dist p q := by
  rw [dist_comm, dist_eq_norm, Prod.norm_def, ← Real.norm_eq_abs]
  rcases i with ⟨a, l⟩ | a
  · exact ((Matrix.norm_le_iff (A := q.1 - p.1) (norm_nonneg _)).mp le_rfl a l).trans
      (le_max_left _ _)
  · exact (PiLp.norm_apply_le (q.2 - p.2) a).trans (le_max_right _ _)

/-- Translate the derivative hypothesis from zero to every point of one coordinate line. -/
private lemma axis_step_le (x : Tests k m) (i : Axis k m) (a t : ℝ)
    (hf : ∀ x j, HasDerivAt (fun r : ℝ ↦ f (x + r • axis j)) (g x j) 0)
    (hB : 0 ≤ B) (ht : |t| ≤ d)
    (hb : ∀ s : ℝ, |s| ≤ d → |g (x + s • axis i) i - a| ≤ B) :
    |f (x + t • axis i) - f x - a * t| ≤ B * d := by
  have hd := (abs_nonneg t).trans ht
  have hder (s : ℝ) : HasDerivAt (fun r : ℝ ↦ f (x + r • axis i))
      (g (x + s • axis i) i) s := by
    have h : HasDerivAt (fun r : ℝ ↦ f (x + s • axis i + r • axis i))
        (g (x + s • axis i) i) (s - s) := by
      rw [sub_self]
      exact hf _ _
    have he (r : ℝ) : s + (r - s) = r := by abel
    simpa only [add_assoc, ← add_smul, he] using h.comp_sub_const s s
  have he (s : ℝ) (_ : s ∈ Icc (-d) d) :
      HasDerivWithinAt (fun r : ℝ ↦ f (x + r • axis i) - a * r)
        (g (x + s • axis i) i - a) (Icc (-d) d) s := by
    simpa only [mul_one] using!
      ((hder s).sub ((hasDerivAt_id' s).const_mul a)).hasDerivWithinAt (s := Icc (-d) d)
  have h := (convex_Icc (-d) d).norm_image_sub_le_of_norm_hasDerivWithin_le he
    (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hb s (abs_le.mpr hs))
    (show (0 : ℝ) ∈ Icc (-d) d from ⟨neg_nonpos.mpr hd, hd⟩) (abs_le.mp ht)
  rw [sub_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hB)
  simpa only [Real.norm_eq_abs, zero_smul, add_zero, mul_zero, sub_zero] using h

/-- A uniform error `B` in each proposed slope costs at most `B * d` per axis.
Each vertex uses the coordinates of `q` on a subset and of `p` elsewhere. -/
private lemma telescope_le (a : Axis k m → ℝ)
    (hf : ∀ x j, HasDerivAt (fun r : ℝ ↦ f (x + r • axis j)) (g x j) 0)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hq : ∀ i, |coord q i - coord p i| ≤ d)
    (hb : ∀ x, (∀ i, |coord x i - coord p i| ≤ d) → ∀ j, |g x j - a j| ≤ B) :
    |f q - f p - ∑ j, a j * (coord q j - coord p j)| ≤
      ((m * k + m : ℕ) : ℝ) * B * d := by
  let z (S : Finset (Axis k m)) := point (fun j ↦ if j ∈ S then coord q j else coord p j)
  have hz (S : Finset (Axis k m)) :
      |f (z S) - f p - ∑ j ∈ S, a j * (coord q j - coord p j)| ≤ (S.card : ℝ) * B * d := by
    induction S using Finset.induction_on with
    | empty => simp [z]
    | @insert i S hi ih =>
      have hins : z (insert i S) = z S + (coord q i - coord p i) • axis i := by
        apply (Function.LeftInverse.injective (g := point) (f := coord) point_coord)
        unfold z
        rw [map_add, map_smul, coord_point, coord_point]
        funext j
        by_cases hj : j = i
        · subst j
          simp [hi, coord_axis]
        · simp [hj, coord_axis]
      have hline (s : ℝ) (hs : |s| ≤ d) (j : Axis k m) :
          |coord (z S + s • axis i) j - coord p j| ≤ d := by
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord_axis]
        unfold z
        rw [coord_point]
        by_cases hj : j = i
        · subst j
          simpa [hi] using hs
        · by_cases hjS : j ∈ S
          · simpa [hj, hjS] using hq j
          · simp [hj, hjS, hd]
      have hstep := axis_step_le (z S) i (a i) _ hf hB (hq i)
        (fun s hs ↦ hb _ (hline s hs) i)
      rw [← hins] at hstep
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      refine le_trans ?_ ((add_le_add hstep ih).trans_eq (by ring))
      exact (abs_add_le _ _).trans' (le_of_eq (congrArg abs (by ring)))
  simpa [z, LocalTrace.card_axis] using hz Finset.univ

/-- A local bound on all second coordinate derivatives gives a quadratic Taylor
remainder. No joint differentiability or continuity of the second derivatives is needed. -/
theorem taylorBox_remainder_le {h : Tests k m → Axis k m → Axis k m → ℝ}
    (hf : ∀ x j, HasDerivAt (fun r : ℝ ↦ f (x + r • axis j)) (g x j) 0)
    (hg : ∀ x j l, HasDerivAt (fun r : ℝ ↦ g (x + r • axis l) j) (h x j l) 0)
    (hR : 1 ≤ R) (hpq : dist p q ≤ side n / R) (hK : 0 ≤ K)
    (hh : ∀ x ∈ testBox R n p, ∀ j l, |h x j l| ≤ K) :
    |f q - f p - ∑ j, g p j * (coordinates q j - coordinates p j)| ≤
      ((m * k + m : ℕ) : ℝ) ^ 2 * K * dist p q ^ 2 := by
  have hbox (x : Tests k m) (hx : ∀ i, |coord x i - coord p i| ≤ dist p q) :
      x ∈ testBox R n p := by
    rw [LocalTrace.mem_testBox_iff]
    exact ⟨fun i l ↦ (hx (.inl (i, l))).trans hpq,
      fun i ↦ (hx (.inr i)).trans (hpq.trans (div_le_self (by unfold side; positivity) hR))⟩
  have hgrad (x : Tests k m) (hx : ∀ i, |coord x i - coord p i| ≤ dist p q) (j : Axis k m) :
      |g x j - g p j| ≤ ((m * k + m : ℕ) : ℝ) * K * dist p q := by
    simpa only [zero_mul, Finset.sum_const_zero, sub_zero] using
      telescope_le (f := fun y ↦ g y j) (g := fun y ↦ h y j) (fun _ ↦ 0)
        (fun y l ↦ hg y j l) dist_nonneg hK hx
        (fun y hy l ↦ by rw [sub_zero]; exact hh y (hbox y hy) j l)
  exact (telescope_le (g p) hf dist_nonneg (by positivity) (coord_sub_le_dist p q) hgrad).trans_eq
    (by ring)

end NullSections
