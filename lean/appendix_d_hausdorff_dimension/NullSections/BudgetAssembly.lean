-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.BandBudget
public import NullSections.ChainMatch

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m q j : ℕ} {s z θ M B : ℝ}

/-- The middle term in the band comparison. -/
def middleWeight (J i : ℕ) := min 1 ((side J / side i)^2)

theorem middleWeight_nonneg (J i : ℕ) : 0 ≤ middleWeight J i :=
  le_min zero_le_one (sq_nonneg _)

/-- Scalar band information remaining after choosing the projection and capped
density. Sides are indexed by depth. The estimates are on expectations of
individual bands, before summation or removal of the record loss. -/
structure BandBounds {Q : Chart k m} (F : Resolution Q q) (p : DeepParams m q s z θ)
    (M K : ℝ) (J : ℕ) (W : ℕ → ℝ) : Prop where
  represents : F.Represents
  discarded : (∫ w, F.lost w ∂F.law) ≤ K / side J ^ (-(m:ℝ)-3)
  middle : ∀ i < p.G * J,
    (∫ w, ‖F.diff J w i‖ ∂F.law) ≤
      K * middleWeight J i *
        (Real.sqrt (side i ^ ((q:ℝ)-θ) * W i *
          (side i ^ (-(m:ℝ)) * Q.effectiveOutput M i)) + side i ^ ((z-θ)/2-m))
  fine : ∀ i, p.G * J ≤ i →
    Integrable (fun w ↦ F.size w i) F.law ∧
    (∫ w, F.size w i ∂F.law) ≤ K * (side J ^ (-(m:ℝ)-3) * side i ^ p.kappa)

def bandCost (m : ℕ) (K U : ℝ) : ℝ := |K| * (Real.sqrt |U| + (2 * gaussianMass m + 2))

theorem bandCost_slow {J : ℕ → ℕ} {K U : ℕ → ℝ} (m : ℕ) (hj : Tendsto J atTop atTop)
    (hk : Slow J K) (hu : Slow J U) : Slow J (fun i ↦ bandCost m (K i) (U i)) :=
  hk.abs.mul (Slow.add hj hu.abs.sqrt (Slow.const hj _))

theorem BandBounds.costs {Q : Chart k m} {J : ℕ} {K U : ℝ} {W : ℕ → ℝ}
    {F : Resolution Q q} {p : DeepParams m q s z θ}
    (h : BandBounds F p M |K| J W)
    (hmatch : ∀ i ≤ p.G * J, Q.effectiveOutput M i * W i ≤
      U * side i ^ (z - (m+(q:ℝ)))) :
    (∀ i < p.G*J, (∫ w, ‖F.diff J w i‖ ∂F.law) ≤ bandCost m K U *
      (min 1 ((side J / side i)^2) * side i ^ ((z-θ)/2-m))) ∧
    (∀ i, p.G*J ≤ i → (∫ w, ‖F.diff J w i‖ ∂F.law) ≤ bandCost m K U *
      (side J ^ (-(m:ℝ)-3) * side i ^ p.kappa)) ∧
    (∫ w, F.lost w ∂F.law) ≤ bandCost m K U / side J ^ (-(m:ℝ)-3) := by
  have ht := side_pos J
  have hm := gaussianMass_nonneg m
  have hK : |K| ≤ bandCost m K U := le_mul_of_one_le_right (abs_nonneg _)
    (by linarith [Real.sqrt_nonneg |U|])
  refine ⟨fun i hi ↦ ?_,fun i hi ↦ ?_,h.discarded.trans
    (div_le_div_of_nonneg_right hK (by positivity))⟩
  · have hs := side_pos i
    have hx := middle_sqrt (θ := θ) (m := m) (q := q) hs (abs_nonneg U)
      ((hmatch i hi.le).trans (mul_le_mul_of_nonneg_right (le_abs_self U) (by positivity)))
    have hw := middleWeight_nonneg J i
    refine (h.middle i hi).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add hx le_rfl) (mul_nonneg (abs_nonneg _) hw)).trans ?_
    have hC : Real.sqrt |U| + 1 ≤ Real.sqrt |U| + (2*gaussianMass m+2) := by linarith
    have hle := mul_le_mul_of_nonneg_left hC (show 0 ≤ |K| * middleWeight J i *
      side i ^ ((z-θ)/2-m) by positivity)
    unfold bandCost
    unfold middleWeight at *
    linarith only [hle]
  · obtain ⟨hi',hcost⟩ := h.fine i hi
    have hc : 0 ≤ 2 * gaussianMass m := by positivity
    have hs := side_pos i
    calc
      _ ≤ ∫ w, (2 * gaussianMass m) * F.size w i ∂F.law := by
        refine integral_mono_ae (h.represents.diff_integrable J i).norm (hi'.const_mul _) ?_
        filter_upwards [h.represents.smooth,h.represents.bounded_band] with w h1 h2
        exact bandDifference_le J (F.loc w) (h1 i) (h2 i)
      _ ≤ 2 * gaussianMass m * (|K| * (side J ^ (-(m:ℝ)-3) * side i ^ p.kappa)) := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hcost hc
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm (2 * gaussianMass m)]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          (by positivity)
        linarith [Real.sqrt_nonneg |U|]

end NullSections
