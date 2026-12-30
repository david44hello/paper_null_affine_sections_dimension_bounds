-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Unsigned
public import NullSections.AverageDiff

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m : ℕ} {R : ClassOf k m} {θ s B C M : ℝ}

/-- Scale-local estimate on a source and a family of output measures.
The constant is independent of the record and of the ambient spatial radius
for Lebesgue matrix measure. -/
def GaussianDifferences (R : ClassOf k m) (θ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ n P, R n P →
    ∀ (S : Set (Sample k m)) (hS : MeasurableSet S) (i : ℕ) (X Y : ℝ),
    let Q := P.cut S hS
    0 ≤ X → 0 ≤ Y →
    (∀ x, Q.avg (Metric.closedBall x (side i)) ≤ ENNReal.ofReal X) →
    (∀ A u, Q.out A (Metric.closedBall u (side i)) ≤ ENNReal.ofReal Y) →
    (∫⁻ A, ENNReal.ofReal |KPlane.dop (k+m) (gaussSeq Q A) i| ∂Q.ξ) ≤
      ENNReal.ofReal (K * side i ^ (-(m:ℝ)-θ/2) * Real.sqrt (X*Y)) * Q.mass

theorem matrix_differences (hk : 1 ≤ k) (hm : 1 ≤ m) (hB : 0 < B) (j : ℕ) (s M C : ℝ) :
    GaussianDifferences (largeProblems k m j s B M C) 0 := by
  obtain ⟨K,hK,h⟩ := integrated_dop hk hm hB
  refine ⟨K,hK,?_⟩
  intro n P hP S hS i X Y Q hx hy h1 h2
  rw [zero_div, sub_zero]
  exact h Q hP.1.2.1 i X Y hx hy h1 h2

/-- For a clipped record the loss η and the angular loss θ each enter the
square estimate just once. -/
theorem GaussianDifferences.on_record (h : GaussianDifferences R θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n P, R n P →
      ∀ (S : Set (Sample k m)) (hS : MeasurableSet S) (J : ℕ) (z η : ℝ),
        Cross P S J (side n ^ (-η)) z →
        ∀ i ≤ J, let Q := P.cut S hS
        (∫⁻ A, ENNReal.ofReal |KPlane.dop (k+m) (gaussSeq Q A) i| ∂Q.ξ) ≤
          ENNReal.ofReal (K * side n ^ (-(η/2)) * side i ^ ((z-θ)/2-m)) * Q.mass := by
  obtain ⟨V,hV,hballs⟩ := record_balls k m
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨D * Real.sqrt V, by positivity, ?_⟩
  intro n P hp S hS J z η hcross i hi Q
  have hn := side_pos n
  have ht := side_pos i
  obtain ⟨X,Y,hpos,hx,hy,hxy⟩ := hballs P S hS J _ z (by positivity) hcross
  have hle := hxy i hi i
  rw [div_self ht.ne', one_pow, max_self, mul_one] at hle
  refine (hd n P hp S hS i (X i) (Y i) (hpos i).1 (hpos i).2 (hx i) (hy i)).trans ?_
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hV.le,
    Real.sqrt_eq_rpow (side n ^ (-η)), Real.sqrt_eq_rpow (side i ^ z),
    ← Real.rpow_mul hn.le, ← Real.rpow_mul ht.le]
  rw [show -η * (1/2:ℝ) = -(η/2) by ring]
  calc
    _ = (D * Real.sqrt V * side n ^ (-(η/2))) *
          (side i ^ (-(m:ℝ)-θ/2) * side i ^ (z * (1/2:ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add ht]; ring_nf

theorem GaussianDifferences.abs_record (h : GaussianDifferences R θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n P, R n P →
      ∀ (S : Set (Sample k m)) (hS : MeasurableSet S) (J : ℕ) (z η : ℝ),
        Cross P S J (side n ^ (-η)) z →
        ∀ i ≤ J, let Q := P.cut S hS
        |KPlane.dop (k+m) Q.gaussian i| ≤
          K * side n ^ (-(η/2)) * Q.mass.toReal * side i ^ ((z-θ)/2-m) := by
  obtain ⟨K,hK,hbound⟩ := h.on_record
  refine ⟨K,hK,?_⟩
  intro n P hp S hS J z η hcross i hi Q
  have hl := (Q.abs_dop_gaussian (k+m) i).trans (hbound n P hp S hS J z η hcross i hi)
  have hr := side_pos n
  have ht := side_pos i
  have hm : Q.mass ≠ ∞ := measure_ne_top Q.joint _
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) hl
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), mul_right_comm] at hreal
  exact hreal

end NullSections
