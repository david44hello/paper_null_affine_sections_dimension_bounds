-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GaussianDop
public import NullSections.GaussianCompare
public import NullSections.GaussianMeas
public import NullSections.DopSolve

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {s B M : ℝ}

def gaussSeq (P : Chart k m) (A : Mat k m) (l : ℕ) : ℝ :=
  KPlane.J (side l) (P.avg.map (PA A)) (P.out A)

theorem gaussSeq_nonneg (P : Chart k m) (A : Mat k m) (l : ℕ) : 0 ≤ gaussSeq P A l :=
  KPlane.J_nonneg (side_pos l) _ _

/-- Crude bound for finitely many low indices. -/
theorem initial_gaussian (k m : ℕ) {W : ℝ} (hw : 0 < W) :
    ∃ D : ℝ, 0 < D ∧ ∀ Q : Chart k m, Q.mass ≤ ENNReal.ofReal W → ∀ i ≤ k+m,
      (∫⁻ A, ENNReal.ofReal |gaussSeq Q A i| ∂Q.ξ) ≤ ENNReal.ofReal D * Q.mass := by
  let c (i : ℕ) := side i ^ (-(m:ℝ)) * W
  have hc (i : ℕ) : 0 < c i := mul_pos (Real.rpow_pos_of_pos (side_pos i) _) hw
  let D := (∑ i ∈ Finset.range (k+m+1), c i) + 1
  refine ⟨D,add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hc i).le) one_pos,?_⟩
  intro Q hQ i hi
  have hd : c i ≤ D :=
    (Finset.single_le_sum (f := c) (fun i _ ↦ (hc i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_right zero_le_one)
  have ht := side_pos i
  simp_rw [abs_of_nonneg (gaussSeq_nonneg Q _ _)]
  refine (gaussian_le_mass_mul_mass Q i).trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  exact (mul_le_mul_of_nonneg_left hQ zero_le).trans
    (by rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hd)

theorem gauss_pairing_forward {ψ : E m → ℝ} (hψ : SmoothProbDensity m ψ)
    (k : ℕ) {W : ℝ} (hW : 0 < W) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ Q : Chart k m, Q.mass ≤ ENNReal.ofReal W →
      ∀ (l : ℕ) (X : ℝ), D ≤ X →
      (∀ i ≤ l, (∫⁻ A, ENNReal.ofReal |KPlane.dop (k+m) (gaussSeq Q A) i| ∂Q.ξ)
        ≤ ENNReal.ofReal X * Q.mass) →
      pairing Q ψ l ≤ ENNReal.ofReal (C * ((l:ℝ)+2)^(k+m) * X) * Q.mass := by
  obtain ⟨D,hD,hi⟩ := initial_gaussian k m hW
  obtain ⟨C,hC,hcmp⟩ := pairing_le_gaussian (k := k) hψ
  refine ⟨D,C,hD,hC,?_⟩
  intro Q hQ l X hx hdop
  have hr := forward_solve (k+m) Q.ξ (gaussSeq Q) l (ENNReal.ofReal X * Q.mass)
    (fun i hi' ↦ (hi Q hQ i hi').trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hx) zero_le))
    hdop (measurable_J_chart Q)
  simp_rw [abs_of_nonneg (gaussSeq_nonneg Q _ _)] at hr
  refine (hcmp Q l).trans ((mul_le_mul_of_nonneg_left hr zero_le).trans ?_)
  rw [ENNReal.ofReal_mul (show 0 ≤ C * ((l:ℝ)+2)^(k+m) by positivity),
    ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast]
  norm_num [mul_assoc]

end NullSections
