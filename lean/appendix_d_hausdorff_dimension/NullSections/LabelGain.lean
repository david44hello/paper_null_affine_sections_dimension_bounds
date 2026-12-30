-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Targets
public import NullSections.Iteration

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


/-- Two lower estimates for the numerators, one upper estimate for the
denominator, and the comparison on the transformed problem. -/
theorem label_transfer {q p f Q P F H r η ε s : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hr : 0 < r) (hr1 : r ≤ 1) (hH : 0 < H)
    (hη : 4 * η ≤ ε) (hq : 0 ≤ q) (hp : 0 ≤ p) (hf : 0 ≤ f)
    (hQ : r ^ η * H ^ (1 - (k : ℝ)) * q ≤ Q)
    (hP : r ^ η * H * p ≤ P) (hF : F ≤ r ^ (-η) * f)
    (hcmp : Q * P ≤ r ^ (-η) * r ^ s * F) :
    q * p ≤ r ^ (-ε) * H ^ (k - 2) * r ^ s * f := by
  have hh : H ^ (1 - (k:ℝ)) * H * H ^ (k-2) = 1 := by
    have hc : ((k-2 : ℕ) : ℝ) = (k:ℝ)-2 := by rw [Nat.cast_sub hk]; norm_num
    rw [← Real.rpow_natCast, hc, ← Real.rpow_add_one hH.ne', ← Real.rpow_add hH]
    rw [show 1 - (k:ℝ) + 1 + (k-2) = 0 by ring, Real.rpow_zero]
  have hr' : r ^ η * r ^ η * r ^ (-η) * r ^ (-η) = 1 := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr,
      show η+η+-η+-η=0 by ring, Real.rpow_zero]
  let a := H ^ (k-2) * (r ^ (-η) * r ^ (-η))
  have ha : 0 ≤ a := by unfold a; positivity
  have hpos : 0 ≤ Q := le_trans (by positivity) hQ
  have haux := mul_le_mul hQ hP (by positivity) hpos
  calc
    _ = (r ^ η * H ^ (1 - (k : ℝ)) * q * (r ^ η * H * p)) * a := by
      unfold a
      calc
        q*p = (H ^ (1 - (k:ℝ)) * H * H ^ (k-2)) *
            (r ^ η * r ^ η * r ^ (-η) * r ^ (-η)) * (q*p) := by rw [hh,hr',one_mul,one_mul]
        _ = _ := by ring
    _ ≤ (Q*P) * a := mul_le_mul_of_nonneg_right haux ha
    _ ≤ (r ^ (-η) * r ^ s * (r ^ (-η) * f)) * a :=
      mul_le_mul_of_nonneg_right
        (hcmp.trans (mul_le_mul_of_nonneg_left hF (by positivity))) ha
    _ = r ^ (-(4*η)) * H ^ (k-2) * r ^ s * f := by
      have hpow : r ^ (-(4*η)) = (r ^ (-η)) ^ 4 := by
        rw [← Real.rpow_mul_natCast hr.le]
        ring_nf
      rw [hpow]
      unfold a
      ring
    _ ≤ _ := by
      have hle := Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_le_neg hη)
      gcongr

end NullSections
