-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Gains
public import NullSections.BallSup
public import NullSections.CapMatch
public import NullSections.DeepParams

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Matching the ball records of a deep chain -/

namespace Chart

variable {k m j : ℕ} {P : Chart k m} {s B M : ℝ}

/-- The output supremum includes exceptional matrices. Cap it at the individual
mass bound when estimating balls almost everywhere. -/
def effectiveOutput (P : Chart k m) (M : ℝ) (n : ℕ) : ℝ :=
  min M (P.outBallSup n)

theorem effectiveOutput_nonneg (P : Chart k m) (hM : 0 ≤ M) (n : ℕ) :
    0 ≤ P.effectiveOutput M n :=
  le_min hM (P.outBallSup_nonneg n)

theorem out_ball_le_effectiveOutput {A : Mat k m} (hA : P.σ A univ ≤ ENNReal.ofReal M)
    (n : ℕ) (u : E m) :
    P.out A (Metric.closedBall u (side n)) ≤ ENNReal.ofReal (P.effectiveOutput M n) := by
  have hmono : Monotone ENNReal.ofReal := fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  rw [effectiveOutput, hmono.map_min]
  refine le_min ?_ (P.out_ball_le_outBallSup n A u)
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  change (P.σ A).map (PA A) (Metric.closedBall u (side n)) ≤ _
  rw [Measure.map_apply hPA measurableSet_closedBall]
  exact (measure_mono (subset_univ _)).trans hA

theorem Valid.ae_out_ball_le_effectiveOutput (hP : P.Valid j s B M) :
    ∀ᵐ A ∂P.ξ, ∀ n u,
      P.out A (Metric.closedBall u (side n)) ≤ ENNReal.ofReal (P.effectiveOutput M n) := by
  filter_upwards [hP.bounded] with A hA using out_ball_le_effectiveOutput hA

/-- The same full-measure set works for every measurable cut, with the output
supremum recomputed on that cut. -/
theorem Valid.ae_cut_out_ball_le_effectiveOutput (hP : P.Valid j s B M) :
    ∀ᵐ A ∂P.ξ, ∀ (S : Set (Sample k m)) (hS : MeasurableSet S) (n : ℕ) (u : E m),
      (P.cut S hS).out A (Metric.closedBall u (side n)) ≤
        ENNReal.ofReal ((P.cut S hS).effectiveOutput M n) := by
  filter_upwards [hP.bounded] with A hA S hS
  exact out_ball_le_effectiveOutput (P := P.cut S hS) (A := A)
    ((Measure.restrict_le_self _).trans hA)

end Chart

/-- For any fixed record multiplier, (2.3) holds eventually on the cut charts
with a single slow loss, uniformly in the output depth. -/
theorem DeepChain.effective_record {k m : ℕ} {R : ClassOf k m} {z : ℝ}
    (r : DeepChain R z) (M : ℝ) (L : ℕ) :
    ∃ A : ℕ → ℝ, Slow r.level A ∧ ∀ᶠ i in atTop, 1 ≤ A i ∧
      ∀ a ≤ L * r.level i, ∀ n,
        (r.Q i).avgBallSup a * (r.Q i).effectiveOutput M n ≤
          A i ^ 2 * side a ^ z * max 1 ((side n / side a) ^ (m : ℝ)) := by
  obtain ⟨C, hC, hmix⟩ := cut_ball_mul_le_of_cross_bound_mixed (k := k) (m := m)
  let A (i : ℕ) := (C + 1) * side (r.n i) ^ (-1 : ℝ)
  refine ⟨A, (Slow.const r.tendsto_level (C + 1)).mul (r.slow_original (-1)), ?_⟩
  filter_upwards [r.hb.eventually (eventually_ge_atTop (max L 1))] with i hi
  obtain ⟨hb, hb₁⟩ := max_le_iff.mp hi
  have hlen : L * r.level i ≤ (r.b i * r.b i) * r.n i := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  have ht := side_pos (r.n i)
  have ht₁ := side_le_one (r.n i)
  have hA : 1 ≤ A i := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hC.le)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (by norm_num))
  let D := side (r.n i) ^ (-((r.b i : ℝ)⁻¹))
  have hD : 0 ≤ D := Real.rpow_nonneg ht.le _
  have hbi : (r.b i : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hb₁)
  have hcost : C * D ≤ A i ^ 2 := by
    calc
      _ ≤ A i := mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (neg_le_neg hbi)) hD (by positivity)
      _ ≤ A i ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hA) hA
  refine ⟨hA, ?_⟩
  intro a ha n
  have hz := Real.rpow_nonneg (side_pos a).le z
  have hF := mul_nonneg hD hz
  have hrow := hmix (r.P i) (r.measurable i) a _ hF
    (fun x hx y hy ↦ r.cross i x hx y hy a (ha.trans hlen)) (side n) (side_pos n).le
  rw [Real.rpow_natCast]
  have hmax : 0 ≤ max 1 ((side n / side a) ^ m) := zero_le_one.trans (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left (min_le_right M _) ((r.Q i).avgBallSup_nonneg a)).trans ?_
  refine ((r.Q i).avgBallSup_mul_outBallSup_le a n
    (mul_nonneg (mul_nonneg hC.le hF) hmax) hrow).trans ?_
  rw [← mul_assoc C D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost hz) hmax

/-- Estimate (2.5) on the actual cut charts, simultaneously through the split
depth, assuming the square-root cap estimate (2.4). -/
theorem chain_match {k m q : ℕ} {R : ClassOf k m} {s z θ M l : ℝ}
    (r : DeepChain R z) (p : DeepParams m q s z θ) (hM : 0 < M)
    (hl : (z - (m + (q : ℝ))) / 2 < l) (B : ℕ → ℕ → ℝ) (K : ℕ → ℝ)
    (hK : Slow r.level K)
    (hcap : ∀ᶠ i in atTop, ∀ n ≤ p.G * r.level i,
      √(B i n) ≤ |K i| * ∑' a, capTerm s (m + (q : ℝ)) l (p.L * r.level i)
        (r.Q i).avgBallSup n a) :
    ∃ F : ℕ → ℝ, Slow r.level F ∧ ∀ᶠ i in atTop, ∀ n ≤ p.G * r.level i,
      (r.Q i).effectiveOutput M n * B i n ≤ F i * side n ^ (z - (m + (q : ℝ))) := by
  obtain ⟨A, hA, hrec⟩ := r.effective_record M p.L
  let T := capMatchFactor s (m + (q : ℝ)) m z l M
  have habs : Slow r.level (fun i ↦ |K i|) := by
    intro ε hε
    simpa only [abs_abs] using hK ε hε
  have hT := habs.mul (Slow.const r.tendsto_level T)
  refine ⟨fun i ↦ (|K i| * T) ^ 2 * A i ^ 2, ?_, ?_⟩
  · simpa only [sq] using (hT.mul hT).mul (hA.mul hA)
  filter_upwards [hrec, hcap] with i hi hcap' n hn
  exact matched_square_of_cap (N := (r.Q i).effectiveOutput M) (B := B i)
    p.dim_lt_s (Nat.cast_nonneg m) p.dim_add_m_lt_z hl hi.1 (abs_nonneg _)
    ((r.Q i).effectiveOutput_nonneg hM.le n) (min_le_left _ _)
    (fun a ha ↦ hi.2 a ha n) (hcap' n hn) (p.cap_match hn).2

end NullSections
