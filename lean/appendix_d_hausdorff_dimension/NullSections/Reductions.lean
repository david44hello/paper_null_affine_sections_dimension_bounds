-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Weighted
public import NullSections.TailGain
public import NullSections.Dimension
public import NullSections.Thresholds
public import NullSections.Density

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {s B M : ℝ} {P : Chart k m}

/-- The analytic steps needed for matrix volume, quantified on large problems. -/
structure MatrixSteps (k m j : ℕ) (s : ℝ) : Prop where
  unsigned : ∀ B M C, 0 < B → 0 < M → 1 ≤ C →
    UnsignedStep (largeProblems k m j s B M C) s 0
  fine : ∀ B M C, 0 < B → 0 < M → 1 ≤ C →
    FineStep (largeProblems k m j s B M C) s 0

/-- Uniform comparison from the two analytic improvements. -/
theorem MatrixSteps.uniform (H : MatrixSteps k m j s)
    (hj : 1 ≤ j) (hs : (m:ℝ)+j < s) : UniformComparison k m j s := by
  apply uniform_from_large
  intro B M C hB hM hC
  have hj' : 0 < (j:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  obtain ⟨M',h⟩ := large_common k m j s B M C
    (by linarith [show 0 ≤ (m:ℝ) by positivity]) hM
  simpa only [sub_zero] using ratio_tail_limit h hj' hs
    (H.unsigned B M C hB hM hC) (H.fine B M C hB hM hC)

theorem Chart.Valid.eventually_large (h : P.Valid j s B M)
    (hξ : P.ξ = matrixLaw k m B) (hmass : 0 < P.mass) :
    ∀ᶠ n in atTop, largeProblems k m j s B M 1 n P := by
  obtain ⟨R,hR,hK⟩ := h.compact.isBounded.subset_closedBall_lt 0 0
  have hr := absorb_constant (C := R) (show (-1:ℝ) < 0 by norm_num)
  have hm : 0 < P.mass.toReal := ENNReal.toReal_pos hmass.ne' (measure_ne_top P.joint _)
  filter_upwards [hr, (side_power_small (show (0:ℝ) < 1+1 by norm_num)).eventually
    (gt_mem_nhds hm)] with n hn hl
  rw [Real.rpow_zero, mul_one] at hn
  exact ⟨⟨h,hξ,hK.trans (Metric.closedBall_subset_closedBall hn)⟩,
    (ENNReal.ofReal_le_ofReal (le_of_lt hl)).trans ENNReal.ofReal_toReal_le⟩

theorem MatrixSteps.fixed (H : MatrixSteps k m j s)
    (hj : 1 ≤ j) (hs : (m:ℝ)+j < s) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hξ : P.ξ = matrixLaw k m B) :
    P.Exponent (2*s) := by
  rcases eq_or_ne P.mass 0 with h0 | hp
  · have hz : P.joint = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [Chart.Exponent,hz]
  have hj' : 0 < (j:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  obtain ⟨M',h⟩ := large_common k m j s B M 1
    (by linarith [show 0 ≤ (m:ℝ) by positivity]) hM
  have htail := product_tail_limit h hj' hs (H.unsigned B M 1 hB hM le_rfl)
    (H.fine B M 1 hB hM le_rfl)
  rw [sub_zero] at htail
  exact htail.exponent (hv.eventually_large hξ (bot_lt_iff_ne_bot.mpr hp))

/-- The reduction includes re-forming both marginals after every measurable cut. -/
theorem MatrixSteps.product (H : MatrixSteps k m j s)
    (hj : 1 ≤ j) (hs : (m:ℝ)+j < s) (hB : 0 < B) (hM : 0 < M)
    (hv : P.Valid j s B M) (hd : BoundedDensity P B) : ProductEstimate P s := by
  have hpos : 0 < s := lt_of_le_of_lt (by positivity) hs
  have recalc (Q : Chart k m) (hq : Q.Valid j s B M) (hdq : BoundedDensity Q B) :
      Q.Exponent (2*s) :=
    hq.exponent_of_boundedDensity hB hM hpos hdq
      (fun _ _ hm' hq' hξ ↦ H.fixed hj hs hB hm' hq' hξ)
  exact ⟨recalc P hv hd, fun S hS ↦ recalc _ (hv.cut hS) hd⟩

/-- The output of chart selection. The dimension comparison records the bounded
coordinate change and the restriction of the original compact set. -/
structure Selected (K : Set (E (m+k))) (j : ℕ) (s B M : ℝ) (P : Chart k m) : Prop where
  bpos : 0 < B
  mpos : 0 < M
  valid : P.Valid j s B M
  nonzero : 0 < P.mass
  dim : dimH P.K ≤ dimH K

def InvariantSelection (m k : ℕ) (K : Set (E (m+k))) (j : ℕ) : Prop :=
  ∀ s : ℝ, m + (j:ℝ) < s → s < (dimH K).toReal →
    (¬ ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal s) →
    ∃ (P : Chart k m) (B M : ℝ), Selected K j s B M P ∧ BoundedDensity P B

/-- The selected chart with a singular direction law has a strictly better
ball exponent than mk−θ. -/
def DirectionGrowth (P : Chart k m) (θ : ℝ) : Prop :=
  ∃ u D : ℝ, (m : ℝ)*k - θ < u ∧ 0 < D ∧ AllScaleBallBound P.ξ u D

def SingularSelection (m k : ℕ) (K : Set (E (m+k))) (j : ℕ) : Prop :=
  ∀ s θ : ℝ, m + (j:ℝ) < s → s < (dimH K).toReal → 0 < θ → θ < s-m-1 →
    ENNReal.ofReal ((m : ℝ)*k - θ) < dimH (exceptional (m := m) (k := k) K j s) →
    ∃ (P : Chart k m) (B M : ℝ), Selected K j s B M P ∧ DirectionGrowth P θ

theorem Selected.forces (K : Set (E (m+k))) (h : Selected K j s B M P) {a : ℝ}
    (hp : P.Exponent a) : a-m ≤ (dimH K).toReal := by
  by_contra! hbad
  have hpos : 0 < a - m := ENNReal.toReal_nonneg.trans_lt hbad
  have hd := (h.valid.dimension h.bpos.le h.nonzero hp).trans h.dim
  exact ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hbad).not_ge
    (hd.trans_eq (ENNReal.ofReal_toReal (dimH_finite_E K)).symm)

/-- Theorem 1.1 reduced to chart selection and the unsigned and fine estimates. -/
theorem point_from_steps (K : Set (E (m+k))) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hsel : InvariantSelection m k K j)
    (hsteps : ∀ s : ℝ, (m:ℝ)+j < s → s < (m:ℝ)+k → MatrixSteps k m j s) :
    PointEstimate (m := m) (k := k) K j := by
  by_contra h
  obtain ⟨s,hs,hsH,hH,hfail⟩ := point_threshold hm h
  obtain ⟨P,B,M,hP,hd⟩ := hsel s hs hsH hfail
  have hn : s < (m:ℝ)+k := hsH.trans_le (by simpa using dimH_toReal_le K)
  have hprod := (hsteps s hs hn).product hj hs hP.bpos hP.mpos hP.valid hd
  exact hH.not_ge (hP.forces K hprod.1)

end NullSections
