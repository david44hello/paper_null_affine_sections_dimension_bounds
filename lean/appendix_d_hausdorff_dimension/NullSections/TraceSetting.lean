-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.TraceInduction
public import NullSections.Invariant
public import NullSections.SliceEnergy
public import NullSections.MinorCount
public import NullSections.SlowSequence

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace TraceInduction

variable {k m j : ℕ} {R : ClassOf k m} {s B M θ z : ℝ}

/-- Common hypotheses for the derivative induction. The support may grow
slowly at the fine side. Both directions use exactly the same estimates
after the matrix ball bound. -/
structure Setting (R : ClassOf k m) (j : ℕ) (s B M θ z : ℝ) : Prop where
  hk : 1 ≤ k
  hm : 1 ≤ m
  hB : 0 < B
  hθ : 0 ≤ θ
  common : Common R j s B M
  exponent : s + m ≤ z
  positive : 2 < (z-θ)/2-m
  angular : ∃ D : ℝ, 0 < D ∧ ∀ n P, R n P →
    AllScaleBallBound P.ξ ((m:ℝ)*k-θ) D
  radius : ∀ r : DeepChain R z, ∃ Y : ℕ → ℝ, Slow r.level Y ∧
    ∀ᶠ i in atTop, 1 ≤ Y i ∧ (r.Q i).K ⊆ Metric.closedBall 0 (Y i)

theorem Setting.scale (h : Setting R j s B M θ z) (r : DeepChain R z) :
    ∃ D : ℝ, 0 < D ∧ ∀ i n, MinorCount.ScaleBound (r.Q i) θ D
      (side n) ((r.Q i).effectiveOutput M n) := by
  obtain ⟨D,hD,hξ⟩ := h.angular
  refine ⟨D,hD,fun i n ↦ ⟨side_pos _, hD.le,
    Chart.effectiveOutput_nonneg _ h.common.pos.le _,
    hξ _ _ (r.admissible i) _ (side_pos n) (side_le_one n),?_⟩⟩
  exact (r.valid h.common i).ae_out_ball_le_effectiveOutput.mono fun _ hA ↦ hA n

theorem Setting.mass (h : Setting R j s B M θ z) (r : DeepChain R z) :
    Slow r.level (fun i ↦ (r.Q i).tests.real univ) := by
  apply (Slow.const r.tendsto_level (M*M)).mono
  refine Eventually.of_forall fun i ↦ ?_
  rw [abs_of_nonneg measureReal_nonneg,abs_of_nonneg (mul_self_nonneg _)]
  have he : (r.Q i).tests = (r.Q i).joint.map (fun p ↦ (p.1, PA p.1 p.2)) :=
    jointOutputMeasure_eq_map_jointSpatialMeasure _ _
  rw [Measure.real,he, Measure.map_apply (measurable_fst.prodMk continuous_PA.measurable)
    MeasurableSet.univ,preimage_univ]
  exact ENNReal.toReal_le_of_le_ofReal (mul_self_nonneg _) (r.mass_le h.common i)

def DerivativeStep (k m : ℕ) : Prop :=
  ∀ {R : ClassOf k m} {j : ℕ} {s B M θ z : ℝ}, Setting R j s B M θ z →
    Step R z ((z-θ)/2-m)

theorem DerivativeStep.matrix (h : DerivativeStep k m) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hjk : j < k) (hs : (m:ℝ)+j < s) (wave : Tube.WaveKakeya (m+1)) :
    UpperOrders k m j s := by
  intro _ _ B M C hB hM hC z hlo hhi ha
  obtain ⟨M',hc⟩ := large_common k m j s B M C (le_trans (by positivity) hs.le) hM
  have he : Setting (largeProblems k m j s B M C) j s B M' 0 z := by
    refine ⟨by omega,hm,hB,le_rfl,hc,hlo,by simpa using ha,?_,DeepChain.large_support⟩
    refine ⟨2^(m*k),by positivity,fun n P hp ↦ ?_⟩
    rw [hp.1.2.1,sub_zero]
    exact SliceEnergy.matrixLaw_ball_bound _ _ _
  simpa only [sub_zero] using (h he).positive (matrix_zero hm hj hjk hs wave B M C hB hM hC z hlo)

theorem DerivativeStep.singular (h : DerivativeStep k m) (hk : 1 ≤ k) (hm : 1 ≤ m)
    {P : Chart k m} (hB : 0 < B) (hM : 0 < M) (hv : P.Valid j s B M)
    (hs : (m:ℝ)+j < s) (hθ : 0 < θ) (hg : DirectionGrowth P θ)
    (hlo : s+m ≤ z) (ha : 2 < (z-θ)/2-m) (hzero : DeepZero (singleChart P) z) :
    PositiveOrders (singleChart P) z ((z-θ)/2-m) := by
  obtain ⟨M',hc⟩ := single_common (le_trans (by positivity) hs.le) hM hv
  obtain ⟨u,D,hu,hD,hgrowth⟩ := hg
  have he : Setting (singleChart P) j s B M' θ z := by
    refine ⟨hk,hm,hB,hθ.le,hc,hlo,ha,?_,fun r ↦ r.fixed_support hv⟩
    refine ⟨D,hD,?_⟩
    rintro n Q (rfl : Q = P) t ht ht1 x
    exact (hgrowth _ ht ht1 x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht1 hu.le) hD.le))
  exact (h he).positive hzero

end TraceInduction

end NullSections
