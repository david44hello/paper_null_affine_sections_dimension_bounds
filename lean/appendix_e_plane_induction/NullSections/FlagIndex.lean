-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Flag
public import NullSections.Spatial

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- The largest integer q strictly below g, also when g is an integer. -/
theorem flag_index {k : ℕ} {g : ℝ} {j : ℕ} (hj : 1 ≤ j) (hg : (j : ℝ) < g)
    (hgk : g ≤ k) : ∃ q : ℕ, j ≤ q ∧ q < k ∧ (q : ℝ) < g ∧ g ≤ (q : ℝ) + 1 := by
  have hjg : j < ⌈g⌉₊ := Nat.lt_ceil.mpr hg
  have hpos : 1 ≤ ⌈g⌉₊ := hj.trans hjg.le
  have hkg : ⌈g⌉₊ ≤ k := Nat.ceil_le.mpr hgk
  refine ⟨⌈g⌉₊ - 1, by omega, by omega, Nat.lt_ceil.mp (by omega), ?_⟩
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel hpos]
  exact Nat.le_ceil g

/-- A positive average cannot have a ball exponent above the ambient dimension. -/
theorem avg_dim_bound {k m : ℕ} {P : Chart k m} {M g : ℝ}
    (hm : 0 < P.mass) (hg : 0 < g) (hM : 0 < M)
    (ha : AllScaleBallBound P.avg ((m : ℝ) + g) M) : g ≤ k := by
  rw [P.mass_eq] at hm
  have havg : P.avg ≠ 0 := Measure.measure_univ_eq_zero.not.mp hm.ne'
  have : NeZero P.joint := ⟨by
    intro h
    apply havg
    rw [← P.snd_map, h, Measure.map_zero]⟩
  obtain ⟨p, hpos, hupper⟩ := (spatial_counts P).exists
  -- The enlarged constant also covers cubes of diameter greater than one.
  let A := max M (P.avg univ).toReal
  have hA : 0 ≤ A := hM.le.trans (le_max_left _ _)
  have hmass : P.avg univ ≤ ENNReal.ofReal A :=
    (ENNReal.ofReal_toReal (measure_ne_top P.avg univ)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have ha' : AllScaleBallBound P.avg ((m : ℝ) + g) A := by
    intro t ht ht1 x
    exact (ha t ht ht1 x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  by_contra! hkg
  obtain ⟨z, hkz, hzg⟩ := exists_between hkg
  have hlower : ∀ᶠ n in atTop, (m : ℝ) + z ≤ rate n (P.q n p) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      absorb_constant (C := A * (Real.sqrt (max k m) + 1) ^ ((m : ℝ) + g))
        (add_lt_add_right hzg (m : ℝ))] with n hn hc
    exact (le_rate_iff hn (hpos n)).mpr
      ((cube_growth (by positivity) hA hmass ha' n p.2).trans hc)
  obtain ⟨n, hlo, hhi⟩ := (hlower.and (hupper _ (half_pos (sub_pos.mpr hkz)))).exists
  linarith only [hkz, hlo, hhi]

end NullSections
