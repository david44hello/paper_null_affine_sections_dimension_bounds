-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.TraceSetting
public import NullSections.ChainMatch

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.TraceInduction

variable {k m j : ℕ} {R : ClassOf k m} {s B M θ z : ℝ}

/-- At sufficiently fine scales the heat factor absorbs any fixed mass bound. -/
private theorem heat_tail (C z : ℝ) :
    ∀ᶠ n in atTop, Real.exp (-(1 / 8 : ℝ) * (side n)⁻¹) * C ≤ side n ^ z := by
  have hs : Tendsto side atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_side, Eventually.of_forall side_pos⟩
  have hinv : Tendsto (fun n ↦ (side n)⁻¹) atTop atTop := hs.inv_tendsto_nhdsGT_zero
  have hdecay := (isLittleO_exp_neg_mul_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 8) (-z)).const_mul_left C
  filter_upwards [hinv.eventually hdecay.eventuallyLE] with n hn
  rw [Real.rpow_neg_eq_inv_rpow, inv_inv, Real.norm_of_nonneg
    (Real.rpow_nonneg (side_pos n).le z), Real.norm_eq_abs] at hn
  rw [mul_comm]
  exact (le_abs_self _).trans hn

/-- The heat weight extends the diagonal record bound to every dyadic scale
with the same slow loss, uniformly in the band index. -/
theorem Setting.heat_product (h : Setting R j s B M θ z) {r : DeepChain R z}
    {d : ℕ} {u : ℕ → ℝ} (hu : Window r d u) :
    ∃ A : ℕ → ℝ, Slow r.level A ∧ ∀ᶠ i in atTop, 1 ≤ A i ∧ ∀ n : ℕ,
      Real.exp (-u i / (8 * side n ^ 2)) ^ 2 * (r.Q i).avgBallSup n *
        (r.Q i).effectiveOutput M n ≤ A i * side n ^ z := by
  obtain ⟨A, hA, hrec⟩ := r.effective_record M 4
  obtain ⟨N, hN⟩ := eventually_atTop.mp (heat_tail (M * M * M) z)
  refine ⟨fun i ↦ A i ^ 2, hA.pow 2, ?_⟩
  filter_upwards [hrec, r.tendsto_level.eventually (eventually_ge_atTop (max d N))]
    with i hi hlevel
  have hA₁ : 1 ≤ A i ^ 2 := one_le_pow₀ hi.1
  refine ⟨hA₁, fun n ↦ ?_⟩
  have ht := side_pos n
  have hout := (r.Q i).effectiveOutput_nonneg h.common.pos.le n
  have he : Real.exp (-u i / (8 * side n ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hu.pos i).le) (by positivity))
  rw [mul_assoc]
  by_cases hn : n ≤ 4 * r.level i
  · refine (mul_le_of_le_one_left (mul_nonneg ((r.Q i).avgBallSup_nonneg n) hout)
      (pow_le_one₀ (Real.exp_pos _).le he)).trans ?_
    simpa only [div_self ht.ne', Real.one_rpow, max_self, mul_one] using hi.2 n hn n
  have htu : side n ≤ u i := calc
    _ ≤ side ((r.level i + d) * 2) := side_antitone (by omega)
    _ = side (r.level i + d) ^ 2 := by
      simp only [side, zpow_neg, zpow_natCast, ← inv_pow, pow_mul]
    _ ≤ _ := (hu i).1
  have hheat : Real.exp (-u i / (8 * side n ^ 2)) ^ 2 ≤
      Real.exp (-(1 / 8 : ℝ) * (side n)⁻¹) := by
    rw [sq]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le he).trans (Real.exp_le_exp.mpr ?_)
    calc
      _ ≤ -side n / (8 * side n ^ 2) :=
        div_le_div_of_nonneg_right (neg_le_neg htu) (by positivity)
      _ = _ := by field_simp
  have havg : (r.Q i).avgBallSup n ≤ M * M :=
    (r.avgBallSup_le h.common i n).trans (mul_le_of_le_one_right (mul_self_nonneg _)
      (Real.rpow_le_one ht.le (side_le_one n) h.common.s_nonneg))
  have hmass := mul_le_mul havg (min_le_left M ((r.Q i).outBallSup n)) hout (mul_self_nonneg M)
  exact (mul_le_mul hheat hmass (mul_nonneg ((r.Q i).avgBallSup_nonneg n) hout)
    (Real.exp_pos _).le).trans ((hN n (by omega)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg ht.le z) hA₁))

end NullSections.TraceInduction
