-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.Flag

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

-- Subtract the geometric tail so that the successive differences telescope
-- with a fixed sign. The constant is independent of the sequence.
private theorem dyadic_tail {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ D : ℝ, ∀ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) →
      (∀ n, |f (n+1) - f n| ≤ C * side n ^ c) → ∀ n, f n ≤ D * side n ^ c := by
  let r := ((2 : ℝ)⁻¹) ^ c
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc
  let D := C / (1 - r)
  have hD : D * (1 - r) = C := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
  have htail (i : ℕ) : D * side i ^ c - D * side (i+1) ^ c = C * side i ^ c := by
    have hs : side (i+1) = side i * (2 : ℝ)⁻¹ := by
      simp only [side, zpow_neg, zpow_natCast, pow_succ, mul_inv]
    rw [hs, Real.mul_rpow (side_pos i).le (by norm_num), ← hD]
    unfold r
    ring
  refine ⟨D, ?_⟩
  intro f hz hstep n
  have hmono : Monotone (fun i => f i - D * side i ^ c) := by
    refine monotone_nat_of_le_succ fun i => ?_
    linarith only [htail i, (abs_le.mp (hstep i)).1]
  have hlim := hz.sub ((side_power_small hc).const_mul D)
  rw [mul_zero, sub_zero] at hlim
  apply sub_nonpos.mp
  exact ge_of_tendsto hlim ((eventually_ge_atTop n).mono fun i hi => hmono hi)

/-- Vanishing at each fixed truncation and a uniform dyadic modulus give
power decay for the full pairing. -/
theorem deep_of_flag_limits {k m q : ℕ} {P : Chart k m} {T : FlagLaws k m q}
    (modulus : FlagModulus P T)
    (vanish : ∀ ψ : E m → ℝ, SmoothProbDensity m ψ → ∀ M,
      Tendsto (fun n => (flagPair P T ψ M n).toReal) atTop (𝓝 0))
    (full : ∀ ψ : E m → ℝ, SmoothProbDensity m ψ → ∀ n,
      Tendsto (fun M => flagPair P T ψ M n) atTop (𝓝 (pairing P ψ n))) :
    DeepEstimate P := by
  intro ψ hψ heven
  obtain ⟨c, C, hc, _, hstep⟩ := modulus ψ hψ heven
  obtain ⟨D, htail⟩ := dyadic_tail hc C
  have hbound (M n : ℕ) : (flagPair P T ψ M n).toReal ≤ D * side n ^ c :=
    htail _ (vanish ψ hψ M) (hstep M) n
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [absorb_constant (C := D) (half_lt_self hc)] with n hn
  have hfin := (pairing_domination P ψ hψ n).1
  have hlim : Tendsto (fun M => (flagPair P T ψ M n).toReal) atTop
      (𝓝 (pairing P ψ n).toReal) :=
    (ENNReal.continuousAt_toReal hfin).tendsto.comp (full ψ hψ n)
  have hle := le_of_tendsto hlim (Eventually.of_forall fun M => hbound M n)
  exact (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal (hle.trans hn))

end NullSections
