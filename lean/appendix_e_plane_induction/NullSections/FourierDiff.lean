-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates
public import NullSections.FourierPair

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal FourierTransform
namespace NullSections

private lemma measurable_shell (m i : ℕ) : MeasurableSet (shell m i) :=
  (measurableSet_le measurable_id.norm measurable_const).inter
    ((MeasurableSet.const _).union (measurableSet_lt measurable_const measurable_id.norm))

private lemma disjoint_shells (m : ℕ) :
    Pairwise (fun i j => Disjoint (shell m i) (shell m j)) := by
  have hlt {i j : ℕ} (h : i < j) : Disjoint (shell m i) (shell m j) := by
    refine Set.disjoint_left.mpr fun ξ hi hj => ?_
    have hpow : (2 : ℝ) ^ i ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (hi.1.trans hpow)) (hj.2.resolve_left (by omega))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

private lemma cover_shells (m : ℕ) : (⋃ i, shell m i) = univ := by
  refine eq_univ_of_forall fun ξ => mem_iUnion.mpr ?_
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖ξ‖ (show (1 : ℝ) < 2 by norm_num)
  have hex : ∃ i : ℕ, ‖ξ‖ ≤ (2 : ℝ) ^ i := ⟨N, hN.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, or_iff_not_imp_left.mpr fun hi => ?_⟩
  exact lt_of_not_ge (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.one_pos))

private lemma integral_le_shells {m : ℕ} {f : E m → ℂ} (hf : Integrable f) :
    ENNReal.ofReal ‖∫ ξ, f ξ‖ ≤ ∑' i : ℕ, ∫⁻ ξ in shell m i, ENNReal.ofReal ‖f ξ‖ := by
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm f)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.norm (ae_of_all _ fun ξ => norm_nonneg (f ξ)),
    ← setLIntegral_univ, ← cover_shells m]
  exact lintegral_iUnion (measurable_shell m) (disjoint_shells m) _

private lemma multiplier_bound {a b : ℂ} (u v : ℂ) {B : ℝ} (hB : 0 ≤ B) (h : ‖a - b‖ ≤ B) :
    ENNReal.ofReal ‖a * v * star u - b * v * star u‖ ≤
      ENNReal.ofReal B * (ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖v‖) := by
  rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, norm_star, mul_assoc, mul_comm ‖v‖,
    ← ENNReal.ofReal_mul (norm_nonneg u), ← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (by positivity))

/-- Bound one dyadic increment of the smoothed pairing by its frequency shell costs. -/
theorem smooth_difference {m : ℕ} (μ ν : Measure (E m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ψ : E m → ℝ} (hs : SmoothProbDensity m ψ) {C : ℝ} (hC : 0 < C)
    (hm : ∀ (n i : ℕ) (ξ : E m), ξ ∈ shell m i →
      ‖𝓕 (fun u : E m => (dilate m ψ (side (n+1)) u : ℂ)) ξ -
        𝓕 (fun u : E m => (dilate m ψ (side n) u : ℂ)) ξ‖ ≤ C * taper n i)
    (n : ℕ) :
    ENNReal.ofReal |(smoothPair μ ν ψ (n+1)).toReal - (smoothPair μ ν ψ n).toReal| ≤
      ∑' i : ℕ, ENNReal.ofReal (C * taper n i) * freqProduct μ ν i := by
  have hi := integrable_smooth_fourier μ ν hs
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    smooth_fourier μ ν hs, smooth_fourier μ ν hs, ← integral_sub (hi (n+1)) (hi n)]
  refine (integral_le_shells ((hi (n+1)).sub (hi n))).trans (tsum_le_tsum fun i => ?_)
  rw [freqProduct, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurable_shell m i) fun ξ hξ => ?_
  have ht : 0 ≤ taper n i := le_min zero_le_one (mul_nonneg (side_pos n).le (by positivity))
  exact multiplier_bound _ _ (mul_nonneg hC.le ht) (hm n i ξ hξ)

end NullSections
