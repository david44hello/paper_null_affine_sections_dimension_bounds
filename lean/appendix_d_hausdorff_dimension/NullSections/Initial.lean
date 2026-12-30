-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Unsigned
public import NullSections.LogLimit

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {B M C s : ℝ}

theorem unsigned_step (hk : 1 ≤ k) (hm : 1 ≤ m) (j : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (C : ℝ) (hB : 0 < B) (hM : 0 < M) :
    UnsignedStep (largeProblems k m j s B M C) s 0 := by
  obtain ⟨M',h⟩ := large_common k m j s B M C hs hM
  intro z hz _ ha
  rw [sub_zero]
  exact (unsigned_pairing hk hm j s C z hB hM).ratio h hB (hs.trans hz) ha

/-- The complete unsigned stage, uniformly in the position and radius of the support. -/
theorem initial_product_tail (hk : 1 ≤ k) (hm : 1 ≤ m) (j : ℕ)
    (hs : (m:ℝ) < s) (C : ℝ) (hB : 0 < B) (hM : 0 < M) :
    ProductTail (largeProblems k m j s B M C) (s+m) := by
  have hs0 := le_trans (show 0 ≤ (m:ℝ) by positivity) hs.le
  obtain ⟨M',h⟩ := large_common k m j s B M C hs0 hM
  apply unsigned_iteration (θ := 0) (by positivity) (by linarith) h.initial
  intro z hz hz' ha
  exact h.from_ratio (unsigned_step hk hm j hs0 C hB hM z hz hz' ha)

/-- The initial ratio estimate through every fixed depth, with the original denominator. -/
theorem initial_ratio_tail (hk : 1 ≤ k) (hm : 1 ≤ m) (j : ℕ) (hs : (m:ℝ) < s)
    (C : ℝ) (hB : 0 < B) (hM : 0 < M) :
    RatioTail (largeProblems k m j s B M C) m := by
  have hm0 : 0 ≤ (m:ℝ) := by positivity
  obtain ⟨M',h⟩ := large_common k m j s B M C (hm0.trans hs.le) hM
  have hlow := unsigned_pairing hk hm j s C (s+m) hB hM
  rw [min_eq_left (by linarith : (m:ℝ) ≤ (s+m)/2)] at hlow
  exact hlow.ratio h hB (by linarith) (initial_product_tail hk hm j hs C hB hM)

/-- Unconditional lower product exponent s+m on a fixed matrix-volume chart. -/
theorem initial_exponent (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hs : (m:ℝ) < s) (hB : 0 < B) (hM : 0 < M)
    (P : Chart k m) (hv : P.Valid j s B M) (hξ : P.ξ = matrixLaw k m B) :
    ∀ᵐ p ∂P.joint, ((s+m : ℝ) : EReal) ≤ P.lowerLogExponent p := by
  rw [← Chart.exponent_iff_le_lowerLogExponent]
  rcases eq_or_ne P.mass 0 with h0 | hp
  · have hz : P.joint = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [Chart.Exponent,hz]
  exact (initial_product_tail hk hm j hs 1 hB hM).exponent
    (hv.eventually_large hξ (bot_lt_iff_ne_bot.mpr hp))

/-- The estimate still needed above the unsigned threshold. -/
def MatrixReturn (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
    ∀ z : ℝ, s+m ≤ z → z < 2*s → PairingBound (largeProblems k m j s B M C) z (z/2)

theorem MatrixReturn.pairing (h : MatrixReturn k m j s) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    InvariantPairing k m j s := by
  intro B M C hB hM hC
  constructor
  · intro z _ _
    rw [sub_zero]
    exact unsigned_pairing hk hm j s C z hB hM
  · simpa only [sub_zero] using h B M C hB hM hC

end NullSections
