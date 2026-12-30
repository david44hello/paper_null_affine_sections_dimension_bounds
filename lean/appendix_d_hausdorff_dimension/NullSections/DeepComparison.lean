-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.DeepBase
public import NullSections.HeatReduction

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j q : ℕ} {s θ : ℝ} {R : ClassOf k m}

/-- Estimates needed on each chart class. The first condition asks for band
constructions with the discarded mass, intermediate square and fine moment
bounds. The second involves only positive derivative orders and is unused for
decay orders at most two. These are internal proof obligations. -/
structure AnalyticEstimates (R : ClassOf k m) (q : ℕ) (s M θ : ℝ) : Prop where
  bands : ∀ z : ℝ, s+m ≤ z → z < 2*s-θ →
    ∃ p : DeepParams m q s z θ, BandConstruction R M p
  derivatives : ∀ z : ℝ, s+m ≤ z → z < 2*s-θ → 2 < (z-θ)/2-m →
    PositiveOrders R z ((z-θ)/2-m)

/-- The same argument handles a fixed piece and the weighted family. -/
theorem AnalyticEstimates.deep {M B : ℝ} (h : AnalyticEstimates R q s M θ)
    (hjq : j ≤ q) (hm : 0 < M) (hv : ∀ n P, R n P → P.Valid j s B M)
    (z : ℝ) (hlo : s+m ≤ z) (hhi : z < 2*s-θ) :
    DeepGain R z ((z-θ)/2-m) := by
  obtain ⟨_,hc⟩ := h.bands z hlo hhi
  refine gain_of_zero_and_orders (deep_zero_of_bands hc hjq hm hv) ?_
  rcases le_or_gt ((z-θ)/2-m) 2 with hd | hd
  · exact positiveOrders_of_le_two hd
  exact h.derivatives z hlo hhi hd

def MovingEstimates (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
    AnalyticEstimates (largeProblems k m j s B M C) j s M 0

def PieceEstimates (k m j q : ℕ) (s θ : ℝ) (hq : q ≤ k) : Prop :=
  ∀ (P : Chart k m) (B M : ℝ), 0 < B → 0 < M → P.Valid j s B M →
    DirectionGrowth P θ → Sliced P q θ hq →
      AnalyticEstimates (singleChart P) q s M θ

theorem MovingEstimates.gain (h : MovingEstimates k m j s) : MatrixGain k m j s := by
  intro B M C hB hM hC z hz hhi
  have hl := (h B M C hB hM hC).deep (j := j) (B := B) le_rfl hM (fun _ _ h ↦ h.1.1)
    z hz (by simpa only [sub_zero] using hhi)
  simpa only [sub_zero] using hl

theorem PieceEstimates.gain {hq : q ≤ k} (h : PieceEstimates k m j q s θ hq)
    (hjq : j ≤ q) : SlicedGain k m j q s θ hq := by
  intro P B M hb hm hv hg hf z hlo hhi
  refine (h P B M hb hm hv hg hf).deep (B := B) hjq hm ?_ z hlo hhi
  intro n Q heq
  change Q = P at heq
  exact heq.symm ▸ hv

/-- The length-zero conclusion in the range H ≤ m+2 needs the projection
construction alone. No positive derivative estimate appears as a premise. -/
theorem length_bound_of_bands (K : Set (E (m+k))) (hK : IsCompact K)
    (hm : 1 ≤ m) (hk : 1 < k) (hH : (dimH K).toReal ≤ m+2)
    (h : ∀ s : ℝ, (m:ℝ)+1 < s → s < (dimH K).toReal →
      ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
      ∀ z : ℝ, s+m ≤ z → z < 2*s →
      ∃ p : DeepParams m 1 s z 0, BandConstruction (largeProblems k m 1 s B M C) M p) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K 1 V) ≤ ENNReal.ofReal ((m:ℝ)+1) := by
  apply length_bound_of_deep_zero K hK hm hk hH
  intro x hx hxH B M C hb hM hc z hz hhi
  obtain ⟨_,hbands⟩ := h x hx hxH B M C hb hM hc z hz hhi
  exact deep_zero_of_bands (j := 1) (B := B) hbands le_rfl hM (fun _ _ h ↦ h.1.1)

end NullSections
