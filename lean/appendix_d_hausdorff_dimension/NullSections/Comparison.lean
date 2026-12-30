-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Gain
public import NullSections.SelectRecord
public import NullSections.LowerCharge
public import NullSections.Singular

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {R : ClassOf k m} {s B M z a θ : ℝ}

/-- Analytic input on a spatial record implies the ratio estimate. All
selection, mass restoration and scale conversions in this implication are proved. -/
theorem PairingBound.ratio (h : PairingBound R z a) (H : Common R j s B M)
    (hB : 0 < B) (hz : 0 ≤ z) (hA : ProductTail R z) : RatioTail R a := by
  apply ratio_from_pairing H hB h
  · intro D L hD hL ε η hε hη
    exact select_record H hz hA hD hL hε hη
  intro P S hS l u v hu hv hbad hsize
  exact lower_charge P hS l hu hv hbad (P.restore_numerators S hS l hu.le) hsize

/-- The unsigned and signed ranges of the analytic estimate. -/
structure PairingEstimates (R : ClassOf k m) (s θ : ℝ) : Prop where
  low : ∀ z : ℝ, s ≤ z → z < s+m → PairingBound R z (min m ((z-θ)/2))
  high : ∀ z : ℝ, s+m ≤ z → z < 2*s-θ → PairingBound R z ((z-θ)/2)

theorem PairingEstimates.steps (h : PairingEstimates R s θ)
    (H : Common R j s B M) (hB : 0 < B) :
    UnsignedStep R s θ ∧ FineStep R s θ := by
  constructor
  · intro z hz hz' hA
    exact (h.low z hz hz').ratio H hB (H.s_nonneg.trans hz) hA
  · intro z hz hz' hA
    have h0 : 0 ≤ (m:ℝ) := by positivity
    exact (h.high z hz hz').ratio H hB (le_trans (add_nonneg H.s_nonneg h0) hz) hA

def InvariantPairing (k m j : ℕ) (s : ℝ) : Prop :=
  ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
    PairingEstimates (largeProblems k m j s B M C) s 0

theorem matrix_steps (h : InvariantPairing k m j s) (hs : 0 ≤ s) : MatrixSteps k m j s := by
  have H (B M C : ℝ) (hB : 0 < B) (hM : 0 < M) (hC : 1 ≤ C) :
      UnsignedStep (largeProblems k m j s B M C) s 0 ∧
      FineStep (largeProblems k m j s B M C) s 0 := by
    obtain ⟨_,hc⟩ := large_common k m j s B M C hs hM
    exact (h B M C hB hM hC).steps hc hB
  exact ⟨fun B M C hB hM hC ↦ (H B M C hB hM hC).1,
    fun B M C hB hM hC ↦ (H B M C hB hM hC).2⟩

def FlagPairing (k m j q : ℕ) (s θ : ℝ) (hq : q ≤ k) : Prop :=
  ∀ (P : Chart k m) (B M : ℝ), 0 < B → 0 < M → P.Valid j s B M →
    DirectionGrowth P θ → Sliced P q θ hq →
    PairingEstimates (singleChart P) s θ

theorem singular_steps {q : ℕ} {hq : q ≤ k}
    (h : FlagPairing k m j q s θ hq) (hs : 0 ≤ s) : SingularSteps k m j q s θ hq := by
  intro P B M hB hM hv hgr hsl
  obtain ⟨_,hc⟩ := single_common hs hM hv
  exact (h P B M hB hM hv hgr hsl).steps hc hB

end NullSections
