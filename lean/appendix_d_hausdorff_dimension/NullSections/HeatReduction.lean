-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Main
public import NullSections.HeatGains
public import NullSections.HeatSmooth

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j q : ℕ} {R : ClassOf k m} {z α s θ : ℝ}

theorem Chart.heat_smooth (P : Chart k m) (j : ℕ) (u : ℝ) (hu : 0 < u) :
    ContDiffAt ℝ j P.heat u := contDiffAt_heat P.energyLaw_nonneg m j hu

theorem HeatGains.gain (h : HeatGains R z α) : DeepGain R z α :=
  h.gain_of_smooth Chart.heat_smooth

/-- Only positive derivative orders remain here. In particular this condition
is automatic for α ≤ 2. -/
def PositiveOrders (R : ClassOf k m) (z α : ℝ) : Prop :=
  ∀ r : DeepChain R z, ∀ j : ℕ, 0 < j → j < k+m → 2*(j:ℝ) < α →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      ∀ u ∈ Set.Icc (side (r.level i+j)^2) (side (r.level i)^2),
        |iteratedDeriv j (r.Q i).heat u| ≤ side (r.level i)^c

theorem positiveOrders_of_le_two (ha : α ≤ 2) : PositiveOrders R z α := by
  intro _ j hj _ hα
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  linarith

theorem gain_of_zero_and_orders (hzero : DeepZero R z) (hpos : PositiveOrders R z α) :
    DeepGain R z α := by
  apply HeatGains.gain
  intro r j hj ha
  rcases j.eq_zero_or_pos with rfl | hj0
  · obtain ⟨c,hc,h⟩ := hzero r
    refine ⟨c,hc,?_⟩
    filter_upwards [h] with i hi u hu
    rw [Nat.add_zero,Set.Icc_self] at hu
    rw [Set.mem_singleton_iff.mp hu,iteratedDeriv_zero,(r.Q i).heat_eq,
      abs_of_nonneg ((r.Q i).gaussian_nonneg _)]
    exact hi
  exact hpos r j hj0 hj ha

theorem matrix_gain_of_heat
    (h : ∀ B M C : ℝ, 0 < B → 0 < M → 1 ≤ C →
      ∀ z : ℝ, s+m ≤ z → z < 2*s →
      DeepZero (largeProblems k m j s B M C) z ∧
      PositiveOrders (largeProblems k m j s B M C) z (z/2-m)) :
    MatrixGain k m j s := by
  intro B M C hB hM hC z hz hz'
  exact (h B M C hB hM hC z hz hz').elim gain_of_zero_and_orders

theorem sliced_gain_of_heat {hq : q ≤ k}
    (h : ∀ (P : Chart k m) (B M : ℝ), 0 < B → 0 < M → P.Valid j s B M →
      DirectionGrowth P θ → Sliced P q θ hq →
      ∀ z : ℝ, s+m ≤ z → z < 2*s-θ →
      DeepZero (singleChart P) z ∧ PositiveOrders (singleChart P) z ((z-θ)/2-m)) :
    SlicedGain k m j q s θ hq := by
  intro P B M hB hM hP hg hs z hz hz'
  exact (h P B M hB hM hP hg hs z hz hz').elim gain_of_zero_and_orders

end NullSections
