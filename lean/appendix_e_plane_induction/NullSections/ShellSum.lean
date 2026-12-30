-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- Choose the first dyadic radius covering the distance, starting at the cell side. -/
theorem shell_index {r : ℝ} {N : ℕ} (_hr : 0 ≤ r) (hrN : r ≤ 2 ^ N) (n : ℕ) :
    ∃ i ∈ Finset.range (n + N + 1), r ≤ side n * 2 ^ i ∧
      (i = 0 ∨ side n * 2 ^ (i - 1) < r) := by
  have htop : r ≤ side n * 2 ^ (n + N) := by
    rw [side, zpow_neg, zpow_natCast, pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact hrN
  have hex : ∃ i : ℕ, r ≤ side n * 2 ^ i := ⟨n + N, htop⟩
  refine ⟨Nat.find hex, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hex htop)),
    Nat.find_spec hex, ?_⟩
  by_cases hi : Nat.find hex = 0
  · exact Or.inl hi
  · exact Or.inr (lt_of_not_ge (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.one_pos)))

/-- Sum the cap bounds on a finite family of shells. For almost every point,
one covering shell suffices whenever its section of the event is nonempty. -/
theorem shell_sum {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) [IsProbabilityMeasure ν] (μ : Measure X) [IsFiniteMeasure μ]
    (E : Set (U × X)) (J : ℕ) (S : ℕ → Set X) (w v : ℕ → ℝ)
    (hE : MeasurableSet E) (hS : ∀ i ∈ Finset.range J, MeasurableSet (S i))
    (hw : ∀ i ∈ Finset.range J, 0 ≤ w i) (hv : ∀ i ∈ Finset.range J, 0 ≤ v i)
    (hμ : ∀ i ∈ Finset.range J, μ (S i) ≤ ENNReal.ofReal (v i))
    (hν : ∀ i ∈ Finset.range J, ∀ x ∈ S i, ν {u | (u,x) ∈ E} ≤ ENNReal.ofReal (w i))
    (hcover : ∀ᵐ x ∂μ, ∀ u, (u,x) ∈ E → ∃ i ∈ Finset.range J, x ∈ S i) :
    (∫⁻ u, μ {x | (u,x) ∈ E} ∂ν) ≤ ENNReal.ofReal (∑ i ∈ Finset.range J, w i * v i) := by
  let f (i : ℕ) := (S i).indicator (fun _ : X => ENNReal.ofReal (w i))
  calc
    _ = ν.prod μ E := (Measure.prod_apply hE).symm
    _ = ∫⁻ x, ν {u | (u,x) ∈ E} ∂μ := Measure.prod_apply_symm hE
    _ ≤ ∫⁻ x, ∑ i ∈ Finset.range J, f i x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hcover] with x hx
      by_cases h : {u | (u,x) ∈ E}.Nonempty
      · obtain ⟨u, hu⟩ := h
        obtain ⟨i, hi, hxi⟩ := hx u hu
        calc
          _ ≤ ENNReal.ofReal (w i) := hν i hi x hxi
          _ = f i x := by simp [f, hxi]
          _ ≤ _ := Finset.single_le_sum (f := fun j => f j x) (fun _ _ => zero_le) hi
      · simp [Set.not_nonempty_iff_eq_empty.mp h]
    _ = ∑ i ∈ Finset.range J, ∫⁻ x, f i x ∂μ :=
      lintegral_finsetSum _ (fun i hi => measurable_const.indicator (hS i hi))
    _ ≤ ∑ i ∈ Finset.range J, ENNReal.ofReal (w i * v i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      dsimp only [f]
      rw [lintegral_indicator_const (hS i hi), ENNReal.ofReal_mul (hw i hi)]
      exact mul_le_mul_of_nonneg_left (hμ i hi) zero_le
    _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (hw i hi) (hv i hi))).symm

end NullSections
