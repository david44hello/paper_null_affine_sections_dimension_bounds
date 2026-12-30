-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.HighDifference
public import NullSections.SpectralMoment

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### High differences for the Gaussian spectral energy -/

private theorem shift_SE_nonneg {m : ℕ} (M : ℕ) (t : ℝ) (α : Measure (E m)) :
    0 ≤ KPlane.SE M t α := by
  unfold KPlane.SE
  exact integral_nonneg fun _ ↦ by positivity

/-- The next `N` projections control the spectral energy at `A`, up to an error
of order `δ ^ (2 * N)` for shifts of norm at most `δ`. -/
theorem spectral_shift {k m : ℕ} (M N : ℕ) (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ],
      μ (Metric.closedBall 0 R)ᶜ = 0 → ∀ (A H : Mat k m) (t δ : ℝ), 0 < t → ‖H‖ ≤ δ →
      KPlane.SE M t (μ.map (PA A)) ≤ C * ((∑ i ∈ Finset.Icc 1 N,
          KPlane.SE M t (μ.map (PA (A + (i : ℝ) • H)))) +
        (μ univ).toReal ^ 2 * δ ^ (2 * N) * t ^ (-((m : ℝ) + 2 * N))) := by
  obtain ⟨D, hD, hd⟩ := high_difference (k := k) (m := m) N hN hR
  obtain ⟨B, hB, hb⟩ := spectral_moment m M N
  refine ⟨D * max 1 B, by positivity, ?_⟩
  intro μ _ hμ A H t δ ht hH
  have hδ : 0 ≤ δ := (norm_nonneg H).trans hH
  let w (ζ : E m) := (t ^ 2 * ‖ζ‖ ^ 2) ^ (2 * M) *
    Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ζ‖ ^ 2) / 2)
  let f (P : Mat k m) (ζ : E m) := ‖charFun (μ.map (PA P)) ζ‖ ^ 2 * w ζ
  let g (i : ℕ) := f (A + (i : ℝ) • H)
  let r (ζ : E m) := ‖ζ‖ ^ (2 * N) * w ζ
  let e := (μ univ).toReal ^ 2 * δ ^ (2 * N)
  have he : 0 ≤ e := by unfold e; positivity
  have hw (ζ : E m) : 0 ≤ w ζ := by unfold w; positivity
  have hSE (P : Mat k m) : KPlane.SE M t (μ.map (PA P)) = ∫ ζ, f P ζ := by
    simp only [KPlane.SE, f, w, mul_assoc]
  have hg : ∀ i ∈ Finset.Icc 1 N, Integrable (g i) :=
    fun i _ ↦ spectral_integrable M (μ.map (PA (A + (i : ℝ) • H))) ht
  have hr : Integrable r := (hb t ht).1
  calc
    _ = ∫ ζ, f A ζ := hSE A
    _ ≤ ∫ ζ, D * ((∑ i ∈ Finset.Icc 1 N, g i ζ) + e * r ζ) := by
      refine integral_mono (spectral_integrable M (μ.map (PA A)) ht)
        (((integrable_finsetSum _ hg).add (hr.const_mul e)).const_mul D) fun ζ ↦ ?_
      have hζ := mul_le_mul_of_nonneg_right (hd μ hμ A H ζ) (hw ζ)
      rw [mul_assoc D, add_mul, Finset.sum_mul, mul_assoc (_ * ‖H‖ ^ (2 * N))] at hζ
      refine hζ.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hD.le)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg H) hH _) (sq_nonneg _))
        (mul_nonneg (by positivity) (hw ζ))
    _ = D * ((∑ i ∈ Finset.Icc 1 N, KPlane.SE M t (μ.map (PA (A + (i : ℝ) • H)))) +
        e * ∫ ζ, r ζ) := by
      rw [integral_const_mul, integral_add (integrable_finsetSum _ hg) (hr.const_mul e),
        integral_finsetSum _ hg, integral_const_mul]
      simp only [g, hSE]
    _ ≤ _ := by
      rw [mul_assoc D (max 1 B), mul_add (max 1 B)]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hD.le
      · exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ shift_SE_nonneg _ _ _)
          (le_max_left _ _)
      · rw [mul_left_comm (max 1 B)]
        exact mul_le_mul_of_nonneg_left ((hb t ht).2.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) he

/-- The spectral shift estimate with each summand lifted to `ℝ≥0∞` for averaging. -/
theorem spectral_shift_enn {k m : ℕ} (M N : ℕ) (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Z k m)) [IsFiniteMeasure μ],
      μ (Metric.closedBall 0 R)ᶜ = 0 → ∀ (A H : Mat k m) (t δ : ℝ), 0 < t → ‖H‖ ≤ δ →
      ENNReal.ofReal (KPlane.SE M t (μ.map (PA A))) ≤ ENNReal.ofReal C *
        ((∑ i ∈ Finset.Icc 1 N, ENNReal.ofReal (KPlane.SE M t (μ.map (PA (A + (i : ℝ) • H))))) +
          ENNReal.ofReal ((μ univ).toReal ^ 2 * δ ^ (2 * N) * t ^ (-((m : ℝ) + 2 * N)))) := by
  obtain ⟨C, hC, h⟩ := spectral_shift (k := k) (m := m) M N hN hR
  refine ⟨C, hC, ?_⟩
  intro μ _ hμ A H t δ ht hH
  have hδ : 0 ≤ δ := (norm_nonneg H).trans hH
  have hs : ∀ i ∈ Finset.Icc 1 N, 0 ≤ KPlane.SE M t (μ.map (PA (A + (i : ℝ) • H))) :=
    fun _ _ ↦ shift_SE_nonneg _ _ _
  have hle := ENNReal.ofReal_le_ofReal (h μ hμ A H t δ ht hH)
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (Finset.sum_nonneg hs) (by positivity),
    ENNReal.ofReal_sum_of_nonneg hs] at hle
  exact hle

end NullSections
