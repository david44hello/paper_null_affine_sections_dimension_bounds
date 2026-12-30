-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.ActualRank
public import NullSections.TraceSplit
public import NullSections.ThinSets
public import NullSections.MomentAssemble

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Localized trace bands on the retained test set

Transfer the band square estimates to the
actual moment functional.
-/

open NormalMoments TraceInduction

/-- Discarding an exceptional set preserves the square bound. Its finiteness
also gives the integrability required for the real integral. -/
private theorem square_bound_restrict {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S F : Set Ω} {U : ℝ} (I : Finset ι) (G : Ω → ι → ℝ)
    (hm : ∀ q, Measurable (fun p ↦ G p q))
    (hb : (∫⁻ p in S, ENNReal.ofReal (∑ q ∈ I, (G p q) ^ 2) ∂μ) ≤ ENNReal.ofReal U)
    (hU : 0 ≤ U) :
    Integrable (fun p ↦ ∑ q ∈ I, (G p q) ^ 2) (μ.restrict (S \ F)) ∧
      (∫ p in S \ F, ∑ q ∈ I, (G p q) ^ 2 ∂μ) ≤ U := by
  have hmeas : Measurable (fun p ↦ ∑ q ∈ I, (G p q) ^ 2) :=
    Finset.measurable_sum _ fun q _ ↦ (hm q).pow_const 2
  have hpos : ∀ᵐ p ∂μ.restrict (S \ F), 0 ≤ ∑ q ∈ I, (G p q) ^ 2 :=
    ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : (∫⁻ p in S \ F, ENNReal.ofReal (∑ q ∈ I, (G p q) ^ 2) ∂μ) ≤
      ENNReal.ofReal U :=
    (lintegral_mono_set (show S \ F ⊆ S from fun _ hp ↦ hp.1)).trans hb
  have hint := (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    hpos).mp (hle.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hU).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hint hpos]

/-- A single coarse constant works for every chain, heat window, grid and
weight. The middle and fine square estimates are only needed on the original
set of tests, before the exceptional set is removed. -/
theorem gridBands_of_lintegral (k m : ℕ) (a : Fin m) (L : List (Fin m)) (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {U : ClassOf k m} {z : ℝ} (r : DeepChain U z) {d : ℕ} {u : ℕ → ℝ}
        (hu : Window r d u) (i : ℕ) (Y R H α C X : ℝ) (h D : ℕ)
        (g : PlaneGrid (Metric.closedBall (0 : E k) Y) Y R) (w : Weight k m)
        (S F : Set (Tests k m)),
      1 ≤ Y → 0 < R → R ≤ 1 → u i ≤ R ^ 2 → 0 ≤ C → 0 ≤ X →
      MeasurableSet S → MeasurableSet F → (∀ p ∈ S, p.1 ∈ matBox k m B) →
      (∀ p, (r.Q i).avg (Metric.closedBall p R) ≤ ENNReal.ofReal X) →
      (∀ l ≤ D, ∀ γ : Fin l → Fin k, ∀ n, side n ≤ R →
        (∫⁻ p in S, ENNReal.ofReal (∑ q ∈ g.centers,
          ((r.Q i).traceBand (weight g Prod.fst w.val q γ) (a :: L) (u i) n p.1 p.2) ^ 2)
          ∂(r.Q i).tests) ≤
        ENNReal.ofReal (C * (if H ≤ side n then R ^ h else 1) *
          side n ^ (2 * (α - (a :: L).length)))) →
      MomentAssemble.GridBands ((r.Q i).tests.restrict (S \ F)) g
        (ActualRank.T hu a L i) Prod.fst w.val D h H α (a :: L).length C
        (K * X * R ^ (-(m : ℝ) - (a :: L).length)) := by
  obtain ⟨K, hK, hsplit⟩ := weightedTrace_split k (a :: L) (by simp) B
  refine ⟨K, hK, ?_⟩
  intro U z r d u hu i Y R H α C X h D g w S F _ hR hR1 hur hC hX hS hF hbox hball hsq
  obtain ⟨N, hN⟩ := (hsplit (u i) (hu.pos i)).exists
  specialize hN (r.Q i) R X hR hR1 hur hX hball
  intro l hl γ
  let G (n : ℕ) (p : Tests k m) (q : E k) :=
    (r.Q i).traceBand (weight g Prod.fst w.val q γ) (a :: L) (u i) n p.1 p.2
  have hbound (n : ℕ) (hn : side n ≤ R) :=
    square_bound_restrict (F := F) g.centers (G n)
      (fun q ↦ (r.Q i).measurable_traceBand (ThinSets.measurable_weight g w q γ)
        (a :: L) (u i) n) (hsq l hl γ n hn) (by
          have hs := side_pos n
          split <;> positivity)
  refine ⟨(Finset.range N).filter (fun n ↦ H ≤ side n ∧ side n ≤ R),
    (Finset.range N).filter (fun n ↦ side n < H ∧ side n ≤ R), G, G,
    fun _ hn ↦ (Finset.mem_filter.mp hn).2.2,
    fun _ hn ↦ (Finset.mem_filter.mp hn).2.1.le, ?_,
    fun n hn ↦ (hbound n (Finset.mem_filter.mp hn).2.2).1, ?_,
    fun n hn ↦ (hbound n (Finset.mem_filter.mp hn).2.2).1, ?_⟩
  · filter_upwards [ae_restrict_mem (hS.diff hF)] with p hp q _
    have hw : Integrable (weight g Prod.fst w.val q γ) (r.Q i).avg :=
      weight_integrable _ (ThinSets.localizedWeight g w q γ)
    rw [ActualRank.T_apply hu a L i p hw]
    exact hN q _ (ThinSets.measurable_weight g w q γ) (ThinSets.abs_weight_le_one g w q γ)
      (ThinSets.norm_sub_le_of_weight_ne_zero g w q γ) H p.1 (hbox p hp.1) p.2
  · intro n hn
    obtain ⟨hH, hR'⟩ := (Finset.mem_filter.mp hn).2
    simpa only [ite_eq_left hH, Real.rpow_natCast] using (hbound n hR').2
  · intro n hn
    obtain ⟨hH, hR'⟩ := (Finset.mem_filter.mp hn).2
    simpa only [ite_eq_right hH.not_ge, mul_one] using (hbound n hR').2

end NullSections
