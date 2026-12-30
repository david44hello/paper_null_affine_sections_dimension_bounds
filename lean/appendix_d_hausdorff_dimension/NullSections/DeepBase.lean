-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.BudgetAssembly
public import NullSections.GaussianEvaluation

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m q j : ℕ} {s z θ B M : ℝ} {R : ClassOf k m}

/-- Reassemble the capped density on the chart and bound the original convolution.
The derivative-free input is exactly the band estimates, the projection identity
and the discarded mass bound. -/
theorem BandBounds.positive {Q : Chart k m} {J : ℕ} {K U : ℝ} {W : ℕ → ℝ}
    {F : Resolution Q q} {p : DeepParams m q s z θ}
    (h : BandBounds F p M |K| J W) (hv : Q.Valid j s B M) (hjq : j ≤ q)
    (hmatch : ∀ i ≤ p.G * J, Q.effectiveOutput M i * W i ≤
      U * side i ^ (z - (m+(q:ℝ)))) :
    Q.gaussian J ≤ bandCost m K U * deepCost m ((z-θ)/2-m) p.kappa p.G J := by
  obtain ⟨hsmall,hbig,hloss⟩ := h.costs hmatch
  obtain ⟨hint,hgauss⟩ := Q.gaussian_evaluation J
  have hga : Integrable (gaussianAt Q J) (F.law.map F.point) := F.marginal ▸ hint
  rw [hgauss,← F.marginal,integral_map F.point_meas.aemeasurable hga.aestronglyMeasurable]
  refine sum_deep_bands (F := fun n w ↦ F.diff J w n) p.kappa_pos
    (hga.comp_measurable F.point_meas) h.represents.loss_integrable
    (h.represents.diff_integrable J) hsmall hbig hloss ?_
  have rep := h.represents
  filter_upwards [rep.aux_lip,rep.dominated,rep.continuous,rep.projection,rep.series,
    rep.smooth,rep.bounded_band,rep.summable,rep.vanishes hv hjq]
    with w hw hdom hc hproj hsum hcont hb hs hz
  obtain ⟨_,hlip⟩ := hw
  refine ⟨_,gaussianAt_le_of_dominated Q J (F.point w).1 (F.point w).2
    hlip.continuous.measurable hdom hc hproj,?_⟩
  exact band_recombine J (F.loc w) hcont hb hs hsum hz

/-- The unresolved projection estimates along a sequence, before matching
the source and test squares or using any summability estimate. -/
def BandConstruction (R : ClassOf k m) (M : ℝ) (p : DeepParams m q s z θ) : Prop :=
  ∀ r : DeepChain R z, ∃ (l : ℝ) (K : ℕ → ℝ) (W : ℕ → ℕ → ℝ),
    (z-(m+(q:ℝ)))/2 < l ∧ Slow r.level K ∧
    (∀ᶠ i in atTop, ∀ n ≤ p.G * r.level i,
      √(W i n) ≤ |K i| * ∑' a, capTerm s (m + (q:ℝ)) l (p.L * r.level i)
        (r.Q i).avgBallSup n a) ∧
    ∀ᶠ i in atTop, ∃ F : Resolution (r.Q i) q, BandBounds F p M |K i| (r.level i) (W i)

/-- The positive convolution bound (2.7) from the component estimates.
The subpower losses may depend on the chosen sequence. -/
theorem deep_zero_of_bands {p : DeepParams m q s z θ}
    (h : BandConstruction R M p) (hjq : j ≤ q) (hm : 0 < M)
    (hv : ∀ n P, R n P → P.Valid j s B M) : DeepZero R z := by
  intro r
  obtain ⟨l,K,W,hl,hK,hcap,hmodel⟩ := h r
  obtain ⟨U,hU,hu⟩ := chain_match r p hm hl W K hK hcap
  have hp : PowerSmall r.level (fun i ↦ (r.Q i).gaussian (r.level i)) := by
    apply PowerSmall.of_deep_cost r.tendsto_level p (bandCost_slow m r.tendsto_level hK hU)
    filter_upwards [hmodel,hu] with i hi hi'
    obtain ⟨F,hF⟩ := hi
    have hQ : (r.Q i).Valid j s B M := (hv _ _ (r.admissible i)).cut _
    rw [abs_of_nonneg (Chart.gaussian_nonneg _ _)]
    exact hF.positive hQ hjq hi'
  obtain ⟨c,hc,h⟩ := hp
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with i hi using (le_abs_self _).trans hi

end NullSections
