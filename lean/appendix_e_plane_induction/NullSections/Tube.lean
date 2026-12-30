-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Rates

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m l : ℕ}

private theorem continuous_mat_vec {X : Type} [TopologicalSpace X]
    {A : X → Mat k m} {y : X → E k} (hA : Continuous A) (hy : Continuous y) :
    Continuous (fun t => Matrix.toEuclideanLin (A t) (y t)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  change Continuous fun t => ∑ j : Fin k, A t i j * y t j
  exact continuous_finsetSum _ fun j _ => (hA.matrix_elem i j).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hy)

private theorem continuous_proj_draw (hl : l ≤ k) :
    Continuous (fun z : Draw k m × Z k m => proj hl z.1.1.1 z.1.2 z.2) := by
  have hA : Continuous (fun z : Draw k m × Z k m => z.1.1.1) := continuous_fst.fst.fst
  have hU : Continuous (fun z : Draw k m × Z k m => (z.1.2 : Mat k k)) :=
    continuous_subtypeVal.comp continuous_fst.snd
  have hy : Continuous (fun z : Draw k m × Z k m => coords hl z.1.2 z.2.1) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castLE hl i)).continuous.comp
      (continuous_mat_vec hU.star continuous_snd.fst)
  have hC : Continuous (fun z : Draw k m × Z k m => freeColumns hl z.1.1.1 z.1.2) :=
    (hA.matrix_mul hU).matrix_submatrix id (Fin.castLE hl)
  exact hy.prodMk ((continuous_PA.comp (hA.prodMk continuous_snd)).add
    (continuous_mat_vec hC hy))

/-- A countable partition has almost surely positive sampled mass. -/
private theorem sampled_mass_pos {X ι : Type} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) [IsFiniteMeasure μ] (c : X → ι) :
    ∀ᵐ x ∂μ, 0 < (μ {y | c y = c x}).toReal := by
  have h : ∀ᵐ x ∂μ, ∀ i, μ {y | c y = i} = 0 → c x ≠ i := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hi
  filter_upwards [h] with x hx
  exact ENNReal.toReal_pos (fun hzero => hx (c x) hzero rfl) (measure_ne_top _ _)

private theorem measurable_section_mass (P : Chart k m)
    {S : Set (Draw k m × Z k m)} (hS : MeasurableSet S) :
    Measurable (fun ω : Draw k m => (P.σ ω.1.1 (Prod.mk ω ⁻¹' S)).toReal) := by
  have hf : Measurable (fun ω : Draw k m => ω.1.1) := measurable_fst.fst
  let κ := P.σ.comap _ hf
  exact (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hS).ennreal_toReal

/-- Integrate the null exceptional cells first over matrices, then over frames. -/
private theorem sampled_mass_pos_draws {ι : Type} [MeasurableSpace ι] [MeasurableEq ι]
    [Countable ι] (P : Chart k m) (c : Mat k m → Ortho k → Z k m → ι)
    (hc : Measurable (fun z : Draw k m × Z k m => c z.1.1.1 z.1.2 z.2)) :
    ∀ᵐ ω ∂draws P, 0 < (P.σ ω.1.1 {x | c ω.1.1 ω.2 x = c ω.1.1 ω.2 ω.1.2}).toReal := by
  have hS := measurableSet_eq_fun hc (hc.comp (measurable_fst.prodMk measurable_fst.fst.snd))
  have hbad : MeasurableSet {ω : Draw k m |
      ¬ 0 < (P.σ ω.1.1 {x | c ω.1.1 ω.2 x = c ω.1.1 ω.2 ω.1.2}).toReal} :=
    (measurableSet_lt measurable_const (measurable_section_mass P hS)).compl
  rw [ae_iff, draws, Measure.prod_apply_symm hbad, ← lintegral_zero (μ := frameLaw k)]
  refine lintegral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [Chart.joint, jointSpatialMeasure_apply _ _ (measurable_prodMk_right hbad),
    ← lintegral_zero (μ := P.ξ)]
  exact lintegral_congr_ae (ae_of_all _ fun A => ae_iff.mp (sampled_mass_pos (P.σ A) (c A U)))

/-- At almost every draw the individual cell masses are positive for every number l of free
columns and every level n. -/
theorem Fcell_pos_ae_all (P : Chart k m) :
    ∀ᵐ ω ∂draws P, ∀ l n, 0 < Fcell P ω l n := by
  refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun n => ?_
  by_cases hl : l < k
  · have : SecondCountableTopology (Ortho k) :=
      inferInstanceAs (SecondCountableTopology {M : Fin k → Fin k → ℝ | Matrix.of M ∈ Ortho k})
    simp only [Fcell, dite_eq_left hl]
    exact sampled_mass_pos_draws P (fun A U x => spatialCell n (proj hl.le A U x))
      ((measurable_spatialCell n).comp (continuous_proj_draw hl.le).measurable)
  · simp only [Fcell, dite_eq_right hl]
    exact sampled_mass_pos_draws P (fun _ _ x => spatialCell n x)
      ((measurable_spatialCell n).comp measurable_snd)

end NullSections
