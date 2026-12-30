-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Restoring the original cell masses after restriction -/

/-- In a countable partition, cells with `μ`-mass at most `a` times their
`ν`-mass together have `μ`-mass at most `a * ν univ`. -/
theorem measure_small_fibers_le {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (cell : X → ι) (hm : ∀ i, MeasurableSet {x | cell x = i})
    {a : ℝ} (ha : 0 ≤ a) :
    μ {x | (μ {y | cell y = cell x}).toReal ≤ a * (ν {y | cell y = cell x}).toReal} ≤
      ENNReal.ofReal a * ν univ := by
  let F (i : ι) := {x | cell x = i}
  let B := {x | (μ (F (cell x))).toReal ≤ a * (ν (F (cell x))).toReal}
  have hcover : (⋃ i, F i) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨cell x, rfl⟩
  have hsum : ν univ = ∑' i, ν (F i) := by
    rw [← hcover]
    exact measure_iUnion (pairwise_disjoint_fiber cell) hm
  calc
    μ B ≤ μ (⋃ i, B ∩ F i) :=
      measure_mono fun x hx ↦ mem_iUnion.mpr ⟨cell x, hx, rfl⟩
    _ ≤ ∑' i, μ (B ∩ F i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal a * ν (F i) := by
      refine tsum_le_tsum fun i ↦ ?_
      by_cases h : (B ∩ F i).Nonempty
      · obtain ⟨x, hx, hi⟩ := h
        change (μ (F (cell x))).toReal ≤ a * (ν (F (cell x))).toReal at hx
        rw [show cell x = i from hi] at hx
        refine (measure_mono inter_subset_right).trans ?_
        simpa only [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          using ENNReal.ofReal_le_ofReal hx
      · simp [Set.not_nonempty_iff_eq_empty.mp h]
    _ = ENNReal.ofReal a * ν univ := by rw [ENNReal.tsum_mul_left, hsum]

namespace Chart

variable {k m : ℕ}

/-- The samples of Q whose average cell mass in Q is at most a times that in P have mass at most a
times the mass of P. -/
theorem measure_q_le (Q P : Chart k m) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Q.joint {p | Q.q n p ≤ a * P.q n p} ≤ ENNReal.ofReal a * P.mass := by
  let T := {x : Z k m | (Q.avg (spatialCube n (spatialCell n x))).toReal ≤
    a * (P.avg (spatialCube n (spatialCell n x))).toReal}
  refine (Measure.le_map_apply (μ := Q.joint) measurable_snd.aemeasurable T).trans ?_
  rw [Q.snd_map, P.mass_eq]
  exact measure_small_fibers_le Q.avg P.avg (spatialCell n) (measurableSet_spatialCube n) ha

private theorem joint_le_of_sections (Q P : Chart k m) (hξ : Q.ξ = P.ξ)
    {T : Set (Sample k m)} (hT : MeasurableSet T) {a : ℝ}
    (h : ∀ A, Q.σ A (Prod.mk A ⁻¹' T) ≤ ENNReal.ofReal a * P.σ A univ) :
    Q.joint T ≤ ENNReal.ofReal a * P.mass := by
  rw [joint, jointSpatialMeasure_apply _ _ hT, hξ, P.mass_eq, P.avg_apply MeasurableSet.univ,
    ← lintegral_const_mul _ (P.σ.measurable_coe MeasurableSet.univ)]
  exact lintegral_mono h

private theorem measurable_f (P : Chart k m) (n : ℕ) : Measurable (P.f n) := by
  have hm : Measurable (fun p : Mat k m × ((Fin k → ℤ) × (Fin m → ℤ)) ↦
      P.σ p.1 (spatialCube n p.2)) :=
    measurable_from_prod_countable_left fun i ↦ P.σ.measurable_coe (measurableSet_spatialCube n i)
  exact (hm.comp (measurable_fst.prodMk
    ((measurable_spatialCell n).comp measurable_snd))).ennreal_toReal

/-- The same for individual cell masses, when Q and P have the same direction law. -/
theorem measure_f_le (Q P : Chart k m) (hξ : Q.ξ = P.ξ) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Q.joint {p | Q.f n p ≤ a * P.f n p} ≤ ENNReal.ofReal a * P.mass := by
  refine joint_le_of_sections Q P hξ
    (measurableSet_le (Q.measurable_f n) (measurable_const.mul (P.measurable_f n))) ?_
  exact fun A ↦ measure_small_fibers_le (Q.σ A) (P.σ A) (spatialCell n)
    (measurableSet_spatialCube n) ha

/-! At factor zero, the non-strict comparisons show that almost every sample
lies in cells of positive mass. -/

/-- At a fixed level, the individual cell mass is positive at almost every sample. -/
theorem f_pos_ae (P : Chart k m) (n : ℕ) : ∀ᵐ p ∂P.joint, 0 < P.f n p := by
  rw [ae_iff]
  simpa only [not_lt, zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero] using
    P.measure_f_le P rfl n (le_refl 0)

/-- At a fixed level, the average cell mass is positive at almost every sample. -/
theorem q_pos_ae (P : Chart k m) (n : ℕ) : ∀ᵐ p ∂P.joint, 0 < P.q n p := by
  rw [ae_iff]
  simpa only [not_lt, zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero] using
    P.measure_q_le P n (le_refl 0)

/-- At almost every sample the individual cell masses are positive at all levels. -/
theorem f_pos_ae_all (P : Chart k m) : ∀ᵐ p ∂P.joint, ∀ n, 0 < P.f n p :=
  ae_all_iff.mpr P.f_pos_ae

/-- At almost every sample the average cell masses are positive at all levels. -/
theorem q_pos_ae_all (P : Chart k m) : ∀ᵐ p ∂P.joint, ∀ n, 0 < P.q n p :=
  ae_all_iff.mpr P.q_pos_ae

end Chart

end NullSections
