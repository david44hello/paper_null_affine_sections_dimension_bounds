-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.LabelPull
public import NullSections.FrameCount
public import NullSections.LabelMeasure

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m : ℕ}

/-- Spatial marginal of the row transformation, including its Jacobian. -/
theorem spatial_marginal (L : Frame k m) (P Q : Chart k m)
    (ht : P.joint.map (fun p ↦ (L.transform p.1, L.spatial p.2)) =
      ENNReal.ofReal (L.H ^ k) • Q.joint) :
    P.avg.map L.spatial = ENNReal.ofReal (L.H ^ k) • Q.avg := by
  rw [← P.snd_map, ← Q.snd_map, ← Measure.map_smul, ← ht]
  have hm : Measurable (fun p : Sample k m ↦ (L.transform p.1, L.spatial p.2)) :=
    (L.continuous_transform.measurable.comp measurable_fst).prodMk
      (L.spatial.continuous.measurable.comp measurable_snd)
  rw [Measure.map_map L.spatial.continuous.measurable measurable_snd,
    Measure.map_map measurable_snd hm]
  · rfl
  · exact measurable_snd.aemeasurable

/-- The old spatial cube meets O(1/H) new cubes. On each of them the spatial marginal
is rescaled by H^k, yielding the numerator cost H^(1-k) on the original chart. -/
theorem spatial_loss (L : Frame k m) (P Q : Chart k m) (n : ℕ) (η B : ℝ)
    (hw : ∀ i, 0 < L.width i ∧ L.width i ≤ 1)
    (hA : L.center ∈ matBox k m B)
    (ht : P.joint.map (fun p ↦ (L.transform p.1, L.spatial p.2)) =
      ENNReal.ofReal (L.H ^ k) • Q.joint) :
    P.joint {p | Q.q n (L.transform p.1, L.spatial p.2) <
      side n ^ η * L.H ^ (1 - (k:ℝ)) * P.q n p} ≤
      ENNReal.ofReal ((2 * (Real.sqrt m * (1 + k * |B|)) + 2) ^ m * side n ^ η) * P.mass := by
  let U := (2 * (Real.sqrt m * (1 + k * |B|)) + 2) ^ m
  have hu : 0 < U := by unfold U; positivity
  have hH := L.H_pos (fun i ↦ (hw i).1)
  have hr := side_pos n
  let D (x : Z k m) := spatialCell n (L.spatial x)
  let S := {x | (P.avg {y | D y = D x}).toReal <
    (side n ^ η * L.H) * (P.avg (spatialCube n (spatialCell n x))).toReal}
  have hS : MeasurableSet S := by
    have hm : Measurable D := (measurable_spatialCell n).comp L.spatial.continuous.measurable
    exact measurableSet_lt
      ((measurable_of_countable (fun q ↦ P.avg {y | D y = q})).comp hm).ennreal_toReal
      (measurable_const.mul (((measurable_of_countable (fun q ↦ P.avg (spatialCube n q))).comp
        (measurable_spatialCell n)).ennreal_toReal))
  have hbound : P.avg S ≤ ENNReal.ofReal (U * side n ^ η) * P.avg univ := by
    have h := measure_small_cell_le P.avg (spatialCell n) D (measurableSet_spatialCube n)
      (show 0 ≤ U/L.H by positivity) (show 0 ≤ side n ^ η * L.H by positivity)
      (L.spatialCell_image_card_le hw hA n)
    rw [show U/L.H * (side n ^ η * L.H) = U * side n ^ η by field_simp] at h
    exact h
  rw [P.mass_eq]
  refine (measure_mono ?_).trans ((Measure.map_apply measurable_snd hS).symm.le.trans
    ((congrArg (fun μ : Measure (Z k m) ↦ μ S) P.snd_map).le.trans hbound))
  intro p hp
  let T := spatialCube n (D p.2)
  have hm : P.avg {y | D y = D p.2} = ENNReal.ofReal (L.H ^ k) * Q.avg T := by
    have he := congrArg (fun μ : Measure (Z k m) ↦ μ T) (spatial_marginal L P Q ht)
    rw [Measure.map_apply L.spatial.continuous.measurable (measurableSet_spatialCube _ _),
      smul_apply, smul_eq_mul] at he
    exact he
  change (P.avg {y | D y = D p.2}).toReal < side n ^ η * L.H * P.q n p
  rw [hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hpow : L.H ^ k * L.H ^ (1 - (k:ℝ)) = L.H := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hH, add_sub_cancel, Real.rpow_one]
  calc
    _ < L.H ^ k * (side n ^ η * L.H ^ (1 - (k:ℝ)) * P.q n p) :=
      mul_lt_mul_of_pos_left hp (by positivity)
    _ = side n ^ η * (L.H ^ k * L.H ^ (1 - (k:ℝ))) * P.q n p := by ring
    _ = _ := by rw [hpow]

end NullSections
