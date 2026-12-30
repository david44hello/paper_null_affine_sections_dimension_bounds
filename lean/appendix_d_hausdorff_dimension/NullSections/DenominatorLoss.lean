-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LabelPull
public import NullSections.LabelMeasure

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Denominator distortion for one label -/

private lemma floor_mem_of_dist {d n R : ℕ} {u v : E d}
    (h : dist u v ≤ (R : ℝ) * side n) (i : Fin d) :
    ⌊(2 : ℝ) ^ n * u i⌋ ∈ Finset.Icc (⌊(2 : ℝ) ^ n * v i⌋ - (R : ℤ))
      (⌊(2 : ℝ) ^ n * v i⌋ + (R : ℤ)) := by
  have hi : |u i - v i| ≤ (R : ℝ) * side n := by
    rw [dist_eq_norm] at h
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (u - v) i).trans h
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [side, zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp] at hi
  have hscaled : |(2 : ℝ) ^ n * u i - (2 : ℝ) ^ n * v i| ≤ (R : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos hp, mul_comm]
    exact hi
  rw [abs_le] at hscaled
  rw [Finset.mem_Icc, Int.le_floor, Int.floor_le_iff]
  push_cast
  constructor <;> linarith [Int.floor_le ((2 : ℝ) ^ n * v i),
    Int.lt_floor_add_one ((2 : ℝ) ^ n * v i)]

/-- Count the possible floor indices around one point of a set of diameter
at most R dyadic sides. This also covers zero-dimensional factors. -/
private lemma spatialCell_card_of_dist {k m n R : ℕ} (S : Set (Z k m))
    (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ (R : ℝ) * side n) :
    (spatialCell n '' S).Finite ∧ (spatialCell n '' S).ncard ≤ (2 * R + 1) ^ (k + m) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  let box {d : ℕ} (q : Fin d → ℤ) :=
    Fintype.piFinset fun i ↦ Finset.Icc (q i - (R : ℤ)) (q i + (R : ℤ))
  let T := box (spatialCell n x).1 ×ˢ box (spatialCell n x).2
  have hsub : spatialCell n '' S ⊆ (T : Set _) := by
    rintro _ ⟨y, hy, rfl⟩
    have hd := hS y hy x hx
    rw [Prod.dist_eq, max_le_iff] at hd
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (floor_mem_of_dist hd.1),
      Fintype.mem_piFinset.mpr (floor_mem_of_dist hd.2)⟩
  have hlen (a : ℤ) : (Finset.Icc (a - (R : ℤ)) (a + (R : ℤ))).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  refine ⟨T.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub T.finite_toSet).trans_eq ?_⟩
  rw [Set.ncard_coe_finset]
  simp only [T, box, Finset.card_product, Fintype.card_piFinset, hlen, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_add]

/-- A single transformed cell pulls back to a set meeting uniformly many
original cells. The bound does not depend on the frame or the scale. -/
private theorem preimage_cell_count (k m : ℕ) {N : ℝ≥0} (hN : 1 ≤ N) :
    ∃ F : ℝ, 0 < F ∧ ∀ (L : Frame k m) (hw : ∀ i, 0 < L.width i)
      (_ : LipschitzWith N (L.spatialEquiv hw).symm) (n : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)),
      let S := spatialCell n '' (L.spatial ⁻¹' spatialCube n q)
      S.Finite ∧ (S.ncard : ℝ) ≤ F := by
  let R := ⌈(N : ℝ) * Real.sqrt (max k m)⌉₊
  have hR : (N : ℝ) * Real.sqrt (max k m) ≤ (R : ℝ) := Nat.le_ceil _
  have hN0 : 0 ≤ (N : ℝ) := by exact_mod_cast (zero_le_one.trans hN)
  refine ⟨(((2 * R + 1) ^ (k + m) : ℕ) : ℝ), by positivity, fun L hw hLip n q ↦ ?_⟩
  suffices h : ∀ x ∈ L.spatial ⁻¹' spatialCube n q, ∀ y ∈ L.spatial ⁻¹' spatialCube n q,
      dist x y ≤ (R : ℝ) * side n by
    obtain ⟨hf, hc⟩ := spatialCell_card_of_dist _ h
    exact ⟨hf, Nat.cast_le.mpr hc⟩
  intro x hx y hy
  have hd := hLip.dist_le_mul (L.spatialEquiv hw x) (L.spatialEquiv hw y)
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at hd
  calc
    dist x y ≤ (N : ℝ) * dist (L.spatial x) (L.spatial y) := hd
    _ ≤ (N : ℝ) * (Real.sqrt (max k m) * side n) := mul_le_mul_of_nonneg_left
      (spatialCube_dist_le (show L.spatial x ∈ spatialCube n q from hx) hy) hN0
    _ ≤ (R : ℝ) * side n := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hR (side_pos n).le

/-- The law of a single label pays for its own denominator distortions,
even when the denominator uses the larger original kernel. We can take
`F = (2 * R + 1) ^ (k + m)` for `R = ⌈N * Real.sqrt (max k m)⌉₊`. -/
theorem denominator_loss (k m : ℕ) {N : ℝ≥0} (hN : 1 ≤ N) :
    ∃ F : ℝ, 0 < F ∧ ∀ (L : Frame k m) (P Q O : Chart k m) (n : ℕ) (η : ℝ)
      (hw : ∀ i, 0 < L.width i)
      (_hLip : LipschitzWith N (L.spatialEquiv hw).symm)
      (_hle : ∀ A, P.σ A ≤ O.σ A)
      (_hσ : ∀ᵐ A ∂P.ξ, Q.σ (L.transform A) = (P.σ A).map L.spatial),
      P.joint {p | side n ^ (-η) * O.f n p < Q.f n (L.transform p.1, L.spatial p.2)} ≤
        ENNReal.ofReal (F * side n ^ η) * P.mass := by
  obtain ⟨F, hF, hcard⟩ := preimage_cell_count k m hN
  refine ⟨F, hF, ?_⟩
  intro L P Q O n η hw hLip hle hσ
  have hf (C : Chart k m) : Measurable (C.f n) := by
    have hm : Measurable (fun p : Mat k m × ((Fin k → ℤ) × (Fin m → ℤ)) ↦
        C.σ p.1 (spatialCube n p.2)) :=
      measurable_from_prod_countable_left fun q ↦ C.σ.measurable_coe (measurableSet_spatialCube n q)
    exact (hm.comp (measurable_fst.prodMk
      ((measurable_spatialCell n).comp measurable_snd))).ennreal_toReal
  have hT : MeasurableSet {p : Sample k m | side n ^ (-η) * O.f n p <
      Q.f n (L.transform p.1, L.spatial p.2)} :=
    measurableSet_lt (measurable_const.mul (hf O)) ((hf Q).comp (L.sampleEquiv hw).measurable)
  rw [Chart.joint, jointSpatialMeasure_apply _ _ hT, P.mass_eq, P.avg_apply MeasurableSet.univ,
    ← lintegral_const_mul _ (P.σ.measurable_coe MeasurableSet.univ)]
  refine lintegral_mono_ae ?_
  filter_upwards [hσ] with A hA
  rw [show F * side n ^ η = F / side n ^ (-η) by
    rw [Real.rpow_neg (side_pos n).le, div_inv_eq_mul]]
  refine (measure_mono ?_).trans (measure_large_cell_le_of_le (P.σ A) (O.σ A) (hle A)
    (spatialCell n) (fun x ↦ spatialCell n (L.spatial x))
    (fun q ↦ L.spatial.continuous.measurable (measurableSet_spatialCube n q))
    hF.le (Real.rpow_pos_of_pos (side_pos n) (-η)) (hcard L hw hLip n))
  intro x hx
  change side n ^ (-η) * (O.σ A (spatialCube n (spatialCell n x))).toReal <
    (Q.σ (L.transform A) (spatialCube n (spatialCell n (L.spatial x)))).toReal at hx
  rw [hA, Measure.map_apply L.spatial.continuous.measurable (measurableSet_spatialCube n _)] at hx
  exact hx

end NullSections
