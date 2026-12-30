-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Haar
public import NullSections.LabelGeometry

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m : ℕ}

/-! ### Uniform bounds for the row transformations in Corollary 4.2 -/

private theorem norm_matBox_apply {B : ℝ} (hB : 0 < B) {A : Mat k m}
    (hA : A ∈ matBox k m B) (x : E k) :
    ‖Matrix.toEuclideanLin A x‖ ≤ √m * ((k : ℝ) * B) * ‖x‖ := by
  rw [mul_assoc (√m), ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  calc
    _ ≤ ∑ _ : Fin m, ((k : ℝ) * B * ‖x‖) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      change ‖∑ j : Fin k, A i j * x j‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin k, B * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (hA i j) (PiLp.norm_apply_le x j) (norm_nonneg _) hB.le
        _ = _ := by simp [mul_assoc]
    _ = _ := by simp

namespace Frame

variable (L : Frame k m)

private theorem scaling_apply_coord (x : E m) (i : Fin m) :
    Matrix.toEuclideanLin L.scaling x i = (L.width i)⁻¹ * orthIso L.orth x i := by
  rw [scaling, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  exact Matrix.mulVec_diagonal (fun a ↦ (L.width a)⁻¹) (orthIso L.orth x).ofLp i

/-- The orthogonal factor preserves norm and every row expands. -/
theorem norm_le_norm_scaling (hw : ∀ i, 0 < L.width i) (hu : ∀ i, L.width i ≤ 1)
    (x : E m) : ‖x‖ ≤ ‖Matrix.toEuclideanLin L.scaling x‖ := by
  calc
    ‖x‖ = ‖orthIso L.orth x‖ := ((orthIso L.orth).norm_map x).symm
    _ ≤ _ := by
      apply norm_le_norm_of_abs_le_abs
      intro i
      change |orthIso L.orth x i| ≤ |Matrix.toEuclideanLin L.scaling x i|
      rw [L.scaling_apply_coord, abs_mul, abs_of_pos (inv_pos.mpr (hw i))]
      exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ (hw i)).mpr (hu i))

/-- A common bound for the reciprocal widths also bounds the output operator. -/
theorem norm_scaling_le {R : ℝ} (hR : 0 ≤ R) (hw : ∀ i, 0 < L.width i)
    (hi : ∀ i, (L.width i)⁻¹ ≤ R) (x : E m) :
    ‖Matrix.toEuclideanLin L.scaling x‖ ≤ R * ‖x‖ := by
  calc
    _ ≤ ‖R • orthIso L.orth x‖ := by
      apply norm_le_norm_of_abs_le_abs
      intro i
      change |Matrix.toEuclideanLin L.scaling x i| ≤ |R * orthIso L.orth x i|
      rw [L.scaling_apply_coord, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hw i)),
        abs_of_nonneg hR]
      exact mul_le_mul_of_nonneg_right (hi i) (abs_nonneg _)
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, LinearIsometryEquiv.norm_map]

/-- Undoing the row scaling does not increase the norm. -/
theorem norm_outputEquiv_symm_le (hw : ∀ i, 0 < L.width i) (hu : ∀ i, L.width i ≤ 1)
    (x : E m) : ‖(L.outputEquiv hw).symm x‖ ≤ ‖x‖ := by
  calc
    _ ≤ ‖L.outputEquiv hw ((L.outputEquiv hw).symm x)‖ :=
      L.norm_le_norm_scaling hw hu _
    _ = _ := by rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Recover the shear from a witness in both boxes. The displacement from the
center has operator norm at most that of its transformed matrix. -/
theorem norm_center_apply_le {B : ℝ} (hB : 0 < B) (hw : ∀ i, 0 < L.width i)
    (hu : ∀ i, L.width i ≤ 1) {A : Mat k m} (hA : A ∈ matBox k m B)
    (ht : L.transform A ∈ matBox k m B) (x : E k) :
    ‖Matrix.toEuclideanLin L.center x‖ ≤ 2 * (√m * ((k : ℝ) * B)) * ‖x‖ := by
  have hd : ‖Matrix.toEuclideanLin (A - L.center) x‖ ≤
      ‖Matrix.toEuclideanLin (L.transform A) x‖ := by
    rw [transform, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    exact L.norm_le_norm_scaling hw hu _
  calc
    _ = ‖Matrix.toEuclideanLin A x - Matrix.toEuclideanLin (A - L.center) x‖ := by
      rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (by
      rw [mul_assoc 2, two_mul]
      exact add_le_add (norm_matBox_apply hB hA x) (hd.trans (norm_matBox_apply hB ht x)))

private theorem center_mem_of_bound {D : ℝ}
    (hc : ∀ y : E k, ‖Matrix.toEuclideanLin L.center y‖ ≤ D * ‖y‖) :
    L.center ∈ matBox k m D := by
  intro i j
  let y : E k := EuclideanSpace.single j 1
  have h := (PiLp.norm_apply_le (Matrix.toEuclideanLin L.center y) i).trans (hc y)
  change ‖L.center.mulVec (Pi.single j 1) i‖ ≤ D * ‖y‖ at h
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, y, EuclideanSpace.single,
    PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_one] using h

private theorem lipschitzWith_spatialEquiv_symm {D : ℝ} {N : ℝ≥0}
    (hw : ∀ i, 0 < L.width i) (hu : ∀ i, L.width i ≤ 1) (hD : 0 ≤ D)
    (hc : ∀ y : E k, ‖Matrix.toEuclideanLin L.center y‖ ≤ D * ‖y‖)
    (hN : 1 + D ≤ N) : LipschitzWith N (L.spatialEquiv hw).symm := by
  refine AddMonoidHomClass.lipschitz_of_bound_nnNorm _ _ fun x ↦ ?_
  change ‖(L.spatialEquiv hw).symm x‖ ≤ (N : ℝ) * ‖x‖
  rw [L.spatialEquiv_symm_apply, Prod.norm_mk]
  refine max_le ?_ ((norm_add_le _ _).trans ?_)
  · exact (norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg _)
      ((le_add_of_nonneg_right hD).trans hN))
  · calc
      _ ≤ ‖x‖ + D * ‖x‖ := add_le_add ((L.norm_outputEquiv_symm_le hw hu _).trans
          (norm_snd_le x)) ((hc _).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) hD))
      _ = (1 + D) * ‖x‖ := by rw [add_mul, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (norm_nonneg _)

private theorem norm_spatial_le {D R : ℝ} (hR : 1 ≤ R) (hw : ∀ i, 0 < L.width i)
    (hi : ∀ i, (L.width i)⁻¹ ≤ R) (hD : 0 ≤ D)
    (hc : ∀ y : E k, ‖Matrix.toEuclideanLin L.center y‖ ≤ D * ‖y‖) (x : Z k m) :
    ‖L.spatial x‖ ≤ (1 + D) * ‖x‖ * R := by
  have hR₀ := zero_le_one.trans hR
  rw [L.spatial_apply, Prod.norm_mk]
  refine max_le ?_ ((L.norm_scaling_le hR₀ hw hi _).trans ?_)
  · exact (norm_fst_le x).trans ((le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right hD)).trans (le_mul_of_one_le_right (by positivity) hR))
  · rw [mul_comm R, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add (norm_snd_le x) ((hc _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le x) hD)))) hR₀

private theorem exists_bounds_of_one_le_rpow (k m : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ N : ℝ≥0, 1 ≤ N ∧ ∀ (r C : ℝ) (hr : 0 < r), 1 ≤ r ^ (-C) →
      ∀ (L : Frame k m) (hwidth : ∀ i, r ^ C ≤ L.width i ∧ L.width i ≤ 1)
        (A : Mat k m), A ∈ matBox k m B → L.transform A ∈ matBox k m B →
        let hw := fun i ↦ (Real.rpow_pos_of_pos hr C).trans_le (hwidth i).1
        L.center ∈ matBox k m N ∧ LipschitzWith N (L.spatialEquiv hw).symm ∧
        ∀ x ∈ Metric.closedBall 0 B, ‖L.spatial x‖ ≤ (N : ℝ) * r ^ (-C) := by
  let D := 2 * (√m * ((k : ℝ) * B))
  have hD : 0 ≤ D := by unfold D; positivity
  let N : ℝ≥0 := ⟨max (1 + D) ((1 + D) * B), by positivity⟩
  have hN : 1 + D ≤ (N : ℝ) := le_max_left _ _
  have hNB : (1 + D) * B ≤ (N : ℝ) := le_max_right _ _
  refine ⟨N, show (1 : ℝ) ≤ N from (le_add_of_nonneg_right hD).trans hN, ?_⟩
  intro r C hr hR L hwidth A hA ht
  have hw := fun i ↦ (Real.rpow_pos_of_pos hr C).trans_le (hwidth i).1
  have hu := fun i ↦ (hwidth i).2
  have hi : ∀ i, (L.width i)⁻¹ ≤ r ^ (-C) := by
    intro i
    rw [Real.rpow_neg hr.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hr C) (hwidth i).1
  have hc := L.norm_center_apply_le hB hw hu hA ht
  refine ⟨fun i j ↦ (L.center_mem_of_bound hc i j).trans
    ((le_add_of_nonneg_left zero_le_one).trans hN),
    L.lipschitzWith_spatialEquiv_symm hw hu hD hc hN, ?_⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact (L.norm_spatial_le hR hw hi hD hc x).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hx (by positivity)).trans hNB) (zero_le_one.trans hR))

/-- A single constant works at all scales for frames meeting both matrix boxes.
With `D = 2 * √m * k * B` bounding the operator norm of the center, we use
`max (1 + D) ((1 + D) * B)`. -/
theorem exists_uniform_bounds (k m : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ N : ℝ≥0, 1 ≤ N ∧ ∀ (r C : ℝ) (hr : 0 < r), r ≤ 1 → 1 ≤ C →
      ∀ (L : Frame k m) (hwidth : ∀ i, r ^ C ≤ L.width i ∧ L.width i ≤ 1)
        (A : Mat k m), A ∈ matBox k m B → L.transform A ∈ matBox k m B →
        let hw := fun i ↦ (Real.rpow_pos_of_pos hr C).trans_le (hwidth i).1
        L.center ∈ matBox k m N ∧ LipschitzWith N (L.spatialEquiv hw).symm ∧
        ∀ x ∈ Metric.closedBall 0 B, ‖L.spatial x‖ ≤ (N : ℝ) * r ^ (-C) := by
  obtain ⟨N, hN, h⟩ := exists_bounds_of_one_le_rpow k m hB
  exact ⟨N, hN, fun r C hr hr₁ hC ↦ h r C hr
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr₁ (neg_nonpos.mpr (zero_le_one.trans hC)))⟩

end Frame

namespace Labels

/-- A label of positive mass has a witness satisfying both chart constraints. -/
theorem exists_matBox_of_mass_pos {d n j : ℕ} {s B M C : ℝ} {P : Chart k m}
    (L : Labels k m d) (hL : L.Fits P n C B) (hP : P.Valid j s B M)
    (i : Fin d) (hi : 0 < (L.part P i).mass) :
    ∃ A ∈ matBox k m B, (L.rows i).transform A ∈ matBox k m B := by
  have hbox : ∀ᵐ p ∂P.joint, p.1 ∈ matBox k m B := by
    have hm : MeasurableSet (matBox k m B) := by
      simp only [matBox, ofPred_forall]
      exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
        (isClosed_le (continuous_id.matrix_elem a b).abs continuous_const).measurableSet
    change P.joint (Prod.fst ⁻¹' (matBox k m B)ᶜ) = 0
    rw [Chart.joint, jointSpatialMeasure_apply _ _ (measurable_fst hm.compl)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [show ∀ᵐ A ∂P.ξ, A ∈ matBox k m B from hP.chart] with A hA
    simp [Set.preimage, hA]
  have hpart : (L.part P i).joint = P.joint.restrict {p | L.label p = i} :=
    jointSpatialMeasure_restrictSpatialKernel P.ξ P.σ {p | L.label p = i}
      (L.meas (measurableSet_singleton i))
  rw [Chart.mass, hpart, Measure.restrict_apply_univ] at hi
  have hfreq : ∃ᵐ p ∂P.joint, L.label p = i := frequently_ae_iff.mpr hi.ne'
  obtain ⟨p, hp, hA, ht⟩ := (hfreq.and_eventually (hbox.and hL.2.2)).exists
  rw [hp] at ht
  exact ⟨p.1, hA, ht⟩

/-- The bounds are uniform over all occupied labels, charts and depths.
The existence of the index already gives the lower bound on the scale factor. -/
theorem exists_uniform_bounds (k m : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ N : ℝ≥0, 1 ≤ N ∧ ∀ {d n j : ℕ} {s M C : ℝ} {P : Chart k m}
      (L : Labels k m d) (hL : L.Fits P n C B), P.Valid j s B M →
      ∀ i : Fin d, 0 < (L.part P i).mass →
        let hw := fun a ↦
          (Real.rpow_pos_of_pos (show 0 < side n by unfold side; positivity) C).trans_le
            (hL.2.1 i a).1
        (L.rows i).center ∈ matBox k m N ∧
        LipschitzWith N ((L.rows i).spatialEquiv hw).symm ∧
        ∀ x ∈ Metric.closedBall 0 B, ‖(L.rows i).spatial x‖ ≤ (N : ℝ) * side n ^ (-C) := by
  obtain ⟨N, hN, h⟩ := Frame.exists_bounds_of_one_le_rpow k m hB
  refine ⟨N, hN, ?_⟩
  intro d n j s M C P L hL hP i hi
  obtain ⟨A, hA, ht⟩ := L.exists_matBox_of_mass_pos hL hP i hi
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr i.pos
  exact h (side n) C (by unfold side; positivity) (hd.trans hL.1) (L.rows i) (hL.2.1 i) A hA ht

end Labels
end NullSections
