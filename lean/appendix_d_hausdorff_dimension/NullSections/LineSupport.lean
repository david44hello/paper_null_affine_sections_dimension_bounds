-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.ProjectFlag
public import NullSections.SplitLines

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.LineSupport

/-! ### Regrouping and projecting onto a line flag

The last input coordinate moves next to the output block. In concatenated
coordinates this preserves the Euclidean norm. Projection then translates
the output on each fixed input slice, so the density cost is exactly the
volume of the ball containing the remaining input block.
-/

open SplitLines

variable {m h d q : ℕ}

/-- Inverse of concatenation in flag order. -/
def unflag (d q : ℕ) : E (d+q) ≃ₜ E d × E q :=
  (glueMK d q).symm.toHomeomorph.trans (Homeomorph.prodComm _ _)

@[simp] theorem flagCoords_unflag (x : E (d+q)) : flagCoords (unflag d q x) = x :=
  (glueMK d q).apply_symm_apply x

@[simp] theorem unflag_flagCoords (p : E d × E q) : unflag d q (flagCoords p) = p := by
  change ((glueMK d q).symm (glueMK d q p.swap)).swap = p
  rw [ContinuousLinearEquiv.symm_apply_apply, Prod.swap_swap]

theorem volume_unflag (d q : ℕ) : MeasurePreserving (unflag d q) := by
  exact (volume_flagCoords (m := d) (q := q)).symm (unflag d q).symm.toMeasurableEquiv

private theorem first_last_norm (w : E (h+1)) :
    ‖first w‖ ^ 2 + ‖last w‖ ^ 2 = ‖w‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, first, last]
  simp

theorem norm_flagCoords_regroup (p : E m × E (h+1)) :
    ‖flagCoords (regroup p)‖ = ‖flagCoords p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [flagCoords_norm_sq, flagCoords_norm_sq]
  change ‖flagCoords (p.1, last p.2)‖ ^ 2 + ‖first p.2‖ ^ 2 = _
  rw [flagCoords_norm_sq]
  dsimp only
  rw [add_assoc, add_comm (‖last p.2‖ ^ 2), first_last_norm]

private theorem regroup_add (p r : E m × E (h+1)) :
    regroup (p + r) = regroup p + regroup r := by
  apply Prod.ext
  · exact map_add (glueMK m 1) (last p.2, p.1) (last r.2, r.1)
  · rfl

private theorem regroup_smul (a : ℝ) (p : E m × E (h+1)) :
    regroup (a • p) = a • regroup p := by
  apply Prod.ext
  · exact map_smul (glueMK m 1) a (last p.2, p.1)
  · rfl

/-- Regroup in Euclidean coordinates, conjugating by the two concatenations. -/
def regroupLin (m h : ℕ) : E (m+(h+1)) →ₗᵢ[ℝ] E (m+1+h) where
  toFun x := flagCoords (regroup (unflag m (h+1) x))
  map_add' x y := by
    have he : unflag m (h+1) (x + y) = unflag m (h+1) x + unflag m (h+1) y :=
      congrArg Prod.swap (map_add (glueMK m (h+1)).symm x y)
    rw [he, regroup_add]
    exact map_add (glueMK (m+1) h) (regroup (unflag m (h+1) x)).swap
      (regroup (unflag m (h+1) y)).swap
  map_smul' a x := by
    have he : unflag m (h+1) (a • x) = a • unflag m (h+1) x :=
      congrArg Prod.swap (map_smul (glueMK m (h+1)).symm a x)
    rw [he, regroup_smul]
    exact map_smul (glueMK (m+1) h) a (regroup (unflag m (h+1) x)).swap
  norm_map' x := (norm_flagCoords_regroup (unflag m (h+1) x)).trans
    (congrArg norm (flagCoords_unflag x))

/-- The coordinate permutation (x, w, z) ↦ (x, z, w) on Euclidean spaces. -/
def regroupIso (m h : ℕ) : E (m+(h+1)) ≃ₗᵢ[ℝ] E (m+1+h) :=
  (regroupLin m h).toLinearIsometryEquiv (by simp only [finrank_euclideanSpace_fin]; omega)

theorem regroupIso_flagCoords (p : E m × E (h+1)) :
    regroupIso m h (flagCoords p) = flagCoords (regroup p) := by
  change flagCoords (regroup (unflag m (h+1) (flagCoords p))) = _
  rw [unflag_flagCoords]

theorem volume_regroup : MeasurePreserving (regroup (m := m) (h := h)) := by
  have he : regroup (m := m) (h := h) =
      unflag (m+1) h ∘ regroupIso m h ∘ flagCoords := by
    funext p
    simp only [Function.comp_apply, regroupIso_flagCoords, unflag_flagCoords]
  rw [he]
  exact (volume_unflag _ _).comp ((regroupIso m h).measurePreserving.comp volume_flagCoords)

theorem map_regroup_flagCoords (μ : Measure (E m × E (h+1))) :
    (μ.map regroup).map flagCoords = (μ.map flagCoords).map (regroupIso m h) := by
  rw [Measure.map_map continuous_flagCoords.measurable continuous_regroup.measurable,
    Measure.map_map (regroupIso m h).continuous.measurable continuous_flagCoords.measurable]
  exact congrArg (fun f ↦ μ.map f) (funext fun p ↦ (regroupIso_flagCoords p).symm)

theorem charFun_regroup (μ : Measure (E m × E (h+1))) (ζ : E (m+(h+1))) :
    charFun ((μ.map regroup).map flagCoords) (regroupIso m h ζ) =
      charFun (μ.map flagCoords) ζ := by
  rw [map_regroup_flagCoords, charFun_apply, charFun_apply,
    integral_map (regroupIso m h).continuous.measurable.aemeasurable (by fun_prop)]
  simp only [LinearIsometryEquiv.inner_map_map]

/-- Change of variables for the annulus in `LineEnergy.volume_square_le`. -/
theorem annulus_regroup (μ : Measure (E m × E (h+1))) (t L : ℝ) :
    (∫⁻ ζ in {ζ : E (m+1+h) | 1/2 ≤ t * ‖ζ‖ ∧ t * ‖ζ‖ ≤ L},
      ENNReal.ofReal (‖charFun ((μ.map regroup).map flagCoords) ζ‖ ^ 2)) =
    ∫⁻ ζ in {ζ : E (m+(h+1)) | 1/2 ≤ t * ‖ζ‖ ∧ t * ‖ζ‖ ≤ L},
      ENNReal.ofReal (‖charFun (μ.map flagCoords) ζ‖ ^ 2) := by
  rw [← (regroupIso m h).measurePreserving.setLIntegral_comp_preimage_emb
    (regroupIso m h).toHomeomorph.measurableEmbedding]
  simp only [preimage_ofPred_eq, LinearIsometryEquiv.norm_map, charFun_regroup]

/-! ### Projection on each slice -/

/-- With the input block restricted to S, every output has the same slice volume. -/
theorem map_project_restrict (W : Mat h d) (S : Set (E h)) :
    (volume.restrict (univ ×ˢ S)).map (FlagShear.project W) = volume S • volume := by
  have hp := (FlagShear.continuous_project W).measurable
  change ((volume.prod volume).restrict (univ ×ˢ S)).map _ = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  refine Measure.ext fun T hT ↦ ?_
  rw [Measure.map_apply hp hT, Measure.prod_apply_symm (hp hT)]
  have he (w : E h) :
      volume ((fun x ↦ (x, w)) ⁻¹' (FlagShear.project W ⁻¹' T)) = volume T := by
    have ht : Measurable (fun x : E d ↦ x - Matrix.toEuclideanLin W w) :=
      measurable_id.sub measurable_const
    exact (Measure.map_apply ht hT).symm.trans
      (congrArg (fun ν : Measure (E d) ↦ ν T) (map_sub_right_eq_self volume _))
  simp only [he, lintegral_const, Measure.restrict_apply_univ, smul_apply, smul_eq_mul, mul_comm]

/-- The only dimensional cost for the density is the unit ball in the discarded block. -/
def densityConst (h : ℕ) : ℝ := (flagUnitVol h).toReal

theorem densityConst_pos (h : ℕ) : 0 < densityConst h :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ zero_lt_one).ne'
    measure_closedBall_lt_top.ne

@[simp] theorem densityConst_zero : densityConst 0 = 1 := by
  rw [densityConst, flagUnitVol, volume_euclideanSpace_eq_dirac (Fin 0),
    Measure.dirac_apply' _ measurableSet_closedBall]
  simp

variable {R H : ℝ}

private theorem snd_le_flagCoords (p : E d × E h) : ‖p.2‖ ≤ ‖flagCoords p‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), flagCoords_norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The density estimate is independent of W. -/
theorem map_project_le {ν : Measure (E d × E h)}
    (hν : ν ≤ ENNReal.ofReal H • volume) (hS : ∀ᵐ p ∂ν, ‖flagCoords p‖ ≤ R)
    (hR : 0 ≤ R) (W : Mat h d) :
    ν.map (FlagShear.project W) ≤ ENNReal.ofReal (densityConst h * R ^ h * H) • volume := by
  let S := Metric.closedBall (0 : E h) R
  have hs : ∀ᵐ p ∂ν, p ∈ univ ×ˢ S := by
    filter_upwards [hS] with p hp
    exact ⟨mem_univ _, mem_closedBall_zero_iff.mpr ((snd_le_flagCoords p).trans hp)⟩
  have hr : ν ≤ ENNReal.ofReal H • volume.restrict (univ ×ˢ S) := by
    rw [← Measure.restrict_smul, ← Measure.restrict_eq_self_of_ae_mem hs]
    exact Measure.restrict_mono_measure hν _
  have hv : volume S = ENNReal.ofReal (densityConst h * R ^ h) := by
    rw [Measure.addHaar_closedBall' volume _ hR, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (densityConst_pos h).le, densityConst, flagUnitVol,
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, mul_comm]
  have hp := (FlagShear.continuous_project W).measurable
  refine (Measure.map_mono hr hp).trans_eq ?_
  rw [Measure.map_smul _ hp.aemeasurable, map_project_restrict, hv, smul_smul,
    ENNReal.ofReal_mul (mul_nonneg (densityConst_pos h).le (pow_nonneg hR _)), mul_comm]

/-- The line flag appearing in the lifted line estimate. -/
abbrev projected (μ : Measure (E m × E (h+1))) (W : Mat h (m+1)) : Measure (E m × E 1) :=
  ((μ.map regroup).map (FlagShear.project W)).map (fun y ↦ ((glueMK m 1).symm y).swap)

variable {μ : Measure (E m × E (h+1))}

theorem ae_regroup (hS : ∀ᵐ p ∂μ, ‖flagCoords p‖ ≤ R) :
    ∀ᵐ p ∂μ.map regroup, ‖flagCoords p‖ ≤ R := by
  refine (ae_map_iff continuous_regroup.measurable.aemeasurable
    (measurableSet_le continuous_flagCoords.measurable.norm measurable_const)).mpr ?_
  simpa only [norm_flagCoords_regroup] using hS

theorem projected_le (hμ : μ ≤ ENNReal.ofReal H • volume)
    (hS : ∀ᵐ p ∂μ, ‖flagCoords p‖ ≤ R) (hR : 0 ≤ R) (W : Mat h (m+1)) :
    projected μ W ≤ ENNReal.ofReal (densityConst h * R ^ h * H) • volume := by
  have hr : μ.map regroup ≤ ENNReal.ofReal H • volume := by
    have hp := volume_regroup (m := m) (h := h)
    exact (Measure.map_mono hμ hp.measurable).trans_eq (by
      rw [Measure.map_smul _ hp.measurable.aemeasurable, hp.map_eq])
  have hp := volume_unflag m 1
  exact (Measure.map_mono (map_project_le hr (ae_regroup hS) hR W) hp.measurable).trans_eq (by
    rw [Measure.map_smul _ hp.measurable.aemeasurable, hp.map_eq])

/-! ### Support in the radius-two matrix box -/

private theorem matrix_norm_le {W : Mat h d} (hW : W ∈ matBox h d 2) (w : E h) :
    ‖Matrix.toEuclideanLin W w‖ ≤ Real.sqrt ((d : ℝ) * (h * 4)) * ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, (h : ℝ) * (4 * ‖w‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change (∑ j, W i j * w j) ^ 2 ≤ _
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ W i j * w j)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) (hW i j) 2
    _ = _ := by simp [mul_assoc]

/-- A uniform bound on the norm of the projection in concatenated coordinates. -/
def supportConst (m h : ℕ) : ℝ := Real.sqrt (1 + ((m+1 : ℕ) : ℝ) * (h * 4))

theorem one_le_supportConst (m h : ℕ) : 1 ≤ supportConst m h :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

@[simp] theorem supportConst_zero (m : ℕ) : supportConst m 0 = 1 := by
  simp [supportConst]

theorem norm_project_le {W : Mat h (m+1)} (hW : W ∈ matBox h (m+1) 2)
    (p : E (m+1) × E h) :
    ‖FlagShear.project W p‖ ≤ supportConst m h * ‖flagCoords p‖ := by
  let k := Real.sqrt (((m+1 : ℕ) : ℝ) * (h * 4))
  have hk : k ^ 2 = ((m+1 : ℕ) : ℝ) * (h * 4) := Real.sq_sqrt (by positivity)
  have hk₀ : 0 ≤ k := Real.sqrt_nonneg _
  calc
    _ ≤ ‖p.1‖ + ‖Matrix.toEuclideanLin W p.2‖ := norm_sub_le _ _
    _ ≤ ‖p.1‖ + k * ‖p.2‖ := add_le_add le_rfl (matrix_norm_le hW p.2)
    _ ≤ _ := by
      unfold supportConst
      rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
        flagCoords_norm_sq, ← hk]
      linarith only [sq_nonneg (k * ‖p.1‖ - ‖p.2‖)]

theorem ae_projected (hS : ∀ᵐ p ∂μ, ‖flagCoords p‖ ≤ R) {W : Mat h (m+1)}
    (hW : W ∈ matBox h (m+1) 2) :
    ∀ᵐ p ∂projected μ W, ‖flagCoords p‖ ≤ supportConst m h * R := by
  refine (ae_map_iff (unflag m 1).continuous.measurable.aemeasurable
    (measurableSet_le continuous_flagCoords.measurable.norm measurable_const)).mpr ?_
  simp only [flagCoords_unflag]
  refine (ae_map_iff (FlagShear.continuous_project W).measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr ?_
  filter_upwards [ae_regroup hS] with p hp
  exact (norm_project_le hW p).trans
    (mul_le_mul_of_nonneg_left hp (zero_le_one.trans (one_le_supportConst _ _)))

/-- Uniform density and support for every graph in the radius-two box.
Both constants are one in the zero-column case. -/
theorem bounds (hμ : μ ≤ ENNReal.ofReal H • volume)
    (hS : ∀ᵐ p ∂μ, ‖flagCoords p‖ ≤ R) (hR : 1 ≤ R)
    {W : Mat h (m+1)} (hW : W ∈ matBox h (m+1) 2) :
    projected μ W ≤ ENNReal.ofReal (densityConst h * R ^ h * H) • volume ∧
      ∀ᵐ p ∂projected μ W, ‖flagCoords p‖ ≤ supportConst m h * R :=
  ⟨projected_le hμ hS (zero_le_one.trans hR) W, ae_projected hS hW⟩

/-- The same two bounds for integration against the matrix law. -/
theorem ae_bounds (hμ : μ ≤ ENNReal.ofReal H • volume)
    (hS : ∀ᵐ p ∂μ, ‖flagCoords p‖ ≤ R) (hR : 1 ≤ R) :
    ∀ᵐ W ∂matrixLaw h (m+1) 2,
      projected μ W ≤ ENNReal.ofReal (densityConst h * R ^ h * H) • volume ∧
        ∀ᵐ p ∂projected μ W, ‖flagCoords p‖ ≤ supportConst m h * R := by
  filter_upwards [ae_iff.mpr (matrixLaw_compl_matBox h (m+1) 2)] with W hW
  exact bounds hμ hS hR hW

end NullSections.LineSupport
