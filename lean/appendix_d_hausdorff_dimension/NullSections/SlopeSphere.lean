-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.ProjectFlag
public import NullSections.Tube

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Graph slopes and oriented directions -/

variable {m : ℕ}

private def slopeColumn (v : Mat 1 m) : E m :=
  Matrix.toEuclideanLin v (EuclideanSpace.single 0 (1 : ℝ))

private theorem slopeColumn_apply (v : Mat 1 m) (i : Fin m) :
    slopeColumn v i = v i 0 := by
  change (∑ j : Fin 1, v i j * (EuclideanSpace.single 0 (1 : ℝ) : E 1) j) = _
  simp

private theorem slopeColumn_eq :
    slopeColumn (m := m) = fun v ↦ WithLp.toLp 2 (fun i ↦ v i 0) := by
  funext v
  ext i
  exact slopeColumn_apply _ _

private theorem continuous_slopeColumn : Continuous (slopeColumn (m := m)) := by
  rw [slopeColumn_eq]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_id.matrix_elem i 0)

/-- The displacement on a graph line as the last coordinate increases by one. -/
def slopeZ (v : Mat 1 m) : E (m + 1) :=
  flagCoords (Matrix.toEuclideanLin v (EuclideanSpace.single 0 (1 : ℝ)),
    (EuclideanSpace.single 0 (1 : ℝ) : E 1))

theorem continuous_slopeZ : Continuous (slopeZ (m := m)) :=
  continuous_flagCoords.comp (continuous_slopeColumn.prodMk continuous_const)

theorem measurable_slopeZ : Measurable (slopeZ (m := m)) :=
  continuous_slopeZ.measurable

private theorem norm_slopeZ_sq (v : Mat 1 m) :
    ‖slopeZ v‖ ^ 2 = ‖slopeColumn v‖ ^ 2 + 1 := by
  rw [slopeZ, flagCoords_norm_sq]
  simp [slopeColumn, PiLp.norm_single]

theorem one_le_norm_slopeZ (v : Mat 1 m) : 1 ≤ ‖slopeZ v‖ := by
  nlinarith [norm_slopeZ_sq v, sq_nonneg ‖slopeColumn v‖, norm_nonneg (slopeZ v)]

private theorem norm_slopeZ_pos (v : Mat 1 m) : 0 < ‖slopeZ v‖ :=
  one_pos.trans_le (one_le_norm_slopeZ v)

private theorem norm_slopeZ_le {v : Mat 1 m} (hv : v ∈ matBox 1 m 1) :
    ‖slopeZ v‖ ≤ Real.sqrt (m + 1 : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [norm_slopeZ_sq, EuclideanSpace.real_norm_sq_eq]
  refine add_le_add_left (calc
    ∑ i, (slopeColumn v i) ^ 2 ≤ ∑ _ : Fin m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [slopeColumn_apply, ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hv i 0)
    _ = (m : ℝ) := by simp) _

/-- Unit direction of a graph line, oriented toward increasing last coordinate. -/
def slopeDir (v : Mat 1 m) : Tube.Direction (m + 1) :=
  ⟨NormedSpace.normalize (slopeZ v), by
    rw [Metric.mem_sphere, dist_zero_right]
    exact NormedSpace.norm_normalize (norm_pos_iff.mp (norm_slopeZ_pos v))⟩

theorem norm_smul_slopeDir (v : Mat 1 m) :
    ‖slopeZ v‖ • (slopeDir v : E (m + 1)) = slopeZ v :=
  NormedSpace.norm_smul_normalize _

theorem continuous_slopeDir : Continuous (slopeDir (m := m)) :=
  ((continuous_slopeZ.norm.inv₀ fun v ↦ (norm_slopeZ_pos v).ne').smul
    continuous_slopeZ).subtype_mk _

theorem measurable_slopeDir : Measurable (slopeDir (m := m)) :=
  continuous_slopeDir.measurable

/-! ### Lebesgue volume in the graph coordinates -/

private theorem volume_slopeColumn :
    MeasurePreserving slopeColumn (matrixVolume 1 m) volume := by
  refine ⟨continuous_slopeColumn.measurable, ?_⟩
  have hm : Measurable (Matrix.of : (Fin m → Fin 1 → ℝ) → Mat 1 m) :=
    continuous_id.matrixOf.measurable
  rw [matrixVolume, Measure.map_map continuous_slopeColumn.measurable hm, slopeColumn_eq]
  exact ((PiLp.volume_preserving_toLp (Fin m)).comp
    (volume_preserving_pi (fun _ : Fin m ↦ volume_preserving_funUnique (Fin 1) ℝ))).map_eq

private theorem volume_slopeAxis :
    MeasurePreserving (fun t : ℝ ↦ t • (EuclideanSpace.single 0 (1 : ℝ) : E 1)) := by
  have heq : (fun t : ℝ ↦ t • (EuclideanSpace.single 0 (1 : ℝ) : E 1)) =
      fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by
    funext t
    ext i
    fin_cases i
    simp
  rw [heq]
  exact (PiLp.volume_preserving_toLp (Fin 1)).comp
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

open scoped Pointwise in
/-- Every horizontal section of the slab contains the slope set dilated by
the height. That dilation preserves or increases volume throughout the unit interval
of heights. Taking a measurable hull allows arbitrary target sets. -/
private theorem slope_slab_le (A : Set (Mat 1 m)) (U : Set (E (m + 1)))
    (hU : ∀ v ∈ A, ∀ t ∈ Ico (1 : ℝ) 2, t • slopeZ v ∈ U) :
    matrixVolume 1 m A ≤ volume U := by
  let F (p : E m × ℝ) :=
    flagCoords (p.1, p.2 • (EuclideanSpace.single 0 (1 : ℝ) : E 1))
  have hF : MeasurePreserving F := volume_flagCoords.comp
    ((MeasurePreserving.id (volume : Measure (E m))).prod volume_slopeAxis)
  let S := toMeasurable volume (F ⁻¹' U)
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  let B := slopeColumn '' A
  have hB : matrixVolume 1 m A ≤ volume B :=
    (measure_mono (subset_preimage_image slopeColumn A)).trans
      (volume_slopeColumn.measure_preimage_le B)
  have hs (t : ℝ) (ht : t ∈ Ico (1 : ℝ) 2) :
      volume B ≤ volume ((fun x : E m ↦ (x, t)) ⁻¹' S) := by
    calc
      volume B ≤ volume (t • B) := by
        rw [Measure.addHaar_smul_of_nonneg _ (zero_le_one.trans ht.1)]
        exact le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.mpr (one_le_pow₀ ht.1))
      _ ≤ _ := by
        apply measure_mono
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        apply subset_toMeasurable volume (F ⁻¹' U)
        change flagCoords (t • slopeColumn v, t • (EuclideanSpace.single 0 (1 : ℝ) : E 1)) ∈ U
        have heq : flagCoords (t • slopeColumn v, t • (EuclideanSpace.single 0 (1 : ℝ) : E 1)) =
            t • slopeZ v :=
          map_smul (glueMK m 1) t ((EuclideanSpace.single 0 (1 : ℝ) : E 1), slopeColumn v)
        rw [heq]
        exact hU v hv t ht
  calc
    matrixVolume 1 m A ≤ volume B := hB
    _ = ∫⁻ _ in Ico (1 : ℝ) 2, volume B := by
      rw [setLIntegral_const, Real.volume_Ico]
      norm_num
    _ ≤ ∫⁻ t in Ico (1 : ℝ) 2, volume ((fun x : E m ↦ (x, t)) ⁻¹' S) :=
      setLIntegral_mono' measurableSet_Ico hs
    _ ≤ ∫⁻ t : ℝ, volume ((fun x : E m ↦ (x, t)) ⁻¹' S) :=
      setLIntegral_le_lintegral _ _
    _ = volume S := (Measure.prod_apply_symm hS).symm
    _ = volume (F ⁻¹' U) := measure_toMeasurable _
    _ ≤ volume U := hF.measure_preimage_le _

open scoped Pointwise in
/-- The slab above the unit matrix box fits in the sector of radius
`2 √(m + 1)`. Surface measure is dimension times the unit sector volume. -/
theorem matrixLaw_map_slopeDir_le_surface (m : ℕ) :
    (matrixLaw 1 m 1).map slopeDir ≤
      ENNReal.ofReal ((2 * Real.sqrt (m + 1 : ℝ)) ^ (m + 1)) • Tube.surface (m + 1) := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply measurable_slopeDir hs, matrixLaw,
    Measure.restrict_apply (measurable_slopeDir hs), smul_apply, smul_eq_mul]
  let R := 2 * Real.sqrt (m + 1 : ℝ)
  have hR : 0 < R := by unfold R; positivity
  have hdim : Module.finrank ℝ (E (m + 1)) = m + 1 := by simp
  let D := Subtype.val '' s
  have hsector : volume (Ioo (0 : ℝ) 1 • D) ≤ Tube.surface (m + 1) s := by
    rw [Tube.surface, Measure.toSphere_apply' _ hs, hdim]
    refine le_mul_of_one_le_left bot_le ?_
    exact_mod_cast (Nat.succ_pos m : 1 ≤ m + 1)
  have hscale : Ioo (0 : ℝ) R = R • Ioo (0 : ℝ) 1 := by
    simp [LinearOrderedField.smul_Ioo hR]
  refine (slope_slab_le _ (Ioo (0 : ℝ) R • D) ?_).trans ?_
  · rintro v ⟨hs', hv⟩ t ht
    refine ⟨t * ‖slopeZ v‖, ⟨mul_pos (one_pos.trans_le ht.1) (norm_slopeZ_pos v), ?_⟩,
      (slopeDir v : E (m + 1)), ⟨slopeDir v, hs', rfl⟩, ?_⟩
    · exact (mul_lt_mul_of_pos_right ht.2 (norm_slopeZ_pos v)).trans_le
        (mul_le_mul_of_nonneg_left (norm_slopeZ_le hv) (by norm_num))
    · change (t * ‖slopeZ v‖) • (slopeDir v : E (m + 1)) = _
      rw [mul_smul, norm_smul_slopeDir]
  · rw [hscale, smul_assoc, Measure.addHaar_smul_of_nonneg _ hR.le, hdim]
    exact mul_le_mul_of_nonneg_left hsector bot_le

/-- Box slopes have a bounded density with respect to uniform directions. -/
theorem matrixLaw_map_slopeDir_le (m : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ (matrixLaw 1 m 1).map slopeDir ≤ C • Tube.uniform (m + 1) := by
  let C := ENNReal.ofReal ((2 * Real.sqrt (m + 1 : ℝ)) ^ (m + 1))
  have hfin : Tube.surface (m + 1) univ ≠ ∞ := measure_ne_top _ _
  refine ⟨C * Tube.surface (m + 1) univ, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin, ?_⟩
  rw [Tube.uniform, smul_smul, ENNReal.mul_inv_cancel_right
    (Tube.surface_univ_ne_zero (Nat.succ_pos m)) hfin]
  exact matrixLaw_map_slopeDir_le_surface m

/-! ### Unit speed along a graph line -/

private theorem slope_line_point (v : Mat 1 m) (x : E m) (t : ℝ) :
    let e : E 1 := EuclideanSpace.single 0 (1 : ℝ)
    flagCoords (x + Matrix.toEuclideanLin v (t • e), t • e) =
      flagCoords (x, (0 : E 1)) + (‖slopeZ v‖ • t) • (slopeDir v : E (m + 1)) := by
  intro e
  rw [smul_eq_mul, mul_comm, mul_smul, norm_smul_slopeDir, map_smul]
  change glueMK m 1 (t • e, x + t • slopeColumn v) =
    glueMK m 1 (0, x) + t • glueMK m 1 (e, slopeColumn v)
  rw [← map_smul, ← map_add]
  simp

/-- In graph coordinates the integral differs from the arclength integral
by the reciprocal of the speed. This also holds for infinite integrals. -/
theorem slope_lintegral_eq (v : Mat 1 m) (x : E m) {g : E (m + 1) → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ y : E 1, g (flagCoords (x + Matrix.toEuclideanLin v y, y))) =
      ENNReal.ofReal (‖slopeZ v‖⁻¹) *
        ∫⁻ a : ℝ, g (flagCoords (x, (0 : E 1)) + a • (slopeDir v : E (m + 1))) := by
  let e : E 1 := EuclideanSpace.single 0 (1 : ℝ)
  let f (a : ℝ) := g (flagCoords (x, (0 : E 1)) + a • (slopeDir v : E (m + 1)))
  have hf : Measurable f := hg.comp (by fun_prop)
  have hgraph : Measurable (fun y : E 1 ↦ g (flagCoords (x + Matrix.toEuclideanLin v y, y))) :=
    hg.comp (continuous_flagCoords.comp
      ((continuous_const.add (Matrix.toEuclideanLin v).continuous_of_finiteDimensional).prodMk
        continuous_id)).measurable
  calc
    _ = ∫⁻ t : ℝ, g (flagCoords (x + Matrix.toEuclideanLin v (t • e), t • e)) :=
      (volume_slopeAxis.lintegral_comp hgraph).symm
    _ = ∫⁻ t : ℝ, f (‖slopeZ v‖ • t) :=
      lintegral_congr fun t ↦ congrArg g (slope_line_point v x t)
    _ = ∫⁻ a, f a ∂(volume.map (‖slopeZ v‖ • ·)) :=
      (lintegral_map hf (measurable_const_smul _)).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul _ (norm_slopeZ_pos v).ne', lintegral_smul_measure,
        Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr (norm_slopeZ_pos v))]
      rfl

/-- Projection along any graph slope is controlled by the maximal integral
over parallel unit-speed lines. No restriction on the slope is needed. -/
theorem slope_lintegral_le_lineMaximal (v : Mat 1 m) (x : E m) {g : E (m + 1) → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ y : E 1, g (flagCoords (x + Matrix.toEuclideanLin v y, y))) ≤
      Tube.lineMaximal g (slopeDir v) := by
  rw [slope_lintegral_eq v x hg]
  refine (mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr
    (inv_le_one_of_one_le₀ (one_le_norm_slopeZ v)))).trans ?_
  exact le_iSup (fun c : E (m + 1) ↦ ∫⁻ a : ℝ, g (c + a • (slopeDir v : E (m + 1))))
    (flagCoords (x, (0 : E 1)))

end NullSections
