-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.Disintegration
public import NullSections.CapGeometry
public import NullSections.ShellSum
public import NullSections.Rates
public import NullSections.Joint
public import NullSections.TailGain
public import NullSections.Horizontal
public import NullSections.Hypotheses
public import NullSections.Tube

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private theorem sphereCap_frameLaw_preimage_mul {k : ℕ} (Q : Ortho k) (s : Set (Ortho k)) :
    frameLaw k ((fun U => Q * U) ⁻¹' s) = frameLaw k s := by
  unfold frameLaw
  exact measure_preimage_mul _ Q s

private theorem sphereCap_orthIso_mul_apply {k : ℕ} (Q U : Ortho k) (x : E k) :
    orthIso (Q * U) x = orthIso Q (orthIso U x) := by
  change Matrix.toEuclideanLin ((Q : Matrix (Fin k) (Fin k) ℝ) * (U : Matrix (Fin k) (Fin k) ℝ)) x =
    Matrix.toEuclideanLin (Q : Matrix (Fin k) (Fin k) ℝ)
      (Matrix.toEuclideanLin (U : Matrix (Fin k) (Fin k) ℝ) x)
  rw [Matrix.toLpLin_mul_same]
  rfl

private theorem sphereCap_orthIso_symm_mul {k : ℕ} (Q U : Ortho k) (y : E k) :
    (orthIso (Q * U)).symm y = (orthIso U).symm ((orthIso Q).symm y) := by
  rw [LinearIsometryEquiv.symm_apply_eq, sphereCap_orthIso_mul_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

private theorem sphereCap_coords_mul {k l : ℕ} (hlk : l ≤ k) (Q U : Ortho k) (y : E k) :
    coords hlk (Q * U) y = coords hlk U ((orthIso Q).symm y) := by
  simp only [coords, sphereCap_orthIso_symm_mul]

private theorem sphereCap_coords_smul {k l : ℕ} (hlk : l ≤ k) (U : Ortho k) (c : ℝ) (y : E k) :
    coords hlk U (c • y) = c • coords hlk U y := by
  ext i
  change ((orthIso U).symm (c • y)) (Fin.castLE hlk i) =
    c • ((orthIso U).symm y (Fin.castLE hlk i))
  rw [map_smul]
  rfl

private theorem sphereCap_coords_zero {k l : ℕ} (hlk : l ≤ k) (U : Ortho k) :
    coords hlk U 0 = 0 := by
  simpa using sphereCap_coords_smul hlk U (0 : ℝ) 0

private theorem sphereCap_exists_ortho {k : ℕ} (f : E k ≃ₗᵢ[ℝ] E k) :
    ∃ Q : Ortho k, ∀ x, orthIso Q x = f x := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  refine ⟨⟨f.toMatrix b.toBasis b.toBasis, f.toMatrix_mem_unitaryGroup b b⟩, fun x => ?_⟩
  change Matrix.toEuclideanLin (f.toMatrix b.toBasis b.toBasis) x = f x
  dsimp only [b]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  rfl

private theorem sphereCap_exists_ortho_symm_eq {k : ℕ} {y y' : E k} (h : ‖y‖ = ‖y'‖) :
    ∃ Q : Ortho k, (orthIso Q).symm y = y' := by
  let f : E k ≃ₗᵢ[ℝ] E k := (Submodule.span ℝ {y' - y})ᗮ.reflection
  obtain ⟨Q, hQ⟩ := sphereCap_exists_ortho f
  refine ⟨Q, ?_⟩
  rw [LinearIsometryEquiv.symm_apply_eq, hQ]
  exact (Submodule.reflection_sub h.symm).symm

private theorem sphereCap_frameLaw_eq_of_norm_eq {k l : ℕ} (hlk : l ≤ k) {y y' : E k}
    (h : ‖y‖ = ‖y'‖) (t : ℝ) :
    frameLaw k {U | ‖coords hlk U y‖ ≤ t} = frameLaw k {U | ‖coords hlk U y'‖ ≤ t} := by
  obtain ⟨Q, hQ⟩ := sphereCap_exists_ortho_symm_eq h
  rw [← sphereCap_frameLaw_preimage_mul Q {U | ‖coords hlk U y‖ ≤ t}]
  congr 1
  ext U
  simp only [mem_preimage, mem_setOf_eq, sphereCap_coords_mul, hQ]

private theorem sphereCap_set_scale_eq {k l : ℕ} (hlk : l ≤ k) {z : E k} (hz : z ≠ 0) (r : ℝ) :
    {U : Ortho k | ‖coords hlk U z‖ ≤ r * ‖z‖} =
      {U : Ortho k | ‖coords hlk U (‖z‖⁻¹ • z)‖ ≤ r} := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  ext U
  simp only [mem_setOf_eq, sphereCap_coords_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    ← div_eq_inv_mul, div_le_iff₀ hpos]

private theorem sphereCap_frameLaw_le {k l : ℕ} (hlk : l ≤ k) {y : E k} (hy : y ≠ 0) (g : E k)
    (r : ℝ) :
    frameLaw k {U | ‖coords hlk U y‖ ≤ r * ‖y‖} ≤
      frameLaw k {U | ‖coords hlk U g‖ ≤ r * ‖g‖} := by
  by_cases hg : g = 0
  · subst hg
    have huniv : {U : Ortho k | ‖coords hlk U (0 : E k)‖ ≤ r * ‖(0 : E k)‖} = univ := by
      ext U
      simp [sphereCap_coords_zero]
    rw [huniv]
    exact measure_mono (subset_univ _)
  · rw [sphereCap_set_scale_eq hlk hy r, sphereCap_set_scale_eq hlk hg r]
    have hnorm : ‖‖y‖⁻¹ • y‖ = ‖‖g‖⁻¹ • g‖ := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
    exact (sphereCap_frameLaw_eq_of_norm_eq hlk hnorm r).le

private theorem sphereCap_measurable_coords {k l : ℕ} (hlk : l ≤ k) :
    Measurable (fun p : Ortho k × E k => coords hlk p.1 p.2) := by
  have h1 : Measurable (fun p : Ortho k × E k => ((p.1, (0 : Mat k 0)), (p.2, (0 : E 0)))) :=
    (measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const)
  exact measurable_fst.comp ((measurable_proj_joint (m := 0) hlk).comp h1)

private theorem sphereCap_measurableSet_event {k l : ℕ} (hlk : l ≤ k) (r : ℝ) :
    MeasurableSet {p : Ortho k × E k | ‖coords hlk p.1 p.2‖ ≤ r * ‖p.2‖} :=
  measurableSet_le (continuous_norm.measurable.comp (sphereCap_measurable_coords hlk))
    ((continuous_const.mul continuous_norm).measurable.comp measurable_snd)

private def sphereCap_boxBound (k l : ℕ) (r : ℝ) (j : Fin k) : ℝ :=
  if j.val < l then r else 1

private theorem sphereCap_prod_boxBound {k l : ℕ} (hlk : l ≤ k) (r : ℝ) :
    ∏ j : Fin k, (sphereCap_boxBound k l r j - (-sphereCap_boxBound k l r) j) =
      (2 : ℝ) ^ k * r ^ l := by
  have h1 : ∀ j : Fin k, sphereCap_boxBound k l r j - (-sphereCap_boxBound k l r) j =
      2 * sphereCap_boxBound k l r j := fun j => by
    simp only [Pi.neg_apply]
    ring
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [show (∏ j : Fin k, sphereCap_boxBound k l r j) =
      ∏ n ∈ Finset.range k, (if n < l then r else (1 : ℝ)) from
    Fin.prod_univ_eq_prod_range (fun n => if n < l then r else (1 : ℝ)) k]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : (Finset.range k).filter (fun n => n < l) = Finset.range l := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, Finset.card_range]

private theorem sphereCap_volume_box {k l : ℕ} (hlk : l ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    volume (Set.Icc (-sphereCap_boxBound k l r) (sphereCap_boxBound k l r)) =
      ENNReal.ofReal ((2 : ℝ) ^ k * r ^ l) := by
  rw [Real.volume_Icc_pi]
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ sphereCap_boxBound k l r j - (-sphereCap_boxBound k l r) j := by
    intro j _
    simp only [Pi.neg_apply, sphereCap_boxBound]
    split_ifs <;> linarith
  rw [← ENNReal.ofReal_prod_of_nonneg hnn, sphereCap_prod_boxBound hlk r]

private theorem sphereCap_slice_subset {k l : ℕ} (hlk : l ≤ k) (U : Ortho k) {r : ℝ}
    (hr : 0 ≤ r) :
    ({g : E k | ‖coords hlk U g‖ ≤ r * ‖g‖} ∩ Metric.closedBall (0 : E k) 1) ⊆
      ((@WithLp.ofLp 2 (Fin k → ℝ)) ∘ (orthIso U).symm) ⁻¹'
        Set.Icc (-sphereCap_boxBound k l r) (sphereCap_boxBound k l r) := by
  rintro g ⟨hg1, hg2⟩
  have hgnorm : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hg2
  have hcoord : ‖coords hlk U g‖ ≤ r :=
    hg1.trans ((mul_le_mul_of_nonneg_left hgnorm hr).trans (mul_one r).le)
  have habs : ∀ j : Fin k, |((orthIso U).symm g) j| ≤ sphereCap_boxBound k l r j := by
    intro j
    by_cases hj : j.val < l
    · simp only [sphereCap_boxBound, if_pos hj]
      let i : Fin l := ⟨j.val, hj⟩
      have hij : Fin.castLE hlk i = j := by ext; rfl
      have heq : ((orthIso U).symm g) j = (coords hlk U g) i := by
        rw [← hij]; rfl
      rw [heq, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (coords hlk U g) i).trans hcoord
    · simp only [sphereCap_boxBound, if_neg hj, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ((orthIso U).symm g) j).trans
        ((LinearIsometryEquiv.norm_map (orthIso U).symm g).trans_le hgnorm)
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only [Function.comp_apply, Pi.neg_apply]
    exact (abs_le.mp (habs j)).1
  · simp only [Function.comp_apply]
    exact (abs_le.mp (habs j)).2

private theorem sphereCap_slice_volume_le {k l : ℕ} (hlk : l ≤ k) (U : Ortho k) {r : ℝ}
    (hr : 0 ≤ r) :
    volume ({g : E k | ‖coords hlk U g‖ ≤ r * ‖g‖} ∩ Metric.closedBall (0 : E k) 1) ≤
      ENNReal.ofReal ((2 : ℝ) ^ k * r ^ l) := by
  have hmp : MeasurePreserving ((@WithLp.ofLp 2 (Fin k → ℝ)) ∘ (orthIso U).symm)
      (volume : Measure (E k)) (volume : Measure (Fin k → ℝ)) :=
    (PiLp.volume_preserving_ofLp (Fin k)).comp (orthIso U).symm.measurePreserving
  calc
    volume ({g : E k | ‖coords hlk U g‖ ≤ r * ‖g‖} ∩ Metric.closedBall (0 : E k) 1)
      ≤ volume (((@WithLp.ofLp 2 (Fin k → ℝ)) ∘ (orthIso U).symm) ⁻¹'
          Set.Icc (-sphereCap_boxBound k l r) (sphereCap_boxBound k l r)) :=
        measure_mono (sphereCap_slice_subset hlk U hr)
    _ ≤ volume (Set.Icc (-sphereCap_boxBound k l r) (sphereCap_boxBound k l r)) :=
        hmp.measure_preimage_le _
    _ = ENNReal.ofReal ((2 : ℝ) ^ k * r ^ l) :=
        sphereCap_volume_box hlk hr

/-- The spherical cap estimate for l retained coordinates. -/
theorem sphere_cap (k l : ℕ) (hl : 1 ≤ l) (hlk : l ≤ k) : SphereCap k l hlk := by
  have _hk : 1 ≤ k := hl.trans hlk
  let B : Set (E k) := Metric.closedBall (0 : E k) 1
  have hB_pos : 0 < (volume : Measure (E k)) B :=
    Metric.measure_closedBall_pos volume (0 : E k) zero_lt_one
  have hB_lt_top : (volume : Measure (E k)) B < ∞ :=
    measure_closedBall_lt_top
  let vB : ℝ := ((volume : Measure (E k)) B).toReal
  have hvB_pos : 0 < vB := ENNReal.toReal_pos hB_pos.ne' hB_lt_top.ne
  refine ⟨(2 : ℝ) ^ k / vB, div_pos (pow_pos zero_lt_two k) hvB_pos, fun y t hy ht => ?_⟩
  let r : ℝ := t / ‖y‖
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hr_pos : 0 < r := div_pos ht hy_pos
  have hrt : r * ‖y‖ = t := div_mul_cancel₀ t hy_pos.ne'
  let μB : Measure (E k) := (volume : Measure (E k)).restrict B
  have : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr hB_lt_top.ne
  let E_set : Set (Ortho k × E k) := {p | ‖coords hlk p.1 p.2‖ ≤ r * ‖p.2‖}
  have hE : MeasurableSet E_set := sphereCap_measurableSet_event hlk r
  have hmul : frameLaw k {U | ‖coords hlk U y‖ ≤ t} * (volume : Measure (E k)) B ≤
      ENNReal.ofReal ((2 : ℝ) ^ k / vB * r ^ l) * (volume : Measure (E k)) B := by
    calc
      frameLaw k {U | ‖coords hlk U y‖ ≤ t} * (volume : Measure (E k)) B
        = frameLaw k {U | ‖coords hlk U y‖ ≤ r * ‖y‖} * μB univ := by
            simp only [μB, hrt, Measure.restrict_apply_univ]
      _ = ∫⁻ _g, frameLaw k {U | ‖coords hlk U y‖ ≤ r * ‖y‖} ∂μB :=
            (lintegral_const _).symm
      _ ≤ ∫⁻ g, frameLaw k ((fun U => (U, g)) ⁻¹' E_set) ∂μB :=
            lintegral_mono fun g => sphereCap_frameLaw_le hlk hy g r
      _ = ((frameLaw k).prod μB) E_set :=
            (Measure.prod_apply_symm (μ := frameLaw k) (ν := μB) hE).symm
      _ = ∫⁻ U, μB (Prod.mk U ⁻¹' E_set) ∂frameLaw k :=
            Measure.prod_apply (μ := frameLaw k) (ν := μB) hE
      _ ≤ ∫⁻ _U, ENNReal.ofReal ((2 : ℝ) ^ k * r ^ l) ∂frameLaw k := by
            refine lintegral_mono fun U => ?_
            dsimp only [μB]
            rw [Measure.restrict_apply (measurable_prodMk_left hE)]
            exact sphereCap_slice_volume_le hlk U hr_pos.le
      _ = ENNReal.ofReal ((2 : ℝ) ^ k * r ^ l) := by
            rw [lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal ((2 : ℝ) ^ k / vB * r ^ l) * (volume : Measure (E k)) B := by
            have hvB_eq : (volume : Measure (E k)) B = ENNReal.ofReal vB :=
              (ENNReal.ofReal_toReal hB_lt_top.ne).symm
            have hnn : 0 ≤ (2 : ℝ) ^ k / vB * r ^ l :=
              mul_nonneg (div_nonneg (pow_nonneg zero_le_two k) hvB_pos.le)
                (pow_nonneg hr_pos.le l)
            rw [hvB_eq, ← ENNReal.ofReal_mul hnn]
            congr 1
            rw [mul_right_comm, div_mul_cancel₀ _ hvB_pos.ne']
  exact (ENNReal.mul_le_mul_iff_left hB_pos.ne' hB_lt_top.ne).mp hmul

end NullSections
