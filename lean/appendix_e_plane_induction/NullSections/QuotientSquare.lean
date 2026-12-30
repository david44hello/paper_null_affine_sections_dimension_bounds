-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Frequencies
public import NullSections.CapGeometry
public import NullSections.MatrixSplit
public import NullSections.RightRotation
public import NullSections.OutSquare

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private theorem os_secondCountableOrtho (k : ℕ) : SecondCountableTopology (Ortho k) :=
  inferInstanceAs (SecondCountableTopology {M : Fin k → Fin k → ℝ | Matrix.of M ∈ Ortho k})

private theorem os_secondCountableMat (k m : ℕ) : SecondCountableTopology (Mat k m) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

private theorem os_locallyCompactMat (k m : ℕ) : LocallyCompactSpace (Mat k m) :=
  inferInstanceAs (LocallyCompactSpace (Fin m → Fin k → ℝ))

attribute [local instance] os_secondCountableOrtho os_secondCountableMat os_locallyCompactMat
  matrixVolume_isAddHaarMeasure

/-! Coordinates. -/

private lemma os_glue_inner (m k : ℕ) (x y : Z k m) :
    inner ℝ (glueMK m k x) (glueMK m k y) = inner ℝ x.2 y.2 + inner ℝ x.1 y.1 := by
  simp only [PiLp.inner_apply]
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp [glueMK]

private lemma os_glue_norm (m k : ℕ) (x : Z k m) :
    ‖glueMK m k x‖ ^ 2 = ‖x.2‖ ^ 2 + ‖x.1‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, os_glue_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private lemma os_le_glue (m k : ℕ) (x : Z k m) : ‖x‖ ≤ ‖glueMK m k x‖ := by
  have h := os_glue_norm m k x
  rw [Prod.norm_def]
  refine max_le ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;> rw [h]
  · exact le_add_of_nonneg_left (by positivity)
  · exact le_add_of_nonneg_right (by positivity)

/-- Integration in block coordinates, up to a constant of the dimensions. -/
private lemma os_glue_volume (m k : ℕ) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
    ∀ f : E (m+k) → ℝ≥0∞, Measurable f →
      ∫⁻ ζ, f ζ = c * ∫⁻ ξ : E m, ∫⁻ y : E k, f (glueMK m k (y,ξ)) := by
  have hZ : Measure.IsAddHaarMeasure (volume : Measure (Z k m)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hH : Measure.IsAddHaarMeasure ((volume : Measure (Z k m)).map (glueMK m k)) :=
    (glueMK m k).isAddHaarMeasure_map volume
  let ν := (volume : Measure (Z k m)).map (glueMK m k)
  let c := Measure.addHaarScalarFactor (volume : Measure (E (m+k))) ν
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have he : (volume : Measure (E (m+k))) = c • ν := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨c, by exact_mod_cast hc.ne', ENNReal.coe_ne_top, fun f hf => ?_⟩
  have hg : Measurable (glueMK m k) := (glueMK m k).continuous.measurable
  calc
    ∫⁻ ζ, f ζ = ∫⁻ ζ, f ζ ∂(c • ν) := by rw [← he]
    _ = c * ∫⁻ ζ, f ζ ∂ν := by rw [lintegral_smul_measure]; rfl
    _ = c * ∫⁻ x : Z k m, f (glueMK m k x) := by rw [lintegral_map hf hg]
    _ = _ := by
      rw [Measure.volume_eq_prod, lintegral_prod_symm' (fun x => f (glueMK m k x)) (hf.comp hg)]

/-! Orthogonal maps. -/

private lemma os_continuous_rot (k : ℕ) :
    Continuous (fun t : Ortho k × E k => orthIso t.1 t.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  change Continuous fun t : Ortho k × E k => ∑ j : Fin k, t.1.val i j * t.2 j
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_subtypeVal.comp continuous_fst).matrix_elem i j).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd)

private lemma os_rot_mul {k : ℕ} (U V : Ortho k) (x : E k) :
    orthIso (U * V) x = orthIso U (orthIso V x) := by
  change Matrix.toEuclideanLin (U.val * V.val) x = _
  rw [Matrix.toLpLin_mul_same]
  rfl

private lemma os_rot_volume {k : ℕ} (U : Ortho k) {g : E k → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (orthIso U x) = ∫⁻ x, g x :=
  (orthIso U).measurePreserving.lintegral_comp hg

private lemma os_transitive {k : ℕ} {x y : E k} (h : ‖x‖ = ‖y‖) :
    ∃ Q : Ortho k, orthIso Q x = y := by
  let T : E k ≃ₗᵢ[ℝ] E k := (Submodule.span ℝ {x - y})ᗮ.reflection
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  refine ⟨⟨T.toMatrix b.toBasis b.toBasis, T.toMatrix_mem_unitaryGroup b b⟩, ?_⟩
  change Matrix.toLin b.toBasis b.toBasis (T.toMatrix b.toBasis b.toBasis) x = y
  rw [Matrix.toLin_toMatrix]
  exact Submodule.reflection_sub h

/-- The average over the rotations depends on the norm only. -/
private lemma os_average {k : ℕ} {g : E k → ℝ≥0∞} (hg : Measurable g) {x y : E k}
    (h : ‖x‖ = ‖y‖) :
    ∫⁻ U, g (orthIso U x) ∂frameLaw k = ∫⁻ U, g (orthIso U y) ∂frameLaw k := by
  obtain ⟨Q, rfl⟩ := os_transitive h
  have hm : Measurable (fun U : Ortho k => g (orthIso U x)) :=
    hg.comp ((os_continuous_rot k).comp (continuous_id.prodMk continuous_const)).measurable
  rw [← (frame_right Q).lintegral_comp hm]
  simp only [os_rot_mul]

/-! Polar coordinates and the frames at a frequency away from zero in the free block. -/

private lemma os_polar (n : ℕ) (hn : 1 ≤ n) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
    ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ x : E n, f ‖x‖ = c * ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s^(n-1)) * f s := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ : Measure (E n) := volume
  refine ⟨μ.toSphere univ, ?_, measure_ne_top _ _, fun f hf => ?_⟩
  · exact Measure.measure_univ_eq_zero.not.mpr μ.toSphere_ne_zero
  have hp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hm : Measurable (fun s : Ioi (0:ℝ) => f s.val) := hf.comp measurable_subtype_coe
  have hm' : Measurable (fun x : Metric.sphere (0 : E n) 1 × Ioi (0:ℝ) => f x.2.val) :=
    hm.comp measurable_snd
  calc
    ∫⁻ x : E n, f ‖x‖ = ∫⁻ x in ({0}ᶜ : Set (E n)), f ‖x‖ ∂μ := by
      rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set (E n)), f ‖x.val‖ ∂(μ.comap (↑)) :=
      (lintegral_subtype_comap (measurableSet_singleton _).compl fun x => f ‖x‖).symm
    _ = ∫⁻ x, f x.2.val ∂(μ.toSphere.prod (Measure.volumeIoiPow (n-1))) := by
      rw [← hp.lintegral_comp hm']
      simp
    _ = μ.toSphere univ * ∫⁻ s : Ioi (0:ℝ), f s ∂Measure.volumeIoiPow (n-1) := by
      rw [lintegral_prod _ hm'.aemeasurable]
      change ∫⁻ _ : Metric.sphere (0 : E n) 1, (∫⁻ s : Ioi (0:ℝ), f s
        ∂Measure.volumeIoiPow (n-1)) ∂μ.toSphere = _
      rw [lintegral_const, mul_comm]
    _ = _ := by
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
      congr 1
      exact lintegral_subtype_comap measurableSet_Ioi
        fun s : ℝ => ENNReal.ofReal (s^(n-1)) * f s

private lemma os_power {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) {R s ρ : ℝ} (hR : 0 < R)
    (hs : R/4 < s) (hρ : s ≤ ρ) :
    s^(q-1) ≤ (4^d * (R^d)⁻¹) * ((s/ρ) * ρ^(q+d-1)) := by
  have hs0 : 0 < s := (by positivity : (0:ℝ) < R/4).trans hs
  have hρ0 : 0 < ρ := hs0.trans_le hρ
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hq
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h1 : R^(b+1) ≤ 4^(b+1) * (s * ρ^b) := by
    calc R^(b+1) ≤ (4*s)^(b+1) := pow_le_pow_left₀ hR.le (by linarith) _
      _ = 4^(b+1) * (s * s^b) := by rw [mul_pow, pow_succ' s]
      _ ≤ _ := by gcongr
  have h2 : s^a ≤ ρ^a := pow_le_pow_left₀ hs0.le hρ a
  have he : (s/ρ) * ρ^(a+1+(b+1)-1) = s * ρ^b * ρ^a := by
    rw [show a+1+(b+1)-1 = a+b+1 by omega, pow_succ, pow_add]
    field_simp
  rw [Nat.add_sub_cancel, he, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc s^a * R^(b+1) ≤ ρ^a * (4^(b+1) * (s * ρ^b)) := by gcongr
    _ = _ := by ring

private lemma os_radial (q d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ R : ℝ, 0 < R → ∀ G : ℝ → ℝ≥0∞, Measurable G → ∀ a : ℝ,
      ∫⁻ η in {η : E q | R/4 < ‖η‖}, G (Real.sqrt (‖η‖^2 + a^2)) ≤
        C * ENNReal.ofReal ((R^d)⁻¹) * ∫⁻ Y : E (q+d), G ‖Y‖ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨0, ENNReal.zero_ne_top, fun R hR G hG a => ?_⟩
    have he : {η : E 0 | R/4 < ‖η‖} = ∅ := by
      ext η
      have h0 : ‖η‖ = 0 := by rw [Subsingleton.elim η 0, norm_zero]
      simp only [mem_ofPred_eq, h0, mem_empty_iff_false, iff_false, not_lt]
      positivity
    rw [he]
    simp
  obtain ⟨c, hc0, hc, hpol⟩ := os_polar q hq
  obtain ⟨c', hc0', hc', hpol'⟩ := os_polar (q+d) (by omega)
  refine ⟨c * ENNReal.ofReal (4^d) * c'⁻¹, ENNReal.mul_ne_top (ENNReal.mul_ne_top hc
    ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr hc0'), fun R hR G hG a => ?_⟩
  let ρ : ℝ → ℝ := fun s => Real.sqrt (s^2 + a^2)
  have hρm : Measurable ρ := by unfold ρ; fun_prop
  have hS : MeasurableSet (Ioi (R/4)) := measurableSet_Ioi
  have hpos {s : ℝ} (hs : s ∈ Ioi (R/4)) : 0 < s :=
    (by positivity : (0:ℝ) < R/4).trans hs
  have hle {s : ℝ} (hs : s ∈ Ioi (R/4)) : s ≤ ρ s :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg a))
  let H : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r^(q+d-1)) * G r
  have hder : ∀ s ∈ Ioi (R/4), HasDerivWithinAt ρ (s / ρ s) (Ioi (R/4)) s := by
    intro s hs
    have h0 : s^2 + a^2 ≠ 0 := by have := hpos hs; positivity
    have h := (((hasDerivAt_pow 2 s).add_const (a^2)).sqrt h0).hasDerivWithinAt
      (s := Ioi (R/4))
    convert h using 1
    unfold ρ
    push_cast
    ring
  have hinj : InjOn ρ (Ioi (R/4)) := by
    intro s hs s' hs' h
    have h' := (Real.sqrt_inj (by positivity) (by positivity)).mp h
    exact (sq_eq_sq₀ (hpos hs).le (hpos hs').le).mp (by linarith)
  calc
    _ = ∫⁻ η : E q, (Ioi (R/4)).indicator (fun s => G (ρ s)) ‖η‖ := by
      rw [← lintegral_indicator (measurableSet_lt measurable_const measurable_norm)]
      rfl
    _ = c * ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s^(q-1)) *
        (Ioi (R/4)).indicator (fun s => G (ρ s)) s :=
      hpol _ ((hG.comp hρm).indicator hS)
    _ ≤ c * ∫⁻ s in Ioi (R/4), ENNReal.ofReal (4^d * (R^d)⁻¹) *
        (ENNReal.ofReal |s / ρ s| * H (ρ s)) := by
      refine mul_le_mul_right ?_ c
      rw [← lintegral_indicator hS]
      refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun s => ?_)
      by_cases hs : s ∈ Ioi (R/4)
      · rw [indicator_of_mem hs, indicator_of_mem hs]
        have hs0 := hpos hs
        have hρ0 := hs0.trans_le (hle hs)
        rw [abs_of_pos (by positivity)]
        simp only [H]
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [mul_assoc (4^d * (R^d)⁻¹)]
        exact os_power hq hd hR hs (hle hs)
      · rw [indicator_of_notMem hs, indicator_of_notMem hs, mul_zero]
    _ = c * (ENNReal.ofReal (4^d * (R^d)⁻¹) * ∫⁻ r in ρ '' Ioi (R/4), H r) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_image_eq_lintegral_abs_deriv_mul hS hder hinj]
    _ ≤ c * (ENNReal.ofReal (4^d * (R^d)⁻¹) * ∫⁻ r in Ioi (0:ℝ), H r) := by
      refine mul_le_mul_right (mul_le_mul_right (lintegral_mono_set ?_) _) _
      rintro _ ⟨s, hs, rfl⟩
      exact (hpos hs).trans_le (hle hs)
    _ = _ := by
      rw [hpol' G hG, ENNReal.ofReal_mul (by positivity)]
      change _ = c * ENNReal.ofReal (4^d) * c'⁻¹ * ENNReal.ofReal ((R^d)⁻¹) *
        (c' * ∫⁻ r in Ioi (0:ℝ), H r)
      calc _ = c * ENNReal.ofReal (4^d) * ENNReal.ofReal ((R^d)⁻¹) *
            (∫⁻ r in Ioi (0:ℝ), H r) * (c'⁻¹ * c') := by
              rw [ENNReal.inv_mul_cancel hc0' hc', mul_one]; ring
        _ = _ := by ring

private lemma os_far (q d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ R : ℝ, 0 < R → ∀ g : E (q+d) → ℝ≥0∞, Measurable g → ∀ p : E d,
      ∫⁻ U, ∫⁻ η in {η : E q | R/4 < ‖η‖}, g (orthIso U (glueMK q d (p,η)))
        ∂volume ∂frameLaw (q+d) ≤ C * ENNReal.ofReal ((R^d)⁻¹) * ∫⁻ Y, g Y := by
  obtain ⟨C, hC, hrad⟩ := os_radial q d hd
  refine ⟨C, hC, fun R hR g hg p => ?_⟩
  let e : E (q+d) := EuclideanSpace.single ⟨0, by omega⟩ (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let G : ℝ → ℝ≥0∞ := fun r => ∫⁻ U, g (orthIso U (r • e)) ∂frameLaw (q+d)
  have hG : Measurable G := by
    have h : Measurable (fun t : ℝ × Ortho (q+d) => g (orthIso t.2 (t.1 • e))) :=
      hg.comp ((os_continuous_rot (q+d)).comp
        (continuous_snd.prodMk (continuous_fst.smul continuous_const))).measurable
    exact h.lintegral_prod_right'
  have hGe {r : ℝ} (hr : 0 ≤ r) {x : E (q+d)} (hx : ‖x‖ = r) :
      ∫⁻ U, g (orthIso U x) ∂frameLaw (q+d) = G r :=
    os_average hg (by rw [hx, norm_smul, he, mul_one, Real.norm_of_nonneg hr])
  calc
    _ = ∫⁻ η in {η : E q | R/4 < ‖η‖}, ∫⁻ U, g (orthIso U (glueMK q d (p,η)))
        ∂frameLaw (q+d) := by
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact hg.comp ((os_continuous_rot (q+d)).comp (continuous_fst.prodMk
        ((glueMK q d).continuous.comp (continuous_const.prodMk continuous_snd)))).measurable
    _ = ∫⁻ η in {η : E q | R/4 < ‖η‖}, G (Real.sqrt (‖η‖^2 + ‖p‖^2)) := by
      refine lintegral_congr fun η => hGe (Real.sqrt_nonneg _) ?_
      rw [← os_glue_norm q d (p,η), Real.sqrt_sq (norm_nonneg _)]
    _ ≤ C * ENNReal.ofReal ((R^d)⁻¹) * ∫⁻ Y : E (q+d), G ‖Y‖ := hrad R hR G hG ‖p‖
    _ = C * ENNReal.ofReal ((R^d)⁻¹) *
        ∫⁻ Y : E (q+d), ∫⁻ U, g (orthIso U Y) ∂frameLaw (q+d) := by
      congr 1
      exact lintegral_congr fun Y => (hGe (norm_nonneg Y) rfl).symm
    _ = C * ENNReal.ofReal ((R^d)⁻¹) *
        ∫⁻ U, ∫⁻ Y : E (q+d), g (orthIso U Y) ∂volume ∂frameLaw (q+d) := by
      congr 1
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact hg.comp ((os_continuous_rot (q+d)).comp
        (continuous_snd.prodMk continuous_fst)).measurable
    _ = _ := by simp only [os_rot_volume _ hg, lintegral_const, measure_univ, mul_one]

/-! The matrix average at a frequency away from zero in the output block. -/

/-- The last d coordinates of minus the transpose applied to the frequency. -/
private def os_shift {q d m : ℕ} (W : Mat (q+d) m) (ξ : E m) : E d :=
  WithLp.toLp 2 fun j => -∑ i, W i (Fin.natAdd q j) * ξ i

private lemma os_continuous_shift (q d m : ℕ) :
    Continuous (fun t : Mat (q+d) m × E m => os_shift t.1 t.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  exact (continuous_finsetSum _ fun i _ => (continuous_fst.matrix_elem i _).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)).neg

private lemma os_measurable_box (k m : ℕ) (B : ℝ) : MeasurableSet (matBox k m B) := by
  simp only [matBox, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    (isClosed_le (continuous_id.matrix_elem i j).abs continuous_const).measurableSet

private lemma os_box_finite (k m : ℕ) (B : ℝ) : matrixVolume k m (matBox k m B) ≠ ∞ := by
  have hm : Measurable (Matrix.of : (Fin m → Fin k → ℝ) → Mat k m) :=
    continuous_id.matrixOf.measurable
  rw [matrixVolume, Measure.map_apply hm (os_measurable_box k m B)]
  refine (lt_of_le_of_lt (measure_mono ?_)
    (isCompact_Icc (a := fun (_ : Fin m) (_ : Fin k) ↦ -B)
      (b := fun _ _ ↦ B)).measure_lt_top).ne
  intro A hA
  exact ⟨fun i j ↦ (abs_le.mp (hA i j)).1, fun i j ↦ (abs_le.mp (hA i j)).2⟩

private lemma os_coord_le {n : ℕ} (x : E n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-- Translating the matrix in the direction of the frequency averages the shift over a ball. -/
private lemma os_translate (q d m : ℕ) (B : ℝ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ ξ : E m, ξ ≠ 0 → ∀ h : E d → ℝ≥0∞, Measurable h →
      ∫⁻ W in matBox (q+d) m B, h (os_shift W ξ) ∂matrixVolume (q+d) m ≤
        C * ENNReal.ofReal ((‖ξ‖^d)⁻¹) * ∫⁻ w, h w := by
  let v : ℝ≥0∞ := volume (Metric.ball (0 : E d) 1)
  have hv0 : v ≠ 0 := (Metric.measure_ball_pos _ _ zero_lt_one).ne'
  have hv : v ≠ ∞ := measure_ball_lt_top.ne
  let D := matrixVolume (q+d) m (matBox (q+d) m (B+1))
  refine ⟨D * v⁻¹, ENNReal.mul_ne_top (os_box_finite _ _ _) (ENNReal.inv_ne_top.mpr hv0),
    fun ξ hξ h hh => ?_⟩
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let T (w : E d) : Mat (q+d) m :=
    Matrix.of fun i j => Fin.addCases (fun _ => (0:ℝ)) (fun l => ξ i * w l / ‖ξ‖^2) j
  have hT (W : Mat (q+d) m) (w : E d) : os_shift (W + T w) ξ = os_shift W ξ - w := by
    ext j
    have hsum : ∑ i, ξ i * w j / ‖ξ‖^2 * ξ i = w j := by
      have hs : ∑ i, ξ i * ξ i = ‖ξ‖^2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => (sq (ξ i)).symm
      calc _ = (∑ i, ξ i * ξ i) * (w j / ‖ξ‖^2) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [hs]; field_simp
    simp only [os_shift, T, Matrix.add_apply, Matrix.of_apply, Fin.addCases_right, add_mul,
      Finset.sum_add_distrib, hsum, PiLp.sub_apply]
    ring
  have hbox (W : Mat (q+d) m) (w : E d) (hw : w ∈ Metric.closedBall (0 : E d) ‖ξ‖)
      (hW : W + T w ∈ matBox (q+d) m B) : W ∈ matBox (q+d) m (B+1) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    intro i j
    have h1 : |T w i j| ≤ 1 := by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simp [T]
      · simp only [T, Matrix.of_apply, Fin.addCases_right]
        rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖ξ‖^2),
          div_le_one (by positivity), sq]
        exact mul_le_mul (os_coord_le ξ i) ((os_coord_le w l).trans hw) (abs_nonneg _)
          (norm_nonneg _)
    have h2 := hW i j
    rw [Matrix.add_apply] at h2
    calc |W i j| = |(W i j + T w i j) - T w i j| := by rw [add_sub_cancel_right]
      _ ≤ |W i j + T w i j| + |T w i j| := abs_sub _ _
      _ ≤ _ := add_le_add h2 h1
  let I := ∫⁻ W in matBox (q+d) m B, h (os_shift W ξ) ∂matrixVolume (q+d) m
  have hcs : Continuous (fun W : Mat (q+d) m => os_shift W ξ) :=
    (os_continuous_shift q d m).comp (continuous_id.prodMk continuous_const)
  have hI (w : E d) (hw : w ∈ Metric.closedBall (0 : E d) ‖ξ‖) :
      I ≤ ∫⁻ W in matBox (q+d) m (B+1), h (os_shift W ξ - w) ∂matrixVolume (q+d) m := by
    unfold I
    rw [← lintegral_indicator (os_measurable_box _ _ _),
      ← lintegral_indicator (os_measurable_box _ _ _),
      ← lintegral_add_right_eq_self _ (T w)]
    refine lintegral_mono fun W => ?_
    by_cases hW : W + T w ∈ matBox (q+d) m B
    · rw [indicator_of_mem hW, indicator_of_mem (hbox W w hw hW), hT]
    · rw [indicator_of_notMem hW]
      exact bot_le
  have hvol : volume (Metric.closedBall (0 : E d) ‖ξ‖) = ENNReal.ofReal (‖ξ‖^d) * v := by
    rw [Measure.addHaar_closedBall _ _ hn.le, finrank_euclideanSpace_fin]
  have hmain : I * (ENNReal.ofReal (‖ξ‖^d) * v) ≤ D * ∫⁻ w, h w := by
    calc
      I * (ENNReal.ofReal (‖ξ‖^d) * v) = ∫⁻ _ in Metric.closedBall (0 : E d) ‖ξ‖, I := by
        rw [setLIntegral_const, hvol]
      _ ≤ ∫⁻ w in Metric.closedBall (0 : E d) ‖ξ‖, ∫⁻ W in matBox (q+d) m (B+1),
          h (os_shift W ξ - w) ∂matrixVolume (q+d) m :=
        setLIntegral_mono' Metric.isClosed_closedBall.measurableSet hI
      _ = ∫⁻ W in matBox (q+d) m (B+1), ∫⁻ w in Metric.closedBall (0 : E d) ‖ξ‖,
          h (os_shift W ξ - w) ∂volume ∂matrixVolume (q+d) m := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact hh.comp ((hcs.comp continuous_snd).sub continuous_fst).measurable
      _ ≤ ∫⁻ _ in matBox (q+d) m (B+1), (∫⁻ w, h w) ∂matrixVolume (q+d) m := by
        refine lintegral_mono fun W => (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
        exact lintegral_sub_left_eq_self h _
      _ = _ := by rw [setLIntegral_const, mul_comm]
  have hr0 : ENNReal.ofReal (‖ξ‖^d) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hr : ENNReal.ofReal (‖ξ‖^d) ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    I ≤ (D * ∫⁻ w, h w) / (ENNReal.ofReal (‖ξ‖^d) * v) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero hr0 hv0))
        (Or.inl (ENNReal.mul_ne_top hr hv))).mpr hmain
    _ = _ := by
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hr0) (Or.inl hr),
        ENNReal.ofReal_inv_of_pos (by positivity)]
      ring

/-- The spatial frequency of a frequency of the quotient. -/
private def os_point {q d m : ℕ} (W : Mat (q+d) m) (U : Ortho (q+d)) (ξ : E m) (η : E q) :
    E (q+d) :=
  orthIso U (glueMK q d (os_shift W ξ, η))

private lemma os_continuous_point {X : Type*} [TopologicalSpace X] {q d m : ℕ}
    {W : X → Mat (q+d) m} {U : X → Ortho (q+d)} {ξ : X → E m} {η : X → E q}
    (hW : Continuous W) (hU : Continuous U) (hξ : Continuous ξ) (hη : Continuous η) :
    Continuous (fun x => os_point (W x) (U x) (ξ x) (η x)) := by
  have h1 : Continuous (fun x => os_shift (W x) (ξ x)) :=
    (os_continuous_shift q d m).comp (hW.prodMk hξ)
  have h2 : Continuous (fun x => glueMK q d (os_shift (W x) (ξ x), η x)) :=
    (glueMK q d).continuous.comp (h1.prodMk hη)
  have h3 : Continuous (fun x => (U x, glueMK q d (os_shift (W x) (ξ x), η x))) :=
    hU.prodMk h2
  have h4 := (os_continuous_rot (q+d)).comp h3
  exact h4

private lemma os_near (q d m : ℕ) (B : ℝ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ ξ : E m, ξ ≠ 0 → ∀ g : E (q+d) → ℝ≥0∞, Measurable g → ∀ U : Ortho (q+d),
      ∫⁻ W in matBox (q+d) m B, ∫⁻ η : E q, g (os_point W U ξ η)
        ∂volume ∂matrixVolume (q+d) m ≤
        C * ENNReal.ofReal ((‖ξ‖^d)⁻¹) * ∫⁻ Y, g Y := by
  obtain ⟨C, hC, htr⟩ := os_translate q d m B
  obtain ⟨c, hc0, hc, hvol⟩ := os_glue_volume q d
  refine ⟨C * c⁻¹, ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr hc0), fun ξ hξ g hg U => ?_⟩
  have hgU : Measurable (fun Y => g (orthIso U Y)) :=
    hg.comp (orthIso U).continuous.measurable
  have hK : C * ENNReal.ofReal ((‖ξ‖^d)⁻¹) ≠ ∞ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  calc
    _ = ∫⁻ η : E q, ∫⁻ W in matBox (q+d) m B, g (os_point W U ξ η)
        ∂matrixVolume (q+d) m := by
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact hg.comp (os_continuous_point continuous_fst continuous_const continuous_const
        continuous_snd).measurable
    _ ≤ ∫⁻ η : E q, C * ENNReal.ofReal ((‖ξ‖^d)⁻¹) *
        ∫⁻ w : E d, g (orthIso U (glueMK q d (w,η))) := by
      refine lintegral_mono fun η => ?_
      exact htr ξ hξ (fun w => g (orthIso U (glueMK q d (w,η))))
        (hgU.comp ((glueMK q d).continuous.comp
          (continuous_id.prodMk continuous_const)).measurable)
    _ = C * ENNReal.ofReal ((‖ξ‖^d)⁻¹) * ∫⁻ η : E q, ∫⁻ w : E d,
        g (orthIso U (glueMK q d (w,η))) := lintegral_const_mul' _ _ hK
    _ = C * ENNReal.ofReal ((‖ξ‖^d)⁻¹) * (c⁻¹ * ∫⁻ Y, g Y) := by
      rw [← os_rot_volume U hg, hvol _ hgU, ← mul_assoc c⁻¹, ENNReal.inv_mul_cancel hc0 hc,
        one_mul]
    _ = _ := by ring

private lemma os_box_mul {k m : ℕ} {B : ℝ} (U : Ortho k) {A : Mat k m}
    (hA : A ∈ matBox k m B) : A * U.val ∈ matBox k m (k*B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _l : Fin k, B := by
        refine Finset.sum_le_sum fun l _ => ?_
        have h1 : |U.val l j| ≤ 1 := by
          simpa using entry_norm_bound_of_unitary U.2 l j
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hA i l)
    _ = _ := by simp

/-- Rotating the matrix box enlarges it by the number of columns. -/
private lemma os_box_rotate {k m : ℕ} {B : ℝ} (U : Ortho k) {F : Mat k m → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ A in matBox k m B, F (A * U.val) ∂matrixVolume k m ≤
      ∫⁻ W in matBox k m (k*B), F W ∂matrixVolume k m := by
  rw [← lintegral_indicator (os_measurable_box _ _ _),
    ← lintegral_indicator (os_measurable_box _ _ _),
    ← (matrix_rotation U).lintegral_comp (hF.indicator (os_measurable_box _ _ _))]
  refine lintegral_mono fun A => ?_
  by_cases hA : A ∈ matBox k m B
  · rw [indicator_of_mem hA, indicator_of_mem (os_box_mul U hA)]
  · rw [indicator_of_notMem hA]
    exact bot_le

/-- The average over frames and matrices at a fixed frequency of the output block. -/
private lemma os_fixed (q d m : ℕ) (hd : 1 ≤ d) (B : ℝ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ R : ℝ, 0 < R → ∀ (ξ : E m) (g : E (q+d) → ℝ≥0∞), Measurable g →
      ∫⁻ A in matBox (q+d) m B, ∫⁻ U : Ortho (q+d),
        ∫⁻ η in {η : E q | (R/2)^2 < ‖ξ‖^2 + ‖η‖^2}, g (os_point (A * U.val) U ξ η)
        ∂volume ∂frameLaw (q+d) ∂matrixVolume (q+d) m ≤
      C * ENNReal.ofReal ((R^d)⁻¹) * ∫⁻ Y, g Y := by
  let B' : ℝ := ((q+d : ℕ) : ℝ) * B
  obtain ⟨C₁, hC₁, hnear⟩ := os_near q d m B'
  obtain ⟨C₂, hC₂, hfar⟩ := os_far q d hd
  let V := matrixVolume (q+d) m (matBox (q+d) m B')
  have hV : V ≠ ∞ := os_box_finite _ _ _
  refine ⟨C₁ * ENNReal.ofReal (4^d) + V * C₂, ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hC₁ ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hV hC₂⟩,
    fun R hR ξ g hg => ?_⟩
  let T : Set (E q) := {η | (R/2)^2 < ‖ξ‖^2 + ‖η‖^2}
  have hmeas : Measurable (fun t : Mat (q+d) m × Ortho (q+d) =>
      ∫⁻ η in T, g (os_point t.1 t.2 ξ η)) := by
    have h : Measurable (fun t : (Mat (q+d) m × Ortho (q+d)) × E q =>
        g (os_point t.1.1 t.1.2 ξ t.2)) :=
      hg.comp (os_continuous_point continuous_fst.fst continuous_fst.snd continuous_const
        continuous_snd).measurable
    exact h.lintegral_prod_right'
  have hrot : Measurable (fun t : Mat (q+d) m × Ortho (q+d) => (t.1 * t.2.val, t.2)) :=
    ((continuous_fst.matrix_mul (continuous_subtypeVal.comp continuous_snd)).prodMk
      continuous_snd).measurable
  calc
    _ = ∫⁻ U : Ortho (q+d), ∫⁻ A in matBox (q+d) m B,
        ∫⁻ η in T, g (os_point (A * U.val) U ξ η)
        ∂volume ∂matrixVolume (q+d) m ∂frameLaw (q+d) :=
      lintegral_lintegral_swap (hmeas.comp hrot).aemeasurable
    _ ≤ ∫⁻ U : Ortho (q+d), ∫⁻ W in matBox (q+d) m B',
        ∫⁻ η in T, g (os_point W U ξ η)
        ∂volume ∂matrixVolume (q+d) m ∂frameLaw (q+d) :=
      lintegral_mono fun U => os_box_rotate U
        (hmeas.comp (measurable_id.prodMk measurable_const))
    _ ≤ _ := by
      rcases le_or_gt (R/4) ‖ξ‖ with h | h
      · have hn : 0 < ‖ξ‖ := (by positivity : (0:ℝ) < R/4).trans_le h
        calc
          _ ≤ ∫⁻ _ : Ortho (q+d), (C₁ * ENNReal.ofReal ((‖ξ‖^d)⁻¹) * ∫⁻ Y, g Y)
              ∂frameLaw (q+d) :=
            lintegral_mono fun U => (lintegral_mono fun W =>
              setLIntegral_le_lintegral _ _).trans (hnear ξ (norm_pos_iff.mp hn) g hg U)
          _ = C₁ * ENNReal.ofReal ((‖ξ‖^d)⁻¹) * ∫⁻ Y, g Y := by
            rw [lintegral_const, measure_univ, mul_one]
          _ ≤ C₁ * (ENNReal.ofReal (4^d) * ENNReal.ofReal ((R^d)⁻¹)) * ∫⁻ Y, g Y := by
            have hle : (‖ξ‖^d)⁻¹ ≤ 4^d * (R^d)⁻¹ := by
              rw [← inv_inv ((4:ℝ)^d), ← mul_inv]
              refine inv_anti₀ (by positivity) ?_
              rw [← inv_pow, ← mul_pow]
              exact pow_le_pow_left₀ (by positivity) (by linarith) d
            rw [← ENNReal.ofReal_mul (by positivity)]
            gcongr
          _ ≤ _ := by
            rw [← mul_assoc C₁]
            gcongr
            exact le_self_add
      · have hsub : T ⊆ {η : E q | R/4 < ‖η‖} := by
          intro η hη
          change (R/2)^2 < ‖ξ‖^2 + ‖η‖^2 at hη
          change R/4 < ‖η‖
          by_contra! hle
          have h1 : ‖ξ‖^2 ≤ (R/4)^2 := pow_le_pow_left₀ (norm_nonneg _) h.le 2
          have h2 : ‖η‖^2 ≤ (R/4)^2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          nlinarith
        calc
          _ = ∫⁻ W in matBox (q+d) m B', ∫⁻ U : Ortho (q+d),
              ∫⁻ η in T, g (os_point W U ξ η)
              ∂volume ∂frameLaw (q+d) ∂matrixVolume (q+d) m :=
            lintegral_lintegral_swap (hmeas.comp measurable_swap).aemeasurable
          _ ≤ ∫⁻ _ in matBox (q+d) m B', (C₂ * ENNReal.ofReal ((R^d)⁻¹) * ∫⁻ Y, g Y)
              ∂matrixVolume (q+d) m :=
            lintegral_mono fun W => (lintegral_mono fun U => lintegral_mono_set hsub).trans
              (hfar R hR g hg (os_shift W ξ))
          _ = V * C₂ * ENNReal.ofReal ((R^d)⁻¹) * ∫⁻ Y, g Y := by
            rw [setLIntegral_const]
            ring
          _ ≤ _ := by
            gcongr
            exact le_add_self

/-! The transform of the projected measure. -/

private lemma os_pairing {q d m : ℕ} (A : Mat (q+d) m) (U : Ortho (q+d)) (x : Z (q+d) m)
    (ξ : E m) (η : E q) :
    inner ℝ (glueMK m q (proj (Nat.le_add_right q d) A U x)) (glueMK m q (η,ξ)) =
      inner ℝ (glueMK m (q+d) x) (glueMK m (q+d) (os_point (A * U.val) U ξ η, ξ)) := by
  let v := (orthIso U).symm x.1
  have hv : x.1 = orthIso U v := ((orthIso U).apply_symm_apply x.1).symm
  have hA : Matrix.toEuclideanLin A x.1 = Matrix.toEuclideanLin (A * U.val) v := by
    rw [hv, Matrix.toLpLin_mul_same]
    rfl
  have h1 : inner ℝ x.1 (os_point (A * U.val) U ξ η) =
      inner ℝ v (glueMK q d (os_shift (A * U.val) ξ, η)) := by
    rw [hv, os_point, LinearIsometryEquiv.inner_map_map]
  rw [os_glue_inner, os_glue_inner]
  simp only [proj, PA]
  rw [h1, hA, inner_add_left, inner_sub_left]
  have h2 : inner ℝ (Matrix.toEuclideanLin (A * U.val) v) ξ =
      inner ℝ (Matrix.toEuclideanLin (freeColumns (Nat.le_add_right q d) A U)
        (coords (Nat.le_add_right q d) U x.1)) ξ +
      ∑ j : Fin d, v (Fin.natAdd q j) * ∑ i, (A * U.val) i (Fin.natAdd q j) * ξ i := by
    have h3 (i : Fin m) : (Matrix.toEuclideanLin (A * U.val) v) i =
        (Matrix.toEuclideanLin (freeColumns (Nat.le_add_right q d) A U)
          (coords (Nat.le_add_right q d) U x.1)) i +
        ∑ j : Fin d, (A * U.val) i (Fin.natAdd q j) * v (Fin.natAdd q j) := by
      change ∑ j, (A * U.val) i j * v j = _
      rw [Fin.sum_univ_add]
      rfl
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, h3, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h4 : inner ℝ v (glueMK q d (os_shift (A * U.val) ξ, η)) =
      inner ℝ (coords (Nat.le_add_right q d) U x.1) η -
      ∑ j : Fin d, v (Fin.natAdd q j) * ∑ i, (A * U.val) i (Fin.natAdd q j) * ξ i := by
    have h5 : glueMK q d ((glueMK q d).symm v) = v := (glueMK q d).apply_symm_apply v
    rw [← h5, os_glue_inner, h5, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (-∑ i, (A * U.val) i (Fin.natAdd q j) * ξ i) * v (Fin.natAdd q j) = _
    ring
  rw [h2, h4]
  ring

private lemma os_transform {q d m : ℕ} (μ : Measure (Z (q+d) m)) (A : Mat (q+d) m)
    (U : Ortho (q+d)) (ξ : E m) (η : E q) :
    magnitude ((μ.map (proj (Nat.le_add_right q d) A U)).map (glueMK m q)) (glueMK m q (η,ξ)) =
      magnitude (μ.map (glueMK m (q+d)))
        (glueMK m (q+d) (os_point (A * U.val) U ξ η, ξ)) := by
  have h1 : Measurable (glueMK m q) := (glueMK m q).continuous.measurable
  have h2 : Measurable (glueMK m (q+d)) := (glueMK m (q+d)).continuous.measurable
  have hp : Measurable (proj (Nat.le_add_right q d) A U) := (continuous_proj _ A U).measurable
  have hc {n : ℕ} (t : E n) : Continuous (fun x : E n => Complex.exp (↑(inner ℝ x t) *
      Complex.I)) := by fun_prop
  unfold magnitude
  rw [charFun_apply, charFun_apply, Measure.map_map h1 hp,
    integral_map (h1.comp hp).aemeasurable (hc _).aestronglyMeasurable,
    integral_map h2.aemeasurable (hc _).aestronglyMeasurable]
  simp only [Function.comp_apply, real_inner_smul_right, os_pairing]

/-! Norms and shells. -/

private lemma os_point_norm {q d m : ℕ} (W : Mat (q+d) m) (U : Ortho (q+d)) (ξ : E m)
    (η : E q) : ‖glueMK m (q+d) (os_point W U ξ η, ξ)‖^2 =
      ‖ξ‖^2 + ‖η‖^2 + ‖os_shift W ξ‖^2 := by
  rw [os_glue_norm, os_point, LinearIsometryEquiv.norm_map, os_glue_norm, add_assoc]

private lemma os_shift_norm {q d m : ℕ} {B : ℝ} {W : Mat (q+d) m}
    (hW : W ∈ matBox (q+d) m B) (ξ : E m) :
    ‖os_shift W ξ‖^2 ≤ d * (m*B)^2 * ‖ξ‖^2 := by
  have h (j : Fin d) : (os_shift W ξ j)^2 ≤ (m*B)^2 * ‖ξ‖^2 := by
    have h1 : |os_shift W ξ j| ≤ m*B*‖ξ‖ := by
      change |-∑ i, W i (Fin.natAdd q j) * ξ i| ≤ _
      rw [abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _i : Fin m, B * ‖ξ‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hW i _) (os_coord_le ξ i) (abs_nonneg _)
              ((abs_nonneg _).trans (hW i (Fin.natAdd q j)))
        _ = _ := by simp [mul_assoc]
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum fun j _ => h j).trans (le_of_eq ?_)
  simp [mul_assoc]

private lemma os_measurable_shell (m i : ℕ) : MeasurableSet (shell m i) :=
  (measurableSet_le measurable_id.norm measurable_const).inter
    ((MeasurableSet.const _).union (measurableSet_lt measurable_const measurable_id.norm))

private lemma os_measurable_magnitude {n : ℕ} (μ : Measure (E n)) [IsFiniteMeasure μ] :
    Measurable (magnitude μ) := by
  have hc : Continuous (charFun μ) := continuous_charFun
  have hs : Continuous (fun ξ : E n => (2 * Real.pi) • ξ) := by fun_prop
  exact (hc.comp hs).norm.measurable.ennreal_ofReal

/-- The squared transform on an annulus of ratio 2^(a+1). -/
private def os_weight {n : ℕ} (μ : Measure (E n)) (i a : ℕ) : E n → ℝ≥0∞ :=
  {ζ : E n | 2^i/2 < ‖ζ‖ ∧ ‖ζ‖ ≤ 2^a*2^i}.indicator (fun ζ => (magnitude μ ζ)^2)

private lemma os_measurable_weight {n : ℕ} (μ : Measure (E n)) [IsFiniteMeasure μ] (i a : ℕ) :
    Measurable (os_weight μ i a) := by
  refine ((os_measurable_magnitude μ).pow_const 2).indicator ?_
  exact (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- An annulus of bounded ratio is covered by a bounded number of shells. -/
private lemma os_annulus {n : ℕ} (μ : Measure (E n)) [IsFiniteMeasure μ] {i : ℕ} (hi : 1 ≤ i)
    (a : ℕ) :
    ∫⁻ ζ, os_weight μ i a ζ ≤ ∑ j ∈ Finset.range (a+1), freqSquare μ (i+j) := by
  have hm := (os_measurable_magnitude μ).pow_const 2
  calc
    _ ≤ ∫⁻ ζ, ∑ j ∈ Finset.range (a+1), (shell n (i+j)).indicator
        (fun ζ => (magnitude μ ζ)^2) ζ := by
      refine lintegral_mono fun ζ => ?_
      unfold os_weight
      by_cases hζ : ζ ∈ {ζ : E n | 2^i/2 < ‖ζ‖ ∧ ‖ζ‖ ≤ 2^a*2^i}
      · rw [indicator_of_mem hζ]
        have hex : ∃ j : ℕ, ‖ζ‖ ≤ (2:ℝ)^(i+j) := ⟨a, by rw [pow_add, mul_comm]; exact hζ.2⟩
        have hle : Nat.find hex ≤ a :=
          Nat.find_min' hex (by rw [pow_add, mul_comm]; exact hζ.2)
        have hmem : ζ ∈ shell n (i + Nat.find hex) := by
          refine ⟨Nat.find_spec hex, Or.inr ?_⟩
          rcases h : Nat.find hex with _ | j
          · have h2 : (2:ℝ)^i/2 = 2^(i+0-1) := by
              obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hi
              rw [Nat.add_zero, Nat.add_sub_cancel, pow_succ, mul_div_cancel_right₀ _ two_ne_zero]
            exact h2 ▸ hζ.1
          · exact lt_of_not_ge (Nat.find_min hex (by omega : j < Nat.find hex))
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum
          (f := fun j => (shell n (i+j)).indicator (fun ζ => (magnitude μ ζ)^2) ζ)
          (fun _ _ => bot_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
        rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hζ]
        exact bot_le
    _ = _ := by
      rw [lintegral_finsetSum _ fun j _ => hm.indicator (os_measurable_shell n (i+j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lintegral_indicator (os_measurable_shell n (i+j))]
      rfl

/-! The measure on the glued space. -/

private lemma os_ball_map {k m : ℕ} {μ : Measure (Z k m)} {u M : ℝ}
    (h : AllScaleBallBound μ u M) : AllScaleBallBound (μ.map (glueMK m k)) u M := by
  intro t ht ht1 ζ
  rw [Measure.map_apply (glueMK m k).continuous.measurable
    Metric.isClosed_closedBall.measurableSet]
  refine (measure_mono fun x hx => ?_).trans (h t ht ht1 ((glueMK m k).symm ζ))
  rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (os_le_glue m k _).trans ?_
  rwa [map_sub, ContinuousLinearEquiv.apply_symm_apply]

/-- A ball exponent above the dimension forces the zero measure. -/
private lemma os_null {n : ℕ} {μ : Measure (E n)} [IsFiniteMeasure μ] {u M : ℝ}
    (hu : (n:ℝ) < u) (hg : AllScaleBallBound μ u M) : μ = 0 := by
  have hball (r : ℕ) : μ (Metric.closedBall (0 : E n) r) = 0 := by
    let K := Metric.closedBall (0 : E n) r
    let K' := Metric.closedBall (0 : E n) (r+1)
    let v : ℝ≥0∞ := volume (Metric.ball (0 : E n) 1)
    have hv0 : v ≠ 0 := (Metric.measure_ball_pos _ _ zero_lt_one).ne'
    have hK' : volume K' ≠ ∞ := measure_closedBall_lt_top.ne
    have hkey (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
        μ K * v ≤ ENNReal.ofReal (M * t^(u-n)) * volume K' := by
      have hS : MeasurableSet {p : E n × E n | dist p.2 p.1 ≤ t} :=
        measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
      let φ : E n → E n → ℝ≥0∞ := fun x z =>
        {p : E n × E n | dist p.2 p.1 ≤ t}.indicator (fun _ => 1) (x,z)
      have hφ : Measurable (Function.uncurry φ) := measurable_const.indicator hS
      have h1 : μ K * (ENNReal.ofReal (t^n) * v) ≤ ENNReal.ofReal (M * t^u) * volume K' := by
        calc
          _ = ∫⁻ x in K, volume (Metric.closedBall x t) ∂μ := by
            simp only [Measure.addHaar_closedBall _ _ ht.1.le, finrank_euclideanSpace_fin]
            rw [setLIntegral_const, mul_comm]
          _ = ∫⁻ x in K, (∫⁻ z, φ x z) ∂μ := by
            refine lintegral_congr fun x => ?_
            rw [← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
            rfl
          _ = ∫⁻ z, (∫⁻ x in K, φ x z ∂μ) := lintegral_lintegral_swap hφ.aemeasurable
          _ ≤ ∫⁻ z, K'.indicator (fun _ => ENNReal.ofReal (M * t^u)) z := by
            refine lintegral_mono fun z => ?_
            have he : ∫⁻ x in K, φ x z ∂μ =
                μ (Metric.closedBall z t ∩ K) := by
              rw [← Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
                ← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
              refine lintegral_congr fun x => ?_
              simp only [φ]
              by_cases hx : dist z x ≤ t
              · rw [indicator_of_mem (show (x,z) ∈ {p : E n × E n | dist p.2 p.1 ≤ t} from hx),
                  indicator_of_mem (show x ∈ Metric.closedBall z t by
                    rwa [Metric.mem_closedBall, dist_comm])]
                rfl
              · rw [indicator_of_notMem
                    (show (x,z) ∉ {p : E n × E n | dist p.2 p.1 ≤ t} from hx),
                  indicator_of_notMem (show x ∉ Metric.closedBall z t by
                    rwa [Metric.mem_closedBall, dist_comm])]
            rw [he]
            by_cases hz : z ∈ K'
            · rw [indicator_of_mem hz]
              exact (measure_mono inter_subset_left).trans (hg t ht.1 ht.2 z)
            · have hempty : Metric.closedBall z t ∩ K = ∅ := by
                refine eq_empty_of_forall_notMem fun x hx => hz ?_
                have h1 := Metric.mem_closedBall.mp hx.1
                have h2 := Metric.mem_closedBall.mp hx.2
                rw [Metric.mem_closedBall]
                have h3 := dist_triangle z x 0
                rw [dist_comm z x] at h3
                linarith [ht.2]
              rw [hempty, measure_empty]
              exact bot_le
          _ = _ := lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
      have ht0 : ENNReal.ofReal (t^n) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos ht.1 n)).ne'
      have hrw : M * t^u = t^n * (M * t^(u-n)) := by
        rw [Real.rpow_sub ht.1, Real.rpow_natCast]
        have := (pow_pos ht.1 n).ne'
        field_simp
      rw [hrw, ENNReal.ofReal_mul (pow_pos ht.1 n).le, mul_left_comm, mul_assoc] at h1
      exact (ENNReal.mul_le_mul_iff_right ht0 ENNReal.ofReal_ne_top).mp h1
    have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (M * t^(u-n)) * volume K')
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t^(u-n)) (𝓝 0) (𝓝 0) := by
        have h := (Real.continuous_rpow_const (sub_pos.mpr hu).le).tendsto (0:ℝ)
        rwa [Real.zero_rpow (sub_pos.mpr hu).ne'] at h
      have h2 := ENNReal.Tendsto.mul_const (b := volume K')
        (ENNReal.tendsto_ofReal ((h1.const_mul M).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))) (Or.inr hK')
      simpa using h2
    have hz : μ K * v ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht using hkey t ht
    exact (mul_eq_zero.mp (le_antisymm hz bot_le)).resolve_right hv0
  rw [← Measure.measure_univ_eq_zero, ← Metric.iUnion_closedBall_nat (0 : E n)]
  exact measure_iUnion_null hball

/-- The integrand after passing to the spatial frequency. -/
private def os_integrand {q d m : ℕ} (μ : Measure (E (m+(q+d)))) (i a : ℕ) (A : Mat (q+d) m)
    (U : Ortho (q+d)) (ξ : E m) (η : E q) : ℝ≥0∞ :=
  {p : E m × E q | (2^i/2)^2 < ‖p.1‖^2 + ‖p.2‖^2}.indicator
    (fun p => os_weight μ i a (glueMK m (q+d) (os_point (A * U.val) U p.1 p.2, p.1))) (ξ,η)

private lemma os_measurable_integrand {q d m : ℕ} (μ : Measure (E (m+(q+d))))
    [IsFiniteMeasure μ] (i a : ℕ) :
    Measurable (fun t : ((Mat (q+d) m × Ortho (q+d)) × E m) × E q =>
      os_integrand μ i a t.1.1.1 t.1.1.2 t.1.2 t.2) := by
  have h0 : Continuous (fun t : ((Mat (q+d) m × Ortho (q+d)) × E m) × E q =>
      os_point (t.1.1.1 * t.1.1.2.val) t.1.1.2 t.1.2 t.2) :=
    os_continuous_point (continuous_fst.fst.fst.matrix_mul
      (continuous_subtypeVal.comp continuous_fst.fst.snd)) continuous_fst.fst.snd
      continuous_fst.snd continuous_snd
  have h1 := (os_measurable_weight μ i a).comp ((glueMK m (q+d)).continuous.comp
    (h0.prodMk continuous_fst.snd)).measurable
  have h2 : MeasurableSet {t : ((Mat (q+d) m × Ortho (q+d)) × E m) × E q |
      (2^i/2)^2 < ‖t.1.2‖^2 + ‖t.2‖^2} :=
    measurableSet_lt measurable_const
      ((measurable_fst.snd.norm.pow_const 2).add (measurable_snd.norm.pow_const 2))
  exact h1.indicator h2

/-- On a shell the transform of the projection is the transform at the spatial frequency,
which lies in an annulus of bounded ratio. -/
private lemma os_level {q d m : ℕ} (μ : Measure (Z (q+d) m)) {B' : ℝ} {i a : ℕ} (hi : 1 ≤ i)
    (ha : 1 + d*(m*B')^2 < 2^a) {A : Mat (q+d) m} {U : Ortho (q+d)}
    (hW : A * U.val ∈ matBox (q+d) m B') (ξ : E m) (η : E q) :
    (shell (m+q) i).indicator (fun θ => (magnitude
      ((μ.map (proj (Nat.le_add_right q d) A U)).map (glueMK m q)) θ)^2) (glueMK m q (η,ξ)) ≤
      os_integrand (μ.map (glueMK m (q+d))) i a A U ξ η := by
  let R : ℝ := 2^i
  have hR : 0 < R := by unfold R; positivity
  by_cases hs : glueMK m q (η,ξ) ∈ shell (m+q) i
  · rw [indicator_of_mem hs, os_transform]
    have hn := os_glue_norm m q (η,ξ)
    have hlo : R/2 < ‖glueMK m q (η,ξ)‖ := by
      have h2 := hs.2.resolve_left (by omega)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [Nat.add_sub_cancel] at h2
      unfold R
      rwa [pow_succ, mul_div_cancel_right₀ _ two_ne_zero]
    have h1 : (R/2)^2 < ‖ξ‖^2 + ‖η‖^2 := by
      rw [← hn]
      exact pow_lt_pow_left₀ hlo (by positivity) two_ne_zero
    have h2 : ‖ξ‖^2 + ‖η‖^2 ≤ R^2 := by
      rw [← hn]
      exact pow_le_pow_left₀ (norm_nonneg _) hs.1 2
    have hz := os_point_norm (A * U.val) U ξ η
    have hsh := os_shift_norm hW ξ
    have hmem : glueMK m (q+d) (os_point (A * U.val) U ξ η, ξ) ∈
        {ζ : E (m+(q+d)) | 2^i/2 < ‖ζ‖ ∧ ‖ζ‖ ≤ 2^a*2^i} := by
      constructor
      · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (h1.trans_le ?_)
        rw [hz]
        exact le_add_of_nonneg_right (by positivity)
      · refine le_of_sq_le_sq ?_ (by positivity)
        rw [hz, mul_pow]
        have hc : 0 ≤ d*(m*B')^2 := by positivity
        have hp : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
        have hp2 : 1 + d*(m*B')^2 ≤ ((2:ℝ)^a)^2 := by nlinarith
        calc _ ≤ (‖ξ‖^2 + ‖η‖^2) + d*(m*B')^2 * (‖ξ‖^2 + ‖η‖^2) :=
              add_le_add le_rfl (hsh.trans (mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_right (by positivity)) hc))
          _ = (1 + d*(m*B')^2) * (‖ξ‖^2 + ‖η‖^2) := by ring
          _ ≤ _ := mul_le_mul hp2 h2 (by positivity) (by positivity)
    unfold os_integrand
    rw [indicator_of_mem (show (ξ,η) ∈ {p : E m × E q | (2^i/2)^2 < ‖p.1‖^2 + ‖p.2‖^2} from h1)]
    unfold os_weight
    rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hs]
    exact bot_le

/-- Interchanging the frequency with the matrix and the frame. -/
private lemma os_swap {q d m : ℕ} (B : ℝ) {J : Mat (q+d) m → Ortho (q+d) → E m → ℝ≥0∞}
    (hJ : Measurable (fun t : (Mat (q+d) m × Ortho (q+d)) × E m => J t.1.1 t.1.2 t.2)) :
    ∫⁻ A in matBox (q+d) m B, ∫⁻ U, ∫⁻ ξ, J A U ξ ∂volume ∂frameLaw (q+d)
        ∂matrixVolume (q+d) m =
      ∫⁻ ξ, ∫⁻ A in matBox (q+d) m B, ∫⁻ U, J A U ξ ∂frameLaw (q+d)
        ∂matrixVolume (q+d) m := by
  calc
    _ = ∫⁻ A in matBox (q+d) m B, ∫⁻ ξ, ∫⁻ U, J A U ξ ∂frameLaw (q+d) ∂volume
        ∂matrixVolume (q+d) m := by
      refine lintegral_congr fun A => lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact hJ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    _ = _ := by
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      have h1 : Measurable (fun t : (Mat (q+d) m × E m) × Ortho (q+d) =>
          J t.1.1 t.2 t.1.2) :=
        hJ.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
      exact h1.lintegral_prod_right'

/-- The averaged Fourier square is at most an integral over an annulus in the spatial
frequencies, with the gain of the d averaged coordinates. -/
private lemma os_reduce (q d m : ℕ) (hd : 1 ≤ d) (B : ℝ) :
    ∃ (K : ℝ≥0∞) (a : ℕ), K ≠ ∞ ∧ ∀ (μ : Measure (Z (q+d) m)) [IsFiniteMeasure μ] (i : ℕ),
      1 ≤ i →
      ∫⁻ A, ∫⁻ U, freqSquare ((μ.map (proj (Nat.le_add_right q d) A U)).map (glueMK m q)) i
        ∂frameLaw (q+d) ∂matrixLaw (q+d) m B ≤
      K * ENNReal.ofReal (((2^i)^d)⁻¹) *
        ∫⁻ ζ, os_weight (μ.map (glueMK m (q+d))) i a ζ := by
  obtain ⟨c₁, -, hc₁, hvol₁⟩ := os_glue_volume m q
  obtain ⟨c₂, hc₂0, hc₂, hvol₂⟩ := os_glue_volume m (q+d)
  obtain ⟨C, hC, hfix⟩ := os_fixed q d m hd B
  let B' : ℝ := ((q+d : ℕ) : ℝ) * B
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (1 + d*(m*B')^2) (show (1:ℝ) < 2 by norm_num)
  refine ⟨c₁ * C * c₂⁻¹, a, ENNReal.mul_ne_top (ENNReal.mul_ne_top hc₁ hC)
    (ENNReal.inv_ne_top.mpr hc₂0), fun μ _ i hi => ?_⟩
  let μ' := μ.map (glueMK m (q+d))
  have hfin : IsFiniteMeasure μ' := inferInstanceAs (IsFiniteMeasure (μ.map _))
  let J (A : Mat (q+d) m) (U : Ortho (q+d)) (ξ : E m) : ℝ≥0∞ :=
    ∫⁻ η, os_integrand μ' i a A U ξ η
  have hJ : Measurable (fun t : (Mat (q+d) m × Ortho (q+d)) × E m => J t.1.1 t.1.2 t.2) :=
    (os_measurable_integrand μ' i a).lintegral_prod_right'
  have hfreq (A : Mat (q+d) m) (hA : A ∈ matBox (q+d) m B) (U : Ortho (q+d)) :
      freqSquare ((μ.map (proj (Nat.le_add_right q d) A U)).map (glueMK m q)) i ≤
        c₁ * ∫⁻ ξ, J A U ξ := by
    let ν := (μ.map (proj (Nat.le_add_right q d) A U)).map (glueMK m q)
    have hν : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((μ.map _).map _))
    change ∫⁻ θ in shell (m+q) i, (magnitude ν θ)^2 ≤ _
    rw [← lintegral_indicator (os_measurable_shell _ _),
      hvol₁ _ (((os_measurable_magnitude ν).pow_const 2).indicator (os_measurable_shell _ _))]
    exact mul_le_mul_right (lintegral_mono fun ξ => lintegral_mono fun η =>
      os_level μ hi ha (os_box_mul U hA) ξ η) _
  have hfixξ (ξ : E m) : ∫⁻ A in matBox (q+d) m B, ∫⁻ U, J A U ξ ∂frameLaw (q+d)
      ∂matrixVolume (q+d) m ≤ C * ENNReal.ofReal (((2^i)^d)⁻¹) *
        ∫⁻ Y, os_weight μ' i a (glueMK m (q+d) (Y,ξ)) := by
    have hT : MeasurableSet {η : E q | ((2:ℝ)^i/2)^2 < ‖ξ‖^2 + ‖η‖^2} :=
      measurableSet_lt measurable_const (measurable_const.add (measurable_norm.pow_const 2))
    refine le_trans (le_of_eq ?_) (hfix (2^i) (by positivity) ξ
      (fun Y => os_weight μ' i a (glueMK m (q+d) (Y,ξ)))
      ((os_measurable_weight μ' i a).comp ((glueMK m (q+d)).continuous.comp
        (continuous_id.prodMk continuous_const)).measurable))
    refine lintegral_congr fun A => lintegral_congr fun U => ?_
    rw [← lintegral_indicator hT]
    rfl
  calc
    _ ≤ ∫⁻ A in matBox (q+d) m B, ∫⁻ U, c₁ * ∫⁻ ξ, J A U ξ ∂volume ∂frameLaw (q+d)
        ∂matrixVolume (q+d) m :=
      setLIntegral_mono' (os_measurable_box _ _ _) fun A hA => lintegral_mono fun U => hfreq A hA U
    _ = c₁ * ∫⁻ A in matBox (q+d) m B, ∫⁻ U, ∫⁻ ξ, J A U ξ ∂volume ∂frameLaw (q+d)
        ∂matrixVolume (q+d) m := by
      simp only [lintegral_const_mul' _ _ hc₁]
    _ = c₁ * ∫⁻ ξ, ∫⁻ A in matBox (q+d) m B, ∫⁻ U, J A U ξ ∂frameLaw (q+d)
        ∂matrixVolume (q+d) m := by rw [os_swap B hJ]
    _ ≤ c₁ * ∫⁻ ξ, C * ENNReal.ofReal (((2^i)^d)⁻¹) *
        ∫⁻ Y, os_weight μ' i a (glueMK m (q+d) (Y,ξ)) :=
      mul_le_mul_right (lintegral_mono hfixξ) _
    _ = _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top),
        hvol₂ _ (os_measurable_weight μ' i a)]
      calc _ = c₁ * C * ENNReal.ofReal (((2^i)^d)⁻¹) *
            (∫⁻ ξ, ∫⁻ Y, os_weight μ' i a (glueMK m (q+d) (Y,ξ))) * (c₂⁻¹ * c₂) := by
              rw [ENNReal.inv_mul_cancel hc₂0 hc₂, mul_one]; ring
        _ = _ := by ring

/-- The bound at the positive levels, for a ball exponent at most the dimension. -/
private lemma os_high (q d m : ℕ) (hd : 1 ≤ d) (g B M : ℝ) (hgk : g ≤ ((q+d : ℕ) : ℝ))
    (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure (Z (q+d) m), μ univ ≤ ENNReal.ofReal M →
      AllScaleBallBound μ ((m:ℝ)+g) M → ∀ i : ℕ, 1 ≤ i →
      ∫⁻ A, ∫⁻ U, freqSquare ((μ.map (proj (Nat.le_add_right q d) A U)).map (glueMK m q)) i
        ∂frameLaw (q+d) ∂matrixLaw (q+d) m B ≤ ENNReal.ofReal (C*side i^(g-q)) := by
  obtain ⟨K, a, hK, hred⟩ := os_reduce q d m hd B
  let h : ℝ := ((q+d : ℕ) : ℝ) - g
  have hh : 0 ≤ h := sub_nonneg.mpr hgk
  obtain ⟨D, hD, hout⟩ := out_square (m+(q+d)) h M hh hM
  let S : ℝ := ∑ j ∈ Finset.range (a+1), side j^(-h)
  have hS : 0 < S := Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (side_pos j) _) (by simp)
  refine ⟨(K.toReal + 1) * (D * S), by positivity, fun μ hμ hball i hi => ?_⟩
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩
  let μ' := μ.map (glueMK m (q+d))
  have hfin : IsFiniteMeasure μ' := inferInstanceAs (IsFiniteMeasure (μ.map _))
  have hμ' : μ' univ ≤ ENNReal.ofReal M := by
    unfold μ'
    rwa [Measure.map_apply (glueMK m (q+d)).continuous.measurable MeasurableSet.univ,
      preimage_univ]
  have hball' : AllScaleBallBound μ' (((m+(q+d) : ℕ):ℝ) - h) M := by
    have he : ((m+(q+d) : ℕ):ℝ) - h = (m:ℝ)+g := by unfold h; push_cast; ring
    rw [he]
    exact os_ball_map hball
  have hsum : ∑ j ∈ Finset.range (a+1), freqSquare μ' (i+j) ≤
      ENNReal.ofReal (D * S * side i^(-h)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (a+1), ENNReal.ofReal (D * side (i+j)^(-h)) :=
        Finset.sum_le_sum fun j _ => hout μ' hμ' hball' (i+j)
      _ = ENNReal.ofReal (∑ j ∈ Finset.range (a+1), D * side (i+j)^(-h)) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ =>
          mul_nonneg hD.le (Real.rpow_nonneg (side_pos _).le _)).symm
      _ = _ := by
        congr 1
        unfold S
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hij : side (i+j) = side i * side j := by
          unfold side
          rw [← zpow_add₀ two_ne_zero]
          congr 1
          push_cast
          ring
        rw [hij, Real.mul_rpow (side_pos i).le (side_pos j).le]
        ring
  have hRi : (((2:ℝ)^i)^d)⁻¹ = side i^(d:ℝ) := by
    unfold side
    rw [zpow_neg, zpow_natCast, Real.rpow_natCast, inv_pow]
  have hK1 : K ≤ ENNReal.ofReal (K.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hK]
    exact le_self_add
  have hint : ∫⁻ ζ, os_weight μ' i a ζ ≤ ENNReal.ofReal (D * S * side i^(-h)) :=
    (os_annulus μ' hi a).trans hsum
  have hi0 := side_pos i
  calc
    _ ≤ K * ENNReal.ofReal (((2^i)^d)⁻¹) * ∫⁻ ζ, os_weight μ' i a ζ := hred μ i hi
    _ ≤ ENNReal.ofReal (K.toReal + 1) * ENNReal.ofReal (((2^i)^d)⁻¹) *
        ENNReal.ofReal (D * S * side i^(-h)) :=
      mul_le_mul' (mul_le_mul' hK1 le_rfl) hint
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hRi]
      congr 1
      have hr : side i^(d:ℝ) * side i^(-h) = side i^(g-q) := by
        rw [← Real.rpow_add hi0]
        congr 1
        unfold h
        push_cast
        ring
      rw [← hr]
      ring

/-- Averaging over frames and matrices, the projection to m+q dimensions of a measure with
ball exponent m+g has Fourier square of order side^(g-q) on each annulus. -/
theorem quotient_square (k m q : ℕ) (hm : 1 ≤ m) (hq : q < k) (g B M : ℝ) (hg : (q:ℝ) < g)
    (hB : 0 < B) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure (Z k m), μ univ ≤ ENNReal.ofReal M →
      AllScaleBallBound μ ((m:ℝ)+g) M → ∀ i : ℕ,
      ∫⁻ A, ∫⁻ U, freqSquare ((μ.map (proj hq.le A U)).map (glueMK m q)) i ∂frameLaw k
        ∂matrixLaw k m B ≤ ENNReal.ofReal (C*side i^(g-q)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq.le
  have hd : 1 ≤ d := by omega
  rcases lt_or_ge (((q+d : ℕ)):ℝ) g with hgk | hgk
  · refine ⟨1, one_pos, fun μ hμ hball i => ?_⟩
    have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩
    have hz : μ.map (glueMK m (q+d)) = 0 :=
      os_null (u := (m:ℝ)+g) (by push_cast at hgk ⊢; linarith) (os_ball_map hball)
    have hμ0 : μ = 0 :=
      (Measure.map_eq_zero_iff (glueMK m (q+d)).continuous.measurable.aemeasurable).mp hz
    simp [hμ0, freqSquare, magnitude]
  · obtain ⟨C, hC, hhigh⟩ := os_high q d m hd g B M hgk hM
    obtain ⟨D, hD, hlow⟩ := low_square (m+q)
    let V := matrixVolume (q+d) m (matBox (q+d) m B)
    have hV : V ≠ ∞ := os_box_finite _ _ _
    refine ⟨C + D * M^2 * V.toReal, by positivity, fun μ hμ hball i => ?_⟩
    have hs : 0 ≤ side i^(g-q) := Real.rpow_nonneg (side_pos i).le _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩
      have hside : side 0^(g-q) = 1 := by simp [side]
      have hb (A : Mat (q+d) m) (U : Ortho (q+d)) :
          freqSquare ((μ.map (proj hq.le A U)).map (glueMK m q)) 0 ≤
            ENNReal.ofReal (D * M^2) := by
        have h1 : Measurable (glueMK m q) := (glueMK m q).continuous.measurable
        have h2 : Measurable (proj hq.le A U) := (continuous_proj _ A U).measurable
        refine (hlow _).trans ?_
        rw [Measure.map_apply h1 MeasurableSet.univ, preimage_univ,
          Measure.map_apply h2 MeasurableSet.univ, preimage_univ, ENNReal.ofReal_mul hD.le,
          ENNReal.ofReal_pow hM.le]
        gcongr
      calc
        _ ≤ ∫⁻ _, ∫⁻ _, ENNReal.ofReal (D * M^2) ∂frameLaw (q+d) ∂matrixLaw (q+d) m B :=
          lintegral_mono fun A => lintegral_mono fun U => hb A U
        _ = ENNReal.ofReal (D * M^2) * V := by
          rw [lintegral_const, lintegral_const, measure_univ (μ := frameLaw (q+d)), mul_one,
            matrixLaw, Measure.restrict_apply_univ]
        _ = ENNReal.ofReal (D * M^2 * V.toReal) := by
          rw [ENNReal.ofReal_mul (p := D * M^2) (by positivity), ENNReal.ofReal_toReal hV]
        _ ≤ _ := by
          rw [hside, mul_one]
          exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hC.le)
    · refine (hhigh μ hμ hball i hi).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs

end NullSections
