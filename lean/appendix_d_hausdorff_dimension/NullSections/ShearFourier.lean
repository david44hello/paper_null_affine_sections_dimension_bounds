-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.HighDifference
public import NullSections.MatrixShift
public import NullSections.LineEnergy

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.ShearFourier

/-! ### Singular annular averaging in graph flags

Uniform Fourier bounds for the middle projection.

At frequency scale `1/t` we take differences with matrix steps in the ball
of radius `r/N`, where `r = t^(1+λ)`. All translated points are then in the
ball of radius `r`. Counting its possible centers costs the given ball bound
at exactly `r`, uniformly in the direction law.
-/

variable {m q : ℕ}

section Averaging

-- The entrywise norm induces the product topology on matrices.
private local instance shearBorel {k d : ℕ} :
    @BorelSpace (Mat k d) (inferInstance : EMetricSpace (Mat k d)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin d → Fin k → ℝ))

private local instance shearHaar {k d : ℕ} :
    @Measure.IsAddHaarMeasure (Mat k d)
      (inferInstance : NormedAddCommGroup (Mat k d)).toAddCommGroup.toAddGroup
      (inferInstance : EMetricSpace (Mat k d)).toUniformSpace.toTopologicalSpace
      inferInstance (matrixVolume k d) :=
  matrixVolume_isAddHaarMeasure k d

/-- Localized change of variables for a single shift, as in MatrixShift. -/
private theorem shift_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ] {a δ r : ℝ} (ha : 1 ≤ a)
    (hr : a * δ ≤ r) (x : X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ h in Metric.closedBall 0 δ, f (x + a • h) ∂μ) ≤
      ∫⁻ y in Metric.closedBall x r, f y ∂μ := by
  let g := (Metric.closedBall x r).indicator f
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hg : Measurable g := hf.indicator measurableSet_closedBall
  have ht : Measurable (fun y ↦ g (x + y)) := hg.comp (measurable_const.add measurable_id)
  calc
    _ = ∫⁻ h in Metric.closedBall 0 δ, g (x + a • h) ∂μ := by
      refine setLIntegral_congr_fun measurableSet_closedBall fun h hh ↦ ?_
      have hmem : x + a • h ∈ Metric.closedBall x r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ha0.le]
        rw [Metric.mem_closedBall, dist_zero_right] at hh
        exact (mul_le_mul_of_nonneg_left hh ha0.le).trans hr
      exact (Set.indicator_of_mem hmem f).symm
    _ ≤ ∫⁻ h, g (x + a • h) ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ y, g y ∂μ := by
      rw [← lintegral_map ht (measurable_const_smul a), Measure.map_addHaar_smul μ ha0.ne',
        lintegral_smul_measure, smul_eq_mul, lintegral_add_left_eq_self]
      apply mul_le_of_le_one_left'
      rw [abs_of_pos (by positivity), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ ha))
    _ = _ := lintegral_indicator measurableSet_closedBall f

/-- Tonelli counts the possible centers of each shifted point. -/
private theorem count_centers {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (ξ μ : Measure X) [SFinite ξ] [SFinite μ]
    {r : ℝ} {K : ℝ≥0∞} (hK : ∀ y, ξ (Metric.closedBall y r) ≤ K)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y in Metric.closedBall x r, f y ∂μ ∂ξ) ≤ K * ∫⁻ y, f y ∂μ := by
  have hs : MeasurableSet {p : X × X | p.2 ∈ Metric.closedBall p.1 r} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hj : Measurable (Function.uncurry (fun x y ↦ (Metric.closedBall x r).indicator f y)) :=
    (hf.comp measurable_snd).indicator hs
  calc
    _ = ∫⁻ x, ∫⁻ y, (Metric.closedBall x r).indicator f y ∂μ ∂ξ := by
      simp_rw [lintegral_indicator measurableSet_closedBall]
    _ = ∫⁻ y, ∫⁻ x, (Metric.closedBall x r).indicator f y ∂ξ ∂μ :=
      lintegral_lintegral_swap hj.aemeasurable
    _ ≤ _ := by
      rw [← lintegral_const_mul K hf]
      refine lintegral_mono fun y ↦ ?_
      have he : (fun x ↦ (Metric.closedBall x r).indicator f y) =
          (Metric.closedBall y r).indicator (fun _ ↦ f y) := by
        funext x
        simp only [Set.indicator, Metric.mem_closedBall, dist_comm y x]
      rw [he, lintegral_indicator measurableSet_closedBall, setLIntegral_const, mul_comm]
      exact mul_le_mul_left (hK y) _

/-- Integrate a finite difference inequality. The step ball is small enough
that all the shifted matrices stay in the radius-two box. -/
private theorem integrate_steps (ξ : Measure (Mat q m)) [IsFiniteMeasure ξ]
    (hbox : ξ (matBox q m 1)ᶜ = 0) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {L : ℝ≥0∞} (hball : ∀ U, ξ (Metric.closedBall U r) ≤ L)
    {N : ℕ} (hN : 1 ≤ N) {K e : ℝ≥0∞} (hK : K ≠ ∞)
    {f : Mat q m → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ U H, ‖H‖ ≤ r → f U ≤ K * ((∑ i ∈ Finset.Icc 1 N, f (U + (i:ℝ) • H)) + e)) :
    let V := matrixVolume q m (Metric.closedBall (0 : Mat q m) (r / N))
    (∫⁻ U, f U ∂ξ) * V ≤ K * (N * (L * ∫⁻ U, f U ∂matrixLaw q m 2) + e * V * ξ univ) := by
  intro V
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans_le hNr
  let δ := r / (N : ℝ)
  let S := Metric.closedBall (0 : Mat q m) δ
  let G (U : Mat q m) := ∫⁻ A in Metric.closedBall U r, f A ∂matrixLaw q m 2
  have hlocal (U : Mat q m) (hU : U ∈ matBox q m 1) :
      f U * V ≤ K * (N * G U + e * V) := by
    have hsub : Metric.closedBall U r ⊆ matBox q m 2 := by
      intro A hA
      have hu : ‖U‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr hU
      have hd : ‖A - U‖ ≤ 1 := by
        rw [← dist_eq_norm]
        exact (Metric.mem_closedBall.mp hA).trans hr1
      exact (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 2)).mp
        ((norm_le_norm_sub_add A U).trans ((add_le_add hd hu).trans_eq (by norm_num)))
    let g (i : ℕ) (H : Mat q m) := f (U + (i : ℝ) • H)
    have : MeasurableAdd₂ (Mat q m) := inferInstanceAs (MeasurableAdd₂ (Fin m → Fin q → ℝ))
    have hg (i : ℕ) : Measurable (g i) :=
      hf.comp (measurable_const.add (measurable_const_smul (i : ℝ)))
    have hsum : (∑ i ∈ Finset.Icc 1 N, ∫⁻ H in S, g i H ∂matrixVolume q m) ≤ N * G U := by
      calc
        _ ≤ ∑ _i ∈ Finset.Icc 1 N, G U := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
          have hi : (i : ℝ) * δ ≤ r :=
            (mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ N by exact_mod_cast hiN)
              (div_nonneg hr.le hNp.le)).trans_eq (mul_div_cancel₀ r hNp.ne')
          unfold G matrixLaw
          rw [Measure.restrict_restrict_of_subset hsub]
          exact shift_local (matrixVolume q m) (by exact_mod_cast hi1 : (1 : ℝ) ≤ i) hi U hf
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    change f U * matrixVolume q m S ≤ _
    rw [← setLIntegral_const]
    calc
      _ ≤ ∫⁻ H in S, K * ((∑ i ∈ Finset.Icc 1 N, g i H) + e) ∂matrixVolume q m := by
        refine setLIntegral_mono' measurableSet_closedBall fun H hH ↦ h U H ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hH
        exact hH.trans (div_le_self hr.le hNr)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ hK, lintegral_add_right _ measurable_const,
          lintegral_finsetSum _ (f := g) (fun i _ ↦ hg i), setLIntegral_const]
        exact mul_le_mul_right (add_le_add hsum le_rfl) _
  have : IsFiniteMeasure (matrixLaw q m 2) := matrixLaw_isFinite _ _ _
  have hae : ∀ᵐ U ∂ξ, U ∈ matBox q m 1 := ae_iff.mpr hbox
  rw [← lintegral_mul_const _ hf]
  refine (lintegral_mono_ae (hae.mono hlocal)).trans ?_
  rw [lintegral_const_mul' _ _ hK, lintegral_add_right _ measurable_const,
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_const]
  exact mul_le_mul_right (add_le_add
    (mul_le_mul_right (count_centers ξ (matrixLaw q m 2) hball hf) _) le_rfl) _

/-- Uniform variant of matrix averaging. Both constants are chosen before ξ,
and the exponent of the ball bound may be arbitrary. -/
private theorem uniform_average (m q : ℕ) (θ : ℝ) {D K : ℝ} (hD : 0 < D) (hK : 0 < K)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (ξ : Measure (Mat q m)) [IsFiniteMeasure ξ],
      ξ (matBox q m 1)ᶜ = 0 → ξ univ ≤ ENNReal.ofReal D →
      AllScaleBallBound ξ ((m : ℝ) * q - θ) D →
      ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ (f : Mat q m → ℝ≥0∞), Measurable f → ∀ e : ℝ, 0 ≤ e →
      (∀ U H, ‖H‖ ≤ r → f U ≤ ENNReal.ofReal K *
        ((∑ i ∈ Finset.Icc 1 N, f (U + (i:ℝ) • H)) + ENNReal.ofReal e)) →
      (∫⁻ U, f U ∂ξ) ≤ ENNReal.ofReal (a * r ^ (-θ)) *
        (∫⁻ U, f U ∂matrixLaw q m 2) + ENNReal.ofReal (b * e) := by
  obtain ⟨v, hv, hvol⟩ := matrixVolume_closedBall q m
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let a := K * N * D * (N : ℝ) ^ (m * q) / v
  refine ⟨a, K * D, by unfold a; positivity, by positivity, ?_⟩
  intro ξ _ hbox hmass hg r hr hr1 f hf e he h
  have hint := integrate_steps ξ hbox hr hr1 (hg r hr hr1) hN ENNReal.ofReal_ne_top hf h
  dsimp only at hint
  rw [hvol _ (div_pos hr hNr)] at hint
  have hV : 0 < v * (r / (N : ℝ)) ^ (m * q) := by positivity
  have hcoef : ENNReal.ofReal (a * r ^ (-θ)) * ENNReal.ofReal (v * (r / (N : ℝ)) ^ (m * q)) =
      ENNReal.ofReal K * (N * ENNReal.ofReal (D * r ^ ((m : ℝ) * q - θ))) := by
    rw [← ENNReal.ofReal_mul' hV.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hNr.le, ← ENNReal.ofReal_mul hK.le]
    congr 1
    rw [← Nat.cast_mul, Real.rpow_sub hr, Real.rpow_natCast, Real.rpow_neg hr.le, div_pow]
    unfold a
    field_simp
  refine (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hV).ne'
    ENNReal.ofReal_ne_top).mp (hint.trans ?_)
  rw [mul_add, add_mul, ENNReal.ofReal_mul' he, ENNReal.ofReal_mul hK.le]
  refine add_le_add ?_ ?_
  · rw [mul_right_comm (ENNReal.ofReal (a * r ^ (-θ))), hcoef]
    exact le_of_eq (by ac_rfl)
  · refine le_trans (mul_le_mul_right (mul_le_mul_right hmass _) _) ?_
    exact le_of_eq (by ac_rfl)

end Averaging

/-! ### High differences on the output annulus -/

private def annulus (m : ℕ) (t : ℝ) : Set (E m) :=
  {ν | 1/2 ≤ t * ‖ν‖ ∧ t * ‖ν‖ ≤ 2}

private theorem measurable_annulus (m : ℕ) (t : ℝ) : MeasurableSet (annulus m t) := by
  have hm : Measurable (fun ν : E m ↦ t * ‖ν‖) := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

private def energy (η : Measure (E m × E q)) (t : ℝ) (U : Mat q m) : ℝ≥0∞ :=
  ∫⁻ ν in annulus m t, ENNReal.ofReal (‖charFun (η.map (FlagShear.project U)) ν‖ ^ 2)

private theorem measurable_energy (η : Measure (E m × E q)) [IsFiniteMeasure η] (t : ℝ) :
    Measurable (energy η t) := by
  have hp : Continuous (fun z : (Mat q m × E m) × (E m × E q) ↦
      FlagShear.project z.1.1 z.2) :=
    continuous_PA.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_swap.comp continuous_snd))
  have hc : Continuous (fun z : (Mat q m × E m) × (E m × E q) ↦
      Complex.exp ((inner ℝ (FlagShear.project z.1.1 z.2) z.1.2 : ℂ) * Complex.I)) := by fun_prop
  have he : (fun u : Mat q m × E m ↦ charFun (η.map (FlagShear.project u.1)) u.2) =
      fun u ↦ ∫ x, Complex.exp ((inner ℝ (FlagShear.project u.1 x) u.2 : ℂ) * Complex.I) ∂η := by
    funext u
    rw [charFun_apply, integral_map (FlagShear.continuous_project u.1).measurable.aemeasurable
      (by fun_prop)]
  have hφ : Measurable (fun u : Mat q m × E m ↦ charFun (η.map (FlagShear.project u.1)) u.2) := by
    rw [he]
    exact (hc.stronglyMeasurable.integral_prod_right' (ν := η)).measurable
  exact (hφ.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'
    (ν := volume.restrict (annulus m t))

private def errorConst (m N : ℕ) (M : ℝ) : ℝ :=
  M ^ 2 * 2 ^ (2 * N) * (flagUnitVol m).toReal * 2 ^ m

private theorem annulus_error (m N : ℕ) (M lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (M ^ 2 * (2 * t ^ lam) ^ (2 * N)) * volume (annulus m t) ≤
      ENNReal.ofReal (errorConst m N M * t ^ (2 * (N : ℝ) * lam - m)) := by
  have hs : annulus m t ⊆ Metric.closedBall 0 (2 / t) := by
    intro ν hν
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ ht, mul_comm]
    exact hν.2
  have hv : volume (Metric.closedBall (0 : E m) (2 / t)) =
      ENNReal.ofReal ((flagUnitVol m).toReal * (2 / t) ^ m) := by
    rw [Measure.addHaar_closedBall' volume _ (by positivity : 0 ≤ 2 / t),
      finrank_euclideanSpace_fin, ENNReal.ofReal_mul ENNReal.toReal_nonneg, flagUnitVol,
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, mul_comm]
  refine (mul_le_mul_right (measure_mono hs) _).trans_eq ?_
  rw [hv, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, ← Real.rpow_mul_natCast ht.le, Real.rpow_sub ht, Real.rpow_natCast, div_pow,
    Nat.cast_mul, Nat.cast_ofNat, mul_comm lam]
  unfold errorConst
  ring

/-- Swapping the two factors identifies the middle projection with `PA`.
On the output annulus, a step of size at most `t^(1+λ)` contributes at most
`2*t^λ` to the frequency factor in each difference. -/
private theorem annulus_difference (m q N : ℕ) (hN : 1 ≤ N) (R M lam : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (η : Measure (E m × E q)) [IsFiniteMeasure η],
      (∀ᵐ p ∂η, ‖p‖ ≤ R) → η univ ≤ ENNReal.ofReal M →
      ∀ t : ℝ, 0 < t → ∀ (U H : Mat q m), ‖H‖ ≤ t ^ (1 + lam) →
      energy η t U ≤ ENNReal.ofReal K *
        ((∑ i ∈ Finset.Icc 1 N, energy η t (U + (i:ℝ) • H)) +
          ENNReal.ofReal (errorConst m N M * t ^ (2 * (N : ℝ) * lam - m))) := by
  obtain ⟨K, hK, hd⟩ := high_difference (k := q) (m := m) N hN
    (show 0 < max 1 R from zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨K, hK, ?_⟩
  intro η _ hη hM t ht U H hH
  let μ : Measure (Z q m) := η.map Prod.swap
  have hμ : μ (Metric.closedBall 0 (max 1 R))ᶜ = 0 := by
    have hs : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 (max 1 R) := by
      refine (ae_map_iff measurable_swap.aemeasurable measurableSet_closedBall).mpr ?_
      filter_upwards [hη] with p hp
      rw [dist_zero_right, Prod.norm_def, max_comm]
      rw [Prod.norm_def] at hp
      exact hp.trans (le_max_right _ _)
    exact ae_iff.mp hs
  have hmass : (μ univ).toReal ^ 2 ≤ M ^ 2 := by
    have hm : (μ univ).toReal ≤ |M| := by
      unfold μ
      rw [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ]
      exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg M)
        (hM.trans (ENNReal.ofReal_le_ofReal (le_abs_self M)))
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hm 2).trans_eq (sq_abs M)
  have hmap (A : Mat q m) : μ.map (PA A) = η.map (FlagShear.project A) := by
    have hm : Measurable (PA A) :=
      (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
    exact Measure.map_map hm measurable_swap
  let g (i : ℕ) (ν : E m) := ‖charFun (η.map (FlagShear.project (U + (i:ℝ) • H))) ν‖ ^ 2
  let e := M ^ 2 * (2 * t ^ lam) ^ (2 * N)
  have he : 0 ≤ e := by unfold e; positivity
  have hstep (ν : E m) (hν : ν ∈ annulus m t) :
      ENNReal.ofReal (‖charFun (η.map (FlagShear.project U)) ν‖ ^ 2) ≤ ENNReal.ofReal K *
        ((∑ i ∈ Finset.Icc 1 N, ENNReal.ofReal (g i ν)) + ENNReal.ofReal e) := by
    have hprod : ‖H‖ * ‖ν‖ ≤ 2 * t ^ lam := by
      calc
        _ ≤ t ^ (1 + lam) * ‖ν‖ := mul_le_mul_of_nonneg_right hH (norm_nonneg _)
        _ = t * ‖ν‖ * t ^ lam := by rw [Real.rpow_add ht, Real.rpow_one, mul_right_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right hν.2 (by positivity)
    have herr : (μ univ).toReal ^ 2 * ‖H‖ ^ (2 * N) * ‖ν‖ ^ (2 * N) ≤ e := by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul hmass (pow_le_pow_left₀ (by positivity) hprod _) (by positivity) (sq_nonneg M)
    have hh := hd μ hμ U H ν
    simp_rw [hmap] at hh
    have hs : ∀ i ∈ Finset.Icc 1 N, 0 ≤ g i ν := fun _ _ ↦ sq_nonneg _
    rw [← ENNReal.ofReal_sum_of_nonneg hs,
      ← ENNReal.ofReal_add (Finset.sum_nonneg hs) he, ← ENNReal.ofReal_mul hK.le]
    exact ENNReal.ofReal_le_ofReal
      (hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) hK.le))
  unfold energy
  refine (setLIntegral_mono' (μ := volume) (measurable_annulus m t) hstep).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
    lintegral_finsetSum _ (f := fun i ν ↦ ENNReal.ofReal (g i ν))
      (fun _ _ ↦ (measurable_charFun.norm.pow_const 2).ennreal_ofReal), setLIntegral_const]
  exact mul_le_mul_right (add_le_add le_rfl (annulus_error m N M lam ht)) _

/-! ### Singular direction estimate -/

/-- The outer radius after lifting frequencies through the radius-two matrix box. -/
def radius (m q : ℕ) : ℝ := 2 * Real.sqrt (1 + 4 * (q : ℝ) * m)

theorem radius_ge_two (m q : ℕ) : 2 ≤ radius m q := by
  unfold radius
  exact le_mul_of_one_le_right (by norm_num)
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))

/-- Singular annular averaging for the middle projection of a graph flag.
The coefficient is uniform in both measures and the scale. The enlarged
annulus depends only on the dimensions. No sign condition on θ or dimension
lower bound is required. -/
theorem singular_annulus_le (m q : ℕ) (R M D θ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η : Measure (E m × E q)) [IsFiniteMeasure η],
      (∀ᵐ p ∂η, ‖p‖ ≤ R) → η univ ≤ ENNReal.ofReal M →
      ∀ (ξ : Measure (Mat q m)) [IsFiniteMeasure ξ],
      ξ (matBox q m 1)ᶜ = 0 → ξ univ ≤ ENNReal.ofReal D →
      AllScaleBallBound ξ ((m : ℝ) * q - θ) D →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∫⁻ U, ∫⁻ ν in {ν : E m | 1/2 ≤ t * ‖ν‖ ∧ t * ‖ν‖ ≤ 2},
        ENNReal.ofReal (‖charFun (η.map (FlagShear.project U)) ν‖ ^ 2) ∂volume ∂ξ) ≤
        ENNReal.ofReal (C * t ^ ((q : ℝ) - (1 + lam) * θ)) *
          (∫⁻ ζ in {ζ : E (m+q) | 1/2 ≤ t * ‖ζ‖ ∧ t * ‖ζ‖ ≤ radius m q},
            ENNReal.ofReal (‖charFun (η.map flagCoords) ζ‖ ^ 2)) +
        ENNReal.ofReal (C * t ^ (2 * (N : ℝ) * lam - m)) := by
  obtain ⟨K, hK, hstep⟩ := annulus_difference m q N hN R M lam
  have hD : 0 < max 1 D := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨a, b, ha, hb, havg⟩ := uniform_average m q θ hD hK hN
  let B := (LineEnergy.boxConst q m).toReal
  have hB : 0 < B := ENNReal.toReal_pos (LineEnergy.boxConst_pos q m).ne'
    (LineEnergy.boxConst_ne_top q m)
  let C := max (a * B) (b * errorConst m N M)
  refine ⟨C, (mul_pos ha hB).trans_le (le_max_left _ _), ?_⟩
  intro η _ hη hM ξ _ hbox hmass hg t ht ht1
  have hmass' := hmass.trans (ENNReal.ofReal_le_ofReal (le_max_right 1 D))
  have hg' : AllScaleBallBound ξ ((m : ℝ) * q - θ) (max 1 D) := by
    intro r hr hr1 U
    exact (hg r hr hr1 U).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hr := Real.rpow_pos_of_pos ht (1 + lam)
  have hr1 := Real.rpow_le_one ht.le ht1 (show 0 ≤ 1 + lam by positivity)
  have herr : 0 ≤ errorConst m N M * t ^ (2 * (N : ℝ) * lam - m) := by
    unfold errorConst
    positivity
  have hsing := havg ξ hbox hmass' hg' _ hr hr1 _ (measurable_energy η t) _ herr
    (hstep η hη hM t ht)
  refine hsing.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_right (LineEnergy.project_annulus_le η 2 ht) _).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    have hboxConst : ENNReal.ofReal B = LineEnergy.boxConst q m :=
      ENNReal.ofReal_toReal (LineEnergy.boxConst_ne_top q m)
    rw [← hboxConst, ← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (show a * B ≤ C from le_max_left _ _) (by positivity))
    rw [← Real.rpow_mul ht.le, mul_neg, Real.rpow_neg ht.le, Real.rpow_sub ht, Real.rpow_natCast]
    ring
  · rw [← mul_assoc]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end NullSections.ShearFourier
