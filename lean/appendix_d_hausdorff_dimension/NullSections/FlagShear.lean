-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LabelGeometry
public import NullSections.Density

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.FlagShear

open ProbabilityTheory

variable {k m q : ℕ} {B : ℝ}

/-! ### Two projections in graph coordinates -/

/-- Keep the graph coordinate at the center together with the extra q coordinates. -/
def intermediate (A₀ : Mat k m) (C : Mat k q) (x : Z k m) : E m × E q :=
  (PA A₀ x, Matrix.toEuclideanLin C x.1)

/-- Project within the intermediate space along the graph of U. -/
def project (U : Mat q m) (y : E m × E q) : E m :=
  y.1 - Matrix.toEuclideanLin U y.2

theorem continuous_intermediate (A₀ : Mat k m) (C : Mat k q) :
    Continuous (intermediate A₀ C) :=
  (continuous_PA.comp (continuous_const.prodMk continuous_id)).prodMk
    ((Matrix.toEuclideanLin C).continuous_of_finiteDimensional.comp continuous_fst)

theorem continuous_project (U : Mat q m) : Continuous (project U) :=
  continuous_fst.sub ((Matrix.toEuclideanLin U).continuous_of_finiteDimensional.comp continuous_snd)

theorem project_intermediate (A₀ : Mat k m) (C : Mat k q) (U : Mat q m) (x : Z k m) :
    project U (intermediate A₀ C x) = PA (A₀ + U * C) x := by
  simp only [project, intermediate, PA, map_add, LinearMap.add_apply,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply, sub_add_eq_sub_sub]

@[simp] theorem project_intermediate_sub (A : Mat k m) (C : Mat k q) (U : Mat q m)
    (x : Z k m) :
    project U (intermediate (A - U * C) C x) = PA A x := by
  rw [project_intermediate, sub_add_cancel]

theorem map_project (μ : Measure (Z k m)) (A₀ : Mat k m) (C : Mat k q) (U : Mat q m) :
    (μ.map (intermediate A₀ C)).map (project U) = μ.map (PA (A₀ + U * C)) := by
  rw [Measure.map_map (continuous_project U).measurable
    (continuous_intermediate A₀ C).measurable]
  exact congrArg (fun g ↦ μ.map g) (funext (project_intermediate A₀ C U))

@[simp] theorem map_project_sub (μ : Measure (Z k m)) (A : Mat k m) (C : Mat k q)
    (U : Mat q m) :
    (μ.map (intermediate (A - U * C) C)).map (project U) = μ.map (PA A) := by
  rw [map_project, sub_add_cancel]

/-- For fixed center and C the spatial kernel is sampled at A₀ + U * C. -/
def kernel (σ : Kernel (Mat k m) (Z k m)) (A₀ : Mat k m) (C : Mat k q) :
    Kernel (Mat q m) (E m × E q) :=
  (σ.comap (fun U ↦ A₀ + U * C)
    (continuous_const.add (continuous_id.matrix_mul continuous_const)).measurable).map
      (intermediate A₀ C)

instance (σ : Kernel (Mat k m) (Z k m)) [IsSFiniteKernel σ] (A₀ : Mat k m)
    (C : Mat k q) : IsSFiniteKernel (kernel σ A₀ C) := by
  unfold kernel
  infer_instance

instance (σ : Kernel (Mat k m) (Z k m)) [IsFiniteKernel σ] (A₀ : Mat k m)
    (C : Mat k q) : IsFiniteKernel (kernel σ A₀ C) := by
  unfold kernel
  infer_instance

theorem kernel_apply (σ : Kernel (Mat k m) (Z k m)) (A₀ : Mat k m) (C : Mat k q)
    (U : Mat q m) :
    kernel σ A₀ C U = (σ (A₀ + U * C)).map (intermediate A₀ C) := by
  rw [kernel, Kernel.map_apply _ (continuous_intermediate A₀ C).measurable, Kernel.comap_apply]

variable (σ : Kernel (Mat k m) (Z k m)) [IsSFiniteKernel σ]

theorem kernel_map_project (A₀ : Mat k m) (C : Mat k q) (U : Mat q m) :
    (kernel σ A₀ C U).map (project U) = pushPAKernel σ (A₀ + U * C) := by
  rw [kernel_apply, map_project]
  rfl

@[simp] theorem kernel_map_project_sub (A : Mat k m) (C : Mat k q) (U : Mat q m) :
    (kernel σ (A - U * C) C U).map (project U) = pushPAKernel σ A := by
  rw [kernel_map_project, sub_add_cancel]

/-- A measurable output test can be imposed before or after the last projection. -/
theorem kernel_map_project_restrict (A₀ : Mat k m) (C : Mat k q) (U : Mat q m)
    {S : Set (E m)} (hS : MeasurableSet S) :
    ((kernel σ A₀ C U).restrict (project U ⁻¹' S)).map (project U) =
      (pushPAKernel σ (A₀ + U * C)).restrict S := by
  rw [← Measure.restrict_map (continuous_project U).measurable hS, kernel_map_project]

/-! ### Translation of matrix Lebesgue measure -/

theorem radius_pos (q : ℕ) (hB : 0 < B) : 0 < B + (q : ℝ) :=
  add_pos_of_pos_of_nonneg hB (Nat.cast_nonneg q)

theorem sub_mul_mem_matBox {A : Mat k m} {C : Mat k q} {U : Mat q m}
    (hA : A ∈ matBox k m B) (hC : C ∈ matBox k q 1) (hU : U ∈ matBox q m 1) :
    A - U * C ∈ matBox k m (B + q) := by
  intro i j
  rw [Matrix.sub_apply, Matrix.mul_apply]
  refine (abs_sub _ _).trans (add_le_add (hA i j) ?_)
  calc
    _ ≤ ∑ l : Fin q, |U i l * C l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin q, (1 : ℝ) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [abs_mul]
      exact (mul_le_mul (hU i l) (hC l j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = q := by simp

attribute [local instance] matrixVolume_isAddHaarMeasure matrixLaw_isFinite

/-- At fixed C and U the change of center has Jacobian one. -/
theorem map_sub_matrixLaw (B : ℝ) (C : Mat k q) (U : Mat q m) :
    (matrixLaw k m B).map (fun A ↦ A - U * C) =
      (matrixVolume k m).restrict ((fun A ↦ A - U * C) '' matBox k m B) := by
  have he : MeasurableEmbedding (fun A : Mat k m ↦ A - U * C) :=
    (Homeomorph.subRight (U * C)).toMeasurableEquiv.measurableEmbedding
  have h := he.restrict_map (matrixVolume k m) ((fun A ↦ A - U * C) '' matBox k m B)
  rw [he.injective.preimage_image, map_sub_right_eq_self] at h
  exact h.symm

theorem map_sub_matrixLaw_le (B : ℝ) {C : Mat k q} {U : Mat q m}
    (hC : C ∈ matBox k q 1) (hU : U ∈ matBox q m 1) :
    (matrixLaw k m B).map (fun A ↦ A - U * C) ≤ matrixLaw k m (B + q) := by
  rw [map_sub_matrixLaw, matrixLaw]
  refine Measure.restrict_mono_set _ ?_
  rintro _ ⟨A, hA, rfl⟩
  exact sub_mul_mem_matBox hA hC hU

private theorem lintegral_rotate {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite ρ] {f : X × Y × Z → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, ∫⁻ z, f (x, y, z) ∂ρ ∂ν ∂μ) =
      ∫⁻ y, ∫⁻ z, ∫⁻ x, f (x, y, z) ∂μ ∂ρ ∂ν := by
  calc
    _ = ∫⁻ x, ∫⁻ p, f (x, p) ∂ν.prod ρ ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      exact (lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable).symm
    _ = ∫⁻ p, ∫⁻ x, f (x, p) ∂μ ∂ν.prod ρ :=
      lintegral_lintegral_swap (f := fun x p ↦ f (x, p)) hf.aemeasurable
    _ = _ := lintegral_prod _ hf.lintegral_prod_left'.aemeasurable

/-- The order of the parameters is center, C, U. -/
abbrev Params (k m q : ℕ) := Mat k m × Mat k q × Mat q m

-- Use the product topology of the entries for the triple of rectangular matrices.
private local instance paramsBorel : BorelSpace (Params k m q) :=
  inferInstanceAs (BorelSpace ((Fin m → Fin k → ℝ) × (Fin q → Fin k → ℝ) × (Fin m → Fin q → ℝ)))

theorem continuous_shear :
    Continuous (fun p : Params k m q ↦ (p.1 - p.2.2 * p.2.1, p.2)) :=
  (continuous_fst.sub ((continuous_snd.comp continuous_snd).matrix_mul
    (continuous_fst.comp continuous_snd))).prodMk continuous_snd

/-- Averaging flags costs only an enlargement of the center box. All three
measures are the unnormalized matrix laws, including in dimension zero. -/
theorem lintegral_le (B : ℝ) {f : Params k m q → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A, ∫⁻ C, ∫⁻ U, f (A - U * C, C, U)
      ∂matrixLaw q m 1 ∂matrixLaw k q 1 ∂matrixLaw k m B) ≤
    ∫⁻ A₀, ∫⁻ C, ∫⁻ U, f (A₀, C, U)
      ∂matrixLaw q m 1 ∂matrixLaw k q 1 ∂matrixLaw k m (B + q) := by
  have hg : Measurable (fun p : Params k m q ↦ f (p.1 - p.2.2 * p.2.1, p.2)) :=
    hf.comp continuous_shear.measurable
  rw [lintegral_rotate _ _ _ hg, lintegral_rotate _ _ _ hf]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_iff.mpr (matrixLaw_compl_matBox k q 1)] with C hC
  refine lintegral_mono_ae ?_
  filter_upwards [ae_iff.mpr (matrixLaw_compl_matBox q m 1)] with U hU
  have hs : Measurable (fun A₀ ↦ f (A₀, C, U)) := hf.comp measurable_prodMk_right
  have ht : Measurable (fun A : Mat k m ↦ A - U * C) :=
    (Homeomorph.subRight (U * C)).continuous.measurable
  rw [← lintegral_map hs ht]
  exact lintegral_mono' (map_sub_matrixLaw_le B hC hU) le_rfl

/-! ### Output tests -/

/-- The original direction associated to a flag. -/
def direction (p : Params k m q) : Mat k m := p.1 + p.2.2 * p.2.1

theorem measurable_direction : Measurable (direction (k := k) (m := m) (q := q)) := by
  have hc : Continuous (direction (k := k) (m := m) (q := q)) :=
    continuous_fst.add ((continuous_snd.comp continuous_snd).matrix_mul
      (continuous_fst.comp continuous_snd))
  exact hc.measurable

/-- Restrict the intermediate measure to the output test before projecting.
The test may depend on the original direction as well as the output. -/
def tested (T : Set (Mat k m × E m)) (A₀ : Mat k m) (C : Mat k q) (U : Mat q m) :
    Measure (E m) :=
  ((kernel σ A₀ C U).restrict
    (project U ⁻¹' (Prod.mk (A₀ + U * C) ⁻¹' T))).map (project U)

variable {T : Set (Mat k m × E m)}

theorem tested_eq (hT : MeasurableSet T) (A₀ : Mat k m) (C : Mat k q) (U : Mat q m) :
    tested σ T A₀ C U =
      (pushPAKernel σ (A₀ + U * C)).restrict (Prod.mk (A₀ + U * C) ⁻¹' T) :=
  kernel_map_project_restrict σ A₀ C U (measurable_prodMk_left hT)

/-- Every upper bound for an output set survives restriction to the test. -/
theorem tested_le (hT : MeasurableSet T) (A₀ : Mat k m) (C : Mat k q) (U : Mat q m) :
    tested σ T A₀ C U ≤ pushPAKernel σ (A₀ + U * C) := by
  rw [tested_eq σ hT]
  exact Measure.restrict_le_self

/-- A uniform estimate is needed only on the chosen output test. -/
theorem lintegral_tested_le_of_bound (hT : MeasurableSet T) (A₀ : Mat k m) (C : Mat k q)
    (U : Mat q m) {g : E m → ℝ≥0∞} {K : ℝ≥0∞}
    (h : ∀ y, (A₀ + U * C, y) ∈ T → g y ≤ K) :
    (∫⁻ y, g y ∂tested σ T A₀ C U) ≤
      K * pushPAKernel σ (A₀ + U * C) (Prod.mk (A₀ + U * C) ⁻¹' T) := by
  rw [tested_eq σ hT, ← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurable_prodMk_left hT)] with y hy
  exact h y hy

theorem measurable_lintegral_tested (hT : MeasurableSet T)
    {f : Params k m q × E m → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : Params k m q ↦
      ∫⁻ y, f (p, y) ∂tested σ T p.1 p.2.1 p.2.2) := by
  let κ : Kernel (Params k m q) (E m) :=
    (pushPAKernel σ).comap direction measurable_direction
  have hm : Measurable (fun z : Params k m q × E m ↦ (direction z.1, z.2)) :=
    (measurable_direction.comp measurable_fst).prodMk measurable_snd
  have h := (hf.indicator (hm hT)).lintegral_kernel_prod_right' (κ := κ)
  convert h using 1
  funext p
  rw [tested_eq σ hT]
  change (∫⁻ y in Prod.mk (direction p) ⁻¹' T, f (p, y) ∂κ p) =
    ∫⁻ y, (Prod.mk (direction p) ⁻¹' T).indicator (fun y ↦ f (p, y)) y ∂κ p
  rw [lintegral_indicator (measurable_prodMk_left hT)]

/-- Transfer a flag estimate with a measurable output test, allowing the
integrand to depend on all the flag parameters and the output point. -/
theorem lintegral_tested_le (B : ℝ) (hT : MeasurableSet T)
    {f : Params k m q × E m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A, ∫⁻ C, ∫⁻ U, ∫⁻ y in Prod.mk A ⁻¹' T, f ((A - U * C, C, U), y)
      ∂pushPAKernel σ A ∂matrixLaw q m 1 ∂matrixLaw k q 1 ∂matrixLaw k m B) ≤
    ∫⁻ A₀, ∫⁻ C, ∫⁻ U, ∫⁻ y, f ((A₀, C, U), y)
      ∂tested σ T A₀ C U ∂matrixLaw q m 1 ∂matrixLaw k q 1 ∂matrixLaw k m (B + q) := by
  simpa only [tested_eq σ hT, sub_add_cancel] using
    lintegral_le B (measurable_lintegral_tested σ hT hf)

/-! ### Transfer of a uniform estimate in U -/

/-- Exact mass of the unnormalized box law, also for an empty index type. -/
theorem matrixLaw_univ (k m : ℕ) (B : ℝ) :
    matrixLaw k m B univ = ENNReal.ofReal (2 * B) ^ (m * k) := by
  have hm : Measurable (Matrix.of : (Fin m → Fin k → ℝ) → Mat k m) :=
    continuous_id.matrixOf.measurable
  have hs : MeasurableSet (matBox k m B) := by
    simp only [matBox, ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_id.matrix_elem i j).abs continuous_const).measurableSet
  have he : (Matrix.of : (Fin m → Fin k → ℝ) → Mat k m) ⁻¹' matBox k m B =
      Set.pi univ (fun _ : Fin m ↦ Icc (fun _ : Fin k ↦ -B) (fun _ ↦ B)) := by
    ext A
    simp only [mem_preimage, matBox, mem_ofPred_eq, Matrix.of_apply, Set.mem_pi,
      mem_univ, forall_const, mem_Icc, Pi.le_def, abs_le, forall_and]
  rw [matrixLaw, Measure.restrict_apply_univ, matrixVolume, Measure.map_apply hm hs,
    he, volume_pi_pi]
  simp [Real.volume_Icc_pi, two_mul, pow_mul, Nat.mul_comm m k]

theorem matrixLaw_univ_pos (k m : ℕ) (hB : 0 < B) : 0 < matrixLaw k m B univ := by
  rw [matrixLaw_univ]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')

private theorem lintegral_restrict_joint (B : ℝ) (hT : MeasurableSet T)
    {g : Mat k m × E m → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p in T, g p ∂jointOutputMeasure (matrixLaw k m B) (pushPAKernel σ)) =
      ∫⁻ A, ∫⁻ y in Prod.mk A ⁻¹' T, g (A, y) ∂pushPAKernel σ A ∂matrixLaw k m B := by
  rw [← lintegral_indicator hT, lintegral_jointOutputMeasure _ _ (hg.indicator hT)]
  refine lintegral_congr fun A ↦ ?_
  exact lintegral_indicator (measurable_prodMk_left hT) (fun y ↦ g (A, y))

/-- A uniform bound on the U integral transfers to the original joint output
on any measurable test. The mass of the C box cancels on the two sides. -/
theorem lintegral_output_le_of_uniform (B : ℝ) (hT : MeasurableSet T)
    {g : Mat k m × E m → ℝ≥0∞} (hg : Measurable g) {K : ℝ≥0∞}
    (h : ∀ᵐ A₀ ∂matrixLaw k m (B + q), ∀ᵐ C ∂matrixLaw k q 1,
      (∫⁻ U, ∫⁻ y, g (A₀ + U * C, y) ∂tested σ T A₀ C U ∂matrixLaw q m 1) ≤ K) :
    (∫⁻ p in T, g p ∂jointOutputMeasure (matrixLaw k m B) (pushPAKernel σ)) ≤
      K * matrixLaw k m (B + q) univ / matrixLaw q m 1 univ := by
  have hU := measure_ne_top (matrixLaw q m 1) univ
  have hC := measure_ne_top (matrixLaw k q 1) univ
  rw [ENNReal.le_div_iff_mul_le (.inl (matrixLaw_univ_pos q m zero_lt_one).ne') (.inl hU),
    ← ENNReal.mul_le_mul_iff_left (matrixLaw_univ_pos k q zero_lt_one).ne' hC]
  let f (p : Params k m q × E m) := g (direction p.1, p.2)
  have hf : Measurable f :=
    hg.comp ((measurable_direction.comp measurable_fst).prodMk measurable_snd)
  refine le_trans ?_ ((lintegral_tested_le σ B hT hf).trans ?_)
  · simp only [f, direction, sub_add_cancel, lintegral_const]
    rw [lintegral_restrict_joint σ B hT hg, lintegral_mul_const' _ _ hC,
      lintegral_mul_const' _ _ hU]
  · rw [mul_right_comm K, ← lintegral_const (μ := matrixLaw k m (B + q))]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with A₀ hA₀
    rw [← lintegral_const (μ := matrixLaw k q 1)]
    exact lintegral_mono_ae hA₀

/-- In particular the estimate transfers to the mass of the test itself. -/
theorem jointOutputMeasure_le_of_uniform (B : ℝ) (hT : MeasurableSet T) {K : ℝ≥0∞}
    (h : ∀ᵐ A₀ ∂matrixLaw k m (B + q), ∀ᵐ C ∂matrixLaw k q 1,
      (∫⁻ U, tested σ T A₀ C U univ ∂matrixLaw q m 1) ≤ K) :
    jointOutputMeasure (matrixLaw k m B) (pushPAKernel σ) T ≤
      K * matrixLaw k m (B + q) univ / matrixLaw q m 1 univ := by
  rw [← setLIntegral_one T]
  refine lintegral_output_le_of_uniform σ B hT (g := fun _ ↦ 1) measurable_const ?_
  simpa only [lintegral_const, one_mul] using h

end NullSections.FlagShear
