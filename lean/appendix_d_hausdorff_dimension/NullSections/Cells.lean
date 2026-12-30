-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Geometry

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Joint measures, restrictions, and pushforward kernels -/

theorem lintegral_jointOutputMeasure {k m : ℕ} (ξ : Measure (Mat k m))
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
    [ProbabilityTheory.IsSFiniteKernel ν]
    {f : Mat k m × E m → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(jointOutputMeasure ξ ν) = ∫⁻ A, ∫⁻ u, f (A, u) ∂(ν A) ∂ξ := by
  unfold jointOutputMeasure
  have hmeas : AEMeasurable (fun A ↦ (ν A).map (Prod.mk A)) ξ := by
    refine Measurable.aemeasurable (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
    have heq : (fun A ↦ ((ν A).map (Prod.mk A)) s) =
        fun A ↦ ∫⁻ u, s.indicator 1 (A, u) ∂(ν A) := by
      funext A
      rw [Measure.map_apply measurable_prodMk_left hs,
        ← lintegral_indicator_one (measurable_prodMk_left hs)]
      rfl
    rw [heq]
    exact (measurable_const.indicator hs).lintegral_kernel_prod_right'
  rw [Measure.lintegral_bind hmeas hf.aemeasurable]
  congr 1; funext A
  exact lintegral_map hf measurable_prodMk_left

theorem lintegral_jointSpatialMeasure {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    {f : Mat k m × Z k m → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(jointSpatialMeasure ξ σ) = ∫⁻ A, ∫⁻ x, f (A, x) ∂(σ A) ∂ξ := by
  unfold jointSpatialMeasure
  have hmeas : AEMeasurable (fun A ↦ (σ A).map (Prod.mk A)) ξ := by
    refine Measurable.aemeasurable (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
    have heq : (fun A ↦ ((σ A).map (Prod.mk A)) s) =
        fun A ↦ ∫⁻ x, s.indicator 1 (A, x) ∂(σ A) := by
      funext A
      rw [Measure.map_apply measurable_prodMk_left hs,
        ← lintegral_indicator_one (measurable_prodMk_left hs)]
      rfl
    rw [heq]
    exact (measurable_const.indicator hs).lintegral_kernel_prod_right'
  rw [Measure.lintegral_bind hmeas hf.aemeasurable]
  congr 1; funext A
  exact lintegral_map hf measurable_prodMk_left

theorem jointOutputMeasure_apply {k m : ℕ} (ξ : Measure (Mat k m))
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
    [ProbabilityTheory.IsSFiniteKernel ν]
    {s : Set (Mat k m × E m)} (hs : MeasurableSet s) :
    jointOutputMeasure ξ ν s = ∫⁻ A, ν A (Prod.mk A ⁻¹' s) ∂ξ := by
  calc jointOutputMeasure ξ ν s
      = ∫⁻ p, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(jointOutputMeasure ξ ν) :=
        (lintegral_indicator_one hs).symm
    _ = ∫⁻ A, ∫⁻ u, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, u) ∂(ν A) ∂ξ :=
        lintegral_jointOutputMeasure ξ ν (measurable_const.indicator hs)
    _ = ∫⁻ A, ∫⁻ u, (Prod.mk A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂(ν A) ∂ξ := rfl
    _ = ∫⁻ A, ν A (Prod.mk A ⁻¹' s) ∂ξ := by
        congr 1; funext A; exact lintegral_indicator_one (measurable_prodMk_left hs)

theorem jointSpatialMeasure_apply {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    {s : Set (Mat k m × Z k m)} (hs : MeasurableSet s) :
    jointSpatialMeasure ξ σ s = ∫⁻ A, σ A (Prod.mk A ⁻¹' s) ∂ξ := by
  calc jointSpatialMeasure ξ σ s
      = ∫⁻ p, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(jointSpatialMeasure ξ σ) :=
        (lintegral_indicator_one hs).symm
    _ = ∫⁻ A, ∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A, x) ∂(σ A) ∂ξ :=
        lintegral_jointSpatialMeasure ξ σ (measurable_const.indicator hs)
    _ = ∫⁻ A, ∫⁻ x, (Prod.mk A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(σ A) ∂ξ := rfl
    _ = ∫⁻ A, σ A (Prod.mk A ⁻¹' s) ∂ξ := by
        congr 1; funext A; exact lintegral_indicator_one (measurable_prodMk_left hs)

theorem jointOutputMeasure_univ_le {k m : ℕ} (ξ : Measure (Mat k m))
    (ν : ProbabilityTheory.Kernel (Mat k m) (E m))
    {M_ξ M_ν : ℝ} (hMξ : 0 ≤ M_ξ) (_hMν : 0 ≤ M_ν)
    (hξ : ξ univ ≤ ENNReal.ofReal M_ξ)
    (hν : ∀ᵐ A ∂ξ, ν A univ ≤ ENNReal.ofReal M_ν) :
    jointOutputMeasure ξ ν univ ≤ ENNReal.ofReal (M_ξ * M_ν) := by
  let E_good : Set (Mat k m) := {A | ν A univ ≤ ENNReal.ofReal M_ν}
  have hE : MeasurableSet E_good :=
    (ν.measurable_coe MeasurableSet.univ) measurableSet_Iic
  classical
  let ν' : ProbabilityTheory.Kernel (Mat k m) (E m) :=
    ⟨fun A ↦ if A ∈ E_good then ν A else 0, by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have heq : (fun A ↦ (if A ∈ E_good then ν A else 0) s) =
          E_good.piecewise (fun A ↦ ν A s) (fun _ ↦ 0) := by
        funext A; by_cases hA : A ∈ E_good <;> simp [Set.piecewise, hA]
      rw [heq]
      exact Measurable.piecewise hE (ν.measurable_coe hs) measurable_const⟩
  have : ProbabilityTheory.IsFiniteKernel ν' := by
    refine ⟨⟨ENNReal.ofReal M_ν, ENNReal.ofReal_lt_top, fun A ↦ ?_⟩⟩
    change (if A ∈ E_good then ν A else 0) univ ≤ ENNReal.ofReal M_ν
    by_cases hA : A ∈ E_good
    · rw [ite_eq_left hA]; exact hA
    · rw [ite_eq_right hA]; simp
  have hae_eq : (fun A ↦ (ν A).map (Prod.mk A)) =ᵐ[ξ] (fun A ↦ (ν' A).map (Prod.mk A)) := by
    filter_upwards [hν] with A hA
    have hA' : A ∈ E_good := hA
    change (ν A).map (Prod.mk A) = (if A ∈ E_good then ν A else 0).map (Prod.mk A)
    simp [hA']
  have hbind_eq : jointOutputMeasure ξ ν = jointOutputMeasure ξ ν' :=
    Measure.bind_congr_right hae_eq
  rw [hbind_eq, jointOutputMeasure_apply ξ ν' MeasurableSet.univ]
  calc ∫⁻ A, ν' A (Prod.mk A ⁻¹' univ) ∂ξ
      = ∫⁻ A, ν' A univ ∂ξ := by rfl
    _ ≤ ∫⁻ _A, ENNReal.ofReal M_ν ∂ξ := by
        refine lintegral_mono fun A ↦ ?_
        change (if A ∈ E_good then ν A else 0) univ ≤ ENNReal.ofReal M_ν
        by_cases hA : A ∈ E_good
        · rw [ite_eq_left hA]; exact hA
        · rw [ite_eq_right hA]; simp
    _ = ENNReal.ofReal M_ν * ξ univ := lintegral_const _
    _ ≤ ENNReal.ofReal M_ν * ENNReal.ofReal M_ξ := by gcongr
    _ = ENNReal.ofReal (M_ξ * M_ν) := by
        rw [mul_comm, ← ENNReal.ofReal_mul hMξ]

instance instIsSFiniteKernel_pushPAKernel {k m : ℕ}
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] :
    ProbabilityTheory.IsSFiniteKernel (pushPAKernel σ) := by
  refine ⟨⟨fun n ↦ pushPAKernel (ProbabilityTheory.Kernel.seq σ n),
    fun n ↦ ⟨by
      obtain ⟨C, hC_lt, hC⟩ :=
        (ProbabilityTheory.Kernel.isFiniteKernel_seq σ n).exists_univ_le
      refine ⟨C, hC_lt, fun A ↦ ?_⟩
      change ((ProbabilityTheory.Kernel.seq σ n A).map (PA A)) univ ≤ C
      have hPA : Measurable (PA A) :=
        (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
      rw [Measure.map_apply hPA MeasurableSet.univ, preimage_univ]
      exact hC A⟩, ?_⟩⟩
  ext A s hs
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  rw [ProbabilityTheory.Kernel.sum_apply' _ A hs]
  change ((σ A).map (PA A)) s = ∑' n, ((ProbabilityTheory.Kernel.seq σ n A).map (PA A)) s
  rw [Measure.map_apply hPA hs]
  simp_rw [Measure.map_apply hPA hs]
  have hsum := congrArg (fun κ : ProbabilityTheory.Kernel (Mat k m) (Z k m) ↦ κ A (PA A ⁻¹' s))
    (ProbabilityTheory.Kernel.kernel_sum_seq σ).symm
  simpa only [ProbabilityTheory.Kernel.sum_apply' _ A (hPA hs)] using hsum

theorem jointOutputMeasure_eq_map_jointSpatialMeasure {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ] :
    jointOutputMeasure ξ (pushPAKernel σ) =
      (jointSpatialMeasure ξ σ).map (fun p : Mat k m × Z k m ↦ (p.1, PA p.1 p.2)) := by
  have hmap_meas : Measurable (fun p : Mat k m × Z k m ↦ (p.1, PA p.1 p.2)) :=
    measurable_fst.prodMk continuous_PA.measurable
  refine Measure.ext fun s hs ↦ ?_
  rw [jointOutputMeasure_apply ξ (pushPAKernel σ) hs,
    Measure.map_apply hmap_meas hs,
    jointSpatialMeasure_apply ξ σ (hmap_meas hs)]
  congr 1; funext A
  have hPA_A : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  change ((σ A).map (PA A)) (Prod.mk A ⁻¹' s) = _
  rw [Measure.map_apply hPA_A (measurable_prodMk_left hs)]
  rfl

instance instIsSFiniteKernel_restrictSpatialKernel {k m : ℕ}
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (E : Set (Mat k m × Z k m)) (hE : MeasurableSet E) :
    ProbabilityTheory.IsSFiniteKernel (restrictSpatialKernel σ E hE) := by
  refine ⟨⟨fun n ↦ restrictSpatialKernel (ProbabilityTheory.Kernel.seq σ n) E hE,
    fun n ↦ ⟨by
      obtain ⟨C, hC_lt, hC⟩ :=
        (ProbabilityTheory.Kernel.isFiniteKernel_seq σ n).exists_univ_le
      refine ⟨C, hC_lt, fun A ↦ ?_⟩
      exact (Measure.restrict_le_self univ).trans (hC A)⟩, ?_⟩⟩
  ext A s hs
  rw [ProbabilityTheory.Kernel.sum_apply' _ A hs]
  change (σ A).restrict (Prod.mk A ⁻¹' E) s =
    ∑' n, (ProbabilityTheory.Kernel.seq σ n A).restrict (Prod.mk A ⁻¹' E) s
  rw [Measure.restrict_apply hs]
  simp_rw [Measure.restrict_apply hs]
  have hsum := congrArg (fun κ : ProbabilityTheory.Kernel (Mat k m) (Z k m) ↦
    κ A (s ∩ Prod.mk A ⁻¹' E)) (ProbabilityTheory.Kernel.kernel_sum_seq σ).symm
  simpa only [ProbabilityTheory.Kernel.sum_apply' _ A (hs.inter (measurable_prodMk_left hE))] using hsum

theorem jointSpatialMeasure_restrictSpatialKernel {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (E : Set (Mat k m × Z k m)) (hE : MeasurableSet E) :
    jointSpatialMeasure ξ (restrictSpatialKernel σ E hE) =
      (jointSpatialMeasure ξ σ).restrict E := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, jointSpatialMeasure_apply ξ _ hs,
    jointSpatialMeasure_apply ξ σ (hs.inter hE)]
  congr 1; funext A
  change (σ A).restrict (Prod.mk A ⁻¹' E) (Prod.mk A ⁻¹' s) = _
  rw [Measure.restrict_apply (measurable_prodMk_left hs)]
  rfl

theorem bind_restrictSpatialKernel_le {k m : ℕ} (ξ : Measure (Mat k m))
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (E : Set (Mat k m × Z k m)) (hE : MeasurableSet E) :
    ξ.bind (restrictSpatialKernel σ E hE) ≤ ξ.bind σ := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.bind_apply hs (restrictSpatialKernel σ E hE).measurable.aemeasurable,
    Measure.bind_apply hs σ.measurable.aemeasurable]
  exact lintegral_mono fun A ↦ Measure.restrict_le_self s

theorem pushPAKernel_restrictSpatialKernel_le {k m : ℕ}
    (σ : ProbabilityTheory.Kernel (Mat k m) (Z k m))
    [ProbabilityTheory.IsSFiniteKernel σ]
    (E : Set (Mat k m × Z k m)) (hE : MeasurableSet E) (A : Mat k m) :
    pushPAKernel (restrictSpatialKernel σ E hE) A ≤ pushPAKernel σ A := by
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  change ((σ A).restrict (Prod.mk A ⁻¹' E)).map (PA A) s ≤ (σ A).map (PA A) s
  rw [Measure.map_apply hPA hs, Measure.map_apply hPA hs]
  exact Measure.restrict_le_self _

theorem BallBoundAt.of_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ' μ : Measure X} {D C t : ℝ} (hle : μ' ≤ μ) (h : BallBoundAt μ D C t) :
    BallBoundAt μ' D C t := fun x ↦ (hle _).trans (h x)

theorem AllScaleBallBound.of_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ' μ : Measure X} {D C : ℝ} (hle : μ' ≤ μ) (h : AllScaleBallBound μ D C) :
    AllScaleBallBound μ' D C := fun t ht0 ht1 ↦ (h t ht0 ht1).of_le hle

theorem AllScaleBallBound.mono_exp {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {D₁ D₂ C : ℝ} (hC : 0 ≤ C) (hD : D₁ ≤ D₂) (h : AllScaleBallBound μ D₂ C) :
    AllScaleBallBound μ D₁ C := by
  intro t ht0 ht1 x
  refine (h t ht0 ht1 x).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : t ^ D₂ ≤ t ^ D₁ := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hD
  exact mul_le_mul_of_nonneg_left hpow hC

/-! ### Dyadic cubes, counting, and witness-in-occupied-cell ball bounds -/

theorem measurable_spatialCell {k m : ℕ} (j : ℕ) : Measurable (@spatialCell k m j) := by
  unfold spatialCell
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_) (measurable_pi_iff.mpr fun i ↦ ?_)
  · exact Int.measurable_floor.comp (measurable_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_fst))
  · exact Int.measurable_floor.comp (measurable_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd))

theorem measurable_outputCell {m : ℕ} (j : ℕ) : Measurable (@outputCell m j) := by
  unfold outputCell
  exact measurable_pi_iff.mpr fun i ↦ Int.measurable_floor.comp
    (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)

theorem measurable_horizCell {k : ℕ} (j : ℕ) : Measurable (@horizCell k j) := by
  unfold horizCell
  exact measurable_pi_iff.mpr fun i ↦ Int.measurable_floor.comp
    (measurable_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)

theorem measurableSet_spatialCube {k m : ℕ} (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (spatialCube j q) :=
  (measurable_spatialCell j) (measurableSet_singleton q)

theorem measurableSet_outputCube {m : ℕ} (j : ℕ) (q : Fin m → ℤ) :
    MeasurableSet (outputCube j q) :=
  (measurable_outputCell j) (measurableSet_singleton q)

theorem measurableSet_horizCube {k : ℕ} (j : ℕ) (q : Fin k → ℤ) :
    MeasurableSet (horizCube j q) :=
  (measurable_horizCell j) (measurableSet_singleton q)

theorem spatialCube_disjoint {k m : ℕ} {j : ℕ} {q₁ q₂ : (Fin k → ℤ) × (Fin m → ℤ)}
    (h : q₁ ≠ q₂) : Disjoint (spatialCube j q₁) (spatialCube j q₂) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ h (hx1.symm.trans hx2)

theorem outputCube_disjoint {m : ℕ} {j : ℕ} {q₁ q₂ : Fin m → ℤ}
    (h : q₁ ≠ q₂) : Disjoint (outputCube j q₁) (outputCube j q₂) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ h (hx1.symm.trans hx2)

theorem horizCube_disjoint {k : ℕ} {j : ℕ} {q₁ q₂ : Fin k → ℤ}
    (h : q₁ ≠ q₂) : Disjoint (horizCube j q₁) (horizCube j q₂) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ h (hx1.symm.trans hx2)

private lemma abs_sub_le_inv_two_pow_of_floor_eq {j : ℕ} {a b : ℝ}
    (h : ⌊(2 : ℝ) ^ j * a⌋ = ⌊(2 : ℝ) ^ j * b⌋) :
    |a - b| ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have ha1 : (⌊(2 : ℝ) ^ j * a⌋ : ℝ) ≤ (2 : ℝ) ^ j * a := Int.floor_le _
  have ha2 : (2 : ℝ) ^ j * a < (⌊(2 : ℝ) ^ j * a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hb1 : (⌊(2 : ℝ) ^ j * a⌋ : ℝ) ≤ (2 : ℝ) ^ j * b := h ▸ Int.floor_le _
  have hb2 : (2 : ℝ) ^ j * b < (⌊(2 : ℝ) ^ j * a⌋ : ℝ) + 1 := h ▸ Int.lt_floor_add_one _
  have hdiff : |(2 : ℝ) ^ j * (a - b)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos h2j] at hdiff
  calc |a - b| = (2 : ℝ) ^ (-(j : ℤ)) * ((2 : ℝ) ^ j * |a - b|) := by
        rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ h2j.ne', one_mul]
    _ ≤ (2 : ℝ) ^ (-(j : ℤ)) * 1 := by gcongr
    _ = (2 : ℝ) ^ (-(j : ℤ)) := mul_one _

private lemma dist_le_sqrt_mul_of_floor_eq {d : ℕ} {j : ℕ} {u v : E d}
    (h : ∀ i : Fin d, ⌊(2 : ℝ) ^ j * u i⌋ = ⌊(2 : ℝ) ^ j * v i⌋) :
    dist u v ≤ Real.sqrt d * (2 : ℝ) ^ (-(j : ℤ)) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hr : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) := by positivity
  have hsum : ∑ i : Fin d, ‖(u - v) i‖ ^ 2 ≤ (d : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ 2 := by
    calc ∑ i : Fin d, ‖(u - v) i‖ ^ 2
        ≤ ∑ _i : Fin d, ((2 : ℝ) ^ (-(j : ℤ))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have habs : |u i - v i| ≤ (2 : ℝ) ^ (-(j : ℤ)) := abs_sub_le_inv_two_pow_of_floor_eq (h i)
          simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (u i - v i)]) habs
      _ = (d : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ 2 := by simp
  calc √(∑ i : Fin d, ‖(u - v) i‖ ^ 2)
      ≤ √((d : ℝ) * ((2 : ℝ) ^ (-(j : ℤ))) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * (2 : ℝ) ^ (-(j : ℤ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr]

theorem spatialCube_dist_le {k m : ℕ} {j : ℕ} {q : (Fin k → ℤ) × (Fin m → ℤ)}
    {x y : Z k m} (hx : x ∈ spatialCube j q) (hy : y ∈ spatialCube j q) :
    dist x y ≤ Real.sqrt (max k m) * (2 : ℝ) ^ (-(j : ℤ)) := by
  have heq : spatialCell j x = spatialCell j y := hx.trans hy.symm
  have h1 : dist x.1 y.1 ≤ Real.sqrt k * (2 : ℝ) ^ (-(j : ℤ)) :=
    dist_le_sqrt_mul_of_floor_eq fun i ↦ congrFun (congrArg Prod.fst heq) i
  have h2 : dist x.2 y.2 ≤ Real.sqrt m * (2 : ℝ) ^ (-(j : ℤ)) :=
    dist_le_sqrt_mul_of_floor_eq fun i ↦ congrFun (congrArg Prod.snd heq) i
  rw [Prod.dist_eq]
  refine max_le (h1.trans ?_) (h2.trans ?_)
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast le_max_left k m)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast le_max_right k m)) (by positivity)

theorem outputCube_dist_le {m : ℕ} {j : ℕ} {q : Fin m → ℤ}
    {u v : E m} (hu : u ∈ outputCube j q) (hv : v ∈ outputCube j q) :
    dist u v ≤ Real.sqrt m * (2 : ℝ) ^ (-(j : ℤ)) :=
  dist_le_sqrt_mul_of_floor_eq fun i ↦ congrFun (hu.trans hv.symm) i

/-- Every spatial cube of side `2⁻ʲ` is the finite disjoint union of `2^{k+m}` child cubes of
side `2^{-(j+1)}`. -/
theorem spatialCube_eq_biUnion_children {k m : ℕ} (j : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    ∃ ch : Finset ((Fin k → ℤ) × (Fin m → ℤ)),
      spatialCube j q = ⋃ q' ∈ ch, spatialCube (j + 1) q' ∧
      ∀ q' ∈ ch, spatialCube (j + 1) q' ⊆ spatialCube j q := by
  let ch1 : Finset (Fin k → ℤ) :=
    Fintype.piFinset fun i : Fin k ↦ ({2 * q.1 i, 2 * q.1 i + 1} : Finset ℤ)
  let ch2 : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun i : Fin m ↦ ({2 * q.2 i, 2 * q.2 i + 1} : Finset ℤ)
  refine ⟨ch1 ×ˢ ch2, ?_, ?_⟩
  · have hfloor_double : ∀ (a : ℝ) (n : ℤ),
        ⌊(2 : ℝ) ^ j * a⌋ = n ↔
          ⌊(2 : ℝ) ^ (j + 1) * a⌋ = 2 * n ∨ ⌊(2 : ℝ) ^ (j + 1) * a⌋ = 2 * n + 1 := by
      intro a n
      have hpow : (2 : ℝ) ^ (j + 1) * a = 2 * ((2 : ℝ) ^ j * a) := by ring
      rw [hpow]
      set t := (2 : ℝ) ^ j * a
      constructor
      · intro hn
        have h1 : (n : ℝ) ≤ t := hn ▸ Int.floor_le t
        have h2 : t < (n : ℝ) + 1 := hn ▸ Int.lt_floor_add_one t
        by_cases hmid : 2 * t < (2 * n + 1 : ℤ)
        · left; rw [Int.floor_eq_iff]; push_cast at hmid ⊢; constructor <;> linarith
        · right; rw [Int.floor_eq_iff]; push_cast at hmid ⊢; constructor <;> linarith
      · rintro (h | h)
        · rw [Int.floor_eq_iff] at h ⊢; push_cast at h; constructor <;> linarith
        · rw [Int.floor_eq_iff] at h ⊢; push_cast at h; constructor <;> linarith
    ext x
    simp only [spatialCube, spatialCell, mem_ofPred_eq, mem_iUnion₂, Finset.mem_product,
      Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, funext_iff,
      ch1, ch2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨spatialCell (j + 1) x, ⟨fun i ↦ (hfloor_double (x.1 i) (q.1 i)).mp (h1 i),
        fun i ↦ (hfloor_double (x.2 i) (q.2 i)).mp (h2 i)⟩, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    · rintro ⟨q', ⟨hq1, hq2⟩, hx1, hx2⟩
      refine ⟨fun i ↦ (hfloor_double (x.1 i) (q.1 i)).mpr ?_,
        fun i ↦ (hfloor_double (x.2 i) (q.2 i)).mpr ?_⟩
      · have h := hq1 i; rw [← hx1 i] at h; exact h
      · have h := hq2 i; rw [← hx2 i] at h; exact h
  · intro q' hq' x hx
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
      ch1, ch2] at hq'
    simp only [spatialCube, spatialCell, mem_ofPred_eq, Prod.ext_iff, funext_iff] at hx ⊢
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h := hq'.1 i; rw [← hx.1 i] at h
      have hpow : (2 : ℝ) ^ (j + 1) * x.1 i = 2 * ((2 : ℝ) ^ j * x.1 i) := by ring
      rw [hpow] at h
      rcases h with h | h <;> rw [Int.floor_eq_iff] at h ⊢ <;> push_cast at h <;> constructor <;> linarith
    · have h := hq'.2 i; rw [← hx.2 i] at h
      have hpow : (2 : ℝ) ^ (j + 1) * x.2 i = 2 * ((2 : ℝ) ^ j * x.2 i) := by ring
      rw [hpow] at h
      rcases h with h | h <;> rw [Int.floor_eq_iff] at h ⊢ <;> push_cast at h <;> constructor <;> linarith

private lemma floor_cell_closedBall_card_le {d : ℕ} {R : ℝ} (hR : 0 < R) (j : ℕ) :
    let f : E d → (Fin d → ℤ) := fun u i ↦ ⌊(2 : ℝ) ^ j * u i⌋
    (f '' Metric.closedBall (0 : E d) R).Finite ∧
      ((f '' Metric.closedBall (0 : E d) R).ncard : ℝ) ≤
        (4 * R + 6) ^ d * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(d : ℝ)) := by
  intro f
  let M : ℤ := ⌈(2 : ℝ) ^ j * R⌉ + 1
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-M) M
  have hsub : f '' Metric.closedBall (0 : E d) R ⊆ (S : Set (Fin d → ℤ)) := by
    rintro _ ⟨u, hu, rfl⟩
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, S]
    intro i
    have hui : |u i| ≤ R := by
      have h1 : ‖u i‖ ≤ ‖u‖ := PiLp.norm_apply_le u i
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      simpa [Real.norm_eq_abs] using h1.trans hu
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hmul : |(2 : ℝ) ^ j * u i| ≤ (2 : ℝ) ^ j * R := by
      rw [abs_mul, abs_of_pos h2j]; exact mul_le_mul_of_nonneg_left hui h2j.le
    rw [abs_le] at hmul
    have hceil : (2 : ℝ) ^ j * R ≤ (⌈(2 : ℝ) ^ j * R⌉ : ℝ) := Int.le_ceil _
    constructor
    · exact Int.le_floor.mpr (by push_cast [M]; linarith)
    · exact Int.floor_le_iff.mpr (by push_cast [M]; linarith)
  refine ⟨S.finite_toSet.subset hsub, ?_⟩
  have hcard_le : (f '' Metric.closedBall (0 : E d) R).ncard ≤ S.card := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard hsub S.finite_toSet
  have hM_nn : (0 : ℤ) ≤ M := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ j * R := by positivity
    have h1 : (0 : ℤ) ≤ ⌈(2 : ℝ) ^ j * R⌉ := Int.ceil_nonneg this
    omega
  have hIcc_card : ((Finset.Icc (-M) M).card : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by
    rw [Int.card_Icc]
    have hnn : (0 : ℤ) ≤ M + 1 - -M := by omega
    have heq : (M + 1 - -M).toNat = (2 * M + 1).toNat := by congr 1; omega
    rw [heq]
    have h2nn : (0 : ℤ) ≤ 2 * M + 1 := by omega
    exact_mod_cast Int.toNat_of_nonneg h2nn
  have hScard : (S.card : ℝ) = ((2 * M + 1 : ℤ) : ℝ) ^ d := by
    simp only [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, hIcc_card]
  have hM_bound : ((2 * M + 1 : ℤ) : ℝ) ≤ (4 * R + 6) * (2 : ℝ) ^ j := by
    have hlt : (⌈(2 : ℝ) ^ j * R⌉ : ℝ) < (2 : ℝ) ^ j * R + 1 := Int.ceil_lt_add_one _
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hcast : ((2 * M + 1 : ℤ) : ℝ) = 2 * ((⌈(2 : ℝ) ^ j * R⌉ : ℝ) + 1) + 1 := by
      push_cast [M]; ring
    nlinarith
  have hrpow_eq : ((2 : ℝ) ^ j) ^ d = ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(d : ℝ)) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_neg (by positivity), Real.rpow_natCast,
      inv_pow, inv_inv]
  calc ((f '' Metric.closedBall (0 : E d) R).ncard : ℝ)
      ≤ (S.card : ℝ) := by exact_mod_cast hcard_le
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ d := hScard
    _ ≤ ((4 * R + 6) * (2 : ℝ) ^ j) ^ d := by
        refine pow_le_pow_left₀ ?_ hM_bound d
        have : (0 : ℤ) ≤ 2 * M + 1 := by omega
        exact_mod_cast this
    _ = (4 * R + 6) ^ d * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(d : ℝ)) := by
        rw [mul_pow, hrpow_eq]

/-- Number of output dyadic `2⁻ʲ`-cubes meeting `closedBall 0 R_o` is `O(2^{j m})`. -/
theorem outputCell_closedBall_card_le {m : ℕ} {R_o : ℝ} (hR : 0 < R_o) :
    ∃ C > 0, ∀ j : ℕ, (outputCell j '' Metric.closedBall (0 : E m) R_o).Finite ∧
      ((outputCell j '' Metric.closedBall (0 : E m) R_o).ncard : ℝ) ≤
        C * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ)) :=
  ⟨(4 * R_o + 6) ^ m, by positivity, fun j ↦ floor_cell_closedBall_card_le hR j⟩

/-- Number of spatial dyadic `2⁻ʲ`-cubes meeting `closedBall 0 R_s` is `O(2^{j (k+m)})`. -/
theorem spatialCell_closedBall_card_le {k m : ℕ} {R_s : ℝ} (hR : 0 < R_s) :
    ∃ C > 0, ∀ j : ℕ, (spatialCell j '' Metric.closedBall (0 : Z k m) R_s).Finite ∧
      ((spatialCell j '' Metric.closedBall (0 : Z k m) R_s).ncard : ℝ) ≤
        C * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-((k + m : ℕ) : ℝ)) := by
  refine ⟨(4 * R_s + 6) ^ (k + m), by positivity, fun j ↦ ?_⟩
  have hk := floor_cell_closedBall_card_le (d := k) hR j
  have hm := floor_cell_closedBall_card_le (d := m) hR j
  let f1 : E k → (Fin k → ℤ) := fun u i ↦ ⌊(2 : ℝ) ^ j * u i⌋
  let f2 : E m → (Fin m → ℤ) := fun u i ↦ ⌊(2 : ℝ) ^ j * u i⌋
  have hsub : spatialCell j '' Metric.closedBall (0 : Z k m) R_s ⊆
      (f1 '' Metric.closedBall (0 : E k) R_s) ×ˢ (f2 '' Metric.closedBall (0 : E m) R_s) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hx
    exact ⟨⟨x.1, hx.1, rfl⟩, ⟨x.2, hx.2, rfl⟩⟩
  refine ⟨(hk.1.prod hm.1).subset hsub, ?_⟩
  have hnc : (spatialCell j '' Metric.closedBall (0 : Z k m) R_s).ncard ≤
      (f1 '' Metric.closedBall (0 : E k) R_s).ncard *
      (f2 '' Metric.closedBall (0 : E m) R_s).ncard := by
    calc (spatialCell j '' Metric.closedBall (0 : Z k m) R_s).ncard
        ≤ ((f1 '' Metric.closedBall (0 : E k) R_s) ×ˢ
            (f2 '' Metric.closedBall (0 : E m) R_s)).ncard :=
          Set.ncard_le_ncard hsub (hk.1.prod hm.1)
      _ = _ := Set.ncard_prod
  calc ((spatialCell j '' Metric.closedBall (0 : Z k m) R_s).ncard : ℝ)
      ≤ ((f1 '' Metric.closedBall (0 : E k) R_s).ncard : ℝ) *
          ((f2 '' Metric.closedBall (0 : E m) R_s).ncard : ℝ) := by exact_mod_cast hnc
    _ ≤ ((4 * R_s + 6) ^ k * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(k : ℝ))) *
          ((4 * R_s + 6) ^ m * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-(m : ℝ))) :=
        mul_le_mul hk.2 hm.2 (Nat.cast_nonneg _) (by positivity)
    _ = (4 * R_s + 6) ^ (k + m) * ((2 : ℝ) ^ (-(j : ℤ))) ^ (-((k + m : ℕ) : ℝ)) := by
        rw [pow_add, Nat.cast_add, neg_add, Real.rpow_add (by positivity)]
        ring

private lemma floor_sub_abs_le_two {j : ℕ} {a b : ℝ} (h : |a - b| ≤ (2 : ℝ) ^ (-(j : ℤ))) :
    ⌊(2 : ℝ) ^ j * b⌋ - 2 ≤ ⌊(2 : ℝ) ^ j * a⌋ ∧ ⌊(2 : ℝ) ^ j * a⌋ ≤ ⌊(2 : ℝ) ^ j * b⌋ + 2 := by
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hmul : |(2 : ℝ) ^ j * a - (2 : ℝ) ^ j * b| ≤ 1 := by
    have : (2 : ℝ) ^ j * a - (2 : ℝ) ^ j * b = (2 : ℝ) ^ j * (a - b) := by ring
    rw [this, abs_mul, abs_of_pos h2j]
    calc (2 : ℝ) ^ j * |a - b| ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (-(j : ℤ)) := by gcongr
      _ = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ h2j.ne']
  rw [abs_le] at hmul
  have hb1 : (⌊(2 : ℝ) ^ j * b⌋ : ℝ) ≤ (2 : ℝ) ^ j * b := Int.floor_le _
  have hb2 : (2 : ℝ) ^ j * b < (⌊(2 : ℝ) ^ j * b⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · exact Int.le_floor.mpr (by push_cast; linarith)
  · exact Int.floor_le_iff.mpr (by push_cast; linarith)

/-- Witness-in-occupied-cell: if every spatial `2⁻ʲ`-cube meeting the support of `μ` has mass
at most `M`, then every ball of radius `2⁻ʲ` has `μ`-mass at most `C_{k, m} * M`. -/
theorem ballBound_of_spatialCube_bound {k m : ℕ} :
    ∃ C > 0, ∀ (j : ℕ) (μ : Measure (Z k m)) (M : ℝ), 0 ≤ M →
      (∀ q, μ (spatialCube j q) ≤ ENNReal.ofReal M) →
      ∀ x : Z k m, μ (Metric.closedBall x ((2 : ℝ) ^ (-(j : ℤ)))) ≤ ENNReal.ofReal (C * M) := by
  refine ⟨(5 : ℝ) ^ (k + m), by positivity, fun j μ M hM hcube x ↦ ?_⟩
  let q0 := spatialCell j x
  let S1 : Finset (Fin k → ℤ) :=
    Fintype.piFinset fun i : Fin k ↦ Finset.Icc (q0.1 i - 2) (q0.1 i + 2)
  let S2 : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun i : Fin m ↦ Finset.Icc (q0.2 i - 2) (q0.2 i + 2)
  have hcov : Metric.closedBall x ((2 : ℝ) ^ (-(j : ℤ))) ⊆
      ⋃ q ∈ (S1 ×ˢ S2), spatialCube j q := by
    intro y hy
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hy
    refine mem_iUnion₂.mpr ⟨spatialCell j y, ?_, rfl⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, S1, S2]
    refine ⟨fun i ↦ floor_sub_abs_le_two ?_, fun i ↦ floor_sub_abs_le_two ?_⟩
    · have h1 : ‖(y.1 - x.1) i‖ ≤ ‖y.1 - x.1‖ := PiLp.norm_apply_le (y.1 - x.1) i
      simpa [Real.norm_eq_abs, dist_eq_norm] using h1.trans hy.1
    · have h1 : ‖(y.2 - x.2) i‖ ≤ ‖y.2 - x.2‖ := PiLp.norm_apply_le (y.2 - x.2) i
      simpa [Real.norm_eq_abs, dist_eq_norm] using h1.trans hy.2
  have hfive : ∀ a : ℤ, (Finset.Icc (a - 2) (a + 2)).card = 5 := fun a ↦ by
    rw [Int.card_Icc]; omega
  have hcard : ((S1 ×ˢ S2).card : ℝ) = (5 : ℝ) ^ (k + m) := by
    simp only [Finset.card_product, S1, S2, Fintype.card_piFinset, hfive, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  calc μ (Metric.closedBall x ((2 : ℝ) ^ (-(j : ℤ))))
      ≤ μ (⋃ q ∈ (S1 ×ˢ S2), spatialCube j q) := measure_mono hcov
    _ ≤ ∑ q ∈ (S1 ×ˢ S2), μ (spatialCube j q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ (S1 ×ˢ S2), ENNReal.ofReal M := Finset.sum_le_sum fun q _ ↦ hcube q
    _ = ((S1 ×ˢ S2).card : ℝ≥0∞) * ENNReal.ofReal M := by simp
    _ = ENNReal.ofReal ((5 : ℝ) ^ (k + m) * M) := by
        rw [ENNReal.ofReal_mul (by positivity), ← hcard, ENNReal.ofReal_natCast]

/-- Witness-in-occupied-cell for output `2⁻ʲ`-cubes: if every output `2⁻ʲ`-cube has `ν`-mass
at most `M`, then every ball of radius `2⁻ʲ` has `ν`-mass at most `C_m * M`. -/
theorem ballBound_of_outputCube_bound {m : ℕ} :
    ∃ C > 0, ∀ (j : ℕ) (ν : Measure (E m)) (M : ℝ), 0 ≤ M →
      (∀ q, ν (outputCube j q) ≤ ENNReal.ofReal M) →
      ∀ u : E m, ν (Metric.closedBall u ((2 : ℝ) ^ (-(j : ℤ)))) ≤ ENNReal.ofReal (C * M) := by
  refine ⟨(5 : ℝ) ^ m, by positivity, fun j ν M hM hcube u ↦ ?_⟩
  let q0 := outputCell j u
  let S : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun i : Fin m ↦ Finset.Icc (q0 i - 2) (q0 i + 2)
  have hcov : Metric.closedBall u ((2 : ℝ) ^ (-(j : ℤ))) ⊆
      ⋃ q ∈ S, outputCube j q := by
    intro v hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    refine mem_iUnion₂.mpr ⟨outputCell j v, ?_, rfl⟩
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, S]
    intro i
    have h1 : ‖(v - u) i‖ ≤ ‖v - u‖ := PiLp.norm_apply_le (v - u) i
    exact floor_sub_abs_le_two (by simpa [Real.norm_eq_abs] using h1.trans hv)
  have hfive : ∀ a : ℤ, (Finset.Icc (a - 2) (a + 2)).card = 5 := fun a ↦ by
    rw [Int.card_Icc]; omega
  have hcard : (S.card : ℝ) = (5 : ℝ) ^ m := by
    simp only [S, Fintype.card_piFinset, hfive, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  calc ν (Metric.closedBall u ((2 : ℝ) ^ (-(j : ℤ))))
      ≤ ν (⋃ q ∈ S, outputCube j q) := measure_mono hcov
    _ ≤ ∑ q ∈ S, ν (outputCube j q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ S, ENNReal.ofReal M := Finset.sum_le_sum fun q _ ↦ hcube q
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal M := by simp
    _ = ENNReal.ofReal ((5 : ℝ) ^ m * M) := by
        rw [ENNReal.ofReal_mul (by positivity), ← hcard, ENNReal.ofReal_natCast]

end NullSections
