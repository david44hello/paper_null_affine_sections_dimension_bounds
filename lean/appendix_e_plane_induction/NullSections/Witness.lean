-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.LinePrinted
public import NullSections.CutoffPrinted
public import NullSections.Sharp
public import NullSections.Frostman
public import NullSections.HyperLaw
public import NullSections.GraphTransport
public import NullSections.Fixed
public import NullSections.Size
public import NullSections.Density

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

open ProbabilityTheory

private lemma wi_rotate_one {n p : ℕ} (V : Gr n p) : rotate (1 : Ortho n) V = V := by
  apply Subtype.ext
  change Submodule.map (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)) V.1 = V.1
  rw [Matrix.toLpLin_one, Submodule.map_id]

attribute [local instance] matrixVolume_isAddHaarMeasure

private lemma wi_sigmaCompact (k m : ℕ) : SigmaCompactSpace (Mat k m) :=
  inferInstanceAs (SigmaCompactSpace (Fin m → Fin k → ℝ))

private lemma wi_locallyCompact (k m : ℕ) : LocallyCompactSpace (Mat k m) :=
  inferInstanceAs (LocallyCompactSpace (Fin m → Fin k → ℝ))

attribute [local instance] wi_sigmaCompact wi_locallyCompact

/-- The matrix law of a box of positive radius is not zero. -/
private lemma wi_law_pos (k m : ℕ) {B : ℝ} (hB : 0 < B) : 0 < matrixLaw k m B univ := by
  rw [matrixLaw, Measure.restrict_apply_univ]
  apply Measure.measure_pos_of_mem_nhds (matrixVolume k m) (x := 0)
  refine mem_of_superset (Metric.closedBall_mem_nhds (0 : Mat k m) hB) fun A hA ↦ ?_
  exact (Matrix.norm_le_iff hB.le).mp (mem_closedBall_zero_iff.mp hA)

private lemma wi_ball_mono {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {s M M' : ℝ} (hM : M ≤ M') (h : AllScaleBallBound μ s M) :
    AllScaleBallBound μ s M' := fun t ht ht1 x ↦
  (h t ht ht1 x).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg ht.le _)))

private lemma wi_valid_mono {k m j : ℕ} {s B M M' : ℝ} {P : Chart k m} (hM : M ≤ M')
    (h : P.Valid j s B M) : P.Valid j s B M' :=
  ⟨h.compact, h.chart, h.onK, h.bounded.mono fun _ hA ↦ hA.trans (ENNReal.ofReal_le_ofReal hM),
    h.growth.mono fun _ hA ↦ wi_ball_mono hM hA, h.zero⟩

/-- A compact set of dimension above s whose points lie on null sections for almost every plane
gives a valid chart of positive mass for the matrix law on the unit box. -/
private lemma wi_chart {k m j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : 0 < s) {K : Set (E (m+k))}
    (hK : IsCompact K) (hdim : ENNReal.ofReal s < dimH K)
    (hnull : ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m), nullSet K j V = K) :
    ∃ (P : Chart k m) (M : ℝ), P.ξ = matrixLaw k m 1 ∧ Selected K j s 1 M P := by
  obtain ⟨C, _, μ, hμ, hon⟩ := spatial_frostman hs K hK.measurableSet hdim
  have : IsFiniteMeasure (matrixLaw k m 1) := matrixLaw_isFinite k m 1
  refine selected_of_graph_kernel (C := C) hK hj hs zero_lt_one 1 (matrixLaw k m 1)
    (matrixLaw_compl_matBox k m 1) (wi_law_pos k m zero_lt_one)
    (Kernel.const _ (μ : Measure (E (m+k)))) ?_
  have hA : ∀ᵐ A ∂matrixLaw k m 1, nullSet K j (graphSubspace A) = K :=
    ae_restrict_of_ae (graph_law hnull)
  filter_upwards [hA] with A hA
  rw [Kernel.const_apply, wi_rotate_one, hA]
  exact ⟨inferInstance, hμ, hon⟩

/-- The total mass bounds the projected measure at exponent zero. -/
private lemma wi_out {k m : ℕ} {P : Chart k m} {M : ℝ} {A : Mat k m}
    (h : P.σ A univ ≤ ENNReal.ofReal M) : AllScaleBallBound (P.out A) 0 M := by
  intro t _ _ x
  have hPA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  rw [Real.rpow_zero, mul_one]
  change (P.σ A).map (PA A) _ ≤ _
  rw [Measure.map_apply hPA measurableSet_closedBall]
  exact (measure_mono (subset_univ _)).trans h

/-- A chart of positive mass on null sections that satisfies every condition which
LineInput and CutoffPrinted place on a chart, with m = 1, k = 4 and j = 2. -/
theorem premises_example :
    ∃ (R : Chart 4 1) (B M : ℝ), 0 < B ∧ 0 < M ∧ 0 < R.mass ∧
      R.Valid 2 (5/2) B M ∧ R.ξ = matrixLaw 4 1 B ∧ (∀ A ∉ matBox 4 1 B, R.σ A = 0) ∧
      AllScaleBallBound R.avg (5/2) M ∧
      (∀ᵐ A ∂R.ξ, AllScaleBallBound (R.out A) (((1:ℕ):ℝ)-1) M) := by
  obtain ⟨K, hK, hdim, hnull⟩ := sharp_set 1 4 2 le_rfl one_le_two (by norm_num)
  have hd : ENNReal.ofReal (5/2) < dimH K := by
    have h3 : dimH K = ENNReal.ofReal 3 := by
      rw [hdim, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, ENNReal.ofReal_natCast]
      norm_num
    rw [h3]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  obtain ⟨P, M, hξ, hP⟩ := wi_chart one_le_two (show (0:ℝ) < 5/2 by norm_num) hK hd hnull
  -- The kernel is set to zero off the box, which has full measure.
  have hS : MeasurableSet (Prod.fst ⁻¹' matBox 4 1 1 : Set (Sample 4 1)) :=
    measurable_fst (measurableSet_matBox 4 1 1)
  let R := P.cut _ hS
  let M' := max M (M * (P.ξ univ).toReal)
  have hv : R.Valid 2 (5/2) 1 M := hP.valid.cut hS
  have hv' : R.Valid 2 (5/2) 1 M' := wi_valid_mono (le_max_left _ _) hv
  refine ⟨R, 1, M', zero_lt_one, hP.mpos.trans_le (le_max_left _ _), ?_, hv', hξ, ?_,
    wi_ball_mono (le_max_right _ _) (hv.avg_growth hP.mpos.le), ?_⟩
  · have hj : R.joint = P.joint.restrict (Prod.fst ⁻¹' matBox 4 1 1) :=
      jointSpatialMeasure_restrictSpatialKernel P.ξ P.σ _ hS
    have h0 : P.joint (Prod.fst ⁻¹' matBox 4 1 1)ᶜ = 0 := by
      rw [Chart.joint, jointSpatialMeasure_apply _ _ hS.compl]
      apply lintegral_eq_zero_of_ae_eq_zero
      have hbox : ∀ᵐ A ∂P.ξ, A ∈ matBox 4 1 1 := ae_iff.mpr hP.valid.chart
      filter_upwards [hbox] with A hA
      have he : Prod.mk A ⁻¹' (Prod.fst ⁻¹' matBox 4 1 1 : Set (Sample 4 1))ᶜ = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ hx hA
      rw [he, measure_empty]
      rfl
    rw [Chart.mass, hj, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr h0)]
    exact hP.nonzero
  · intro A hA
    change (P.σ A).restrict (Prod.mk A ⁻¹' (Prod.fst ⁻¹' matBox 4 1 1)) = 0
    have he : Prod.mk A ⁻¹' (Prod.fst ⁻¹' matBox 4 1 1 : Set (Sample 4 1)) = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hA hx
    rw [he, Measure.restrict_empty]
  · filter_upwards [hv'.bounded] with A hA
    rw [Nat.cast_one, sub_self]
    exact wi_out hA

end NullSections
