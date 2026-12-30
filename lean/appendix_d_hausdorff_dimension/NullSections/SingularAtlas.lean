-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Haar
public import NullSections.Atlas
public import NullSections.Targets

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Countable stability in graph coordinates

We use just the permutation charts to cover the exceptional set. Neither the predicate
nor any of the covering sets needs to be measurable. The dimension argument only
uses the forward Lipschitz estimates in Atlas. For the measure argument we first
isolate the bounded chart hypothesis, then prove it by comparing Haar probability
with Hausdorff measure in the projection metric.
-/

variable {m k : ℕ}
  {R : Gr (m + k) k → Prop}
  {T : Matrix.orthogonalGroup (Fin (m + k)) ℝ → ℕ → Set (Mat k m)}

theorem subset_iUnion_perm_graphSubspace
    (hcover : ∀ Q A, R (rotate Q (graphSubspace A)) → ∃ i, A ∈ T Q i) :
    {V | R V} ⊆ ⋃ σ : Equiv.Perm (Fin (m + k)), ⋃ i,
      (rotate (permOrth σ) ∘ graphSubspace) '' T (permOrth σ) i := by
  intro V hV
  obtain ⟨σ, A, rfl⟩ := exists_perm_graphSubspace_of_Gr V
  obtain ⟨i, hi⟩ := hcover (permOrth σ) A hV
  exact mem_iUnion.mpr ⟨σ, mem_iUnion.mpr ⟨i, A, hi, rfl⟩⟩

/-- A strict dimension lower bound survives in at least one chart piece. -/
theorem exists_lt_dimH_of_chartCover {d : ℝ≥0∞}
    (hcover : ∀ Q A, R (rotate Q (graphSubspace A)) → ∃ i, A ∈ T Q i)
    (hd : d < dimH {V | R V}) : ∃ Q i, d < dimH (T Q i) := by
  by_contra! h
  refine hd.not_ge ((dimH_mono (subset_iUnion_perm_graphSubspace hcover)).trans ?_)
  rw [dimH_iUnion]
  refine iSup_le fun σ ↦ ?_
  rw [dimH_iUnion]
  refine iSup_le fun i ↦ ?_
  have hlip := (lipschitzWith_rotate (k := k) (permOrth σ)).comp (lipschitzWith_graphSubspace m k)
  exact (hlip.dimH_image_le _).trans (h (permOrth σ) i)

/-- Null sets for matrix volume in bounded regions give null sets of planes. -/
def GraphChartAC (m k : ℕ) : Prop :=
  ∀ (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ) (S : Set (Mat k m)),
    Bornology.IsBounded S → matrixVolume k m S = 0 →
      grassmannian (m + k) k (Nat.le_add_left k m) ((rotate Q ∘ graphSubspace) '' S) = 0

-- The entrywise norm induces the product topology on the matrix entries.
private local instance atlasBorel :
    @BorelSpace (Mat k m) (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

/-- For countable stability of nullity it suffices to transfer bounded measurable
supersets of the matrix-null pieces, cut out using closed balls. -/
theorem grassmannian_null_of_chartCover_of_measurable_ac
    (hac : ∀ (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ) (S : Set (Mat k m)),
      MeasurableSet S → Bornology.IsBounded S → matrixVolume k m S = 0 →
        grassmannian (m + k) k (Nat.le_add_left k m) ((rotate Q ∘ graphSubspace) '' S) = 0)
    (hcover : ∀ Q A, R (rotate Q (graphSubspace A)) → ∃ i, A ∈ T Q i)
    (hnull : ∀ Q i, matrixVolume k m (T Q i) = 0) :
    grassmannian (m + k) k (Nat.le_add_left k m) {V | R V} = 0 := by
  refine measure_mono_null (subset_iUnion_perm_graphSubspace hcover)
    (measure_iUnion_null fun σ ↦ measure_iUnion_null fun i ↦ ?_)
  obtain ⟨S, hsub, hS, h0⟩ := exists_measurable_superset_of_null (hnull (permOrth σ) i)
  refine measure_mono_null (image_mono hsub) ?_
  have heq : S = ⋃ n : ℕ, S ∩ Metric.closedBall (0 : Mat k m) n := by
    rw [← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ]
  rw [heq, image_iUnion]
  exact measure_iUnion_null fun n ↦ hac (permOrth σ) _ (hS.inter measurableSet_closedBall)
    (Metric.isBounded_closedBall.subset inter_subset_right) (measure_mono_null inter_subset_left h0)

theorem false_of_chartCover_of_ac (hac : GraphChartAC m k)
    (hcover : ∀ Q A, R (rotate Q (graphSubspace A)) → ∃ i, A ∈ T Q i)
    (hpos : ¬ ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m), ¬ R V)
    (hnull : ∀ Q i, matrixVolume k m (T Q i) = 0) : False :=
  hpos (measure_eq_zero_iff_ae_notMem.mp (grassmannian_null_of_chartCover_of_measurable_ac
    (fun Q S _ ↦ hac Q S) hcover hnull))

/-! ### Comparing Haar probability with Hausdorff measure

We use the Haar averaging idea of KPlaneVisibility/Transfer.lean (haar_bad).
Here the auxiliary measure is Hausdorff measure restricted to one graph patch.
The existence of a patch of finite positive measure suffices, by transitivity.
-/

private theorem atlas_rotate_mul {n : ℕ} (Q U : Matrix.orthogonalGroup (Fin n) ℝ)
    (V : Gr n k) : rotate (Q * U) V = rotate Q (rotate U V) := by
  apply Subtype.ext
  change Submodule.map _ _ = Submodule.map _ (Submodule.map _ _)
  rw [← Submodule.map_comp, ← Matrix.toLpLin_mul_same]
  rfl

private theorem atlas_rotate_inv {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (V : Gr n k) : rotate Q⁻¹ (rotate Q V) = V := by
  rw [← atlas_rotate_mul, inv_mul_cancel]
  apply Subtype.ext
  change Submodule.map (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)) V.1 = V.1
  rw [Matrix.toLpLin_one, Submodule.map_id]

/-- The action of the orthogonal group on planes of the same dimension is transitive. -/
theorem exists_rotate_eq {n : ℕ} (V W : Gr n k) :
    ∃ Q : Matrix.orthogonalGroup (Fin n) ℝ, rotate Q V = W := by
  let e : V.1 ≃ₗᵢ[ℝ] W.1 :=
    (stdOrthonormalBasis ℝ V.1).repr.trans
      ((stdOrthonormalBasis ℝ W.1).reindex (finCongr (W.2.trans V.2.symm))).repr.symm
  let f := W.1.subtypeₗᵢ.comp e.toLinearIsometry
  let U := f.extend.toLinearIsometryEquiv rfl
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let Q : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨U.toMatrix b.toBasis b.toBasis, U.toMatrix_mem_unitaryGroup b b⟩
  refine ⟨Q, Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_
    ((rotate Q V).2.trans W.2.symm))⟩
  rintro _ ⟨x, hx, rfl⟩
  change Matrix.toLin b.toBasis b.toBasis (U.toMatrix b.toBasis b.toBasis) x ∈ W.1
  rw [Matrix.toLin_toMatrix]
  change f.extend (⟨x, hx⟩ : V.1) ∈ W.1
  rw [LinearIsometry.extend_apply]
  exact (e ⟨x, hx⟩).property

private theorem grassmannian_ac_of_patch {n : ℕ} (hk : k ≤ n)
    {d : ℝ} (hd : 0 ≤ d) {P : Set (Gr n k)}
    (hpos : Measure.hausdorffMeasure d P ≠ 0) (hfin : Measure.hausdorffMeasure d P < ⊤) :
    grassmannian n k hk ≪ Measure.hausdorffMeasure d := by
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts
    (Matrix.orthogonalGroup (Fin n) ℝ))
  let ν := (Measure.hausdorffMeasure d : Measure (Gr n k)).restrict P
  have : IsFiniteMeasure ν := ⟨by unfold ν; rwa [Measure.restrict_apply_univ]⟩
  have : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin n → Fin n → ℝ))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have hemb : IsEmbedding (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Q.val) :=
    IsEmbedding.subtypeVal
  have : TopologicalSpace.MetrizableSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
    hemb.metrizableSpace
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
    hemb.secondCountableTopology
  intro S hS
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null hS
  have havoids (Q : Matrix.orthogonalGroup (Fin n) ℝ) : ∀ᵐ V ∂ν, rotate Q V ∉ N := by
    apply ae_restrict_of_ae
    change ∀ᵐ V ∂Measure.hausdorffMeasure d, V ∉ (rotate Q ⁻¹' N)
    apply measure_eq_zero_iff_ae_notMem.mp
    refine measure_mono_null (t := rotate Q⁻¹ '' N)
      (fun V hV ↦ ⟨rotate Q V, hV, atlas_rotate_inv Q V⟩) ?_
    exact nonpos_iff_eq_zero.mp (((lipschitzWith_rotate Q⁻¹).hausdorffMeasure_image_le hd N).trans
      (by rw [h0, mul_zero]))
  have hm : Measurable (Function.uncurry (rotate (n := n) (k := k))) :=
    measurable_uncurry_of_continuous_of_measurable continuous_rotate_left measurable_rotate_right
  have hswap : ∀ᵐ V ∂ν, ∀ᵐ Q ∂μ, rotate Q V ∉ N :=
    (Measure.ae_ae_comm (μ := μ) (ν := ν) (p := fun Q V ↦ rotate Q V ∉ N)
      (hm hN.compl)).mp (Eventually.of_forall havoids)
  obtain ⟨V, _, hV⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos hswap
  let V₀ := stdSubspace n k hk
  obtain ⟨U, rfl⟩ := exists_rotate_eq V₀ V
  refine measure_mono_null hsub ?_
  change μ.map (fun Q ↦ rotate Q V₀) N = 0
  rw [Measure.map_apply (measurable_rotate_left V₀) hN]
  apply Measure.absolutelyContinuous_isHaarMeasure μ (μ.map (· * U))
  rw [Measure.map_apply (measurable_mul_const U) (measurable_rotate_left V₀ hN)]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hV] with Q hQ
  change rotate (Q * U) V₀ ∉ N
  rwa [atlas_rotate_mul]

/-! ### A Lipschitz inverse on a bounded patch -/

private def atlasOp (m k : ℕ) : Mat k m ≃L[ℝ] (E k →L[ℝ] E m) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private def atlasGraph (A : Mat k m) : E k →L[ℝ] E (m + k) :=
  (glueMK m k).toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (E k) (E m) +
      (ContinuousLinearMap.inr ℝ (E k) (E m)).comp (atlasOp m k A))

private def atlasError (B : Mat k m) : E (m + k) →L[ℝ] E m :=
  (ContinuousLinearMap.snd ℝ (E k) (E m) -
    (atlasOp m k B).comp (ContinuousLinearMap.fst ℝ (E k) (E m))).comp
      (glueMK m k).symm.toContinuousLinearMap

private theorem atlasGraph_apply (A : Mat k m) (x : E k) :
    atlasGraph A x = glueMK m k (x, Matrix.toEuclideanLin A x) := by
  change glueMK m k ((x, 0) + (0, Matrix.toEuclideanLin A x)) = _
  simp

private theorem atlasError_apply (B : Mat k m) (x : E k) (z : E m) :
    atlasError B (glueMK m k (x, z)) = z - Matrix.toEuclideanLin B x := by
  change PA B ((glueMK m k).symm (glueMK m k (x, z))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

-- Evaluate the difference of the two projections on the graph of A, then apply
-- (y,z) ↦ z - B y. This annihilates the projection onto the graph of B.
private theorem atlas_factor (A B : Mat k m) :
    atlasOp m k A - atlasOp m k B =
      (atlasError B).comp (((graphSubspace A).1.starProjection -
        (graphSubspace B).1.starProjection).comp (atlasGraph A)) := by
  ext1 x
  have hA : atlasGraph A x ∈ (graphSubspace A).1 := ⟨x, (atlasGraph_apply A x).symm⟩
  have hB : atlasError B ((graphSubspace B).1.starProjection (atlasGraph A x)) = 0 := by
    obtain ⟨y, hy⟩ := Submodule.starProjection_apply_mem (graphSubspace B).1 (atlasGraph A x)
    change glueMK m k (y, Matrix.toEuclideanLin B y) = _ at hy
    rw [← hy, atlasError_apply, sub_self]
  change Matrix.toEuclideanLin A x - Matrix.toEuclideanLin B x =
    atlasError B ((graphSubspace A).1.starProjection (atlasGraph A x) -
      (graphSubspace B).1.starProjection (atlasGraph A x))
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hA, hB, sub_zero,
    atlasGraph_apply, atlasError_apply]

/-- On a compact set of matrices the inverse graph coordinates are Lipschitz. -/
theorem exists_dist_le_mul_dist_graphSubspace {S : Set (Mat k m)} (hS : IsCompact S) :
    ∃ C : ℝ≥0, ∀ A ∈ S, ∀ B ∈ S,
      dist A B ≤ (C : ℝ) * dist (graphSubspace A) (graphSubspace B) := by
  have hg : Continuous (atlasGraph (m := m) (k := k)) := by
    unfold atlasGraph
    fun_prop
  have hf : Continuous (atlasError (m := m) (k := k)) := by
    unfold atlasError
    fun_prop
  obtain ⟨G, hG⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨F, hF⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨C, hC⟩ : ∃ C, AntilipschitzWith C (atlasOp m k) :=
    ⟨_, (atlasOp m k).antilipschitzWith⟩
  refine ⟨C * F.toNNReal * G.toNNReal, fun A hA B hB ↦ ?_⟩
  let D := (graphSubspace A).1.starProjection - (graphSubspace B).1.starProjection
  have hD : dist (graphSubspace A) (graphSubspace B) = ‖D‖ :=
    dist_eq_norm (graphSubspace A).1.starProjection (graphSubspace B).1.starProjection
  refine (hC.le_mul_dist A B).trans ?_
  rw [hD, dist_eq_norm, atlas_factor, NNReal.coe_mul, NNReal.coe_mul]
  calc
    _ ≤ (C : ℝ) * (‖atlasError B‖ * ‖D.comp (atlasGraph A)‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) C.coe_nonneg
    _ ≤ (C : ℝ) * (F.toNNReal * (‖D‖ * G.toNNReal)) := by
      have h1 := (hF B hB).trans (Real.le_coe_toNNReal F)
      have h2 := (hG A hA).trans (Real.le_coe_toNNReal G)
      have h3 := (D.opNorm_comp_le (atlasGraph A)).trans
        (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      gcongr
    _ = _ := by ring

private local instance atlasSecondCountable : SecondCountableTopology (Mat k m) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

private local instance atlasLocallyCompact : LocallyCompactSpace (Mat k m) :=
  inferInstanceAs (LocallyCompactSpace (Fin m → Fin k → ℝ))

private theorem atlas_hausdorff_addHaar (m k : ℕ) :
    Measure.IsAddHaarMeasure (μH[((m * k : ℕ) : ℝ)] : Measure (Mat k m)) := by
  have hdim : Module.finrank ℝ (Mat k m) = m * k := by
    rw [Module.finrank_matrix]
    simp
  rw [← hdim]
  exact @isAddHaarMeasure_hausdorffMeasure (Mat k m) _ _ _ _ atlasBorel

/-- In the projection metric, Haar probability is absolutely continuous with respect
to Hausdorff measure in the dimension of the matrix space. -/
theorem grassmannian_absolutelyContinuous_hausdorffMeasure (m k : ℕ) :
    grassmannian (m + k) k (Nat.le_add_left k m) ≪ μH[((m * k : ℕ) : ℝ)] := by
  let d : ℝ := (m * k : ℕ)
  have hd : 0 ≤ d := by unfold d; positivity
  have : Measure.IsAddHaarMeasure (μH[d] : Measure (Mat k m)) := atlas_hausdorff_addHaar m k
  let S := Metric.closedBall (0 : Mat k m) 1
  have hS : IsCompact S := isCompact_closedBall _ _
  refine grassmannian_ac_of_patch _ hd (P := graphSubspace '' S) ?_ ?_
  · obtain ⟨C, hC⟩ := exists_dist_le_mul_dist_graphSubspace hS
    have hinj : InjOn graphSubspace S := by
      intro A hA B hB he
      have h := hC A hA B hB
      rw [he, dist_self, mul_zero] at h
      exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
    have hlip : LipschitzOnWith C (Function.invFunOn graphSubspace S) (graphSubspace '' S) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      rw [hinj.leftInvOn_invFunOn hA, hinj.leftInvOn_invFunOn hB]
      exact hC A hA B hB
    intro h0
    have h := hlip.hausdorffMeasure_image_le hd
    rw [hinj.invFunOn_image Subset.rfl, h0, mul_zero] at h
    exact (Metric.measure_closedBall_pos μH[d] (0 : Mat k m) zero_lt_one).not_ge h
  · refine ((lipschitzWith_graphSubspace m k).hausdorffMeasure_image_le hd S).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top)
      hS.measure_lt_top

/-- Absolute continuity in graph coordinates, including unbounded and nonmeasurable sets. -/
theorem grassmannian_image_rotate_graphSubspace_null
    (Q : Matrix.orthogonalGroup (Fin (m + k)) ℝ) {S : Set (Mat k m)}
    (hS : matrixVolume k m S = 0) :
    grassmannian (m + k) k (Nat.le_add_left k m) ((rotate Q ∘ graphSubspace) '' S) = 0 := by
  let d : ℝ := (m * k : ℕ)
  have hd : 0 ≤ d := by unfold d; positivity
  have : Measure.IsAddHaarMeasure (μH[d] : Measure (Mat k m)) := atlas_hausdorff_addHaar m k
  -- Same identification as in NullSections.LabelGeometry, kept local to this proof.
  have : Measure.IsAddHaarMeasure (matrixVolume k m) := by
    let e : (Fin m → Fin k → ℝ) ≃ₗ[ℝ] Mat k m := Matrix.ofLinearEquiv ℝ
    exact e.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  have h0 : μH[d] S = 0 := Measure.absolutelyContinuous_isAddHaarMeasure _ _ hS
  have hlip := (lipschitzWith_rotate (k := k) Q).comp (lipschitzWith_graphSubspace m k)
  apply grassmannian_absolutelyContinuous_hausdorffMeasure m k
  exact nonpos_iff_eq_zero.mp ((hlip.hausdorffMeasure_image_le hd S).trans (by rw [h0, mul_zero]))

theorem graphChartAC (m k : ℕ) : GraphChartAC m k :=
  fun Q _ _ hS ↦ grassmannian_image_rotate_graphSubspace_null Q hS

/-- A countable matrix-null cover in every chart gives a Grassmannian-null set. -/
theorem grassmannian_null_of_chartCover
    (hcover : ∀ Q A, R (rotate Q (graphSubspace A)) → ∃ i, A ∈ T Q i)
    (hnull : ∀ Q i, matrixVolume k m (T Q i) = 0) :
    grassmannian (m + k) k (Nat.le_add_left k m) {V | R V} = 0 :=
  grassmannian_null_of_chartCover_of_measurable_ac (fun Q S _ ↦ graphChartAC m k Q S) hcover hnull

/-- Countably many matrix-null pieces per chart cannot cover a non-null predicate. -/
theorem false_of_chartCover
    (hcover : ∀ Q A, R (rotate Q (graphSubspace A)) → ∃ i, A ∈ T Q i)
    (hpos : ¬ ∀ᵐ V ∂grassmannian (m + k) k (Nat.le_add_left k m), ¬ R V)
    (hnull : ∀ Q i, matrixVolume k m (T Q i) = 0) : False :=
  false_of_chartCover_of_ac (graphChartAC m k) hcover hpos hnull

end NullSections
