-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.SingularAtlas
public import NullSections.RightRotation

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m : ℕ}

attribute [local instance] matrixVolume_isAddHaarMeasure

private local instance hl_borel :
    @BorelSpace (Mat k m) (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

private local instance hl_secondCountable : SecondCountableTopology (Mat k m) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

private local instance hl_locallyCompact : LocallyCompactSpace (Mat k m) :=
  inferInstanceAs (LocallyCompactSpace (Fin m → Fin k → ℝ))

private theorem hl_metrizableOrtho (n : ℕ) : TopologicalSpace.MetrizableSpace (Ortho n) := by
  have : TopologicalSpace.MetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin n → Fin n → ℝ))
  exact (IsEmbedding.subtypeVal : IsEmbedding (fun Q : Ortho n ↦ Q.val)).metrizableSpace

private theorem hl_secondCountableOrtho (n : ℕ) : SecondCountableTopology (Ortho n) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact (IsEmbedding.subtypeVal :
    IsEmbedding (fun Q : Ortho n ↦ Q.val)).secondCountableTopology

attribute [local instance] hl_metrizableOrtho hl_secondCountableOrtho

private theorem hl_rotate_mul {n p : ℕ} (Q U : Ortho n) (V : Gr n p) :
    rotate (Q * U) V = rotate Q (rotate U V) := by
  apply Subtype.ext
  change Submodule.map _ _ = Submodule.map _ (Submodule.map _ _)
  rw [← Submodule.map_comp, ← Matrix.toLpLin_mul_same]
  rfl

private theorem hl_rotate_one {n p : ℕ} (V : Gr n p) : rotate (1 : Ortho n) V = V := by
  apply Subtype.ext
  change Submodule.map (Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)) V.1 = V.1
  rw [Matrix.toLpLin_one, Submodule.map_id]

private theorem hl_measurable_rotate {n p : ℕ} :
    Measurable (Function.uncurry (rotate (n := n) (k := p))) :=
  measurable_uncurry_of_continuous_of_measurable continuous_rotate_left measurable_rotate_right

/-- The law of a uniform rotation of any fixed plane is the invariant measure. -/
private theorem hl_rotate_ae {n p : ℕ} (hpn : p ≤ n) {q : Gr n p → Prop}
    (hq : ∀ᵐ V ∂grassmannian n p hpn, q V) (V₀ : Gr n p) :
    ∀ᵐ Q ∂frameLaw n, q (rotate Q V₀) := by
  obtain ⟨U, rfl⟩ := exists_rotate_eq (stdSubspace n p hpn) V₀
  have h1 : ∀ᵐ Q ∂frameLaw n, q (rotate Q (stdSubspace n p hpn)) :=
    ae_of_ae_map (measurable_rotate_left _).aemeasurable hq
  filter_upwards [(frame_right U).quasiMeasurePreserving.ae h1] with Q hQ
  rwa [← hl_rotate_mul]

private theorem hl_hausdorff_addHaar (m k : ℕ) :
    Measure.IsAddHaarMeasure (μH[((m * k : ℕ) : ℝ)] : Measure (Mat k m)) := by
  have hdim : Module.finrank ℝ (Mat k m) = m * k := by
    rw [Module.finrank_matrix]
    simp
  rw [← hdim]
  exact @isAddHaarMeasure_hausdorffMeasure (Mat k m) _ _ _ _ hl_borel

/-- Finitely many graph charts, each a countable union of compact sets. -/
private theorem hl_sigmaFinite (m k : ℕ) :
    SigmaFinite (μH[((m * k : ℕ) : ℝ)] : Measure (Gr (m+k) k)) := by
  have hd : (0:ℝ) ≤ ((m * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have := hl_hausdorff_addHaar m k
  let T : Equiv.Perm (Fin (m+k)) × ℕ → Set (Gr (m+k) k) := fun i ↦
    (rotate (permOrth i.1) ∘ graphSubspace) '' Metric.closedBall (0 : Mat k m) i.2
  refine Measure.sigmaFinite_of_countable (S := range T) (countable_range T) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    have hlip := (lipschitzWith_rotate (k := k) (permOrth i.1)).comp
      (lipschitzWith_graphSubspace m k)
    have hS : IsCompact (Metric.closedBall (0 : Mat k m) i.2) := isCompact_closedBall _ _
    have hfin : (μH[((m * k : ℕ) : ℝ)] : Measure (Mat k m))
        (Metric.closedBall (0 : Mat k m) i.2) < ⊤ := hS.measure_lt_top
    refine (hlip.hausdorffMeasure_image_le hd _).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top) hfin
  · refine eq_univ_of_forall fun V ↦ ?_
    obtain ⟨σ, A, h⟩ := exists_perm_graphSubspace_of_Gr V
    obtain ⟨i, hi⟩ := exists_nat_ge ‖A‖
    exact ⟨T (σ, i), ⟨_, rfl⟩, A, mem_closedBall_zero_iff.mpr hi, h⟩

/-- Hausdorff measure does not charge the null sets of the invariant measure. -/
private theorem hl_hausdorff_null {N : Set (Gr (m+k) k)} (hN : MeasurableSet N)
    (h0 : grassmannian (m+k) k (Nat.le_add_left k m) N = 0) :
    (μH[((m * k : ℕ) : ℝ)] : Measure (Gr (m+k) k)) N = 0 := by
  have hd : (0:ℝ) ≤ ((m * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have := hl_sigmaFinite m k
  have h1 : ∀ᵐ V ∂(μH[((m * k : ℕ) : ℝ)] : Measure (Gr (m+k) k)),
      ∀ᵐ Q ∂frameLaw (m+k), rotate Q V ∉ N :=
    Eventually.of_forall fun V ↦ hl_rotate_ae _ (measure_eq_zero_iff_ae_notMem.mp h0) V
  have h2 := (Measure.ae_ae_comm (μ := frameLaw (m+k)) (p := fun Q V ↦ rotate Q V ∉ N)
    (hl_measurable_rotate hN.compl)).mpr h1
  obtain ⟨Q, hQ⟩ := h2.exists
  have h3 : (μH[((m * k : ℕ) : ℝ)] : Measure (Gr (m+k) k)) (rotate Q ⁻¹' N) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr hQ
  refine measure_mono_null (t := rotate Q '' (rotate Q ⁻¹' N)) (fun V hV ↦ ?_) ?_
  · have h : rotate Q (rotate Q⁻¹ V) = V := by
      rw [← hl_rotate_mul, mul_inv_cancel, hl_rotate_one]
    exact ⟨rotate Q⁻¹ V, by rwa [mem_preimage, h], h⟩
  · exact nonpos_iff_eq_zero.mp (((lipschitzWith_rotate Q).hausdorffMeasure_image_le hd _).trans
      (by rw [h3, mul_zero]))

/-- Graphs of Lebesgue matrices avoid null sets of the invariant measure. -/
theorem graph_law {p : Gr (m+k) k → Prop}
    (hp : ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m), p V) :
    ∀ᵐ A ∂matrixVolume k m, p (graphSubspace A) := by
  have hd : (0:ℝ) ≤ ((m * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have := hl_hausdorff_addHaar m k
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hH := hl_hausdorff_null hN h0
  have hmain : matrixVolume k m (graphSubspace ⁻¹' N) = 0 := by
    apply Measure.absolutelyContinuous_isAddHaarMeasure (matrixVolume k m)
      (μH[((m * k : ℕ) : ℝ)] : Measure (Mat k m))
    have hcov : graphSubspace ⁻¹' N ⊆
        ⋃ i : ℕ, Metric.closedBall (0 : Mat k m) i ∩ graphSubspace ⁻¹' N := by
      intro A hA
      obtain ⟨i, hi⟩ := exists_nat_ge ‖A‖
      exact mem_iUnion.mpr ⟨i, mem_closedBall_zero_iff.mpr hi, hA⟩
    refine measure_mono_null hcov (measure_iUnion_null fun i ↦ ?_)
    let S := Metric.closedBall (0 : Mat k m) i
    obtain ⟨C, hC⟩ := exists_dist_le_mul_dist_graphSubspace (isCompact_closedBall (0 : Mat k m) i)
    have hinj : InjOn graphSubspace S := by
      intro A hA B hB he
      have h := hC A hA B hB
      rw [he, dist_self, mul_zero] at h
      exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
    have hlip : LipschitzOnWith C (Function.invFunOn graphSubspace S)
        (graphSubspace '' (S ∩ graphSubspace ⁻¹' N)) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      rw [hinj.leftInvOn_invFunOn hA.1, hinj.leftInvOn_invFunOn hB.1]
      exact hC A hA.1 B hB.1
    have h := hlip.hausdorffMeasure_image_le hd
    rw [hinj.invFunOn_image inter_subset_left] at h
    refine nonpos_iff_eq_zero.mp (h.trans ?_)
    rw [measure_mono_null (image_subset_iff.mpr inter_subset_right) hH, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hmain] with A hA
  by_contra hcon
  exact hA (hsub hcon)

/-! ### Planes over a random hyperplane

A matrix B with m+1 rows and l columns splits into its row b of index zero and the
other rows A'. The graph of B, with coordinates rearranged, is the graph of A' over
the hyperplane {(b y, y)}. A rotation of the horizontal space then moves the hyperplane. -/

variable {l : ℕ}

/-- Image of a plane under a linear isometry equivalence. -/
private def hl_mapGr {n n' p : ℕ} (e : E n' ≃ₗᵢ[ℝ] E n) (V : Gr n' p) : Gr n p :=
  ⟨V.1.map e.toLinearEquiv.toLinearMap, (e.toLinearEquiv.finrank_map_eq V.1).trans V.2⟩

private theorem hl_continuous_mapGr {n n' p : ℕ} (e : E n' ≃ₗᵢ[ℝ] E n) :
    Continuous (hl_mapGr e : Gr n' p → Gr n p) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun V W ↦ ?_)
  rw [NNReal.coe_one, one_mul]
  change dist (hl_mapGr e V).1.starProjection (hl_mapGr e W).1.starProjection ≤
    dist V.1.starProjection W.1.starProjection
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have heq (S : Gr n' p) :
      (hl_mapGr e S).1.starProjection x = e (S.1.starProjection (e.symm x)) :=
    Submodule.starProjection_map_apply e S.1 x
  change ‖(hl_mapGr e V).1.starProjection x - (hl_mapGr e W).1.starProjection x‖ ≤ _
  rw [heq, heq, ← map_sub, e.norm_map]
  have h := (V.1.starProjection - W.1.starProjection).le_opNorm (e.symm x)
  rw [e.symm.norm_map] at h
  exact h

/-- Isometries carry the invariant measure to the invariant measure. -/
private theorem hl_mapGr_ae {n n' p : ℕ} (hpn : p ≤ n) (hpn' : p ≤ n') (e : E n' ≃ₗᵢ[ℝ] E n)
    {q : Gr n p → Prop} (hq : ∀ᵐ V ∂grassmannian n p hpn, q V) :
    ∀ᵐ V ∂grassmannian n' p hpn', q (hl_mapGr e V) := by
  obtain rfl : n' = n := by simpa using e.toLinearEquiv.finrank_eq
  let b := EuclideanSpace.basisFun (Fin n') ℝ
  let Q : Ortho n' := ⟨e.toMatrix b.toBasis b.toBasis, e.toMatrix_mem_unitaryGroup b b⟩
  have hQ : ∀ V : Gr n' p, hl_mapGr e V = rotate Q V := by
    intro V
    apply Subtype.ext
    change _ = Submodule.map (Matrix.toLin b.toBasis b.toBasis (e.toMatrix b.toBasis b.toBasis)) V.1
    rw [Matrix.toLin_toMatrix]
    rfl
  simp only [hQ]
  refine ae_of_ae_map (measurable_rotate_right Q).aemeasurable (p := q) ?_
  rwa [map_rotate_grassmannian]

/-- Index zero of the first block moves to index zero of the second block. -/
private def hl_index (m l : ℕ) : Fin (m+(l+1)) → Fin (m+1+l) :=
  Fin.addCases (fun i ↦ Fin.castAdd l i.succ)
    (Fin.cases (Fin.castAdd l 0) (fun j ↦ Fin.natAdd (m+1) j))

private theorem hl_index_surjective (m l : ℕ) : Function.Surjective (hl_index m l) := by
  intro i
  refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) i
  · refine Fin.cases ?_ (fun r ↦ ?_) r
    · exact ⟨Fin.natAdd m 0, by simp [hl_index]⟩
    · exact ⟨Fin.castAdd (l+1) r, by simp [hl_index]⟩
  · exact ⟨Fin.natAdd m s.succ, by simp [hl_index]⟩

private def hl_perm (m l : ℕ) : Fin (m+(l+1)) ≃ Fin (m+1+l) :=
  Equiv.ofBijective (hl_index m l)
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hl_index_surjective m l, by simp; omega⟩)

private def hl_iso (m l : ℕ) : E (m+1+l) ≃ₗᵢ[ℝ] E (m+(l+1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (hl_perm m l).symm

private theorem hl_iso_apply (w : E (m+1+l)) (i : Fin (m+(l+1))) :
    hl_iso m l w i = w (hl_index m l i) := rfl

/-- The hyperplane {(b y, y)} as image of the last l coordinates. -/
private def hl_lift (b : Fin l → ℝ) : Mat l (l+1) :=
  Matrix.of (Fin.cons b (1 : Matrix (Fin l) (Fin l) ℝ))

private def hl_stack (b : Fin l → ℝ) (A : Mat l m) : Mat l (m+1) :=
  Matrix.of (Fin.cons b A)

private theorem hl_lift_zero (b : Fin l → ℝ) (j : Fin l) : hl_lift b 0 j = b j := rfl
private theorem hl_lift_succ (b : Fin l → ℝ) (i j : Fin l) :
    hl_lift b i.succ j = (1 : Matrix (Fin l) (Fin l) ℝ) i j := rfl
private theorem hl_stack_zero (b : Fin l → ℝ) (A : Mat l m) (j : Fin l) :
    hl_stack b A 0 j = b j := rfl
private theorem hl_stack_succ (b : Fin l → ℝ) (A : Mat l m) (i : Fin m) (j : Fin l) :
    hl_stack b A i.succ j = A i j := rfl

private theorem hl_iso_glue (b : Fin l → ℝ) (A : Mat l m) (y : E l) :
    hl_iso m l (glueMK (m+1) l (y, Matrix.toEuclideanLin (hl_stack b A) y)) =
      glueMK m (l+1) (Matrix.toEuclideanLin (hl_lift b) y, Matrix.toEuclideanLin A y) := by
  ext i
  rw [hl_iso_apply]
  refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) i
  · simp [hl_index, glueMK, hl_stack_succ, Matrix.toLpLin_apply, Matrix.mulVec]
  · refine Fin.cases ?_ (fun s ↦ ?_) s
    · simp [hl_index, glueMK, hl_stack_zero, hl_lift_zero, Matrix.toLpLin_apply, Matrix.mulVec]
    · simp [hl_index, glueMK, hl_lift_succ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply]

/-- Rotation of the horizontal block only. -/
private def hl_block (m : ℕ) (Q : Ortho k) : Ortho (m+k) :=
  ⟨(Matrix.fromBlocks 1 0 0 Q.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.star_eq_conjTranspose Q.val, Matrix.mem_unitaryGroup_iff.mp Q.2]
    simp⟩

private theorem hl_continuous_block (m k : ℕ) : Continuous (hl_block m : Ortho k → Ortho (m+k)) := by
  refine Continuous.subtype_mk ?_ _
  exact (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
    continuous_subtypeVal).matrix_submatrix _ _

private theorem hl_block_glue (Q : Ortho k) (y : E k) (z : E m) :
    Matrix.toEuclideanLin (hl_block m Q).val (glueMK m k (y, z)) =
      glueMK m k (Matrix.toEuclideanLin Q.val y, z) := by
  ext i
  refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) i
  · simp [hl_block, glueMK, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
      Matrix.one_apply]
  · simp [hl_block, glueMK, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- Graph of A over the subspace H of the horizontal space. -/
private def hl_over (A : Mat k m) (H : Submodule ℝ (E k)) : Submodule ℝ (E (m+k)) :=
  Submodule.map ((glueMK m k).toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.prod LinearMap.id (Matrix.toEuclideanLin A)) H

/-- The graph over the rotated hyperplane, in the coordinates of the graph chart. -/
private def hl_plane (Q : Ortho (l+1)) (b : Fin l → ℝ) (A : Mat l m) : Gr (m+(l+1)) l :=
  rotate (hl_block m Q) (hl_mapGr (hl_iso m l) (graphSubspace (hl_stack b A)))

private theorem hl_plane_eq (Q : Ortho (l+1)) (b : Fin l → ℝ) (A : Mat (l+1) m) :
    (hl_plane Q b (A * Q.val * hl_lift b)).1 =
      hl_over A ((LinearMap.range (Matrix.toEuclideanLin (hl_lift b))).map
        (Matrix.toEuclideanLin Q.val)) := by
  change Submodule.map _ (Submodule.map _ (LinearMap.range _)) = Submodule.map _ _
  rw [← LinearMap.range_comp, ← LinearMap.range_comp, ← LinearMap.range_comp,
    ← LinearMap.range_comp]
  congr 1
  ext1 y
  change Matrix.toEuclideanLin (hl_block m Q).val (hl_iso m l (glueMK (m+1) l
    (y, Matrix.toEuclideanLin (hl_stack b (A * Q.val * hl_lift b)) y))) =
    glueMK m (l+1) (Matrix.toEuclideanLin Q.val (Matrix.toEuclideanLin (hl_lift b) y),
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin Q.val (Matrix.toEuclideanLin (hl_lift b) y)))
  rw [hl_iso_glue, hl_block_glue, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rfl

private theorem hl_continuous_stack :
    Continuous (fun x : (Fin l → ℝ) × Mat l m ↦ hl_stack x.1 x.2) := by
  refine continuous_matrix fun i j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact (continuous_apply j).comp continuous_fst
  · exact continuous_snd.matrix_elem i j

private theorem hl_continuous_lift : Continuous (hl_lift : (Fin l → ℝ) → Mat l (l+1)) := by
  refine continuous_matrix fun i j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact continuous_apply j
  · exact continuous_const

private theorem hl_continuous_restrict :
    Continuous (fun x : (Ortho (l+1) × (Fin l → ℝ)) × Mat (l+1) m ↦
      x.2 * x.1.1.val * hl_lift x.1.2) :=
  (continuous_snd.matrix_mul (continuous_subtypeVal.comp
    (continuous_fst.comp continuous_fst))).matrix_mul
      (hl_continuous_lift.comp (continuous_snd.comp continuous_fst))

private theorem hl_continuous_chart (m l : ℕ) :
    Continuous (fun B : Mat l (m+1) ↦ hl_mapGr (hl_iso m l) (graphSubspace B)) :=
  (hl_continuous_mapGr (hl_iso m l)).comp (lipschitzWith_graphSubspace (m+1) l).continuous

private theorem hl_measurable_stack :
    Measurable (fun x : (Ortho (l+1) × (Fin l → ℝ)) × Mat (l+1) m ↦
      hl_stack x.1.2 (x.2 * x.1.1.val * hl_lift x.1.2)) := by
  have h : Continuous (fun x : (Ortho (l+1) × (Fin l → ℝ)) × Mat (l+1) m ↦
      hl_stack x.1.2 (x.2 * x.1.1.val * hl_lift x.1.2)) :=
    hl_continuous_stack.comp
      ((continuous_snd.comp continuous_fst).prodMk hl_continuous_restrict)
  exact h.measurable

private theorem hl_measurable_rotate_comp {X : Type*} [MeasurableSpace X] {n p : ℕ}
    {f : X → Ortho n} {g : X → Gr n p} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ rotate (f x) (g x)) := by
  have h1 : Measurable (fun x ↦ (f x, g x)) := hf.prodMk hg
  have h2 := (hl_measurable_rotate (n := n) (p := p)).comp h1
  exact h2

private theorem hl_measurable_chart {X : Type*} [MeasurableSpace X]
    {f : X → Ortho (l+1)} {g : X → Mat l (m+1)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ rotate (hl_block m (f x)) (hl_mapGr (hl_iso m l) (graphSubspace (g x)))) :=
  hl_measurable_rotate_comp ((hl_continuous_block m (l+1)).measurable.comp hf)
    ((hl_continuous_chart m l).measurable.comp hg)

private theorem hl_measurable_plane :
    Measurable (fun x : (Ortho (l+1) × (Fin l → ℝ)) × Mat (l+1) m ↦
      hl_plane x.1.1 x.1.2 (x.2 * x.1.1.val * hl_lift x.1.2)) := by
  unfold hl_plane
  exact hl_measurable_chart (measurable_fst.comp measurable_fst) hl_measurable_stack

private theorem hl_volume (k m : ℕ) :
    matrixVolume k m = (volume : Measure (Fin m → Fin k → ℝ)) := Measure.map_id

/-- Fubini for the first row and the other rows. -/
private theorem hl_split {q : Mat l (m+1) → Prop} (hq : ∀ᵐ B ∂matrixVolume l (m+1), q B) :
    ∀ᵐ b : Fin l → ℝ, ∀ᵐ A ∂matrixVolume l m, q (hl_stack b A) := by
  rw [hl_volume] at hq ⊢
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ Fin l → ℝ) 0).symm
  have h1 := Measure.ae_ae_of_ae_prod (h.quasiMeasurePreserving.ae hq)
  filter_upwards [h1] with b hb
  filter_upwards [hb] with A hA
  have he (A' : Fin m → Fin l → ℝ) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ Fin l → ℝ) 0).symm (b, A') =
        (Fin.cons b A' : Fin (m+1) → Fin l → ℝ) := Fin.insertNth_zero' b A'
  exact Eq.mp (congrArg q (he A)) hA

private theorem hl_linear {m k l : ℕ} (L : (Fin m → Fin k → ℝ) →ₗ[ℝ] (Fin m → Fin l → ℝ))
    (hL : Function.Surjective L) : QuasiMeasurePreserving L volume volume := by
  refine ⟨L.continuous_of_finiteDimensional.aemeasurable, ?_⟩
  obtain ⟨c, -, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar volume volume hL
  rw [hc]
  exact Measure.smul_absolutelyContinuous

/-- Restriction of a Lebesgue matrix to a hyperplane does not charge null sets. -/
private theorem hl_restrict (Q : Ortho (l+1)) (b : Fin l → ℝ) :
    QuasiMeasurePreserving (fun A : Mat (l+1) m ↦ A * Q.val * hl_lift b)
      (matrixVolume (l+1) m) (matrixVolume l m) := by
  let L : Mat (l+1) m →ₗ[ℝ] Mat l m :=
    { toFun := fun A ↦ A * Q.val * hl_lift b
      map_add' := fun A B ↦ by rw [Matrix.add_mul, Matrix.add_mul]
      map_smul' := fun c A ↦ by rw [Matrix.smul_mul, Matrix.smul_mul]; rfl }
  have hsurj : Function.Surjective L := by
    intro B
    let D : Matrix (Fin l) (Fin (l+1)) ℝ := Matrix.of fun i j ↦ if j = i.succ then 1 else 0
    have hD : D * hl_lift b = 1 := by
      ext i j
      simp [D, hl_lift_succ, Matrix.mul_apply]
    refine ⟨B * D * star Q.val, ?_⟩
    change B * D * star Q.val * Q.val * hl_lift b = B
    rw [Matrix.mul_assoc (B * D), Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.mul_one,
      Matrix.mul_assoc, hD, Matrix.mul_one]
  rw [hl_volume, hl_volume]
  exact hl_linear L hsurj

private theorem hl_normal_perp (hk : 1 ≤ k) (V : Ortho k) :
    (Submodule.span ℝ {normal hk V})ᗮ =
      (Submodule.span ℝ {(EuclideanSpace.single ⟨0,hk⟩ (1:ℝ) : E k)})ᗮ.map
        (Matrix.toEuclideanLin V.val) := by
  have h := Submodule.map_orthogonal_equiv
    (Submodule.span ℝ {(EuclideanSpace.single ⟨0,hk⟩ (1:ℝ) : E k)}) (orthIso V)
  rw [Submodule.map_span, image_singleton] at h
  exact h.symm

private theorem hl_range_lift (b : Fin l → ℝ) :
    Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin (hl_lift b))) = l := by
  rw [LinearMap.finrank_range_of_inj, finrank_euclideanSpace_fin]
  intro y y' h
  ext i
  have h1 := congrArg (fun w : E (l+1) ↦ w i.succ) h
  simpa [hl_lift_succ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using h1

private theorem hl_perp_finrank (hk : 1 ≤ l+1) :
    Module.finrank ℝ (Submodule.span ℝ {(EuclideanSpace.single ⟨0,hk⟩ (1:ℝ) : E (l+1))})ᗮ = l := by
  have hne : (EuclideanSpace.single ⟨0,hk⟩ (1:ℝ) : E (l+1)) ≠ 0 := by simp
  have : Fact (Module.finrank ℝ (E (l+1)) = l+1) := ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.finrank_orthogonal_span_singleton hne

private theorem hl_hyper (hk : 1 ≤ l+1) {N : Set (Gr (m+(l+1)) l)} (hN : MeasurableSet N)
    (h0 : ∀ᵐ W ∂grassmannian (m+(l+1)) l (by omega), W ∉ N) :
    ∀ᵐ V ∂frameLaw (l+1), ∀ᵐ A ∂matrixVolume (l+1) m,
      ∃ W : Gr (m+(l+1)) l, W ∉ N ∧ W.1 = hyperGraph hk A V := by
  have h1 (Q : Ortho (l+1)) : ∀ᵐ b : Fin l → ℝ, ∀ᵐ A ∂matrixVolume (l+1) m,
      hl_plane Q b (A * Q.val * hl_lift b) ∉ N := by
    have hrot : ∀ᵐ W ∂grassmannian (m+(l+1)) l (by omega), rotate (hl_block m Q) W ∉ N := by
      refine ae_of_ae_map (measurable_rotate_right (hl_block m Q)).aemeasurable (p := (· ∉ N)) ?_
      rwa [map_rotate_grassmannian]
    have hgr := graph_law (hl_mapGr_ae _ (Nat.le_add_left l (m+1)) (hl_iso m l) hrot)
    filter_upwards [hl_split hgr] with b hb
    exact QuasiMeasurePreserving.ae (hl_restrict Q b) hb
  have hmeas : MeasurableSet {x : Ortho (l+1) × (Fin l → ℝ) |
      ∀ᵐ A ∂matrixVolume (l+1) m, hl_plane x.1 x.2 (A * x.1.val * hl_lift x.2) ∉ N} := by
    have h := measurable_measure_prodMk_left (ν := matrixVolume (l+1) m)
      (hl_measurable_plane (m := m) (l := l) hN)
    have h' := h (measurableSet_singleton 0)
    convert h' using 1
    ext x
    exact (measure_eq_zero_iff_ae_notMem (μ := matrixVolume (l+1) m)
      (s := {A | hl_plane x.1 x.2 (A * x.1.val * hl_lift x.2) ∈ N})).symm
  have h2 := (Measure.ae_ae_comm (μ := frameLaw (l+1)) (ν := (volume : Measure (Fin l → ℝ)))
    (p := fun Q b ↦ ∀ᵐ A ∂matrixVolume (l+1) m, hl_plane Q b (A * Q.val * hl_lift b) ∉ N)
    hmeas).mp (Eventually.of_forall h1)
  obtain ⟨b, hb⟩ := h2.exists
  obtain ⟨U, hU⟩ := exists_rotate_eq (⟨_, hl_perp_finrank hk⟩ : Gr (l+1) l)
    ⟨_, hl_range_lift b⟩
  have hU' := congrArg Subtype.val hU
  change Submodule.map (Matrix.toEuclideanLin U.val) _ = LinearMap.range _ at hU'
  filter_upwards [(frame_right U⁻¹).quasiMeasurePreserving.ae hb] with V hV
  filter_upwards [hV] with A hA
  refine ⟨_, hA, ?_⟩
  rw [hl_plane_eq, ← hU', ← Submodule.map_comp, ← Matrix.toLpLin_mul_same]
  have hVU : (V * U⁻¹).val * U.val = V.val :=
    congrArg Subtype.val (inv_mul_cancel_right V U)
  rw [hVU, ← hl_normal_perp]
  rfl

/-- For almost every horizontal hyperplane, the graphs of Lebesgue matrices over it avoid null
sets of the invariant measure on (k-1)-planes. -/
theorem hyperplane_law (hk : 1 ≤ k) {p : Submodule ℝ (E (m+k)) → Prop}
    (hp : ∀ᵐ W ∂grassmannian (m+k) (k-1) (by omega), p W.1) :
    ∀ᵐ V ∂frameLaw k, ∀ᵐ A ∂matrixVolume k m, p (hyperGraph hk A V) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  have hp' : ∀ᵐ W ∂grassmannian (m+(l+1)) l (by omega), p W.1 := hp
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hp')
  filter_upwards [hl_hyper hk hN (measure_eq_zero_iff_ae_notMem.mp h0)] with V hV
  filter_upwards [hV] with A hA
  obtain ⟨W, hW, he⟩ := hA
  rw [← he]
  by_contra hcon
  exact hW (hsub hcon)

end NullSections
