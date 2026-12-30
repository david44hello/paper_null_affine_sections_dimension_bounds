-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Haar

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Hausdorff dimension and the coordinate graph atlas

We adapt the permutation charts of the sparse covers argument. Orthogonal projection
gives a global Lipschitz estimate for the graph map. Thus each chart can use the whole
matrix space, and any basis of restricted coordinate functionals gives a chart.
-/

/-- Every subset of Euclidean `n`-space has Hausdorff dimension at most `n`. -/
theorem dimH_E_le {n : ℕ} (K : Set (E n)) : dimH K ≤ (n : ℝ≥0∞) := by
  refine (dimH_mono (subset_univ K)).trans_eq ?_
  rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]

theorem lipschitzWith_rotate {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    LipschitzWith 1 (rotate Q : Gr n k → Gr n k) := by
  refine LipschitzWith.of_dist_le_mul fun V W ↦ ?_
  rw [NNReal.coe_one, one_mul]
  change dist (rotate Q V).1.starProjection (rotate Q W).1.starProjection ≤
    dist V.1.starProjection W.1.starProjection
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let U := orthIso Q
  have heq (S : Gr n k) :
      (rotate Q S).1.starProjection x = U (S.1.starProjection (U.symm x)) :=
    Submodule.starProjection_map_apply U S.1 x
  change ‖(rotate Q V).1.starProjection x - (rotate Q W).1.starProjection x‖ ≤ _
  rw [heq, heq, ← map_sub, U.norm_map]
  have h := (V.1.starProjection - W.1.starProjection).le_opNorm (U.symm x)
  rw [U.symm.norm_map] at h
  exact h

/-! ### Covering by permutations of the graph chart -/

def permOrth {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨σ⁻¹.permMatrix ℝ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_inv, mul_inv_cancel,
      Matrix.permMatrix_one]⟩

private theorem permOrth_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : E n) (a : Fin n) :
    Matrix.toEuclideanLin (permOrth σ : Matrix (Fin n) (Fin n) ℝ) w (σ a) = w a := by
  change Matrix.mulVec (σ⁻¹.permMatrix ℝ) w.ofLp (σ a) = w a
  rw [Matrix.permMatrix_mulVec, Function.comp_apply, Equiv.Perm.inv_def, σ.symm_apply_apply]

private def coords {n k d : ℕ} (V : Gr n k) (f : Fin d → Fin n) : V.1 →ₗ[ℝ] E d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.pi (fun i ↦ (EuclideanSpace.projₗ (f i)).comp V.1.subtype)

-- The coordinate functionals separate points on V, so some k of them form a dual basis.
private theorem exists_coords_equiv {n k : ℕ} (V : Gr n k) :
    ∃ (f : Fin k ↪ Fin n) (e : V.1 ≃ₗ[ℝ] E k), ∀ x i, e x i = (x : E n) (f i) := by
  classical
  let L : Fin n → Module.Dual ℝ V.1 := fun i ↦ (EuclideanSpace.projₗ i).comp V.1.subtype
  have hspan : Submodule.span ℝ (range L) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun x hx ↦ ?_
    by_contra! h
    apply hx
    apply Subtype.ext
    ext i
    exact h (L i) ⟨i, rfl⟩
  obtain ⟨S, hS, htop, hli⟩ := exists_linearIndependent ℝ (range L)
  rw [hspan] at htop
  let : Fintype S := ((finite_range L).subset hS).fintype
  have hc : Fintype.card S = k := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe_subtype, ofPred_mem_eq, htop, finrank_top, Subspace.dual_finrank_eq,
      V.2] at h
    exact h.symm
  let b : Fin k ≃ S := (Fintype.equivFinOfCardEq hc).symm
  choose f hf using fun i ↦ hS (b i).property
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply b.injective
    apply Subtype.ext
    rw [← hf, ← hf, hij]
  have hinj : Function.Injective (coords V f) := by
    intro x y hxy
    have hz : x - y ∈ (Submodule.span ℝ S).dualCoannihilator := by
      rw [← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span]
      intro g hg
      obtain ⟨i, hi⟩ := b.surjective ⟨g, hg⟩
      have heq : L (f i) = g := (hf i).trans (congrArg Subtype.val hi)
      rw [← heq, map_sub, sub_eq_zero]
      exact congrArg (fun z : E k ↦ z i) hxy
    rw [htop, Submodule.dualCoannihilator_top, Submodule.mem_bot] at hz
    exact sub_eq_zero.mp hz
  exact ⟨⟨f, hf_inj⟩, (coords V f).linearEquivOfInjective hinj
    (V.2.trans finrank_euclideanSpace_fin.symm), fun _ _ ↦ rfl⟩

theorem exists_perm_graphSubspace_of_Gr {m k : ℕ} (V : Gr (m + k) k) :
    ∃ (σ : Equiv.Perm (Fin (m + k))) (A : Mat k m),
      rotate (permOrth σ) (graphSubspace A) = V := by
  obtain ⟨f, e, he⟩ := exists_coords_equiv V
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.natAdd m) f
    (Fin.natAdd_injective k m) f.injective
  let T := coords V (σ ∘ Fin.castAdd k) ∘ₗ e.symm.toLinearMap
  let A : Mat k m := Matrix.toEuclideanLin.symm T
  refine ⟨σ, A, Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_
    ((rotate (permOrth σ) (graphSubspace A)).2.trans V.2.symm))⟩
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  suffices Matrix.toEuclideanLin (permOrth σ : Matrix (Fin (m + k)) (Fin (m + k)) ℝ)
      (glueMK m k (y, Matrix.toEuclideanLin A y)) = (e.symm y : E (m + k)) from
    this.symm ▸ (e.symm y).property
  have hA : Matrix.toEuclideanLin A = T := Matrix.toEuclideanLin.apply_symm_apply T
  ext i
  obtain ⟨a, rfl⟩ := σ.surjective i
  rw [permOrth_apply, hA]
  refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) a
  · change Fin.append (fun r ↦ T y r) (fun s ↦ y s) (Fin.castAdd k r) = _
    rw [Fin.append_left]
    rfl
  · change Fin.append (fun r ↦ T y r) (fun s ↦ y s) (Fin.natAdd m s) = _
    rw [Fin.append_right, hσ, ← he, e.apply_symm_apply]

/-! ### A uniform Lipschitz estimate for the graph map -/

private local instance instNormedAddCommGroupMatCLM {k m : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    NormedAddCommGroup (Mat k m →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup

-- In graph coordinates this operator sends (y,z) to (0,Ay).
def graphOffset (m k : ℕ) : Mat k m →L[ℝ] E (m + k) →L[ℝ] E (m + k) :=
  let input := LinearMap.fst ℝ (E k) (E m) ∘ₗ (glueMK m k).symm.toLinearEquiv.toLinearMap
  let output := (glueMK m k).toLinearEquiv.toLinearMap ∘ₗ LinearMap.inr ℝ (E k) (E m)
  let M : Mat k m →ₗ[ℝ] E k →ₗ[ℝ] E m := Matrix.toEuclideanLin.toLinearMap
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (M.compl₂ input).compr₂ output)

private theorem graphOffset_apply {m k : ℕ} (A : Mat k m) (y : E k) (z : E m) :
    graphOffset m k A (glueMK m k (y, z)) = glueMK m k (0, Matrix.toEuclideanLin A y) := by
  change glueMK m k (0, Matrix.toEuclideanLin A ((glueMK m k).symm (glueMK m k (y, z))).1) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

-- For a vector on graph A, compare with the vector having the same y-coordinate on graph B.
private theorem norm_orthogonal_mul_graph_le {m k : ℕ} (A B : Mat k m) :
    ‖(graphSubspace B).1ᗮ.starProjection * (graphSubspace A).1.starProjection‖ ≤
      ‖graphOffset m k‖ * ‖A - B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let v := (graphSubspace A).1.starProjection x
  have hv : v ∈ (graphSubspace A).1 := Submodule.starProjection_apply_mem _ x
  have hmem : v - graphOffset m k (A - B) v ∈ (graphSubspace B).1 := by
    obtain ⟨y, hy⟩ := hv
    change glueMK m k (y, Matrix.toEuclideanLin A y) = v at hy
    rw [← hy, graphOffset_apply, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, ← map_sub]
    refine ⟨y, ?_⟩
    change glueMK m k (y, Matrix.toEuclideanLin B y) = _
    apply congrArg (glueMK m k)
    exact Prod.ext (sub_zero y).symm (sub_sub_cancel _ _).symm
  have hzero : (graphSubspace B).1ᗮ.starProjection (v - graphOffset m k (A - B) v) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (graphSubspace B).1ᗮ).mpr
      ((graphSubspace B).1.le_orthogonal_orthogonal hmem)
  rw [map_sub, sub_eq_zero] at hzero
  change ‖(graphSubspace B).1ᗮ.starProjection v‖ ≤ _
  rw [hzero]
  calc
    _ ≤ ‖graphOffset m k (A - B) v‖ := Submodule.norm_starProjection_apply_le _ _
    _ ≤ ‖graphOffset m k (A - B)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖graphOffset m k‖ * ‖A - B‖ * ‖x‖ :=
      mul_le_mul ((graphOffset m k).le_opNorm _) (Submodule.norm_starProjection_apply_le _ _)
        (norm_nonneg _) (by positivity)

-- Split the projection difference into the two one-sided errors, taking one adjoint.
private theorem norm_sub_starProjection_le {n : ℕ} (U V : Submodule ℝ (E n)) :
    ‖U.starProjection - V.starProjection‖ ≤
      ‖Vᗮ.starProjection * U.starProjection‖ + ‖Uᗮ.starProjection * V.starProjection‖ := by
  have heq : U.starProjection - V.starProjection =
      Vᗮ.starProjection * U.starProjection - star (Uᗮ.starProjection * V.starProjection) := by
    rw [star_mul, (isSelfAdjoint_starProjection V).star_eq,
      (isSelfAdjoint_starProjection Uᗮ).star_eq, Submodule.starProjection_orthogonal',
      Submodule.starProjection_orthogonal', sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [heq]
  exact (norm_sub_le _ _).trans_eq (by rw [ContinuousLinearMap.star_eq_adjoint,
    LinearIsometryEquiv.norm_map])

theorem lipschitzWith_graphSubspace (m k : ℕ) :
    letI : NormedAddCommGroup (Mat k m →L[ℝ] E (m+k) →L[ℝ] E (m+k)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    LipschitzWith (2 * ‖graphOffset m k‖₊) (graphSubspace (m := m) (k := k)) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  change dist (graphSubspace A).1.starProjection (graphSubspace B).1.starProjection ≤ _
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]
  refine (norm_sub_starProjection_le _ _).trans ?_
  have hBA := norm_orthogonal_mul_graph_le B A
  rw [norm_sub_rev B A] at hBA
  rw [mul_assoc, two_mul]
  exact add_le_add (norm_orthogonal_mul_graph_le A B) hBA

/-- The Grassmannian `G(m + k, k)` has Hausdorff dimension at most `m * k`. -/
theorem dimH_Gr_univ_le (m k : ℕ) :
    dimH (Set.univ : Set (Gr (m + k) k)) ≤ ENNReal.ofReal ((m * k : ℕ) : ℝ) := by
  rw [ENNReal.ofReal_natCast]
  let chart := fun (σ : Equiv.Perm (Fin (m + k))) (A : Mat k m) ↦
    rotate (permOrth σ) (graphSubspace A)
  have hcov : (univ : Set (Gr (m + k) k)) ⊆ ⋃ σ, range (chart σ) := by
    intro V _
    obtain ⟨σ, A, h⟩ := exists_perm_graphSubspace_of_Gr V
    exact mem_iUnion.mpr ⟨σ, A, h⟩
  refine (dimH_mono hcov).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun σ ↦ ?_
  have hlip := (lipschitzWith_rotate (k := k) (permOrth σ)).comp (lipschitzWith_graphSubspace m k)
  refine hlip.dimH_range_le.trans_eq ?_
  rw [Real.dimH_univ_eq_finrank, Module.finrank_matrix]
  simp

end NullSections
