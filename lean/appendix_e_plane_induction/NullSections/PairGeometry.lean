-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private def basisMat {k m : ℕ} (i : Fin m) (j : Fin k) : Mat k m :=
  Matrix.of fun i' j' => if i' = i then (if j' = j then 1 else 0) else 0

private lemma mat_eq_sum_basis {k m : ℕ} (A : Mat k m) :
    A = ∑ i : Fin m, ∑ j : Fin k, A i j • basisMat i j := by
  ext i' j'
  rw [Matrix.sum_apply, Finset.sum_eq_single i']
  · rw [Matrix.sum_apply, Finset.sum_eq_single j']
    · simp [basisMat]
    · intro j _ hj
      simp [basisMat, hj.symm]
    · intro h
      exact absurd (Finset.mem_univ j') h
  · intro i _ hi
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [basisMat, hi.symm]
  · intro h
    exact absurd (Finset.mem_univ i') h

private def linOp (k m : ℕ) : Mat k m →ₗ[ℝ] (E k →L[ℝ] E m) where
  toFun A := (Matrix.toEuclideanLin A).toContinuousLinearMap
  map_add' A₁ A₂ := by
    ext v
    simp
  map_smul' c A := by
    ext v
    simp

private lemma continuous_linOp (k m : ℕ) : Continuous (linOp k m) :=
  (linOp k m).continuous_of_finiteDimensional

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have heq : (fun x : X => ∑ i ∈ (∅ : Finset ι), f i x) = fun _ => (0 : ℝ) := by
        funext x
        exact Finset.sum_empty
      rw [heq]
      exact continuous_const
    · intro a s' ha ih
      have heq : (fun x : X => ∑ i ∈ insert a s', f i x) = fun x => f a x + ∑ i ∈ s', f i x := by
        funext x
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

private def freeColumnsLin {k m b : ℕ} (hb : b ≤ k) (U : Ortho k) : Mat k m →ₗ[ℝ] Mat b m where
  toFun A := freeColumns hb A U
  map_add' A₁ A₂ := by
    ext i j
    simp [freeColumns, Matrix.add_mul]
  map_smul' c A := by
    ext i j
    simp [freeColumns, Matrix.smul_mul]

private lemma norm_linearMap_matBox_le {k m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (T : Mat k m →ₗ[ℝ] F) {B : ℝ} {A : Mat k m} (hA : A ∈ matBox k m B) :
    ‖T A‖ ≤ B * ∑ i : Fin m, ∑ j : Fin k, ‖T (basisMat i j)‖ := by
  have hT : T A = ∑ i : Fin m, ∑ j : Fin k, A i j • T (basisMat i j) := by
    conv_lhs => rw [mat_eq_sum_basis A]
    simp only [map_sum, map_smul]
  rw [hT, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)

private lemma coords_sub {k b : ℕ} (hb : b ≤ k) (U : Ortho k) (y x : E k) :
    coords hb U (y - x) = coords hb U y - coords hb U x := by
  ext i
  simp [coords, map_sub]

/-- A small quotient displacement restricts the output and the retained coordinates,
uniformly over frames and matrices in the bounded chart. -/
theorem pair_geometry (k m b : ℕ) (hb : b ≤ k) (B R : ℝ) (hB : 0 < B) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Mat k m), A ∈ matBox k m B → ∀ (U : Ortho k) (x y : Z k m) (n : ℕ),
      dist (proj hb A U x) (proj hb A U y) ≤ R*side n →
      ‖PA A y - PA A x‖ ≤ C*side n ∧ ‖coords hb U (y.1-x.1)‖ ≤ C*side n ∧
      dist x y ≤ C*(side n + ‖y.1-x.1‖) := by
  let M₀ : ℝ := ∑ i : Fin m, ∑ j : Fin k, ‖linOp k m (basisMat i j)‖
  have hM₀ : 0 ≤ M₀ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let g : Ortho k → ℝ := fun U =>
    ∑ i : Fin m, ∑ j : Fin k, ‖linOp b m (freeColumns hb (basisMat i j) U)‖
  have hg : Continuous g := by
    refine continuous_sum_univ
      (fun i U => ∑ j : Fin k, ‖linOp b m (freeColumns hb (basisMat i j) U)‖) fun i => ?_
    refine continuous_sum_univ
      (fun j U => ‖linOp b m (freeColumns hb (basisMat i j) U)‖) fun j => ?_
    have hfc : Continuous (fun U : Ortho k => freeColumns hb (basisMat i j) U) :=
      (continuous_freeColumns_joint hb).comp (continuous_id.prodMk continuous_const)
    exact ((continuous_linOp b m).comp hfc).norm
  obtain ⟨U₀, _, hU₀⟩ :=
    isCompact_univ.exists_isMaxOn ⟨(1 : Ortho k), Set.mem_univ _⟩ hg.continuousOn
  let M₁ : ℝ := g U₀
  have hM₁ : 0 ≤ M₁ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBM₀ : 0 ≤ B * M₀ := mul_nonneg hB.le hM₀
  have hBM₁ : 0 ≤ B * M₁ := mul_nonneg hB.le hM₁
  let C : ℝ := (1 + B * M₁) * R + B * M₀ + 1
  have h1R : 0 < (1 + B * M₁) * R := mul_pos (by linarith) hR
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hC_ge_one : 1 ≤ C := by dsimp [C]; linarith
  have hC_ge_PA : (1 + B * M₁) * R ≤ C := by dsimp [C]; linarith
  have hC_ge_R : R ≤ C := by
    have hle : R ≤ (1 + B * M₁) * R := le_mul_of_one_le_left hR.le (by linarith)
    dsimp [C]
    linarith
  have hC_ge_A : B * M₀ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC_pos, fun A hA U x y n hdist => ?_⟩
  have hside : 0 < side n := zpow_pos (by norm_num) _
  have hproj : max (dist (proj hb A U x).1 (proj hb A U y).1)
      (dist (proj hb A U x).2 (proj hb A U y).2) ≤ R * side n := by
    simpa [Prod.dist_eq] using hdist
  have hfst : dist (coords hb U x.1) (coords hb U y.1) ≤ R * side n :=
    (le_max_left _ _).trans hproj
  have hsnd : dist (PA A x + Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U x.1))
      (PA A y + Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U y.1)) ≤ R * side n :=
    (le_max_right _ _).trans hproj
  have ha : ‖coords hb U (y.1 - x.1)‖ ≤ R * side n := by
    rw [coords_sub, ← dist_eq_norm, dist_comm]
    exact hfst
  have hsum : ‖(PA A y - PA A x) +
      Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U (y.1 - x.1))‖ ≤ R * side n := by
    have heq : (PA A y - PA A x) +
        Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U (y.1 - x.1)) =
        (PA A y + Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U y.1)) -
        (PA A x + Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U x.1)) := by
      rw [coords_sub, map_sub]
      abel
    rw [heq, ← dist_eq_norm, dist_comm]
    exact hsnd
  have hF_op : ‖linOp b m (freeColumns hb A U)‖ ≤ B * M₁ := by
    have h1 := norm_linearMap_matBox_le ((linOp b m).comp (freeColumnsLin hb U)) hA
    exact h1.trans (mul_le_mul_of_nonneg_left (hU₀ (Set.mem_univ U)) hB.le)
  have hFa : ‖Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U (y.1 - x.1))‖ ≤
      B * M₁ * (R * side n) := by
    have hle : ‖Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U (y.1 - x.1))‖ ≤
        ‖linOp b m (freeColumns hb A U)‖ * ‖coords hb U (y.1 - x.1)‖ := by
      simpa [linOp] using ContinuousLinearMap.le_opNorm
        (linOp b m (freeColumns hb A U)) (coords hb U (y.1 - x.1))
    exact hle.trans (mul_le_mul hF_op ha (norm_nonneg _) hBM₁)
  have hPA : ‖PA A y - PA A x‖ ≤ (1 + B * M₁) * R * side n := by
    have hsplit : PA A y - PA A x =
        ((PA A y - PA A x) +
          Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U (y.1 - x.1))) -
        Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U (y.1 - x.1)) := by abel
    have htri : ‖PA A y - PA A x‖ ≤
        ‖(PA A y - PA A x) +
          Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U (y.1 - x.1))‖ +
        ‖Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U (y.1 - x.1))‖ := by
      conv_lhs => rw [hsplit]
      exact norm_sub_le _ _
    calc ‖PA A y - PA A x‖
        ≤ ‖(PA A y - PA A x) +
            Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U (y.1 - x.1))‖ +
          ‖Matrix.toEuclideanLin (freeColumns hb A U) (coords hb U (y.1 - x.1))‖ := htri
      _ ≤ R * side n + B * M₁ * (R * side n) := add_le_add hsum hFa
      _ = (1 + B * M₁) * R * side n := by ring
  have hA_op : ‖linOp k m A‖ ≤ B * M₀ := norm_linearMap_matBox_le (linOp k m) hA
  have hA_vec : ‖Matrix.toEuclideanLin A (y.1 - x.1)‖ ≤ B * M₀ * ‖y.1 - x.1‖ := by
    have hle : ‖Matrix.toEuclideanLin A (y.1 - x.1)‖ ≤ ‖linOp k m A‖ * ‖y.1 - x.1‖ := by
      simpa [linOp] using ContinuousLinearMap.le_opNorm (linOp k m A) (y.1 - x.1)
    exact hle.trans (mul_le_mul_of_nonneg_right hA_op (norm_nonneg _))
  have hy2 : ‖y.2 - x.2‖ ≤ (1 + B * M₁) * R * side n + B * M₀ * ‖y.1 - x.1‖ := by
    have hsplit : y.2 - x.2 = (PA A y - PA A x) + Matrix.toEuclideanLin A (y.1 - x.1) := by
      simp only [PA, map_sub]
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hPA hA_vec)
  refine ⟨hPA.trans (mul_le_mul_of_nonneg_right hC_ge_PA hside.le),
    ha.trans (mul_le_mul_of_nonneg_right hC_ge_R hside.le), ?_⟩
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_comm, dist_eq_norm, mul_add]
    have h1 : ‖y.1 - x.1‖ ≤ C * ‖y.1 - x.1‖ := le_mul_of_one_le_left (norm_nonneg _) hC_ge_one
    have h2 : 0 ≤ C * side n := mul_nonneg hC_pos.le hside.le
    linarith
  · rw [dist_comm, dist_eq_norm, mul_add]
    have h1 : (1 + B * M₁) * R * side n ≤ C * side n :=
      mul_le_mul_of_nonneg_right hC_ge_PA hside.le
    have h2 : B * M₀ * ‖y.1 - x.1‖ ≤ C * ‖y.1 - x.1‖ :=
      mul_le_mul_of_nonneg_right hC_ge_A (norm_nonneg _)
    linarith

end NullSections
