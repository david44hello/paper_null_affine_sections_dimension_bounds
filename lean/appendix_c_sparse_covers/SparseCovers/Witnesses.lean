-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SparseCovers.Grassmannian
public import SparseCovers.Sec1Cor
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.MeasureTheory.Geometric.PackingMeasure

/-!
# Non-vacuous witnesses and equivalence with standard library notions

Verifies that:
1. `SparseCovers.packingDim` coincides with `Metric.packingDim`.
2. `Gr (m + k) k` with its operator-norm metric is nontrivial (`dist = 1` for orthogonal lines in `ℝ²`).
3. The uniform probability sequence on `{1, ..., d + 1}` is a valid `AvgSeq`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SparseCovers

/-- `SparseCovers.packingDim` agrees with `Metric.packingDim`. -/
theorem packingDim_eq_metric {n : ℕ} (A : Set (E n)) :
    packingDim A = Metric.packingDim A := by
  have hpack : ∀ (B : Set (E n)) (δ : ℝ) (N : ℕ) (x : Fin N → E n) (r : Fin N → ℝ),
      IsPacking B δ x r ↔ Metric.IsClosedBallPacking δ B x r := fun B δ N x r ↦
    ⟨fun h ↦ ⟨fun i ↦ (h.1 i).1, fun i ↦ (h.1 i).2, fun i j hij ↦ h.2 i j hij⟩,
      fun h ↦ ⟨fun i ↦ ⟨h.1 i, h.2.1 i⟩, fun i j hij ↦ h.2.2 hij⟩⟩
  have hpre : ∀ (s : ℝ) (B : Set (E n)),
      packingPre s B = MeasureTheory.packingPreMeasure s B := fun s B ↦ by
    simp only [packingPre, MeasureTheory.packingPreMeasure, MeasureTheory.packingPreMeasureAux, hpack]
  have hmeas : ∀ (s : ℝ) (B : Set (E n)),
      packingMeasure s B = MeasureTheory.packingOuterMeasure s B := fun s B ↦ by
    rw [MeasureTheory.packingOuterMeasure_apply]
    simp only [packingMeasure, hpre]
  simp only [packingDim, Metric.packingDim_def, hmeas]

/-- Two orthogonal lines in `ℝ²` are at operator-norm distance `1` in `Gr 2 1`. -/
theorem gr_nontrivial_dist : ∃ V W : Gr 2 1, dist V W = 1 := by
  let V : Gr 2 1 := stdSubspace 2 1 (by omega)
  let e1 : E 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let W : Gr 2 1 :=
    ⟨Submodule.span ℝ {e1}, by
      rw [finrank_span_singleton]
      intro h0
      have := congrFun (congrArg WithLp.ofLp h0) (1 : Fin 2)
      simp [e1] at this⟩
  refine ⟨V, W, ?_⟩
  change dist V.1.starProjection W.1.starProjection = 1
  rw [dist_eq_norm]
  have he0_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V.1 := by
    refine Submodule.subset_span ⟨(0 : Fin 1), rfl⟩
  have he1_mem : e1 ∈ W.1 := Submodule.subset_span (mem_singleton e1)
  have he0_orth : ∀ w ∈ W.1, inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) w = 0 := by
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    rw [real_inner_smul_right, EuclideanSpace.inner_single_left]
    simp [e1]
  have hPe0_V : V.1.starProjection (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    Submodule.starProjection_eq_self_iff.mpr he0_mem
  have hPe0_W : W.1.starProjection (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    intro w hw
    rw [real_inner_comm]
    exact he0_orth w hw
  have hge : 1 ≤ ‖V.1.starProjection - W.1.starProjection‖ := by
    have hnorm : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E 2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp
    have hle := ContinuousLinearMap.le_opNorm (V.1.starProjection - W.1.starProjection)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have happ : (V.1.starProjection - W.1.starProjection) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      change V.1.starProjection (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
        W.1.starProjection (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = _
      rw [hPe0_V, hPe0_W, sub_zero]
    rw [happ, hnorm, mul_one] at hle
    exact hle
  have hle : ‖V.1.starProjection - W.1.starProjection‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    change ‖V.1.starProjection x - W.1.starProjection x‖ ≤ ‖x‖
    have hVW_orth : ∀ v ∈ V.1, ∀ w ∈ W.1, inner ℝ v w = 0 := by
      intro v hv w hw
      have hv' : v ∈ Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
        simpa [V, stdSubspace, Set.range_unique] using hv
      rw [Submodule.mem_span_singleton] at hv'
      rcases hv' with ⟨c, rfl⟩
      rw [real_inner_smul_left, he0_orth w hw, mul_zero]
    have hinner : inner ℝ (V.1.starProjection x) (W.1.starProjection x) = 0 :=
      hVW_orth _ (Submodule.starProjection_apply_mem _ _) _ (Submodule.starProjection_apply_mem _ _)
    have hsq : ‖V.1.starProjection x - W.1.starProjection x‖ ^ 2 =
        ‖V.1.starProjection x‖ ^ 2 + ‖W.1.starProjection x‖ ^ 2 := by
      rw [norm_sub_sq_real, hinner]; ring
    have hsum : V.1.starProjection x + W.1.starProjection x = x := by
      ext i
      have hV_val : ∀ y : E 2, V.1.starProjection y = (y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        intro y
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
          (Submodule.smul_mem _ _ he0_mem) fun v hv ↦ ?_
        have hv' : v ∈ Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} := by
          simpa [V, stdSubspace, Set.range_unique] using hv
        rw [Submodule.mem_span_singleton] at hv'
        rcases hv' with ⟨c, rfl⟩
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_right, EuclideanSpace.inner_single_right,
          EuclideanSpace.inner_single_right]
        simp
        ring
      have hW_val : ∀ y : E 2, W.1.starProjection y = (y 1) • e1 := by
        intro y
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
          (Submodule.smul_mem _ _ he1_mem) fun w hw ↦ ?_
        rw [Submodule.mem_span_singleton] at hw
        rcases hw with ⟨c, rfl⟩
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_right, EuclideanSpace.inner_single_right,
          EuclideanSpace.inner_single_right]
        simp [e1]
        ring
      rw [hV_val, hW_val]
      fin_cases i <;> simp [e1]
    have hsqx : ‖x‖ ^ 2 = ‖V.1.starProjection x‖ ^ 2 + ‖W.1.starProjection x‖ ^ 2 := by
      conv_lhs => rw [← hsum]
      rw [norm_add_sq_real, hinner]
      ring
    nlinarith [norm_nonneg (V.1.starProjection x - W.1.starProjection x), norm_nonneg x]
  exact le_antisymm hle hge

/-- Uniform probabilities on `{1, ..., d + 1}` form a concrete non-vacuous `AvgSeq`
(the main example in §4 of the paper). -/
noncomputable def uniformAvgSeq : AvgSeq where
  lam d := ((((d + 1 : ℕ) : ℝ≥0∞)⁻¹) •
    (Measure.count.restrict (↑(Finset.Icc 1 (d + 1)) : Set ℕ)))
  isProb d := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Measure.count_apply_finset (Finset.Icc 1 (d + 1))]
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩
  pos_supp d := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton 0)]
    have hempty : ({0} : Set ℕ) ∩ (↑(Finset.Icc 1 (d + 1)) : Set ℕ) = ∅ := by
      ext k; simp
    rw [hempty, measure_empty, mul_zero]
  fin_supp d := by
    refine ⟨Finset.Icc 1 (d + 1), ?_⟩
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply (Finset.finite_toSet _).measurableSet.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  vanish L := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun d : ℕ ↦ ((L : ℝ≥0∞) / ((d + 1 : ℕ) : ℝ≥0∞))) ?_ (fun _ ↦ bot_le) ?_
    · rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      rcases ENNReal.exists_inv_nat_lt hε.ne' with ⟨N, hN⟩
      refine ⟨N * L, fun d hd ↦ ?_⟩
      by_cases hL : L = 0
      · simp [hL]
      · have h1 : (L : ℝ≥0∞) / ((d + 1 : ℕ) : ℝ≥0∞) ≤ (N : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
          by_cases hN0 : N = 0
          · simp [hN0] at hN
          · rw [← ENNReal.div_eq_inv_mul,
              ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
            have hle : L * N ≤ d + 1 := by nlinarith
            exact_mod_cast hle
        exact h1.trans hN.le
    · intro d
      dsimp only
      rw [smul_apply, smul_eq_mul,
        Measure.restrict_apply (Set.to_countable _).measurableSet,
        ENNReal.div_eq_inv_mul]
      gcongr
      calc Measure.count (Set.Icc 1 L ∩ (↑(Finset.Icc 1 (d + 1)) : Set ℕ))
          ≤ Measure.count (↑(Finset.Icc 1 L) : Set ℕ) :=
            measure_mono (inter_subset_left.trans (by simp [Finset.coe_Icc]))
        _ = (L : ℝ≥0∞) := by
            rw [Measure.count_apply_finset (Finset.Icc 1 L)]
            simp [Nat.card_Icc]

end SparseCovers
