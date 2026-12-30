-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Haar
public import NullSections.SingularAtlas
public import NullSections.MatrixShift

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Uniform lower bound for the Haar mass of Grassmannian balls -/

/-- All closed balls of a fixed radius have the same Haar mass. -/
theorem grassmannian_closedBall_eq {n k : ℕ} (hk : k ≤ n) (V W : Gr n k) (r : ℝ) :
    grassmannian n k hk (Metric.closedBall V r) =
      grassmannian n k hk (Metric.closedBall W r) := by
  suffices h : ∀ X Y : Gr n k, grassmannian n k hk (Metric.closedBall X r) ≤
      grassmannian n k hk (Metric.closedBall Y r) from le_antisymm (h V W) (h W V)
  intro X Y
  obtain ⟨Q, rfl⟩ := exists_rotate_eq X Y
  have hmap := Measure.map_apply (μ := grassmannian n k hk)
    (measurable_rotate_right (k := k) Q)
    (show MeasurableSet (Metric.closedBall (rotate Q X) r) from measurableSet_closedBall)
  rw [map_rotate_grassmannian] at hmap
  rw [hmap]
  apply measure_mono
  intro Z hZ
  change dist (rotate Q Z) (rotate Q X) ≤ r
  have h := (lipschitzWith_rotate Q).dist_le_mul Z X
  rw [NNReal.coe_one, one_mul] at h
  exact h.trans (Metric.mem_closedBall.mp hZ)

/-- One bounded piece of the countable permutation atlas has positive mass. -/
private theorem exists_positive_graph_patch (m q : ℕ) :
    ∃ (f : Mat m q → Gr (q + m) m) (K : ℝ≥0) (R : ℕ), LipschitzWith K f ∧
      0 < grassmannian (q + m) m (Nat.le_add_left m q)
        (f '' Metric.closedBall 0 (R : ℝ)) := by
  let S := fun (_ : Matrix.orthogonalGroup (Fin (q + m)) ℝ) (i : ℕ) ↦
    Metric.closedBall (0 : Mat m q) (i : ℝ)
  have hcover := subset_iUnion_perm_graphSubspace (R := fun _ ↦ True) (T := S) (by
    intro Q A _
    obtain ⟨i, hi⟩ := exists_nat_ge (dist A 0)
    exact ⟨i, Metric.mem_closedBall.mpr hi⟩)
  by_contra h
  have hz : grassmannian (q + m) m (Nat.le_add_left m q) univ = 0 := by
    refine measure_mono_null hcover
      (measure_iUnion_null fun σ ↦ measure_iUnion_null fun i ↦ ?_)
    by_contra hne
    exact h ⟨_, _, i, (lipschitzWith_rotate (k := m) (permOrth σ)).comp
      (lipschitzWith_graphSubspace q m), pos_iff_ne_zero.mpr hne⟩
  exact one_ne_zero (measure_univ.symm.trans hz)

/-- Count pairs with the plane within distance `r` of the chart value.
Every point in the smaller patch sees a whole matrix ball of radius `δ`
inside the larger parameter domain. -/
private theorem chart_ball_comparison
    {X Y : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ] (ω : Measure Y) [IsFiniteMeasure ω]
    {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (R : ℝ)
    {r δ : ℝ} (hδ : δ ≤ 1) (hr : (K : ℝ) * δ ≤ r)
    {b : ℝ≥0∞} (hb : ∀ y, ω (Metric.closedBall y r) = b) :
    μ (Metric.closedBall 0 δ) * ω (f '' Metric.closedBall 0 R) ≤
      b * μ (Metric.closedBall 0 (R + 1)) := by
  let ν := μ.restrict (Metric.closedBall 0 (R + 1))
  have : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  let S := {p : X × Y | dist p.2 (f p.1) ≤ r}
  have hS : MeasurableSet S := by
    have hd := measurable_uncurry_of_continuous_of_measurable (u := fun x y ↦ dist y (f x))
      (fun _ ↦ continuous_const.dist hf.continuous)
      (fun _ ↦ (continuous_id.dist continuous_const).measurable)
    exact measurableSet_le hd measurable_const
  have hP := ((isCompact_closedBall (0 : X) R).image hf.continuous).measurableSet
  calc
    _ ≤ ν.prod ω S := by
      rw [Measure.prod_apply_symm hS, ← setLIntegral_const]
      refine le_trans ?_ (setLIntegral_le_lintegral (f '' Metric.closedBall 0 R) _)
      refine setLIntegral_mono' hP ?_
      rintro _ ⟨x, hx, rfl⟩
      have hsub : Metric.closedBall x δ ⊆ Metric.closedBall 0 (R + 1) :=
        Metric.closedBall_subset_closedBall' (by
          rw [add_comm R]
          exact add_le_add hδ (Metric.mem_closedBall.mp hx))
      calc
        _ = ν (Metric.closedBall x δ) := by
          unfold ν
          rw [Measure.restrict_apply measurableSet_closedBall,
            inter_eq_left.mpr hsub, Measure.addHaar_closedBall_center μ x]
        _ ≤ _ := by
          apply measure_mono
          intro z hz
          change dist (f x) (f z) ≤ r
          rw [dist_comm]
          exact (hf.dist_le_mul z x).trans
            ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) K.coe_nonneg).trans hr)
    _ = _ := by
      rw [Measure.prod_apply hS]
      change (∫⁻ x in Metric.closedBall 0 (R + 1), ω (Metric.closedBall (f x) r) ∂μ) = _
      simp_rw [hb, setLIntegral_const]

-- The topology from the entrywise norm is the product topology on matrices.
private local instance orbitBorel {m q : ℕ} :
    @BorelSpace (Mat m q) (inferInstance : EMetricSpace (Mat m q)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin q → Fin m → ℝ))

private local instance orbitHaar {m q : ℕ} :
    @Measure.IsAddHaarMeasure (Mat m q)
      (inferInstance : NormedAddCommGroup (Mat m q)).toAddCommGroup.toAddGroup
      (inferInstance : EMetricSpace (Mat m q)).toUniformSpace.toTopologicalSpace
      inferInstance (matrixVolume m q) :=
  matrixVolume_isAddHaarMeasure m q

/-- Haar probability of a closed ball of positive radius at most one is bounded below
uniformly in its center, with exponent equal to the dimension of the Grassmannian. -/
theorem grassmannian_closedBall_lower (m q : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ V : Gr (q + m) m, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * r ^ ((m * q : ℕ) : ℝ)) ≤
        grassmannian (q + m) m (Nat.le_add_left m q) (Metric.closedBall V r) := by
  let ω := grassmannian (q + m) m (Nat.le_add_left m q)
  obtain ⟨f, K, R, hf, hP⟩ := exists_positive_graph_patch m q
  obtain ⟨v, hv, hvol⟩ := matrixVolume_closedBall m q
  let P := f '' Metric.closedBall 0 (R : ℝ)
  have hp : 0 < (ω P).toReal := ENNReal.toReal_pos hP.ne' (measure_ne_top ω P)
  -- Enlarging the Lipschitz constant ensures r / D ≤ 1 even for a constant chart.
  let D : ℝ := (K : ℝ) + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left K.coe_nonneg
  have hDpos := zero_lt_one.trans_le hD
  have hR : 0 < (R : ℝ) + 1 := by positivity
  refine ⟨(ω P).toReal / (D ^ (m * q) * ((R : ℝ) + 1) ^ (m * q)), by positivity, ?_⟩
  intro V r hr hr1
  have hδ : 0 < r / D := div_pos hr hDpos
  have hK : (K : ℝ) * (r / D) ≤ r :=
    (mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ D from le_add_of_nonneg_right zero_le_one)
      hδ.le).trans_eq (mul_div_cancel₀ r hDpos.ne')
  have h := chart_ball_comparison (matrixVolume m q) ω hf R
    ((div_le_self hr.le hD).trans hr1) hK
    (fun W ↦ grassmannian_closedBall_eq (Nat.le_add_left m q) W V r)
  -- Both parameter balls have the same unit-volume factor v, which cancels.
  rw [hvol _ hδ, hvol _ hR] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top ω _)
    ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), div_pow, ← mul_div_assoc, div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hDpos _)] at ht
  apply ENNReal.ofReal_le_of_le_toReal
  rw [Real.rpow_natCast, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hv).mp
  convert ht using 1 <;> ring

end NullSections
