-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LabelGeometry
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

-- Use the topology induced by the entrywise norm for the Haar lemmas.
private local instance matrixShiftBorel {k m : ℕ} :
    @BorelSpace (Mat k m) (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

private local instance matrixShiftHaar {k m : ℕ} :
    @Measure.IsAddHaarMeasure (Mat k m)
      (inferInstance : NormedAddCommGroup (Mat k m)).toAddCommGroup.toAddGroup
      (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance (matrixVolume k m) :=
  matrixVolume_isAddHaarMeasure k m

/-- The volume factor for a matrix ball is the volume of the closed unit ball. -/
theorem matrixVolume_closedBall (k m : ℕ) :
    ∃ v : ℝ, 0 < v ∧ ∀ δ : ℝ, 0 < δ →
      matrixVolume k m (Metric.closedBall (0 : Mat k m) δ) =
        ENNReal.ofReal (v * δ ^ (m * k)) := by
  have hdim : Module.finrank ℝ (Mat k m) = m * k := by
    rw [Module.finrank_matrix]
    simp
  have hv := Metric.measure_closedBall_pos (matrixVolume k m) (0 : Mat k m) zero_lt_one
  have hfin : matrixVolume k m (Metric.closedBall (0 : Mat k m) 1) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  refine ⟨_, ENNReal.toReal_pos hv.ne' hfin, fun δ hδ ↦ ?_⟩
  rw [Measure.addHaar_closedBall' (matrixVolume k m) _ hδ.le, hdim,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, mul_comm]

/-- Dilation by a factor at least one has inverse Jacobian at most one. -/
private theorem shift_lintegral_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [Measure.IsAddHaarMeasure μ] {a : ℝ} (ha : 1 ≤ a)
    (x : X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ h, g (x + a • h) ∂μ) ≤ ∫⁻ y, g y ∂μ := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have ht : Measurable (fun y ↦ g (x + y)) := hg.comp (measurable_const.add measurable_id)
  rw [← lintegral_map ht (measurable_const_smul a), Measure.map_addHaar_smul μ ha0.ne',
    lintegral_smul_measure, smul_eq_mul, lintegral_add_left_eq_self]
  apply mul_le_of_le_one_left'
  rw [abs_of_pos (by positivity), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ ha))

/-- Tonelli counts the possible centers of a ball containing a fixed output. -/
private theorem shift_ball_average_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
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

/-- Averaging shifts of a possibly singular law costs at most the mass bound for an
`N * δ`-ball. Shifts from the box of radius `B` stay in the box of radius `B + 1`. -/
theorem matrix_shift_bound {k m : ℕ} (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] {B D u : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hu : 0 ≤ u) (hbox : ξ (matBox k m B)ᶜ = 0)
    (hg : AllScaleBallBound ξ u D) (N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → N * δ ≤ 1 →
      ∀ (f : Mat k m → ℝ≥0∞), Measurable f → ∀ i : ℕ, 1 ≤ i → i ≤ N →
       (∫⁻ A, ∫⁻ H in Metric.closedBall (0 : Mat k m) δ, f (A + (i : ℝ) • H) ∂matrixVolume k m ∂ξ)
         ≤ ENNReal.ofReal (C * δ ^ u) * ∫⁻ A, f A ∂matrixLaw k m (B + 1) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN' := zero_lt_one.trans_le hN1
  refine ⟨D * (N : ℝ) ^ u, mul_pos hD (zero_lt_one.trans_le (Real.one_le_rpow hN1 hu)), ?_⟩
  intro δ hδ hsmall f hf i hi hiN
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hbound := hg (N * δ) (mul_pos hN' hδ) hsmall
  rw [BallBoundAt, Real.mul_rpow hN'.le hδ.le, ← mul_assoc] at hbound
  have : SFinite (matrixVolume k m) := by
    unfold matrixVolume
    infer_instance
  unfold matrixLaw
  refine le_trans ?_ (shift_ball_average_le ξ ((matrixVolume k m).restrict
    (matBox k m (B + 1))) hbound hf)
  have hae : ∀ᵐ A ∂ξ, A ∈ matBox k m B := ae_iff.mpr hbox
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with A hA
  have hsub : Metric.closedBall A (N * δ) ⊆ matBox k m (B + 1) := by
    intro X hX
    have hn : ‖A‖ ≤ B := (Matrix.norm_le_iff hB.le).mpr hA
    have hd : ‖X - A‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_closedBall.mp hX).trans hsmall
    have hnorm : ‖X‖ ≤ B + 1 :=
      (norm_le_norm_sub_add X A).trans ((add_le_add hd hn).trans_eq (add_comm _ _))
    exact (Matrix.norm_le_iff (show 0 ≤ B + 1 by positivity)).mp hnorm
  rw [Measure.restrict_restrict_of_subset hsub,
    ← lintegral_indicator (s := Metric.closedBall A (N * δ)) measurableSet_closedBall]
  let g := (Metric.closedBall A (N * δ)).indicator f
  refine le_trans ?_ (shift_lintegral_le (matrixVolume k m) hi' A
    (show Measurable g from hf.indicator measurableSet_closedBall))
  refine le_trans ?_ (setLIntegral_le_lintegral (Metric.closedBall (0 : Mat k m) δ) _)
  refine (setLIntegral_congr_fun measurableSet_closedBall ?_).le
  intro H hH
  have hmem : A + (i : ℝ) • H ∈ Metric.closedBall A (N * δ) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg i)]
    rw [Metric.mem_closedBall, dist_zero_right] at hH
    exact mul_le_mul (by exact_mod_cast hiN) hH (norm_nonneg _) hN'.le
  exact (Set.indicator_of_mem hmem f).symm

end NullSections
