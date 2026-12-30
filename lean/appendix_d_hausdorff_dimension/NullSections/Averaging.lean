-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.MatrixShift

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-- Integrate the pointwise estimate first over the shifts, then over the centers.
The error term acquires the mass of both measures. -/
private theorem integrate_shifts {X : Type*} [MeasurableSpace X]
    (ξ μ : Measure X) [SFinite μ] {s : Set X} (hs : MeasurableSet s)
    {f : X → ℝ≥0∞} (hf : Measurable f) (g : ℕ → X → X → ℝ≥0∞)
    (hg : ∀ i, Measurable (Function.uncurry (g i))) (N : ℕ)
    {K e T : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ x y, y ∈ s → f x ≤ K * ((∑ i ∈ Finset.Icc 1 N, g i x y) + e))
    (hT : ∀ i, 1 ≤ i → i ≤ N → (∫⁻ x, ∫⁻ y in s, g i x y ∂μ ∂ξ) ≤ T) :
    (∫⁻ x, f x ∂ξ) * μ s ≤ K * (N * T + e * μ s * ξ univ) := by
  let G (i : ℕ) (x : X) := ∫⁻ y in s, g i x y ∂μ
  have hG (i : ℕ) : Measurable (G i) := (hg i).lintegral_prod_right
  have hx (x : X) : f x * μ s ≤ K * ((∑ i ∈ Finset.Icc 1 N, G i x) + e * μ s) := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' hs (h x)).trans_eq ?_
    rw [lintegral_const_mul' _ _ hK, lintegral_add_right _ measurable_const,
      lintegral_finsetSum _ (f := fun i ↦ g i x) (fun i _ ↦ (hg i).comp measurable_prodMk_left),
      setLIntegral_const]
  have hsum : (∑ i ∈ Finset.Icc 1 N, ∫⁻ x, G i x ∂ξ) ≤ N * T := by
    calc
      _ ≤ ∑ _i ∈ Finset.Icc 1 N, T := Finset.sum_le_sum fun i hi ↦
        hT i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  rw [← lintegral_mul_const _ hf]
  refine (lintegral_mono hx).trans ?_
  rw [lintegral_const_mul' _ _ hK, lintegral_add_right _ measurable_const,
    lintegral_finsetSum _ (f := G) (fun i _ ↦ hG i), lintegral_const]
  exact mul_le_mul_right (add_le_add hsum le_rfl) _

-- As in MatrixShift, use the Borel structure of the entrywise matrix norm.
private local instance averagingBorel {k m : ℕ} :
    @BorelSpace (Mat k m) (inferInstance : EMetricSpace (Mat k m)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin m → Fin k → ℝ))

/-- Average a finite-shift inequality against a law with all-scale ball bounds. -/
theorem matrix_averaging {k m : ℕ} (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] {B D u : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hu : 0 ≤ u) (hbox : ξ (matBox k m B)ᶜ = 0)
    (hg : AllScaleBallBound ξ u D) (N : ℕ) (hN : 1 ≤ N) {K : ℝ} (hK : 0 < K) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ δ : ℝ, 0 < δ → N*δ ≤ 1 →
      ∀ (f : Mat k m → ℝ≥0∞), Measurable f → ∀ (E : ℝ), 0 ≤ E →
      (∀ (A H : Mat k m), ‖H‖ ≤ δ → f A ≤ ENNReal.ofReal K *
        ((∑ i ∈ Finset.Icc 1 N, f (A + (i:ℝ) • H)) + ENNReal.ofReal E)) →
       (∫⁻ A, f A ∂ξ) ≤ ENNReal.ofReal (a * δ ^ (u - (m:ℝ)*k)) *
         (∫⁻ A, f A ∂matrixLaw k m (B+1)) + ENNReal.ofReal (b*E) := by
  obtain ⟨C, hC, hshift⟩ := matrix_shift_bound ξ hB hD hu hbox hg N hN
  obtain ⟨v, hv, hvol⟩ := matrixVolume_closedBall k m
  let a := K * N * C / v
  let b := K * (ξ univ).toReal + 1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hmass : ENNReal.ofReal K * ξ univ ≤ ENNReal.ofReal b := by
    calc
      _ = ENNReal.ofReal (K * (ξ univ).toReal) := by
        rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  refine ⟨a, b, ha, hb, ?_⟩
  intro δ hδ hsmall f hf E hE h
  have : SFinite (matrixVolume k m) := by
    unfold matrixVolume
    infer_instance
  have : MeasurableAdd₂ (Mat k m) := inferInstanceAs (MeasurableAdd₂ (Fin m → Fin k → ℝ))
  let g (i : ℕ) (A H : Mat k m) := f (A + (i : ℝ) • H)
  have hgm (i : ℕ) : Measurable (Function.uncurry (g i)) :=
    hf.comp (measurable_fst.add (measurable_snd.const_smul (i : ℝ)))
  have hint := integrate_shifts ξ (matrixVolume k m)
    (s := Metric.closedBall (0 : Mat k m) δ) measurableSet_closedBall hf g hgm N
    (K := ENNReal.ofReal K) (e := ENNReal.ofReal E) ENNReal.ofReal_ne_top
    (fun A H hH ↦ h A H (by simpa only [Metric.mem_closedBall, dist_zero_right] using hH))
    (hshift δ hδ hsmall f hf)
  rw [hvol δ hδ] at hint
  have hV : 0 < v * δ ^ (m * k) := by positivity
  have hcoef : ENNReal.ofReal (a * δ ^ (u - (m : ℝ) * k)) * ENNReal.ofReal (v * δ ^ (m * k)) =
      ENNReal.ofReal K * (N * ENNReal.ofReal (C * δ ^ u)) := by
    rw [← ENNReal.ofReal_mul' hV.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hNr.le, ← ENNReal.ofReal_mul hK.le]
    congr 1
    rw [← Nat.cast_mul, Real.rpow_sub hδ, Real.rpow_natCast]
    unfold a
    field_simp
  -- Only the finite, positive volume is cancelled, even when an integral is infinite.
  refine (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hV).ne'
    ENNReal.ofReal_ne_top).mp (hint.trans ?_)
  rw [mul_add, add_mul, ENNReal.ofReal_mul' hE]
  refine add_le_add ?_ ?_
  · rw [mul_right_comm (ENNReal.ofReal (a * δ ^ (u - (m : ℝ) * k))), hcoef]
    exact le_of_eq (by ac_rfl)
  · calc
      _ = (ENNReal.ofReal K * ξ univ) * ENNReal.ofReal E * ENNReal.ofReal (v * δ ^ (m * k)) := by
        ac_rfl
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left hmass _) _

end NullSections
