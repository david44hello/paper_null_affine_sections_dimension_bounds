-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LocalTrace
public import NullSections.ShiftedVolume

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### From local Sobolev estimates to the chart test measure -/

variable {k m : ℕ} {w : Z k m → ℝ} {c : E k} {R B D : ℝ} {S : Set (Tests k m)}

namespace LocalTrace

theorem testBox_eq_box (R : ℝ) (n : ℕ) (p : Tests k m) :
    testBox R n p = ShiftedVolume.box p (side n / R) (side n) :=
  Set.ext (mem_testBox_iff R n p)

private theorem integrableOn_testBox {f : Tests k m → ℝ} (hf : Continuous f)
    (R : ℝ) (n : ℕ) (p : Tests k m) :
    IntegrableOn f (testBox R n p) ((matrixVolume k m).prod volume) := by
  have hi : IntegrableOn (f ∘ point) (box R n p) volume :=
    (hf.comp point.continuous_of_finiteDimensional).integrableOn_Icc
  simpa only [Function.comp_def, point_coord, testBox] using
    ((measurePreserving_coord k m).integrableOn_comp_preimage
      (measurableEmbedding_coord k m)).mpr hi

/-- Translate a fixed compact box to take the supremum continuously in its center. -/
theorem continuous_sup_testBox {f : Tests k m → ℝ} (hf : Continuous f) (R : ℝ) (n : ℕ) :
    Continuous (fun p : Tests k m ↦ ⨆ q : testBox R n p, f q) := by
  have shift (p q : Tests k m) : q ∈ testBox R n p ↔ q - p ∈ testBox R n 0 := by
    simp [mem_testBox_iff]
  have he : (fun p : Tests k m ↦ ⨆ q : testBox R n p, f q) =
      fun p ↦ sSup ((fun q ↦ f (q + p)) '' testBox R n 0) := by
    funext p
    change sSup (range (fun q : testBox R n p ↦ f q)) = _
    apply congrArg sSup
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.val - p, (shift p q.val).mp q.property, congrArg f (sub_add_cancel _ _)⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q + p, (shift p _).mpr (by rwa [add_sub_cancel_right])⟩, rfl⟩
  rw [he]
  exact (isCompact_testBox R n (0 : Tests k m)).continuous_sSup
    (f := fun p q ↦ f (q + p)) (hf.comp (continuous_snd.add continuous_fst))

end LocalTrace

open LocalTrace MinorCount

/-- Sum of the normalized mixed squares at a single point in sheared coordinates. -/
def localMassIntegrand (Q : Chart k m) (w : Z k m → ℝ) (c : E k) (R : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ D ∈ (Finset.univ : Finset (Axis k m)).powerset,
    (side n ^ D.card) ^ 2 * |Q.localTraceBand (weight w c R D) c (orders L D) u n p| ^ 2)

theorem measurable_localMassIntegrand (Q : Chart k m) (hw : Measurable w) (c : E k) (R : ℝ)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) :
    Measurable (localMassIntegrand Q w c R L u n) := by
  unfold localMassIntegrand
  refine Measurable.ennreal_ofReal (Finset.measurable_fun_sum _ fun T _ ↦ ?_)
  have hm : Measurable (Q.localTraceBand (weight w c R T) c (orders L T) u n) :=
    (Q.measurable_localTraceBand_joint (measurable_weight hw c R T) c (orders L T)).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact measurable_const.mul (hm.abs.pow_const 2)

theorem Chart.measurable_localTraceBand_sup_sq (Q : Chart k m) (hw : Integrable w Q.avg)
    (c : E k) (R : ℝ) (L : List (Fin m)) (u : ℝ) (n : ℕ) :
    Measurable (fun p : Tests k m ↦
      ⨆ q : testBox R n (shear c p), |Q.localTraceBand w c L u n q| ^ 2) :=
  (continuous_sup_testBox ((Q.continuous_localTraceBand hw c L u n).abs.pow 2) R n).measurable.comp
    (shear_measurePreserving (0 : Measure (Mat k m)) c).measurable

/-- The local Sobolev estimate with the real sum of integrals combined into
one nonnegative integral over the same box. -/
theorem Chart.localTraceBand_sup_sq_lintegral (Q : Chart k m) (hR : 0 < R)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) :
    ENNReal.ofReal (⨆ q : testBox R n p, |Q.localTraceBand w c L u n q| ^ 2) ≤
      ENNReal.ofReal (3 ^ (m * k + m) / ((2 * (side n / R)) ^ (m * k) * (2 * side n) ^ m)) *
        ∫⁻ q in testBox R n p, localMassIntegrand Q w c R L u n q
          ∂((matrixVolume k m).prod volume) := by
  let F (T : Finset (Axis k m)) (q : Tests k m) :=
    (side n ^ T.card) ^ 2 * |Q.localTraceBand (weight w c R T) c (orders L T) u n q| ^ 2
  have hi (T) : IntegrableOn (F T) (testBox R n p) ((matrixVolume k m).prod volume) :=
    integrableOn_testBox (continuous_const.mul
      ((Q.continuous_localTraceBand (integrable_weight hR hw hb hs T) c (orders L T) u n).abs.pow 2))
      R n p
  have he : ENNReal.ofReal (∫ q in testBox R n p,
      ∑ T ∈ (Finset.univ : Finset (Axis k m)).powerset, F T q ∂((matrixVolume k m).prod volume)) =
      ∫⁻ q in testBox R n p, localMassIntegrand Q w c R L u n q
        ∂((matrixVolume k m).prod volume) :=
    ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ (fun T _ ↦ hi T))
      (ae_of_all _ fun q ↦ Finset.sum_nonneg fun T _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h := Q.localTraceBand_sup_sq hR hw hb hs L u n p
  rw [card_axis, volume_testBox hR] at h
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  have ht := side_pos n
  rw [ENNReal.ofReal_mul (by positivity), ← he, integral_finsetSum _ (fun T _ ↦ hi T)]
  simp only [F, integral_const_mul]

/-- The volume in the local mean cancels the volume in the box mass bound.
Only the matrix domain grows, by one unit in each entry. -/
theorem Chart.lintegral_localTraceBand_sup_sq_le (Q : Chart k m) (hR : 0 < R)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (hH : side n / R ≤ 1)
    (hS : MeasurableSet S) (hB : ∀ p ∈ S, p.1 ∈ matBox k m B) (hD : 0 ≤ D)
    (hmass : ∀ q, Q.tests (S ∩ shear c ⁻¹' testBox R n q) ≤
      ENNReal.ofReal (D * ((2 * (side n / R)) ^ (m * k) * (2 * side n) ^ m))) :
    ∫⁻ p in S, ENNReal.ofReal (⨆ q : testBox R n (shear c p),
        |Q.localTraceBand w c L u n q| ^ 2) ∂Q.tests ≤
      ENNReal.ofReal (3 ^ (m * k + m) * D) *
        ∫⁻ A, ∫⁻ v, localMassIntegrand Q w c R L u n (A, v) ∂volume ∂matrixLaw k m (B + 1) := by
  let V := (2 * (side n / R)) ^ (m * k) * (2 * side n) ^ m
  have hV : 0 < V := by
    have ht := side_pos n
    unfold V
    positivity
  let C := ENNReal.ofReal (3 ^ (m * k + m) / V)
  have hf : Measurable (fun q ↦ C * localMassIntegrand Q w c R L u n q) :=
    measurable_const.mul (measurable_localMassIntegrand Q hw c R L u n)
  simp_rw [testBox_eq_box] at hmass
  refine (ShiftedVolume.meanValue_to_trace_measure Q.tests c hS hB hH hmass hf ?_).trans_eq ?_
  · intro p _
    rw [← testBox_eq_box, lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
    exact Q.localTraceBand_sup_sq_lintegral hR hw hb hs L u n (shear c p)
  · have hc : ENNReal.ofReal (D * V) * C = ENNReal.ofReal (3 ^ (m * k + m) * D) := by
      unfold C
      rw [← ENNReal.ofReal_mul (mul_nonneg hD hV.le), mul_assoc, mul_div_cancel₀ _ hV.ne',
        mul_comm]
    simp_rw [lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
    rw [← mul_assoc, hc]

/-- At the sheared box center the local trace is the original trace. -/
theorem Chart.traceBand_sq_le_localTraceBand_sup_sq (Q : Chart k m) (hw : Integrable w Q.avg)
    (c : E k) (hR : 0 < R) (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) :
    |Q.traceBand w L u n p.1 p.2| ^ 2 ≤
      ⨆ q : testBox R n (shear c p), |Q.localTraceBand w c L u n q| ^ 2 := by
  have hp : shear c p ∈ testBox R n (shear c p) := by
    simp [mem_testBox_iff, (side_pos n).le, (div_pos (side_pos n) hR).le]
  have he : Q.traceBand w L u n p.1 p.2 = Q.localTraceBand w c L u n (shear c p) := by
    simp only [localTraceBand, shear, add_sub_cancel_right]
  rw [he]
  refine le_ciSup (f := fun q : testBox R n (shear c p) ↦ |Q.localTraceBand w c L u n q| ^ 2)
    ?_ ⟨shear c p, hp⟩
  have hc := (Q.continuous_localTraceBand hw c L u n).abs.pow 2
  exact ((isCompact_testBox R n (shear c p)).image hc).bddAbove.mono
    (by rintro _ ⟨q, rfl⟩; exact ⟨q.val, q.property, rfl⟩)

/-- Pointwise bound for the original trace by the mean on its sheared box. -/
theorem Chart.traceBand_sq_le_localMass (Q : Chart k m) (hR : 0 < R)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (p : Tests k m) :
    ENNReal.ofReal (|Q.traceBand w L u n p.1 p.2| ^ 2) ≤
      ENNReal.ofReal (3 ^ (m * k + m) / ((2 * (side n / R)) ^ (m * k) * (2 * side n) ^ m)) *
        ∫⁻ q in testBox R n (shear c p), localMassIntegrand Q w c R L u n q
          ∂((matrixVolume k m).prod volume) := by
  have hi : Integrable w Q.avg :=
    Integrable.of_bound hw.aestronglyMeasurable 1 (ae_of_all _ hb)
  exact (ENNReal.ofReal_le_ofReal (Q.traceBand_sq_le_localTraceBand_sup_sq hi c hR L u n p)).trans
    (Q.localTraceBand_sup_sq_lintegral hR hw hb hs L u n (shear c p))

/-- The same bound for the original trace square integrated against the test law. -/
theorem Chart.lintegral_traceBand_sq_le_localMass (Q : Chart k m) (hR : 0 < R)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ 1) (hs : ∀ y, w y ≠ 0 → ‖y.1 - c‖ ≤ R)
    (L : List (Fin m)) (u : ℝ) (n : ℕ) (hH : side n / R ≤ 1)
    (hS : MeasurableSet S) (hB : ∀ p ∈ S, p.1 ∈ matBox k m B) (hD : 0 ≤ D)
    (hmass : ∀ q, Q.tests (S ∩ shear c ⁻¹' testBox R n q) ≤
      ENNReal.ofReal (D * ((2 * (side n / R)) ^ (m * k) * (2 * side n) ^ m))) :
    ∫⁻ p in S, ENNReal.ofReal (|Q.traceBand w L u n p.1 p.2| ^ 2) ∂Q.tests ≤
      ENNReal.ofReal (3 ^ (m * k + m) * D) *
        ∫⁻ A, ∫⁻ v, localMassIntegrand Q w c R L u n (A, v) ∂volume ∂matrixLaw k m (B + 1) := by
  have hi : Integrable w Q.avg :=
    Integrable.of_bound hw.aestronglyMeasurable 1 (ae_of_all _ hb)
  refine le_trans ?_ (Q.lintegral_localTraceBand_sup_sq_le hR hw hb hs L u n hH hS hB hD hmass)
  exact lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal
    (Q.traceBand_sq_le_localTraceBand_sup_sq hi c hR L u n p)

end NullSections
