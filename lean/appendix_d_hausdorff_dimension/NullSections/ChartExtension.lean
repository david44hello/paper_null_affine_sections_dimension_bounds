-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Transformed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory

private theorem Chart.cells_eq_of_joint_sigma {k m : ℕ} {Q P : Chart k m} {p : Sample k m}
    (hj : Q.joint = P.joint) (hσ : Q.σ p.1 = P.σ p.1) (n : ℕ) :
    Q.q n p = P.q n p ∧ Q.f n p = P.f n p ∧ Q.pOut n p = P.pOut n p := by
  have hout : Q.out p.1 = P.out p.1 := by
    change (Q.σ p.1).map (PA p.1) = (P.σ p.1).map (PA p.1)
    rw [hσ]
  unfold q f pOut
  rw [← Q.snd_map, ← P.snd_map, hj, hσ, hout]
  exact ⟨rfl, rfl, rfl⟩

/-- Extend the kernel by zero to the full matrix box. The same conull set of samples
works for all scales and all finite measurable labelings. -/
theorem Chart.extend_box {k m j : ℕ} {s B M : ℝ} {P : Chart k m}
    (hv : P.Valid j s B M)
    (hξ : ∃ U : Set (Mat k m), MeasurableSet U ∧ P.ξ = (matrixLaw k m B).restrict U) :
    ∃ Q : Chart k m, Q.Valid j s B M ∧ Q.ξ = matrixLaw k m B ∧ Q.K = P.K ∧
      Q.joint = P.joint ∧ ∀ᵐ p ∂P.joint,
        (∀ n, Q.q n p = P.q n p ∧ Q.f n p = P.f n p ∧ Q.pOut n p = P.pOut n p) ∧
        (∀ {d : ℕ} (L : Labels k m d) (i : Fin d) (n : ℕ),
          (L.part Q i).q n p = (L.part P i).q n p ∧
          (L.part Q i).pOut n p = (L.part P i).pOut n p) := by
  classical
  obtain ⟨U, hU, hξ⟩ := hξ
  let Q : Chart k m := ⟨P.K, matrixLaw k m B, Kernel.piecewise hU P.σ 0,
    matrixLaw_isFinite k m B, inferInstance⟩
  have hσ (A : Mat k m) : Q.σ A = if A ∈ U then P.σ A else 0 := by
    simp only [Q, Kernel.piecewise_apply, zero_apply]
  have hj : Q.joint = P.joint := by
    ext S hS
    rw [joint, joint, jointSpatialMeasure_apply _ _ hS, jointSpatialMeasure_apply _ _ hS,
      hξ, ← lintegral_indicator hU]
    refine lintegral_congr fun A ↦ ?_
    by_cases hA : A ∈ U <;> simp [hσ, hA]
  have transfer (R : Measure (Z k m) → Prop) (hz : R 0) (h : ∀ᵐ A ∂P.ξ, R (P.σ A)) :
      ∀ᵐ A ∂Q.ξ, R (Q.σ A) := by
    rw [hξ, ae_restrict_iff' hU] at h
    filter_upwards [h] with A hA
    rw [hσ]
    split_ifs with ha
    · exact hA ha
    · exact hz
  refine ⟨Q, ?_, rfl, rfl, hj, ?_⟩
  · refine ⟨hv.compact, matrixLaw_compl_matBox k m B,
      transfer (fun μ ↦ μ P.Kᶜ = 0) (by simp) hv.onK,
      transfer (fun μ ↦ μ univ ≤ ENNReal.ofReal M) (by simp) hv.bounded,
      transfer (fun μ ↦ AllScaleBallBound μ s M) (by intro t _ _ x; simp) hv.growth, ?_⟩
    rw [hj]
    exact hv.zero
  have hmem : ∀ᵐ p ∂P.joint, p.1 ∈ U := by
    rw [ae_iff]
    change P.joint (Prod.fst ⁻¹' Uᶜ) = 0
    rw [joint, jointSpatialMeasure_apply _ _ (measurable_fst hU.compl), hξ,
      ← lintegral_zero (μ := (matrixLaw k m B).restrict U)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hU] with A hA
    simp [preimage, hA]
  filter_upwards [hmem] with p hp
  have hpσ : Q.σ p.1 = P.σ p.1 := (hσ p.1).trans (ite_eq_left hp)
  refine ⟨cells_eq_of_joint_sigma hj hpσ, ?_⟩
  intro d L i n
  have hpart : (L.part Q i).joint = (L.part P i).joint := by
    rw [L.part_joint, L.part_joint, hj]
  have hcut : (L.part Q i).σ p.1 = (L.part P i).σ p.1 :=
    congrArg (fun μ : Measure (Z k m) ↦ μ.restrict (Prod.mk p.1 ⁻¹' {x | L.label x = i})) hpσ
  have hc := cells_eq_of_joint_sigma (p := p) hpart hcut n
  exact ⟨hc.1, hc.2.2⟩

end NullSections
