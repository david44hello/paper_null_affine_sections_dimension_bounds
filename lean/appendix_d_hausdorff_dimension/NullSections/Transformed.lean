-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.LabelPull
public import NullSections.LabelKernel

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory
variable {k m j d n : ℕ} {B M C s : ℝ} {N : ℝ≥0}
  {P : Chart k m} {L : Labels k m d}

/-- An unused label is represented by zero individual measures, so its center
need not satisfy a bound. -/
def emptyChart (k m : ℕ) (B : ℝ) : Chart k m where
  K := ∅
  ξ := matrixLaw k m B
  σ := 0
  finiteLaw := matrixLaw_isFinite k m B
  finiteKernel := inferInstance

theorem emptyChart_joint (k m : ℕ) (B : ℝ) : (emptyChart k m B).joint = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  change (emptyChart k m B).mass = 0
  rw [Chart.mass_eq, Chart.avg_apply _ MeasurableSet.univ]
  simp [emptyChart]

theorem emptyChart_moving (k m j : ℕ) (s B M C : ℝ) (n : ℕ) :
    Moving j s B M C n (emptyChart k m B) := by
  refine ⟨⟨isCompact_empty,matrixLaw_compl_matBox k m B,?_,?_,?_,?_⟩, rfl, empty_subset _⟩
  · simp [emptyChart]
  · simp [emptyChart]
  · exact ae_of_all _ fun _ _ _ _ _ ↦ by simp [emptyChart]
  · rw [emptyChart_joint]
    simp

theorem Chart.Valid.increase (h : P.Valid j s B M) {M' : ℝ} (hm : M ≤ M') :
    P.Valid j s B M' := by
  refine ⟨h.compact,h.chart,h.onK,?_,?_,h.zero⟩
  · filter_upwards [h.bounded] with A hA using hA.trans (ENNReal.ofReal_le_ofReal hm)
  filter_upwards [h.growth] with A hA r hr hr' x
  exact (hA r hr hr' x).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hm (by positivity)))

theorem Chart.Valid.mass_bound (h : P.Valid j s B M) (hM : 0 < M)
    (hξ : P.ξ = matrixLaw k m B) :
    P.mass ≤ ENNReal.ofReal (M * (matrixLaw k m B univ).toReal) := by
  rw [P.mass_eq, P.avg_apply MeasurableSet.univ]
  calc
    _ ≤ ∫⁻ _A, ENNReal.ofReal M ∂P.ξ := lintegral_mono_ae h.bounded
    _ = _ := by
      rw [lintegral_const, ENNReal.ofReal_mul hM.le, ← hξ,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]

namespace Labels

def Controlled (L : Labels k m d) (P : Chart k m) (n : ℕ) (C B : ℝ) (N : ℝ≥0) : Prop :=
  ∀ i, 0 < (L.part P i).mass →
    ∃ hw : ∀ a, 0 < (L.rows i).width a,
      (L.rows i).center ∈ matBox k m N ∧ LipschitzWith N ((L.rows i).spatialEquiv hw).symm ∧
      ∀ x ∈ Metric.closedBall 0 B, ‖(L.rows i).spatial x‖ ≤ (N:ℝ) * side n ^ (-C)

def Fibers (L : Labels k m d) (P : Chart k m) (Q : Fin d → Chart k m) : Prop :=
  ∀ i, 0 < (L.part P i).mass → ∀ᵐ A ∂(L.part P i).ξ,
    (Q i).σ ((L.rows i).transform A) = ((L.part P i).σ A).map (L.rows i).spatial

theorem part_joint (L : Labels k m d) (P : Chart k m) (i : Fin d) :
    (L.part P i).joint = P.joint.restrict {p | L.label p = i} :=
  jointSpatialMeasure_restrictSpatialKernel P.ξ P.σ _ (L.meas (measurableSet_singleton i))

theorem part_transform (hf : L.Fits P n C B) (i : Fin d) :
    ∀ᵐ p ∂(L.part P i).joint, (L.rows i).transform p.1 ∈ matBox k m B := by
  rw [part_joint]
  filter_upwards [ae_restrict_of_ae hf.2.2,
    ae_restrict_mem (L.meas (measurableSet_singleton i))] with p hp hi
  rwa [show L.label p = i from hi] at hp

theorem transformed_problems (hP : P.Valid j s B M) (hξ : P.ξ = matrixLaw k m B)
    (hK : P.K ⊆ Metric.closedBall 0 B) (hf : L.Fits P n C B) (hL : L.Controlled P n C B N)
    (hB : 0 < B) (hM : 0 < M) (hs : 0 < s) (hN : 1 ≤ N)
    (hn : (N:ℝ) * side n ^ (-C) ≤ side n ^ (-(C+1))) {M' : ℝ} (hm' : M * (N:ℝ) ^ s ≤ M') :
    ∃ Q : Fin d → Chart k m, L.Transport P Q ∧ L.Fibers P Q ∧
      ∀ i, Moving j s B M' (C+1) n (Q i) := by
  have aux (i : Fin d) : ∃ Q : Chart k m,
      (L.part P i).joint.map (L.send i) = L.weight i • Q.joint ∧
      (0 < (L.part P i).mass → ∀ᵐ A ∂(L.part P i).ξ,
        Q.σ ((L.rows i).transform A) = ((L.part P i).σ A).map (L.rows i).spatial) ∧
      Moving j s B M' (C+1) n Q := by
    by_cases hi : 0 < (L.part P i).mass
    · obtain ⟨hw,_,hlip,hR⟩ := hL i hi
      have hv : (L.part P i).Valid j s B M :=
        hP.cut (L.meas (measurableSet_singleton i))
      have hlip' : LipschitzWith (N:ℝ).toNNReal ((L.rows i).spatialEquiv hw).symm := by
        simpa using hlip
      obtain ⟨Q,hξ',hK',hv',ht,hσ⟩ := (L.rows i).exists_labelChart hw hv hξ
        (part_transform hf i) hB hB hM hs (by exact_mod_cast hN) hlip'
      refine ⟨Q,ht,fun _ ↦ hσ, hv'.increase hm', hξ', ?_⟩
      rw [hK']
      rintro _ ⟨x,hx,rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR x (hK hx)).trans hn
    · have hz : (L.part P i).joint = 0 :=
        Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp (le_of_not_gt hi))
      refine ⟨emptyChart k m B,?_,fun h ↦ False.elim (hi h),emptyChart_moving _ _ _ _ _ _ _ _⟩
      rw [hz, emptyChart_joint, Measure.map_zero, smul_zero]
  choose Q h using aux
  exact ⟨Q,fun i ↦ (h i).1,fun i ↦ (h i).2.1,fun i ↦ (h i).2.2⟩

end Labels

end NullSections
