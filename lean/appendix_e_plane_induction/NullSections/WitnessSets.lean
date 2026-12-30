-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.JointSelection
public import NullSections.Density

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m j : ℕ} {K : Set (E (m+k))} {s : ℝ}

/-- The matrices in the box of radius n + 1 that have a witness with ball constant n + 1. -/
def matricesWithWitness (K : Set (E (m+k))) (j : ℕ) (s : ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) (n : ℕ) : Set (Mat k m) :=
  {A ∈ matBox k m (n+1) | ∃ μ, WitnessAt K j Q s (n+1) A μ}

/-- Every matrix with a witness lies in one of these sets. -/
theorem witness_in_piece (A : Mat k m) (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ)
    {C : ℝ} {μ : ProbabilityMeasure (E (m+k))} (h : WitnessAt K j Q s C A μ) :
    ∃ n : ℕ, A ∈ matricesWithWitness K j s Q n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max C ‖A‖)
  have hb : A ∈ matBox k m (n+1) :=
    (Matrix.norm_le_iff (by positivity : (0:ℝ) ≤ n+1)).mp
      (le_trans ((le_max_right _ _).trans hn.le) (by linarith))
  refine ⟨n,hb,μ,?_,h.2⟩
  intro t ht ht' x
  exact (h.1 t ht ht' x).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith [le_max_left C ‖A‖]) (by positivity)))

/-- For compact K these sets are analytic. -/
theorem analytic_witness_piece (hK : IsCompact K) (hj : 1 ≤ j) (hs : 0 < s)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) (n : ℕ) :
    AnalyticSet (matricesWithWitness (m := m) (k := k) K j s Q n) :=
  analyticSet_exists_witnessAt_matBox hK hj Q hs (by simp) _

/-- If one of these sets has positive volume, there is a selected chart whose direction law has a
bounded density. -/
theorem select_of_volume (hK : IsCompact K) (hj : 1 ≤ j) (hs : 0 < s)
    (Q : Matrix.orthogonalGroup (Fin (m+k)) ℝ) (n : ℕ)
    (hvol : 0 < matrixVolume k m (matricesWithWitness K j s Q n)) :
    ∃ (P : Chart k m) (B M : ℝ), Selected K j s B M P ∧ BoundedDensity P B := by
  let S := matricesWithWitness (m := m) (k := k) K j s Q n
  let ν := matrixLaw k m (n+1)
  haveI : IsFiniteMeasure ν := matrixLaw_isFinite k m _
  have hsub : S ⊆ matBox k m (n+1) := fun _ h ↦ h.1
  have hmeas : MeasurableSet (matBox k m (n+1)) := by
    simp only [matBox, ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦
      (isClosed_le (continuous_id.matrix_elem i l).abs continuous_const).measurableSet
  have hν : 0 < ν S := by
    unfold ν matrixLaw
    rwa [Measure.restrict_apply' hmeas, inter_eq_left.mpr hsub]
  obtain ⟨r,hr0,hr⟩ := exists_between hν
  have hAS : AnalyticSet S := analytic_witness_piece hK hj hs Q n
  have compact : ∃ T : Set (Mat k m), IsCompact T ∧ T ⊆ S ∧ r ≤ ν T :=
    @exists_compact_subset_of_analyticSet (Fin m → Fin k → ℝ)
      (inferInstance : MetricSpace (Fin m → Fin k → ℝ))
      (inferInstance : MeasurableSpace (Fin m → Fin k → ℝ))
      (inferInstance : BorelSpace (Fin m → Fin k → ℝ)) ν ‹IsFiniteMeasure ν› S hAS r hr
  obtain ⟨T,hT,hTS,hpos⟩ := compact
  have ht : 0 < (ν.restrict T) univ := by rw [Measure.restrict_apply_univ]; exact hr0.trans_le hpos
  have ha : ∀ᵐ A ∂ν.restrict T, A ∈ S := (ae_restrict_mem hT.measurableSet).mono fun _ hx ↦ hTS hx
  obtain ⟨P,M,hξ,hp⟩ := select_chart hK hj Q hs (show (1:ℝ) ≤ n+1 by simp)
    (show 0 < (n:ℝ)+1 by positivity) _ ht ha
  refine ⟨P,n+1,M,hp,1,?_⟩
  rw [hξ, ENNReal.coe_one, one_smul]
  exact Measure.restrict_le_self

end NullSections
