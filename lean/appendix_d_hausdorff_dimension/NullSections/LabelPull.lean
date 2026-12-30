-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.LabelGain
public import NullSections.LabelGeometry
public import NullSections.Fixed

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m d j : ℕ} {s B C M η ε : ℝ} {n : ℕ}

namespace Labels

def weight (L : Labels k m d) (i : Fin d) : ℝ≥0∞ :=
  ENNReal.ofReal ((L.rows i).H ^ k)

def indexLaw (L : Labels k m d) : Measure (Fin d) :=
  Measure.sum fun i ↦ L.weight i • Measure.dirac i

def send (L : Labels k m d) (i : Fin d) (p : Sample k m) : Sample k m :=
  ((L.rows i).transform p.1, (L.rows i).spatial p.2)

/-- The transformed law has its original mass after the Jacobian correction. -/
def Transport (L : Labels k m d) (P : Chart k m) (Q : Fin d → Chart k m) : Prop :=
  ∀ i, (L.part P i).joint.map (L.send i) = L.weight i • (Q i).joint

def distortions (L : Labels k m d) (P : Chart k m) (Q : Fin d → Chart k m)
    (n : ℕ) (η : ℝ) : Set (Sample k m) :=
  {p | let i := L.label p
       let y := L.send i p
       (Q i).q n y < side n ^ η * (L.rows i).H ^ (1 - (k:ℝ)) * (L.part P i).q n p ∨
       (Q i).pOut n y < side n ^ η * (L.rows i).H * (L.part P i).pOut n p ∨
       side n ^ (-η) * P.f n p < (Q i).f n y}

variable {P : Chart k m} {L : Labels k m d} {Q : Fin d → Chart k m}

theorem Fits.pos (h : L.Fits P n C B) (i : Fin d) (a : Fin m) :
    0 < (L.rows i).width a := (Real.rpow_pos_of_pos (side_pos n) C).trans_le (h.2.1 i a).1

theorem index_integral (L : Labels k m d) (f : Fin d → ℝ≥0∞) :
    ∫⁻ i, f i ∂L.indexLaw = ∑' i, L.weight i * f i := by
  rw [indexLaw, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem Fits.index_mass (h : L.Fits P n C B) :
    L.indexLaw univ ≤ ENNReal.ofReal (side n ^ (-C)) := by
  have hw (i : Fin d) : L.weight i ≤ 1 := by
    have hH : (L.rows i).H ≤ 1 := Finset.prod_le_one₀
      (fun a _ ↦ (h.pos i a).le) (fun a _ ↦ (h.2.1 i a).2)
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ ((L.rows i).H_pos (h.pos i)).le hH)
  calc
    _ = ∑' i, L.weight i * 1 := by simpa using L.index_integral (fun _ ↦ 1)
    _ ≤ ∑' _ : Fin d, (1 : ℝ≥0∞) := tsum_le_tsum fun i ↦ by simpa using hw i
    _ = ENNReal.ofReal d := by simp [tsum_fintype]
    _ ≤ _ := ENNReal.ofReal_le_ofReal h.1

/-- Pullback through the label partition, for arbitrary events. -/
theorem Transport.pull (h : L.Transport P Q) (hf : L.Fits P n C B)
    (S : Fin d → Set (Sample k m)) :
    P.joint {p | L.send (L.label p) p ∈ S (L.label p)} = weighted L.indexLaw Q S := by
  let X := {p | L.send (L.label p) p ∈ S (L.label p)}
  let A (i : Fin d) := {p | L.label p = i}
  have hm (i) : MeasurableSet (A i) := L.meas (measurableSet_singleton i)
  have hp : (Measure.sum fun i ↦ P.joint.restrict (A i)) = P.joint := by
    rw [← Measure.restrict_iUnion (s := A) (pairwise_disjoint_fiber L.label) hm,
      show (⋃ i, A i) = univ from eq_univ_of_forall fun p ↦ mem_iUnion.mpr ⟨L.label p, rfl⟩,
      Measure.restrict_univ]
  unfold weighted
  rw [L.index_integral]
  have hsum : P.joint X = ∑' i, P.joint.restrict (A i) X := by
    conv_lhs => rw [← hp]
    exact Measure.sum_apply_of_countable _ _
  refine hsum.trans (tsum_congr fun i ↦ ?_)
  have heq : P.joint.restrict (A i) = (L.part P i).joint :=
    (jointSpatialMeasure_restrictSpatialKernel P.ξ P.σ _ (hm i)).symm
  have hmeas : MeasurableEmbedding (L.send i) :=
    ((L.rows i).sampleEquiv (hf.pos i)).toMeasurableEquiv.measurableEmbedding
  calc
    _ = P.joint.restrict (A i) (L.send i ⁻¹' S i) := by
      rw [Measure.restrict_apply' (hm i), Measure.restrict_apply' (hm i)]
      congr 1
      ext p
      by_cases hi : L.label p = i <;> simp [X,A,hi]
    _ = _ := by
      rw [heq, ← hmeas.map_apply, h i, smul_apply, smul_eq_mul]

theorem Transport.mass (h : L.Transport P Q) (hf : L.Fits P n C B) :
    (∫⁻ i, (Q i).mass ∂L.indexLaw) = P.mass := by
  simpa [weighted, Chart.mass] using (h.pull hf (fun _ ↦ univ)).symm

theorem transfer_failures (hk : 2 ≤ k) (hη : 4*η ≤ ε)
    (hf : L.Fits P n C B) (h : L.Transport P Q) :
    P.joint (L.failures P n ε s) ≤ P.joint (L.distortions P Q n η) +
      weighted L.indexLaw Q (fun i ↦ (Q i).bad n 1 η s) := by
  rw [← h.pull hf]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro p hp
  by_cases hdist : p ∈ L.distortions P Q n η
  · exact Or.inl hdist
  right
  let i := L.label p
  let y := L.send i p
  simp only [distortions, Set.mem_ofPred, not_or, not_lt] at hdist
  refine ⟨n, by simp, ?_⟩
  by_contra! hcmp
  exact (not_lt.mpr (label_transfer hk (side_pos n) (side_le_one n)
    ((L.rows i).H_pos (hf.pos i)) hη
    (show 0 ≤ (L.part P i).q n p from ENNReal.toReal_nonneg)
    (show 0 ≤ (L.part P i).pOut n p from ENNReal.toReal_nonneg)
    (show 0 ≤ P.f n p from ENNReal.toReal_nonneg)
    hdist.1 hdist.2.1 hdist.2.2 hcmp)) hp

end Labels

end NullSections
