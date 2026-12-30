-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Singular

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

open ProbabilityTheory

variable {k m j q : ℕ} {θ s B M : ℝ} {hq : q ≤ k}

/-- The countable pieces given by flag disintegration. Each kernel has its own
uniform constant on almost every fiber over W. Only the sum of their V-marginals
is prescribed. The incidence condition uses E = Vᗮ. -/
def FlagPieces (ξ : Measure (Mat k m)) (q : ℕ) (θ : ℝ) (hq : q ≤ k) : Prop :=
  let Wlaw := grassmannian (m+k) (m+q) (Nat.add_le_add_left hq m)
  ∃ (κ : ℕ → Kernel (Gr (m+k) (m+q)) (Gr (m+k) k)) (D : ℕ → ℝ),
    (∀ i, 0 < D i ∧
      ∀ᵐ W ∂Wlaw, κ i W univ ≤ ENNReal.ofReal (D i) ∧
        AllScaleBallBound (κ i W) ((m:ℝ)*q-θ) (D i) ∧
        ∀ᵐ (V : Gr (m+k) k) ∂κ i W, V.1.orthogonal ≤ W.1) ∧
    Measure.sum (fun i ↦ Wlaw.bind (κ i)) = ξ.map graphSubspace

/-- The disintegration input for finite nonzero chart laws with direction growth.
Finiteness of the direction law is part of `Chart`. -/
def FlagDisintegration (k m q : ℕ) (θ : ℝ) (hq : q ≤ k) : Prop :=
  ∀ P : Chart k m, P.ξ ≠ 0 → DirectionGrowth P θ → FlagPieces P.ξ q θ hq

/-- A countable decomposition of μ gives a piece comparable to μ on a set
of positive ν-mass for any nonzero ν absolutely continuous with respect to μ.
Taking ν to count samples lets the spatial kernels vanish on some directions. -/
theorem exists_comparable_restriction_of_sum {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] {ρ : ℕ → Measure X}
    (hsum : Measure.sum ρ = μ) (hac : ν ≪ μ) (hν : 0 < ν univ) :
    ∃ (i : ℕ) (S : Set X) (c : ℝ≥0), MeasurableSet S ∧ 0 < ν S ∧ 0 < c ∧
      (ρ i).restrict S ≤ μ.restrict S ∧ μ.restrict S ≤ (c : ℝ≥0∞) • (ρ i).restrict S := by
  have hle (i : ℕ) : ρ i ≤ μ := (Measure.le_sum ρ i).trans_eq hsum
  let S (i n : ℕ) := {x | 1 < (n : ℝ≥0∞) * (ρ i).rnDeriv μ x}
  have hS (i n : ℕ) : MeasurableSet (S i n) :=
    measurableSet_lt measurable_const (measurable_const.mul (Measure.measurable_rnDeriv _ _))
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ i, ⋃ n, S i n := by
    refine hsum.symm.absolutelyContinuous.ae_le ?_
    refine Measure.ae_sum_iff.mpr fun i ↦ ?_
    have : IsFiniteMeasure (ρ i) := isFiniteMeasure_of_le μ (hle i)
    filter_upwards [Measure.rnDeriv_pos (hle i).absolutelyContinuous] with x hx
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hx.ne' ENNReal.one_ne_top
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨n, hn⟩⟩
  have hpos : 0 < ν (⋃ i, ⋃ n, S i n) := by
    refine hν.trans_le (measure_mono_ae ?_)
    filter_upwards [hac.ae_le hcover] with x hx using fun _ ↦ hx
  obtain ⟨i, hi⟩ := exists_measure_pos_of_not_measure_iUnion_null hpos.ne'
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hi.ne'
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [S] at hn
  refine ⟨i, S i n, n, hS i n, hn, by positivity, Measure.restrict_mono_measure (hle i) _, ?_⟩
  refine Measure.le_iff.mpr fun T hT ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hT, Measure.restrict_apply hT,
    ENNReal.coe_natCast]
  calc
    μ (T ∩ S i n) = ∫⁻ _ in T ∩ S i n, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one _).symm
    _ ≤ ∫⁻ x in T ∩ S i n, (n : ℝ≥0∞) * (ρ i).rnDeriv μ x ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hT.inter (hS i n))] with x hx using le_of_lt hx.2
    _ ≤ _ := by
      rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)]
      exact mul_le_mul' le_rfl (Measure.setLIntegral_rnDeriv_le _)

private theorem bind_restrict_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) {S : Set Y} (hS : MeasurableSet S) :
    μ.bind (κ.restrict hS) = (μ.bind κ).restrict S := by
  ext T hT
  rw [Measure.bind_apply hT (κ.restrict hS).measurable.aemeasurable,
    Measure.restrict_apply hT, Measure.bind_apply (hT.inter hS) κ.measurable.aemeasurable]
  exact lintegral_congr fun x ↦ Kernel.restrict_apply' κ hS x hT

/-- Pull the chosen set back to matrices and restrict the original direction law.
The weighted pushforward counts the samples retained by this restriction. -/
theorem FlagPieces.select {P : Chart k m} (h : FlagPieces P.ξ q θ hq)
    (hv : P.Valid j s B M) (hp : 0 < P.mass) (hg : DirectionGrowth P θ) :
    ∃ Q : Chart k m, Q.K = P.K ∧ Q.Valid j s B M ∧ 0 < Q.mass ∧
      DirectionGrowth Q θ ∧ Sliced Q q θ hq := by
  obtain ⟨κ, D, hκ, hsum⟩ := h
  have hcont : Continuous (graphSubspace (m := m) (k := k)) :=
    (lipschitzWith_graphSubspace m k).continuous
  have hgraph := hcont.measurable
  let ν := (P.ξ.withDensity fun A ↦ P.σ A univ).map graphSubspace
  have hac : ν ≪ P.ξ.map graphSubspace := (withDensity_absolutelyContinuous _ _).map hgraph
  have hν : 0 < ν univ := by
    rw [P.mass_eq, P.avg_apply MeasurableSet.univ] at hp
    unfold ν
    rw [Measure.map_apply hgraph MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hp
  obtain ⟨i, S, c, hS, hpos, hc, hlo, hhi⟩ :=
    exists_comparable_restriction_of_sum hsum hac hν
  let Q : Chart k m :=
    ⟨P.K, P.ξ.restrict (graphSubspace ⁻¹' S), P.σ, inferInstance, P.finiteKernel⟩
  have hξ : Q.ξ ≤ P.ξ := Measure.restrict_le_self
  have hj : Q.joint ≤ P.joint := by
    refine Measure.le_iff.mpr fun T hT ↦ ?_
    rw [Chart.joint, Chart.joint, jointSpatialMeasure_apply _ _ hT,
      jointSpatialMeasure_apply _ _ hT]
    exact lintegral_mono' hξ le_rfl
  refine ⟨Q, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨hv.compact, nonpos_iff_eq_zero.mp ((hξ _).trans hv.chart.le),
      ae_restrict_of_ae hv.onK, ae_restrict_of_ae hv.bounded, ae_restrict_of_ae hv.growth,
      ae_mono hj hv.zero⟩
  · rw [Q.mass_eq, Q.avg_apply MeasurableSet.univ]
    unfold ν at hpos
    rw [Measure.map_apply hgraph hS, withDensity_apply _ (hgraph hS)] at hpos
    exact hpos
  · obtain ⟨u, C, hu, hC, hbound⟩ := hg
    exact ⟨u, C, hu, hC, hbound.of_le hξ⟩
  · obtain ⟨hD, hfiber⟩ := hκ i
    refine ⟨(κ i).restrict hS, D i, c, hD, hc, ?_, ?_, ?_⟩
    · filter_upwards [hfiber] with W hW
      rw [Kernel.restrict_apply]
      exact ⟨(Measure.restrict_le_self _).trans hW.1, hW.2.1.of_le Measure.restrict_le_self,
        ae_restrict_of_ae hW.2.2⟩
    · rw [bind_restrict_kernel]
      rw [Measure.restrict_map hgraph hS] at hlo
      exact hlo
    · rw [bind_restrict_kernel]
      rw [Measure.restrict_map hgraph hS] at hhi
      exact hhi

/-- The flag disintegration input suffices for singular chart selection. -/
theorem sliceSelection_of_flagDisintegration (h : FlagDisintegration k m q θ hq) :
    SliceSelection k m j q s θ hq := by
  intro P B M _ _ hv hp hg
  have hξ : P.ξ ≠ 0 := by
    intro hz
    rw [P.mass_eq, P.avg_apply MeasurableSet.univ, hz, lintegral_zero_measure] at hp
    exact lt_irrefl _ hp
  exact (h P hξ hg).select hv hp hg

end NullSections
