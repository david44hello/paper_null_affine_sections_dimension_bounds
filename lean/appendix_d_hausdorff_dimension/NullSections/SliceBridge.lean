-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SlicePieces
public import NullSections.SliceBump
public import NullSections.FlatMap

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlatSlice

open FlagShear ProbabilityTheory
attribute [local instance] matrixLaw_isFinite

variable {k m q j : ℕ} {Q : Chart k m} {s B M θ : ℝ}

theorem HasDensity.transfer {μ ν σ : Measure (Centers k m q)} [IsFiniteMeasure μ]
    [IsFiniteMeasure σ] {L c : ℝ≥0∞} (h : HasDensity ν σ L) (hc : c ≠ ∞)
    (hle : μ ≤ c • ν) : HasDensity μ σ (c ^ 2 * L) := by
  obtain ⟨f,hf,rfl,hL⟩ := h
  have hac : μ ≪ σ := (Measure.absolutelyContinuous_of_le_smul hle).trans
    (withDensity_absolutelyContinuous _ _)
  have hbound : μ.rnDeriv σ ≤ᵐ[σ] fun x ↦ c * f x := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun S hS _ ↦ ?_
    rw [lintegral_const_mul' _ _ hc]
    refine (Measure.setLIntegral_rnDeriv_le S).trans ((hle S).trans_eq ?_)
    rw [smul_apply,withDensity_apply _ hS,smul_eq_mul]
  refine ⟨_,Measure.measurable_rnDeriv μ σ,(Measure.withDensity_rnDeriv_eq μ σ hac).symm,?_⟩
  refine le_trans ?_ (mul_le_mul_right hL _)
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
  refine lintegral_mono_ae ?_
  filter_upwards [hbound] with x hx
  exact (pow_le_pow_left₀ bot_le hx 2).trans_eq (mul_pow _ _ 2)

theorem HasDensity.enlarge {μ σ : Measure (Centers k m q)} {L L' : ℝ≥0∞}
    (h : HasDensity μ σ L) (hle : L ≤ L') : HasDensity μ σ L' := by
  obtain ⟨f,hf,he,hf'⟩ := h
  exact ⟨f,hf,he,hf'.trans hle⟩

theorem flat_embedding : MeasurableEmbedding (flat (m := m) (k := k)) := by
  let e : Mat k m ≃ₜ E (m*k) :=
    ⟨⟨flat,unflat,unflat_flat,flat_unflat⟩,continuous_flat,continuous_unflat⟩
  exact ⟨e.injective,flat_measurePreserving.measurable,fun S hS ↦ by
    have he : flat '' S = unflat ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨A,hA,rfl⟩
        simpa using hA
      · intro hx
        exact ⟨unflat x,hx,flat_unflat x⟩
    rw [he]
    exact unflat_measurePreserving.measurable hS⟩

theorem avg_proj (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] (w : Mat q m)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ C, flagFourierSquare (proj ξ (bump w r) C) ∂matrixLaw k q (1/2)) =
      ENNReal.ofReal (bandGaussianMass (m*q)^2) * fourierCost ξ q r := by
  apply avg_fourier ξ w r continuous_dual
  exact fun C x ↦ proj_fourier hr w ξ C x continuous_flat continuous_flat continuous_unflat
    (fun y ↦ by rw [flat_add, flat_unflat]) (fun A U ↦ inner_shear A U C x)

theorem growth_flat {ξ : Measure (Mat k m)} {a D : ℝ}
    (hg : AllScaleBallBound ξ a D) : AllScaleBallBound (ξ.map flat) a D := by
  intro t ht h1 x
  rw [Measure.map_apply flat_measurePreserving.measurable measurableSet_closedBall]
  refine (measure_mono ?_).trans (hg t ht h1 (unflat x))
  intro y hy
  rw [Metric.mem_closedBall,dist_eq_norm]
  refine (norm_le_norm_flat _).trans ?_
  rw [flat_sub,flat_unflat,← dist_eq_norm]
  exact hy

theorem joint_eq {ξ : Measure (Mat k m)} {ρ : Measure (Mat q m)}
    [IsFiniteMeasure ξ] [IsFiniteMeasure ρ] (σ : Measure (Centers k m q))
    (κ : Kernel (Centers k m q) (Mat q m)) (he : joint ξ ρ = σ ⊗ₘ κ) :
    ((ξ.prod ρ).prod (matrixLaw k q (1/2))).map graphShear = tripleLaw σ κ := by
  rw [tripleLaw,← he,joint,Measure.map_map]
  · rfl
  · exact (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  · exact ((measurable_fst.comp measurable_graphShear).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)

theorem joint_box (h : Q.Valid j s B M) (q : ℕ) (hq : 1 ≤ q) (hb : 0 < B) :
    ∀ᵐ p ∂(joint Q.ξ (matrixLaw q m (1/2))).fst,
      p ∈ matBox k m (B+q) ×ˢ matBox k q (B+q) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hm : MeasurableSet (matBox k m (B+q) ×ˢ matBox k q (B+q)) :=
    (SliceEnergy.compact_matBox _ _ _).measurableSet.prod
      (SliceEnergy.compact_matBox _ _ _).measurableSet
  have hpair := SliceEnergy.ae_mem h q
  have hC : ∀ᵐ C ∂matrixLaw k q (1/2), C ∈ matBox k q (1/2) :=
    ae_iff.mpr (matrixLaw_compl_matBox _ _ _)
  let f := fun p : (Mat k m × Mat q m) × Mat k q ↦ ((p.1.1 - p.1.2 * p.2, p.2),p.1.2)
  have hf : Measurable f :=
    ((measurable_fst.comp measurable_graphShear).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  apply ae_iff.mpr
  change (joint Q.ξ (matrixLaw q m (1/2))).fst (matBox k m (B+q) ×ˢ matBox k q (B+q))ᶜ = 0
  rw [Measure.fst_apply hm.compl,joint,Measure.map_apply hf (measurable_fst hm.compl)]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpair,
    Measure.quasiMeasurePreserving_snd.ae hC] with p hp hc
  exact fun hn ↦ hn ⟨SliceEnergy.sub_mul_mem_matBox hp.1 hc hp.2,
    fun i l ↦ (hc i l).trans (by linarith)⟩

end FlatSlice

end NullSections
