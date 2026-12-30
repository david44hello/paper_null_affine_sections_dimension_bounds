-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SliceBound
public import NullSections.SliceDom
public import NullSections.SlicePair

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


namespace FlatSlice

open FlagShear ProbabilityTheory
attribute [local instance] matrixLaw_isFinite

variable {k m q j : ℕ} {Q : Chart k m} {s B M θ a D : ℝ}

private local instance matBorel (c b : ℕ) :
    @BorelSpace (Mat c b) (inferInstance : EMetricSpace (Mat c b)).toUniformSpace.toTopologicalSpace
      inferInstance :=
  inferInstanceAs (BorelSpace (Fin b → Fin c → ℝ))

instance finite_joint (ξ : Measure (Mat k m)) (ρ : Measure (Mat q m)) [IsFiniteMeasure ξ]
    [IsFiniteMeasure ρ] : IsFiniteMeasure (joint ξ ρ) := by
  unfold joint
  infer_instance

/-- The local squared norm costs twice the volume exponent, less the
deficit of the direction law. The same constant works for every center. -/
theorem local_density (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hB : 0 < B) (hQ : Q.Valid j s B M) (ha : 0 < a) (haq : a < q) (hD : 0 < D)
    (hg : AllScaleBallBound Q.ξ ((m:ℝ)*k-a) D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (w : Mat q m),
      HasDensity (((joint Q.ξ (matrixLaw q m (1/2))).restrict
          (Prod.snd ⁻¹' Metric.closedBall w (2 * side n))).fst)
        (centerLaw k m q (B+q)) (ENNReal.ofReal (K * side n ^ (2 * ((m*q:ℕ):ℝ) - a))) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hb : 1 ≤ B + q := by linarith
  obtain ⟨K,hK,hk'⟩ := smooth_density hk hm hq hb ha haq hD Q.ξ hg
  obtain ⟨C,hC,hc⟩ := bump_ball m q
  refine ⟨C^2 * K,by positivity,?_⟩
  intro n w
  let μ := joint Q.ξ (matrixLaw q m (1/2))
  let S : Set (Centers k m q × Mat q m) := Prod.snd ⁻¹' Metric.closedBall w (2 * side n)
  let T := matBox k m (B+q) ×ˢ matBox k q (B+q)
  have hT : ∀ᵐ p ∂(μ.restrict S).fst, p ∈ T := by
    have hle : (μ.restrict S).fst ≤ μ.fst := Measure.fst_mono Measure.restrict_le_self
    exact (Measure.absolutelyContinuous_of_le hle).ae_le (joint_box hQ q hq hB)
  have hr := side_pos n
  have := bump_finite w hr
  have hle := joint_restrict_fst_le (ξ := Q.ξ) measurableSet_closedBall
    ENNReal.ofReal_ne_top (hc w _ hr)
  have hle' := Measure.restrict_mono_measure hle T
  change (μ.restrict S).fst.restrict T ≤ _ at hle'
  rw [Measure.restrict_eq_self_of_ae_mem hT,Measure.restrict_smul] at hle'
  have : IsFiniteMeasure (centerLaw k m q (B+q)) := by unfold centerLaw; infer_instance
  refine ((hk' n w).transfer ENNReal.ofReal_ne_top hle').enlarge ?_
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (sq_nonneg _),
    sub_eq_add_neg, Real.rpow_add hr, mul_comm (2:ℝ) (((m*q:ℕ):ℝ)),Real.rpow_mul hr.le, Real.rpow_natCast,Real.rpow_two]
  apply le_of_eq
  congr 1
  ring

/-- With n = 0 and center zero the source ball contains the entire
auxiliary matrix box. -/
theorem full_at_zero (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] (q : ℕ) :
    (joint ξ (matrixLaw q m (1/2))).restrict
      (Prod.snd ⁻¹' Metric.closedBall 0 (2 * side 0)) = joint ξ (matrixLaw q m (1/2)) := by
  apply Measure.restrict_eq_self_of_ae_mem
  let f := fun p : (Mat k m × Mat q m) × Mat k q ↦ ((p.1.1-p.1.2*p.2,p.2),p.1.2)
  have hf : Measurable f :=
    ((measurable_fst.comp measurable_graphShear).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  unfold joint
  refine (ae_map_iff (p := fun x ↦ x.2 ∈ Metric.closedBall 0 (2 * side 0))
    hf.aemeasurable (measurable_snd measurableSet_closedBall)).mpr ?_
  have h : ∀ᵐ U ∂matrixLaw q m (1/2), U ∈ matBox q m (1/2) :=
    ae_iff.mpr (matrixLaw_compl_matBox q m _)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_snd.ae h)] with p hp
  have hl : ‖p.1.2‖ ≤ 1/2 := (Matrix.norm_le_iff (by norm_num : (0:ℝ) ≤ 1/2)).mpr hp
  change p.1.2 ∈ Metric.closedBall 0 (2 * side 0)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hl.trans (by norm_num [side])

theorem energy_slices (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hB : 0 < B) (hQ : Q.Valid j s B M) (hθ : 0 < θ) (hθq : θ < q)
    (hg : DirectionGrowth Q θ) :
    ∃ κ : Kernel (Centers k m q) (Mat q m), IsSFiniteKernel κ ∧
      (tripleLaw (centerLaw k m q (B+q)) κ).map direction = Q.ξ ∧
      (∀ᵐ t ∂centerLaw k m q (B+q), ∀ᵐ U ∂κ t, U ∈ matBox q m (1/2)) ∧
      ∀ᵐ t ∂centerLaw k m q (B+q),
        (∫⁻ U, ∫⁻ V, edist U V ^ (-((m:ℝ) * q - θ)) ∂κ t ∂κ t) < ∞ := by
  obtain ⟨a,D,ha,haθ,hD,hg'⟩ := choose_deficit hθ hg
  obtain ⟨K,hK,hlocal⟩ := local_density hk hm hq hB hQ ha (haθ.trans hθq) hD hg'
  have hfull := hlocal 0 0
  rw [full_at_zero] at hfull
  have : IsFiniteMeasure (centerLaw k m q (B+q)) := by unfold centerLaw; infer_instance
  obtain ⟨κ,hκ,he,_,hmass,hball⟩ := hfull.disintegrate
  have heq := joint_eq _ _ he
  have hbox := graphShear_slice_mem (B := B) (ae_iff.mp (SliceEnergy.ae_mem hQ q)) heq
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < (m:ℝ)*q - θ :=
    sub_pos.mpr (hθq.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg _) hm'))
  refine ⟨κ,hκ,heq ▸ graphShear_direction Q.ξ q,hbox,?_⟩
  exact ae_energy_lt_top_of_ball_sq _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass)
    hbox hd ha (by rw [Nat.cast_mul]; linarith) hK
    (fun n w ↦ hball _ measurableSet_closedBall _ (hlocal n w))

end FlatSlice

end NullSections
