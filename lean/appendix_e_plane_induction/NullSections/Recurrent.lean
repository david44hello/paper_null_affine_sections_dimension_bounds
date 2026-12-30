-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.HyperLaw
public import NullSections.HyperNull
public import NullSections.HyperMeasure
public import NullSections.Disintegration
public import NullSections.MassDim
public import NullSections.NullGraph

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m j : ℕ} {d U : ℝ} {P : Chart k m}

/-- A section over the hyperplane is the image of the hyperplane part of a fiber. -/
private lemma rec_section (hk : 1 ≤ k) (K : Set (Z k m)) (A : Mat k m) (V : Ortho k) (x : Z k m) :
    sectionAt (glueMK m k '' K) (hyperGraph hk A V) (glueMK m k x) =
      glueMK m k '' hyperFiber hk K V (A,x) := by
  ext z
  rw [mem_sectionAt_iff_sub_mem]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hz⟩
    obtain ⟨h, hh, he⟩ := hz
    rw [← map_sub] at he
    have he' : (h, Matrix.toEuclideanLin A h) = y - x := (glueMK m k).injective he
    have h1 : h = y.1 - x.1 := congrArg Prod.fst he'
    have h2 : Matrix.toEuclideanLin A h = y.2 - x.2 := congrArg Prod.snd he'
    refine ⟨y, ⟨⟨hy, ?_⟩, ?_⟩, rfl⟩
    · rw [h1, map_sub] at h2
      simp only [PA]
      rw [← sub_eq_zero]
      have e : y.2 - Matrix.toEuclideanLin A y.1 - (x.2 - Matrix.toEuclideanLin A x.1) =
          (y.2 - x.2) - (Matrix.toEuclideanLin A y.1 - Matrix.toEuclideanLin A x.1) := by abel
      rw [e, h2, sub_self]
    · rw [← h1]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hh
  · rintro ⟨y, ⟨⟨hy, h1⟩, h2⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, y.1 - x.1, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h2, ?_⟩
    rw [← map_sub]
    change glueMK m k (y.1 - x.1, Matrix.toEuclideanLin A (y.1 - x.1)) = _
    congr 1
    refine Prod.ext rfl ?_
    simp only [PA] at h1
    rw [map_sub]
    rw [← sub_eq_zero] at h1 ⊢
    have e : Matrix.toEuclideanLin A y.1 - Matrix.toEuclideanLin A x.1 - (y - x).2 =
        -(y.2 - Matrix.toEuclideanLin A y.1 - (x.2 - Matrix.toEuclideanLin A x.1)) := by
      rw [Prod.snd_sub]; abel
    rw [e, h1, neg_zero]

/-- A finite measure carried by a set of dimension at most U cannot have cell masses
below side^(U+η) from some level on, on a set of positive mass. -/
private lemma rec_dimension (T : Measure (Z k m)) [IsFiniteMeasure T] (N : Set (Z k m)) (hN : MeasurableSet N)
    (hT : T Nᶜ = 0) (hU : 0 ≤ U) (hdim : dimH N ≤ ENNReal.ofReal U) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ x ∂T, ∃ᶠ n in atTop,
      ENNReal.ofReal (side n ^ (U+η)) ≤ T (spatialCube n (spatialCell n x)) := by
  let G : ℕ → Set (Z k m) := fun n =>
    {x | T (spatialCube n (spatialCell n x)) < ENNReal.ofReal (side n ^ (U+η))}
  have hG (n : ℕ) : MeasurableSet (G n) :=
    measurableSet_lt ((measurable_of_countable (fun q => T (spatialCube n q))).comp
      (measurable_spatialCell n)) measurable_const
  let D : Set (Z k m) := ⋃ i : ℕ, ⋂ n : ℕ, ⋂ _ : i ≤ n, G n
  have hD : MeasurableSet D := MeasurableSet.iUnion fun i =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hG n
  have hbad : {x | ¬ ∃ᶠ n in atTop,
      ENNReal.ofReal (side n ^ (U+η)) ≤ T (spatialCube n (spatialCell n x))} = D := by
    ext x
    simp only [mem_setOf_eq, not_frequently, not_le, eventually_atTop, D, mem_iUnion, mem_iInter]
    rfl
  rw [ae_iff, hbad]
  by_contra hpos
  have hpos' : 0 < T (D ∩ N) := by
    have h1 : T D ≤ T (D ∩ N) + T Nᶜ := by
      refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
      by_cases h : x ∈ N
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    rw [hT, add_zero] at h1
    exact (pos_iff_ne_zero.mpr hpos).trans_le h1
  obtain ⟨Q, hQ, hQc, hQpos⟩ := (hD.inter hN).exists_lt_isCompact hpos'
  have hQm : (T.restrict Q) Q = T Q := by rw [Measure.restrict_apply_self]
  have h := le_dimH_of_ae_spatialCube_bound (T.restrict Q) Q hQc (by rw [hQm]; exact hQpos) (U+η) (by
    refine (ae_restrict_iff' hQc.measurableSet).mpr (ae_of_all _ fun x hx z hz => ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hQ hx).1
    filter_upwards [eventually_ge_atTop i] with n hn
    have h1 : T (spatialCube n (spatialCell n x)) < ENNReal.ofReal (side n ^ (U+η)) :=
      mem_iInter₂.mp hi n hn
    refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (side_pos n).le _) ?_
    refine (Measure.restrict_le_self _).trans (h1.le.trans (ENNReal.ofReal_le_ofReal ?_))
    exact Real.rpow_le_rpow_of_exponent_ge (side_pos n) (side_le_one n) hz.le)
  have h2 := (h.trans (dimH_mono fun x hx => (hQ hx).2)).trans hdim
  rw [ENNReal.ofReal_le_ofReal_iff hU] at h2
  linarith

/-- The recurrence (2.2), the first half of the proof of Proposition 2.1. -/
theorem recurrent (hj : 1 ≤ j) (hk : 3 ≤ k) (family : SourceFamily P j d) (hd : 0 ≤ (m:ℝ)+d)
    (hU : (m:ℝ)+d ≤ U) (prev : Previous P j U) : Recurrent P U := by
  have hk1 : 1 ≤ k := by omega
  have hU0 : 0 ≤ U := hd.trans hU
  obtain ⟨B, M, hB, hM, hv, hξ, hz, _, _⟩ := family.chart
  have hj' : 1 ≤ max 1 (j-1) := le_max_left _ _
  have hO : SecondCountableTopology (Ortho k) :=
    inferInstanceAs (SecondCountableTopology {M : Fin k → Fin k → ℝ | Matrix.of M ∈ Ortho k})
  -- the hyperplane sections are null
  have hnullm := measurable_hyperFiber_null hk1 hv.compact hj'
  have hnull : ∀ᵐ V ∂frameLaw k, ∀ᵐ x ∂P.joint,
      Measure.hausdorffMeasure ((max 1 (j-1) : ℕ):ℝ≥0) (hyperFiber hk1 P.K V x) = 0 := by
    refine (Measure.ae_ae_comm hnullm).mpr ?_
    filter_upwards [hv.zero] with x hx
    exact hyperplane_null hk1 hj x.1 x.2 (fiber P.K x) (fun y hy => hy.2) hx
  have hdim := hyperplane_law hk1 (p := fun W => dimH {x ∈ glueMK m k '' P.K |
    Measure.hausdorffMeasure ((max 1 (j-1) : ℕ):ℝ≥0) (sectionAt (glueMK m k '' P.K) W x) = 0} ≤
      ENNReal.ofReal U) prev
  obtain ⟨D, hD, hsupp⟩ := replace_support P hk1 B hB hz
  intro η hη
  have hmass := measurable_hyperMass_joint P
  have hgood : MeasurableSet {p : Ortho k × Sample k m | ∃ᶠ n in atTop,
      ENNReal.ofReal (side n ^ (U+η)) ≤ hyperMass P p.1 n p.2} := by
    simp only [frequently_atTop, ofPred_forall, ofPred_exists, ofPred_and]
    refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun n => ?_
    exact (MeasurableSet.const _).inter (measurableSet_le measurable_const (hmass n))
  have hgood' : MeasurableSet {ω : Draw k m | ∃ᶠ n in atTop,
      ENNReal.ofReal (side n ^ (U+η)) ≤ hyperMass P ω.2 n ω.1} :=
    (measurable_snd.prodMk measurable_fst) hgood
  rw [draws, Measure.ae_prod_iff_ae_ae hgood', Measure.ae_ae_comm hgood']
  filter_upwards [hnull, hdim] with V hV1 hV2
  have hm1 : MeasurableSet {x : Sample k m | Measure.hausdorffMeasure ((max 1 (j-1) : ℕ):ℝ≥0)
      (hyperFiber hk1 P.K V x) = 0} := measurable_prodMk_left hnullm
  have hm2 : MeasurableSet {x : Sample k m | ∃ᶠ n in atTop,
      ENNReal.ofReal (side n ^ (U+η)) ≤ hyperMass P V n x} := measurable_prodMk_left hgood
  have hV1' := (replace_ae_iff hk1 V (measurable_fiber_ae P hm1)).mpr
    ((joint_full_iff P hξ hz hm1).mp hV1)
  have hK' : ∀ᵐ A ∂matrixVolume k m, P.σ A P.Kᶜ = 0 := by
    have hon := hv.onK
    rw [hξ, matrixLaw, ae_restrict_iff' (measurableSet_matBox k m B)] at hon
    filter_upwards [hon] with A hA
    by_cases ha : A ∈ matBox k m B
    · exact hA ha
    · rw [hz A ha]; rfl
  have hKm : MeasurableSet {A | P.σ A P.Kᶜ = 0} :=
    measurableSet_eq_fun (P.σ.measurable_coe hv.compact.measurableSet.compl) measurable_const
  have hK'' := (replace_ae_iff hk1 V hKm).mpr hK'
  refine (joint_full_iff P hξ hz hm2).mpr ((replace_ae_iff hk1 V (measurable_fiber_ae P hm2)).mp ?_)
  filter_upwards [hV1', hV2, hK''] with A hA1 hA2 hA3
  -- the measure obtained by integrating the free column
  let κ := P.σ.comap (fun C : Mat 1 m => replaceColumns A V C) (measurable_replaceColumns A V)
  let T : Measure (Z k m) := (matrixLaw 1 m D).bind κ
  have hTapply (S : Set (Z k m)) (hS : MeasurableSet S) :
      T S = ∫⁻ C, P.σ (replaceColumns A V C) S ∂matrixLaw 1 m D :=
    Measure.bind_apply hS κ.measurable.aemeasurable
  have hTfull (S : Set (Z k m)) (hS : MeasurableSet S) :
      T S = ∫⁻ C, P.σ (replaceColumns A V C) S ∂matrixVolume 1 m := by
    rw [hTapply S hS, matrixLaw, ← lintegral_indicator (measurableSet_matBox 1 m D)]
    refine lintegral_congr fun C => ?_
    by_cases hC : C ∈ matBox 1 m D
    · rw [indicator_of_mem hC]
    · rw [indicator_of_notMem hC, hsupp A V C hC]; rfl
  have hTfin : IsFiniteMeasure T := by
    obtain ⟨L, hL, hσ⟩ := P.finiteKernel.exists_univ_le
    constructor
    rw [hTapply _ MeasurableSet.univ]
    refine lt_of_le_of_lt (lintegral_mono fun C => hσ _) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hL (measure_lt_top _ _)
  let N : Set (Z k m) := {y ∈ P.K | Measure.hausdorffMeasure ((max 1 (j-1) : ℕ):ℝ≥0)
    (hyperFiber hk1 P.K V (A,y)) = 0}
  have hN : MeasurableSet N :=
    hv.compact.measurableSet.inter (measurable_prodMk_left hm1)
  have hTN : T Nᶜ = 0 := by
    rw [hTfull _ hN.compl]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hA1, hA3] with C hC1 hC3
    have : ∀ᵐ y ∂P.σ (replaceColumns A V C), y ∈ N := by
      filter_upwards [hC1, ae_iff.mpr hC3] with y hy1 hy2
      refine ⟨hy2, ?_⟩
      rwa [hyperFiber_replace] at hy1
    exact this
  have hNdim : dimH N ≤ ENNReal.ofReal U := by
    rw [← (glueMK m k).dimH_image N]
    refine (dimH_mono ?_).trans hA2
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨y, hy.1, rfl⟩, ?_⟩
    rw [rec_section]
    have hL := (glueMK m k).toContinuousLinearMap.lipschitz.hausdorffMeasure_image_le
      (d := (((max 1 (j-1) : ℕ):ℝ≥0):ℝ)) (by positivity) (hyperFiber hk1 P.K V (A,y))
    rw [hy.2, mul_zero] at hL
    exact nonpos_iff_eq_zero.mp hL
  have hT := rec_dimension T N hN hTN hU0 hNdim hη
  have hTm : MeasurableSet {y : Z k m | ∃ᶠ n in atTop, ENNReal.ofReal (side n ^ (U+η)) ≤
      T (spatialCube n (spatialCell n y))} := by
    simp only [frequently_atTop, ofPred_forall, ofPred_exists, ofPred_and]
    refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun n => ?_
    exact (MeasurableSet.const _).inter (measurableSet_le measurable_const
      ((measurable_of_countable (fun q => T (spatialCube n q))).comp (measurable_spatialCell n)))
  have hzero : ∫⁻ C, P.σ (replaceColumns A V C) {y : Z k m | ∃ᶠ n in atTop,
      ENNReal.ofReal (side n ^ (U+η)) ≤ T (spatialCube n (spatialCell n y))}ᶜ ∂matrixVolume 1 m = 0 := by
    rw [← hTfull _ hTm.compl]
    exact hT
  have hzm : Measurable fun C : Mat 1 m => P.σ (replaceColumns A V C) {y : Z k m | ∃ᶠ n in atTop,
      ENNReal.ofReal (side n ^ (U+η)) ≤ T (spatialCube n (spatialCell n y))}ᶜ :=
    (P.σ.measurable_coe hTm.compl).comp (measurable_replaceColumns A V)
  filter_upwards [(lintegral_eq_zero_iff hzm).mp hzero] with C hC
  have hC' : ∀ᵐ y ∂P.σ (replaceColumns A V C), ∃ᶠ n in atTop,
      ENNReal.ofReal (side n ^ (U+η)) ≤ T (spatialCube n (spatialCell n y)) := hC
  filter_upwards [hC'] with y hy
  refine hy.mono fun n hn => hn.trans (le_of_eq ?_)
  rw [hyperMass_replace, hTfull _ (measurableSet_spatialCube n _)]
  rfl

end NullSections
