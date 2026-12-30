-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Dimension
public import NullSections.Spatial
public import NullSections.Disintegration
public import NullSections.Density
public import NullSections.CellGrowth
public import NullSections.ProductExponent
public import NullSections.CountOutput
public import NullSections.Rates

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m : ℕ}

/-- Samples whose average and output cell masses obey power bounds from level N onward. -/
private def sfSet (Q : Chart k m) (x y : ℝ) (N : ℕ) : Set (Sample k m) :=
  {p | ∀ n ≥ N, Q.q n p ≤ side n ^ x ∧ Q.pOut n p ≤ side n ^ y}

private lemma sfSet_measurable (Q : Chart k m) (x y : ℝ) (N : ℕ) :
    MeasurableSet (sfSet Q x y N) := by
  have hm := measurable_chartMasses Q
  have hq (n : ℕ) : Measurable (Q.q n) := (measurable_pi_apply n).comp (measurable_fst.comp hm)
  have hp (n : ℕ) : Measurable (Q.pOut n) :=
    (measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp hm))
  simp only [sfSet, ofPred_forall]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    (measurableSet_le (hq n) measurable_const).inter (measurableSet_le (hp n) measurable_const)

private lemma sfSet_avg (Q : Chart k m) (x y : ℝ) (N n : ℕ) (hn : N ≤ n)
    (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    (Q.cut (sfSet Q x y N) (sfSet_measurable Q x y N)).avg (spatialCube n q) ≤
      ENNReal.ofReal (side n ^ x) := by
  let S := sfSet Q x y N
  let R := Q.cut S (sfSet_measurable Q x y N)
  have hq := measurableSet_spatialCube n q
  have hj : R.joint = Q.joint.restrict S :=
    jointSpatialMeasure_restrictSpatialKernel Q.ξ Q.σ S (sfSet_measurable Q x y N)
  change R.avg _ ≤ _
  rw [← R.snd_map, Measure.map_apply measurable_snd hq, hj]
  apply restrict_cell_bound Q.joint (measurable_snd hq)
  intro p hp hs
  have h := (hs n hn).1
  unfold Chart.q at h
  rw [show spatialCell n p.2 = q from hp] at h
  rw [← Measure.map_apply measurable_snd hq, Q.snd_map]
  exact h

private lemma sfSet_out (Q : Chart k m) (x y : ℝ) (N n : ℕ) (hn : N ≤ n) (q : Fin m → ℤ)
    (A : Mat k m) :
    (Q.cut (sfSet Q x y N) (sfSet_measurable Q x y N)).out A (outputCube n q) ≤
      ENNReal.ofReal (side n ^ y) := by
  have hq := measurableSet_outputCube n q
  have hA : Measurable (PA A) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  change ((Q.σ A).restrict (Prod.mk A ⁻¹' sfSet Q x y N)).map (PA A) (outputCube n q) ≤ _
  rw [Measure.map_apply hA hq]
  apply restrict_cell_bound (Q.σ A) (hA hq)
  intro z hz hs
  have h := ((show (A,z) ∈ sfSet Q x y N from hs) n hn).2
  unfold Chart.pOut at h
  rw [show outputCell n (PA A z) = q from hz] at h
  rw [← Measure.map_apply hA hq]
  exact h

/-- Section 2, selection of a fixed positive family with the three ball exponents
at a strict violation. No upper bound on d is needed. -/
theorem select_family (cmp : ComparisonInput) (m k j : ℕ) (d : ℝ) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hjk : j < k) (hd : (j:ℝ) ≤ d) (h : ¬Bound m k j (m+d)) :
    ∃ P : Chart k m, Family P j d := by
  obtain ⟨s, hs, hbad⟩ : ∃ s : ℝ, (m:ℝ)+d < s ∧ ¬Bound m k j s := by
    by_contra! hno
    exact h (bound_closed m k j _ hno)
  obtain ⟨K, hK, hV⟩ : ∃ K : Set (E (m+k)), IsCompact K ∧
      ¬ ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
        dimH (nullSet K j V) ≤ ENNReal.ofReal s := by
    by_contra hno
    exact hbad fun K hK => by_contra fun hV => hno ⟨K, hK, hV⟩
  have hsH : s < (dimH K).toReal := by
    by_contra! hle
    exact hV (ae_of_all _ fun V => (null_dimH_le K j V).trans
      ((ENNReal.ofReal_toReal (dimH_finite_E K)).symm.le.trans (ENNReal.ofReal_le_ofReal hle)))
  have hn : s < (m:ℝ)+k := hsH.trans_le (by simpa using dimH_toReal_le K)
  obtain ⟨P₀, B, M₀, hsel, hdens⟩ := invariant_selection (m := m) (k := k) hK hj s
    (by linarith) hsH hV
  have hB := hsel.bpos
  obtain ⟨Q, M, hM, hv, hξ, hz, hjoint⟩ := hsel.valid.to_matrixLaw hsel.mpos hdens
  have hexp : Q.Exponent (2*s) :=
    product_of_comparison cmp m k j s B M Q hm hj hjk (by linarith) hn hB hM hv hξ
  set g := s-(m+d) with hg
  have hg0 : 0 < g := by linarith
  let x : ℝ := m+2*d
  let y : ℝ := m-loss k d
  obtain ⟨T, hT, hout⟩ := hv.output_radius hB.le
  have hcount : ∀ᵐ p ∂Q.joint, ∀ z : ℝ, (m : ℝ) < z → ∀ᶠ n in atTop,
      side n ^ z ≤ Q.pOut n p := ae_outputCube_mass_lower Q.ξ Q.σ hT hout
  have hev : ∀ᵐ p ∂Q.joint, ∃ N : ℕ, p ∈ sfSet Q x y N := by
    filter_upwards [hexp, hcount, spatial_counts Q] with p h1 h2 h3
    have h4 : ∀ᶠ n in atTop, Q.q n p ≤ side n ^ x ∧ Q.pOut n p ≤ side n ^ y := by
      filter_upwards [h1 (2*s-g/2) (by linarith), h2 (m+g/2) (by linarith), h3.2 (g/2) (by linarith),
        eventually_gt_atTop 0] with n e1 e2 e3 hn0
      have hr := side_pos n
      have hr1 := side_le_one n
      have hqpos := h3.1 n
      have hq : side n ^ ((m:ℝ)+k+g/2) ≤ Q.q n p := by
        refine (rate_le_iff hn0 hqpos).mp ?_
        linarith
      have hp0 : 0 < Q.pOut n p := (Real.rpow_pos_of_pos hr _).trans_le e2
      unfold Chart.product at e1
      constructor
      · have h5 := (mul_le_mul_of_nonneg_left e2 hqpos.le).trans e1
        have h6 := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hr.le (-(m+g/2)))
        rw [mul_assoc, ← Real.rpow_add hr, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero,
          mul_one] at h6
        refine h6.trans (Real.rpow_le_rpow_of_exponent_ge hr hr1 ?_)
        simp only [x]
        linarith
      · have h5 := (mul_le_mul_of_nonneg_right hq hp0.le).trans e1
        have h6 := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hr.le (-((m:ℝ)+k+g/2)))
        rw [← mul_assoc, ← Real.rpow_add hr, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero,
          one_mul] at h6
        refine h6.trans (Real.rpow_le_rpow_of_exponent_ge hr hr1 ?_)
        simp only [y, loss]
        linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp h4
    exact ⟨N, hN⟩
  have hpos : 0 < Q.joint univ := by
    rw [hjoint]
    exact hsel.nonzero
  obtain ⟨N, hN⟩ : ∃ N, 0 < Q.joint (sfSet Q x y N) := by
    by_contra! hno
    have h0 : Q.joint (⋃ N, sfSet Q x y N) = 0 :=
      measure_iUnion_null fun N => nonpos_iff_eq_zero.mp (hno N)
    have h1 : Q.joint univ = 0 := by
      refine measure_mono_null (t := (⋃ N, sfSet Q x y N) ∪ {p | ¬ ∃ N, p ∈ sfSet Q x y N}) ?_
        (measure_union_null h0 (ae_iff.mp hev))
      intro p _
      by_cases hp : ∃ N, p ∈ sfSet Q x y N
      · exact Or.inl (mem_iUnion.mpr hp)
      · exact Or.inr hp
    exact hpos.ne' h1
  let S := sfSet Q x y N
  have hS : MeasurableSet S := sfSet_measurable Q x y N
  let P := Q.cut S hS
  have hPj : P.joint = Q.joint.restrict S :=
    jointSpatialMeasure_restrictSpatialKernel Q.ξ Q.σ S hS
  have hPv : P.Valid j s B M := hv.cut hS
  obtain ⟨D₁, hD₁, hb₁⟩ := ballBound_of_spatialCube_bound (k := k) (m := m)
  obtain ⟨D₂, hD₂, hb₂⟩ := ballBound_of_outputCube_bound (m := m)
  obtain ⟨K₁, hK₁⟩ := ball_bound_of_cells (X := Z k m) spatialCube hD₁ hb₁ N x
    (P.avg univ).toReal ENNReal.toReal_nonneg
  obtain ⟨K₂, hK₂⟩ := ball_bound_of_cells (X := E m) outputCube hD₂ hb₂ N y M hM.le
  let M' := max M (max K₁ K₂)
  have hMM : M ≤ M' := le_max_left _ _
  have hPξ : P.ξ = matrixLaw k m B := hξ
  refine ⟨P, ?_, B, M', s, hB, hM.trans_le hMM, hs, hn, ?_, hPξ, ?_, ?_, ?_⟩
  · change 0 < P.joint univ
    rw [hPj, Measure.restrict_apply_univ]
    exact hN
  · refine ⟨hPv.compact, hPv.chart, hPv.onK, ?_, ?_, hPv.zero⟩
    · filter_upwards [hPv.bounded] with A hA using hA.trans (ENNReal.ofReal_le_ofReal hMM)
    · filter_upwards [hPv.growth] with A hA
      intro t ht ht1 z
      exact (hA t ht ht1 z).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hMM (Real.rpow_nonneg ht.le _)))
  · intro A hA
    change (Q.σ A).restrict _ = 0
    rw [hz A hA, Measure.restrict_zero]
  · exact hK₁ M' ((le_max_left _ _).trans (le_max_right _ _)) P.avg
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le fun n hn q => sfSet_avg Q x y N n hn q
  · filter_upwards [hPv.bounded] with A hA
    have hm : Measurable (PA A) :=
      (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
    refine hK₂ M' ((le_max_right _ _).trans (le_max_right _ _)) (P.out A) ?_
      fun n hn q => sfSet_out Q x y N n hn q A
    change (P.σ A).map (PA A) univ ≤ _
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
    exact hA

/-- The statement Selection follows from ComparisonInput. -/
theorem selection (cmp : ComparisonInput) : Selection := by
  intro m k j d hm hk hj hjd hd h
  refine select_family cmp m k j d hm hj ?_ hjd h
  have : (j:ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact_mod_cast this

end NullSections
