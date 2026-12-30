-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.Selection
public import NullSections.Reductions

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private lemma allScaleBallBound_mono_const {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {s M M' : ℝ} (h : AllScaleBallBound μ s M) (hle : M ≤ M') :
    AllScaleBallBound μ s M' :=
  fun t ht ht1 x =>
    (h t ht ht1 x).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (by positivity)))

private lemma valid_mono_M {k m j : ℕ} {s B M M' : ℝ} {P : Chart k m}
    (hP : P.Valid j s B M) (hMM' : M ≤ M') : P.Valid j s B M' where
  compact := hP.compact
  chart := hP.chart
  onK := hP.onK
  bounded := hP.bounded.mono fun _ hA => hA.trans (ENNReal.ofReal_le_ofReal hMM')
  growth := hP.growth.mono fun _ hA => allScaleBallBound_mono_const hA hMM'
  zero := hP.zero

/-- ProductInput follows from the cited statement ComparisonInput, applied to one fixed chart. -/
theorem product_of_comparison (cmp : ComparisonInput) : ProductInput := by
  intro m k j s B M P hm hj hjk hmj hsk hB hM hP hξ
  have hmass_ne : P.mass ≠ ⊤ := measure_ne_top P.joint univ
  let M' : ℝ := max M P.mass.toReal
  have hMM' : M ≤ M' := le_max_left _ _
  have hM' : 0 < M' := hM.trans_le hMM'
  have hmass_le : P.mass ≤ ENNReal.ofReal M' := by
    rw [← ENNReal.ofReal_toReal hmass_ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hP' : P.Valid j s B M' := valid_mono_M hP hMM'
  obtain ⟨R, hKR⟩ := hP.compact.isBounded.subset_closedBall (0 : Z k m)
  have hR : ∀ᶠ n in atTop, R ≤ side n ^ (-(1 : ℝ)) := by
    filter_upwards [absorb_constant (C := R) (show (-1 : ℝ) < 0 by norm_num)] with n hn
    rwa [Real.rpow_zero, mul_one] at hn
  have hcmp : PrintedComparison k m j s := cmp m k j s hm hj hjk hmj hsk
  have hstep : ∀ r : ℕ, ∀ᵐ p ∂P.joint, ∀ᶠ n in atTop,
      P.product n p ≤ side n ^ (-(1 / ((r : ℝ) + 1))) * side n ^ s * P.f n p := by
    intro r
    set ε : ℝ := 1 / ((r : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨c, hc, hEvent⟩ := hcmp B M' 1 1 ε hB hM' le_rfl le_rfl hε
    have hbad : ∀ᶠ n in atTop,
        P.joint {p | side n ^ (-ε) * side n ^ s * P.f n p < P.product n p} ≤
          ENNReal.ofReal (side n ^ c) * 1 := by
      filter_upwards [hEvent, hR] with n hn hRn
      have hpos : 0 < side n := side_pos n
      have hside_inv : (1 : ℝ) ≤ side n ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one]
        exact le_of_mul_le_mul_right
          (by rw [one_mul, inv_mul_cancel₀ hpos.ne']; exact side_le_one n) hpos
      have hρ : (Measure.dirac () : Measure Unit) univ ≤ ENNReal.ofReal (side n ^ (-(1 : ℝ))) := by
        rw [measure_univ, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hside_inv
      have hmov : ∀ _i : Unit, Moving j s B M' 1 n P := fun _ =>
        ⟨hP', hξ, hKR.trans (Metric.closedBall_subset_closedBall hRn)⟩
      have hint : (∫⁻ _ : Unit, P.mass ∂(Measure.dirac () : Measure Unit)) ≤ ENNReal.ofReal M' := by
        rw [lintegral_const, measure_univ, mul_one]
        exact hmass_le
      have hwt := hn (Measure.dirac () : Measure Unit) (fun _ : Unit => P) hρ hmov
        measurable_const (P.σ.measurable.comp measurable_snd)
        (measurable_snd hP.compact.measurableSet) hint
      have hwt' : P.joint (P.bad n 1 ε s) ≤ ENNReal.ofReal (side n ^ c) := by
        simpa [weighted, lintegral_const, measure_univ] using hwt
      rw [mul_one]
      refine (measure_mono ?_).trans hwt'
      intro p hp
      exact ⟨n, le_of_eq (Real.rpow_one (side n)), hp⟩
    have hae := ae_avoid_power_tail (C := 1) hc (by simp) hbad
    filter_upwards [hae] with p hp
    filter_upwards [hp] with n hn
    exact le_of_not_gt hn
  have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hmj
  let C' : ℝ := M * (Real.sqrt (max k m) + 1) ^ s
  have hf := hP.f_bound hs_pos.le hM.le
  filter_upwards [ae_all_iff.mpr hstep, hf] with p hp hfp
  intro z hz
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt (show 0 < (2 * s - z) / 2 by linarith)
  set ε : ℝ := 1 / ((r : ℝ) + 1)
  have hlt : z < 2 * s - ε := by
    have hr' : ε < (2 * s - z) / 2 := by simpa [ε, Nat.cast_add, Nat.cast_one] using hr
    linarith
  have habs := absorb_constant (C := C') hlt
  filter_upwards [hp r, habs] with n hprod hCside
  have hpos : 0 < side n := side_pos n
  have hnonneg : 0 ≤ side n ^ (-ε) * side n ^ s :=
    mul_nonneg (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg hpos.le _)
  calc P.product n p
      ≤ side n ^ (-ε) * side n ^ s * P.f n p := hprod
    _ ≤ side n ^ (-ε) * side n ^ s * (C' * side n ^ s) :=
        mul_le_mul_of_nonneg_left (hfp n) hnonneg
    _ = C' * (side n ^ (-ε) * side n ^ s * side n ^ s) := by ring
    _ = C' * side n ^ (2 * s - ε) := by
        congr 1
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        congr 1
        ring
    _ ≤ side n ^ z := hCside

/-- The bound m + max(j, k/2) follows from the product exponent, since K has dimension at most m +
k. -/
theorem half_bound (cmp : ComparisonInput) : HalfBound Bound := by
  apply half_of_hausdorff
  intro m k j hm hj hjk K hK _hKne
  change PointEstimate (m := m) (k := k) K j
  by_contra h
  obtain ⟨s, hs, hsH, hH, hfail⟩ := point_threshold hm h
  obtain ⟨P, B, M, hP, hd⟩ := invariant_selection (m := m) (k := k) hK hj s hs hsH hfail
  have hn : s < (m : ℝ) + k := hsH.trans_le (by simpa using dimH_toReal_le K)
  have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hexp : P.Exponent (2 * s) :=
    hP.valid.exponent_of_boundedDensity hP.bpos hP.mpos hs_pos hd fun P' M' hM' hP' hξ' =>
      product_of_comparison cmp m k j s B M' P' hm hj hjk hs hn hP.bpos hM' hP' hξ'
  exact hH.not_ge (hP.forces K hexp)

end NullSections
