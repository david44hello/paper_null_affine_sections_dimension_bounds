-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.TubeUpper
public import NullSections.CapLower
public import NullSections.Spatial
public import NullSections.TailGain
public import NullSections.Disintegration
public import NullSections.CountOutput
public import NullSections.Dimension
public import NullSections.Rates

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m b j : ℕ} {d D h : ℝ} {P : Chart k m}

/-- Samples whose individual cell masses obey one power bound from level N onward. -/
private def thinSet (R : Chart b m) (s : ℝ) (N : ℕ) : Set (Sample b m) :=
  {x | ∀ n ≥ N, R.f n x ≤ side n ^ s}

private lemma measurableSet_thinSet (R : Chart b m) (s : ℝ) (N : ℕ) :
    MeasurableSet (thinSet R s N) := by
  simp only [thinSet, ofPred_forall]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hσ : Measurable (fun x : Mat b m × ((Fin b → ℤ) × (Fin m → ℤ)) ↦
      R.σ x.1 (spatialCube n x.2)) :=
    measurable_from_prod_countable_left fun q ↦ R.σ.measurable_coe (measurableSet_spatialCube n q)
  have hf : Measurable (R.f n) := (hσ.comp (measurable_fst.prodMk
    ((measurable_spatialCell n).comp measurable_snd))).ennreal_toReal
  exact measurableSet_le hf measurable_const

private lemma thinSet_cubes (R : Chart b m) (s : ℝ) (N n : ℕ) (hn : N ≤ n)
    (q : (Fin b → ℤ) × (Fin m → ℤ)) (A : Mat b m) :
    (R.cut (thinSet R s N) (measurableSet_thinSet R s N)).σ A (spatialCube n q) ≤
      ENNReal.ofReal (side n ^ s) := by
  have hq := measurableSet_spatialCube n q
  change (R.σ A).restrict (Prod.mk A ⁻¹' thinSet R s N) (spatialCube n q) ≤ _
  rw [Measure.restrict_apply hq]
  rcases (spatialCube n q ∩ Prod.mk A ⁻¹' thinSet R s N).eq_empty_or_nonempty with he | ⟨x,hx,hs⟩
  · rw [he, measure_empty]
    exact zero_le
  refine (measure_mono inter_subset_left).trans ?_
  have h := (show (A,x) ∈ thinSet R s N from hs) n hn
  unfold Chart.f at h
  rw [show spatialCell n x = q from hx] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (R.σ A) (spatialCube n q))]
  exact ENNReal.ofReal_le_ofReal h

/-- Dyadic bounds below a starting side give ball bounds with one constant. -/
private lemma ball_constant (b m N : ℕ) {s : ℝ} (hs : 0 ≤ s) (L : ℝ) :
    ∃ K : ℝ, ∀ C ≥ K, ∀ μ : Measure (Z b m), μ univ ≤ ENNReal.ofReal L →
      (∀ n ≥ N, ∀ q, μ (spatialCube n q) ≤ ENNReal.ofReal (side n ^ s)) →
      AllScaleBallBound μ s C := by
  obtain ⟨D, hD, hball⟩ := ballBound_of_spatialCube_bound (k := b) (m := m)
  refine ⟨max (D * 2 ^ s) (L / side N ^ s), ?_⟩
  intro C hC μ hmass hcube r hr hr1 x
  obtain ⟨hsmall, hlarge⟩ := max_le_iff.mp hC
  rcases le_total r (side N) with hrN | hrN
  · have hside (n : ℕ) : side n = (1 / 2 : ℝ) ^ n := by
      simp [side, zpow_neg, one_div, inv_pow]
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hlt : (1 / 2 : ℝ) < 1 := by norm_num
    obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hr hr1 hhalf hlt
    rw [hside] at hrN
    have hn : N ≤ n := Nat.lt_succ_iff.mp
      ((pow_right_strictAnti₀ hhalf hlt).lt_iff_gt.mp (hlo.trans_le hrN))
    rw [← hside] at hhi
    have h2 : side n ≤ 2 * r := by
      rw [hside]
      rw [pow_succ] at hlo
      linarith
    refine (measure_mono (Metric.closedBall_subset_closedBall hhi)).trans
      ((hball n μ _ (Real.rpow_nonneg (side_pos n).le _) (hcube n hn) x).trans
        (ENNReal.ofReal_le_ofReal ?_))
    calc
      D * side n ^ s ≤ D * (2 * r) ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (side_pos n).le h2 hs) hD.le
      _ = D * 2 ^ s * r ^ s := by rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc]
      _ ≤ C * r ^ s := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hr.le s)
  · have hC0 : 0 ≤ C := le_trans (by positivity) hsmall
    refine (measure_mono (subset_univ _)).trans (hmass.trans (ENNReal.ofReal_le_ofReal ?_))
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos (side_pos N) s)).mp hlarge).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (side_pos N).le hrN hs) hC0)

/-- One fixed chart with individual ball exponent s has individual cells of mass at
least side^(2m+b-s) up to any loss. -/
private lemma fixed_lower (cmp : ComparisonInput) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjb : j < b) {s B M z : ℝ}
    (hs : (m:ℝ)+j < s) (hsb : s < (m:ℝ)+b) (hB : 0 < B) (hM : 0 < M) (Q : Chart b m)
    (hv : Q.Valid j s B M) (hξ : Q.ξ = matrixLaw b m B) (hz : 2*(m:ℝ)+b-s < z) :
    ∀ᵐ x ∂Q.joint, ∀ᶠ n in atTop, side n ^ z ≤ Q.f n x := by
  let ε := (z-(2*(m:ℝ)+b-s))/3
  have hε : 0 < ε := by simp only [ε]; linarith
  have hεz : 2*(m:ℝ)+b-s+3*ε = z := by simp only [ε]; ring
  let M' := max M Q.mass.toReal
  have hMM : M ≤ M' := le_max_left _ _
  have hM' : 0 < M' := hM.trans_le hMM
  have hv' : Q.Valid j s B M' := by
    refine ⟨hv.compact, hv.chart, hv.onK, ?_, ?_, hv.zero⟩
    · filter_upwards [hv.bounded] with A hA using hA.trans (ENNReal.ofReal_le_ofReal hMM)
    · filter_upwards [hv.growth] with A hA
      intro t ht ht1 x
      exact (hA t ht ht1 x).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hMM (Real.rpow_nonneg ht.le _)))
  have hmass : Q.mass ≠ ∞ := measure_ne_top Q.joint univ
  obtain ⟨c, hc, hcmp⟩ := cmp m b j s hm hj hjb hs hsb B M' 1 1 ε hB hM' le_rfl le_rfl hε
  obtain ⟨R, hR, hK⟩ := hv.compact.isBounded.subset_closedBall_lt 0 0
  have hr := absorb_constant (C := R) (show (-1:ℝ) < 0 by norm_num)
  have hbad : ∀ᶠ n in atTop, Q.joint (Q.bad n 1 ε s) ≤ ENNReal.ofReal (side n ^ c) * 1 := by
    filter_upwards [hcmp, hr] with n hn hnr
    rw [Real.rpow_zero, mul_one] at hnr
    have h := hn (ι := Unit) (Measure.dirac ()) (fun _ => Q) ?_ (fun _ => ⟨hv', hξ, ?_⟩)
      measurable_const (Q.σ.measurable.comp measurable_snd)
      (measurable_snd hv.compact.measurableSet) ?_
    · simpa [weighted] using h
    · rw [measure_univ, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (side_pos n) (side_le_one n) (by norm_num))
    · exact hK.trans (Metric.closedBall_subset_closedBall hnr)
    · rw [lintegral_dirac]
      exact ENNReal.le_ofReal_iff_toReal_le hmass hM'.le |>.mpr (le_max_right _ _)
  obtain ⟨T, hT, hout⟩ := hv.output_radius hB.le
  have hcount : ∀ᵐ p ∂Q.joint, ∀ z : ℝ, (m : ℝ) < z → ∀ᶠ n in atTop,
      side n ^ z ≤ Q.pOut n p := ae_outputCube_mass_lower Q.ξ Q.σ hT hout
  filter_upwards [ae_avoid_power_tail hc ENNReal.one_ne_top hbad, hcount, spatial_counts Q,
    Q.f_pos_ae_all] with x hx1 hx2 hx3 hx4
  filter_upwards [hx1, hx2 (m+ε) (by linarith), hx3.2 ε hε, eventually_gt_atTop 0]
    with n hn1 hn2 hn3 hn0
  have hq : side n ^ ((m:ℝ)+b+ε) ≤ Q.q n x := by
    refine (rate_le_iff hn0 (hx3.1 n)).mp ?_
    linarith
  have hr0 := side_pos n
  have hprod : Q.product n x ≤ side n ^ (-ε) * side n ^ s * Q.f n x := by
    by_contra! hlt
    exact hn1 ⟨n, by simp, hlt⟩
  have h1 : side n ^ ((m:ℝ)+b+ε) * side n ^ ((m:ℝ)+ε) ≤ Q.product n x :=
    mul_le_mul hq hn2 (Real.rpow_nonneg hr0.le _) (hx3.1 n).le
  have h2 := h1.trans hprod
  rw [← Real.rpow_add hr0, ← Real.rpow_add hr0] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr0.le (ε-s))
  rw [← mul_assoc, ← Real.rpow_add hr0, ← Real.rpow_add hr0,
    show ε-s+(-ε+s) = 0 by ring, Real.rpow_zero, one_mul] at h3
  refine le_trans (le_of_eq ?_) h3
  congr 1
  linarith

/-- The cited comparison ComparisonInput at one fixed chart, applied to an exhausting sequence of
restrictions. A lower exponent m + D of the individual masses with j < D < b forces the upper
exponent m + b - D. -/
theorem chart_comparison (cmp : ComparisonInput) (hm : 1 ≤ m) (hj : 1 ≤ j) (hD : (j:ℝ) < D)
    (hDb : D < b) (R : Chart b m) (hR : SliceLaw R j h) :
    ∀ᵐ x ∂R.joint, Lower (massRate (chartMasses R x).2.1) ((m:ℝ)+D) →
      Upper (massRate (chartMasses R x).2.1) ((m:ℝ)+b-D) := by
  obtain ⟨B, M, hB, hM, hv, hξ, _⟩ := hR
  have hjb : j < b := by
    have : (j:ℝ) < b := hD.trans hDb
    exact_mod_cast this
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  -- one restriction and one exponent
  have key (s z : ℝ) (N : ℕ) (hs : (m:ℝ)+j < s) (hsb : s < (m:ℝ)+b) (hz : 2*(m:ℝ)+b-s < z) :
      ∀ᵐ x ∂R.joint, x ∈ thinSet R s N → ∀ᶠ n in atTop, side n ^ z ≤ R.f n x := by
    let S := thinSet R s N
    have hS : MeasurableSet S := measurableSet_thinSet R s N
    let Q := R.cut S hS
    have hQ : Q.Valid j 0 B M := hv.cut hS
    obtain ⟨K, hK⟩ := ball_constant b m N (show 0 ≤ s by linarith) M
    have hQ' : Q.Valid j s B (max M K) := by
      refine ⟨hQ.compact, hQ.chart, hQ.onK, ?_, ?_, hQ.zero⟩
      · filter_upwards [hQ.bounded] with A hA
        exact hA.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · filter_upwards [hQ.bounded] with A hA
        exact hK _ (le_max_right _ _) (Q.σ A) hA fun n hn q => thinSet_cubes R s N n hn q A
    have h := fixed_lower cmp hm hj hjb hs hsb hB (hM.trans_le (le_max_left M K)) Q hQ' hξ hz
    have hjoint : Q.joint = R.joint.restrict S :=
      jointSpatialMeasure_restrictSpatialKernel R.ξ R.σ S hS
    rw [hjoint, ae_restrict_iff' hS] at h
    filter_upwards [h] with x hx hxS
    filter_upwards [hx hxS] with n hn
    refine hn.trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_)
    exact Measure.restrict_le_self _
  have hall : ∀ᵐ x ∂R.joint, ∀ s z : ℚ, ∀ N : ℕ, (m:ℝ)+j < s → (s:ℝ) < (m:ℝ)+b →
      2*(m:ℝ)+b-s < z → x ∈ thinSet R s N → ∀ᶠ n in atTop, side n ^ (z:ℝ) ≤ R.f n x := by
    refine ae_all_iff.mpr fun s => ae_all_iff.mpr fun z => ae_all_iff.mpr fun N => ?_
    by_cases hc : (m:ℝ)+j < s ∧ (s:ℝ) < (m:ℝ)+b ∧ 2*(m:ℝ)+b-s < z
    · filter_upwards [key s z N hc.1 hc.2.1 hc.2.2] with x hx _ _ _ using hx
    · exact ae_of_all _ fun x h1 h2 h3 => absurd ⟨h1,h2,h3⟩ hc
  filter_upwards [hall, R.f_pos_ae_all] with x hx hpos hlow
  intro ε hε
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn
    (show max ((m:ℝ)+j) ((m:ℝ)+D-ε/2) < (m:ℝ)+D from max_lt (by linarith) (by linarith))
  obtain ⟨hs3, hs4⟩ := max_lt_iff.mp hs1
  obtain ⟨z, hz1, hz2⟩ := exists_rat_btwn
    (show 2*(m:ℝ)+b-s < (m:ℝ)+b-D+ε by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlow ((m:ℝ)+D-s) (by linarith)).and
    (eventually_gt_atTop 0))
  have hmem : x ∈ thinSet R s N := by
    intro n hn
    obtain ⟨h1, h2⟩ := hN n hn
    refine (le_rate_iff h2 (hpos n)).mp ?_
    change (s:ℝ) ≤ massRate (chartMasses R x).2.1 n
    linarith
  filter_upwards [hx s z N hs3 (by linarith) hz1 hmem, eventually_gt_atTop 0] with n hn hn0
  have h1 : rate n (R.f n x) ≤ z := (rate_le_iff hn0 (hpos n)).mpr hn
  change rate n (R.f n x) - ε ≤ _
  linarith

/-- Lemma 3.2 for any individual exponent m+D of the projected measure with j < D < b. -/
theorem tube_of_individual (cmp : ComparisonInput) (setup : Setup P j d)
    (hbk : b < k) (hD : (j:ℝ) < D) (hDb : D < b)
    (hf : ∀ᵐ ω ∂draws P, Lower (fRate P ω b) ((m:ℝ)+D)) :
    Tube P hbk.le ((m:ℝ)+b-D) := by
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast setup.2.2.1
  have hb : 2 ≤ b := by
    have : (1:ℝ) < b := by linarith
    have : 1 < b := by exact_mod_cast this
    omega
  let S : Set Profile := {u | Lower (massRate u.2.1) ((m:ℝ)+D) →
    Upper (massRate u.2.1) ((m:ℝ)+b-D)}
  have h2 : MeasurableSet {u : Profile | Lower (massRate u.2.1) ((m:ℝ)+D)} :=
    measurable_above (fun u : Profile => massRate u.2.1) (fun _ _ => (m:ℝ)+D)
      (measurable_rate (q := fun u : Profile => u.2.1) (measurable_fst.comp measurable_snd))
      (fun _ => measurable_const)
  have h3 : MeasurableSet {u : Profile | Upper (massRate u.2.1) ((m:ℝ)+b-D)} :=
    measurable_above (fun _ _ => (m:ℝ)+b-D) (fun u : Profile => massRate u.2.1)
      (fun _ => measurable_const)
      (measurable_rate (q := fun u : Profile => u.2.1) (measurable_fst.comp measurable_snd))
  have hS : MeasurableSet S := h2.imp h3
  have htr : ∀ᵐ ω ∂draws P, frameMasses P b ω ∈ S :=
    slice_transfer setup b hb hbk S hS fun R hR =>
      chart_comparison cmp setup.1 setup.2.2.1 hD hDb R hR
  refine tube_of_upper hbk ?_
  filter_upwards [htr, hf] with ω hω hωf
  exact hω hωf

/-- Lemma 3.2. Here D = ind k b d. -/
theorem tube_step (cmp : ComparisonInput) (setup : Setup P j d)
    (hb : 1 ≤ b) (hbk : b < k) (hD : (j:ℝ) < ind k b d) :
    Tube P hbk.le ((m:ℝ)+b-ind k b d) := by
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast setup.2.2.1
  have hd : 0 < d := by linarith [setup.2.2.2.1]
  refine tube_of_individual cmp setup hbk hD ?_ (cap_lower setup.1 hd.le setup.2.2.2.2.2 hb hbk.le)
  have hk : (0:ℝ) < k := by linarith [setup.2.2.2.2.1]
  have h2 : 0 < d/k := div_pos hd hk
  have h3 : (1:ℝ) ≤ b := by exact_mod_cast hb
  unfold ind loss
  nlinarith [setup.2.2.2.2.1]

end NullSections
