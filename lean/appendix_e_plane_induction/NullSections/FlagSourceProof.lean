-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.OutSquare
public import NullSections.QuotientSquare
public import NullSections.TruncateSquare
public import NullSections.ShearAverage
public import NullSections.FlagDensity
public import NullSections.Borel
public import NullSections.Size

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

open ProbabilityTheory

variable {k m q : ℕ}

/-! Measurability in the matrix and the frame. -/

private theorem fd_measurable_magnitude {X : Type} [MeasurableSpace X] {n : ℕ}
    {μ : X → Measure (E n)} (hμ : Measurable μ) (hfin : ∀ x, IsFiniteMeasure (μ x)) :
    Measurable (fun p : X × E n => magnitude (μ p.1) p.2) := by
  classical
  let κ : Kernel (X × E n) (E n) := ⟨fun p => μ p.1, hμ.comp measurable_fst⟩
  let S (j : ℕ) := {p : X × E n | κ p univ ≤ j}
  have hS (j : ℕ) : MeasurableSet (S j) :=
    measurableSet_le (κ.measurable_coe MeasurableSet.univ) measurable_const
  let K (j : ℕ) : Kernel (X × E n) (E n) :=
    ⟨(S j).indicator κ, κ.measurable.indicator (hS j)⟩
  have (j : ℕ) : IsFiniteKernel (K j) := by
    refine ⟨j, ENNReal.natCast_lt_top j, fun p => ?_⟩
    change ((S j).indicator κ p) univ ≤ j
    by_cases hp : p ∈ S j
    · rw [indicator_of_mem hp]
      exact hp
    · rw [indicator_of_notMem hp]
      simp
  have hK (j : ℕ) : Measurable (fun p : X × E n => magnitude (K j p) p.2) := by
    have hc : Continuous (fun z : E n × E n =>
        Complex.exp (↑(inner ℝ z.2 ((2 * Real.pi) • z.1)) * Complex.I)) := by fun_prop
    have hp : Measurable (fun z : (X × E n) × E n => (z.1.2, z.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have hi := (hc.measurable.comp hp).stronglyMeasurable.integral_kernel_prod_right' (κ := K j)
    simp only [magnitude, charFun_apply]
    exact hi.measurable.norm.ennreal_ofReal
  refine measurable_of_tendsto_metrizable hK (tendsto_pi_nhds.mpr fun p => ?_)
  have := hfin p.1
  obtain ⟨j, hj⟩ := ENNReal.exists_nat_gt (measure_ne_top (μ p.1) univ)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop j] with l hl
  have hp : p ∈ S l := hj.le.trans (Nat.cast_le.mpr hl)
  change magnitude (μ p.1) p.2 = magnitude ((S l).indicator κ p) p.2
  rw [indicator_of_mem hp]
  rfl

private theorem fd_measurable_square {X : Type} [MeasurableSpace X] {n : ℕ}
    {μ : X → Measure (E n)} (hμ : Measurable μ) (hfin : ∀ x, IsFiniteMeasure (μ x)) (i : ℕ) :
    Measurable (fun x => freqSquare (μ x) i) :=
  ((fd_measurable_magnitude hμ hfin).pow_const 2).lintegral_prod_right'
    (ν := volume.restrict (shell n i))

private theorem fd_measurable_map {X Y W : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace W] (μ : Measure W) [SFinite μ] {F : X × W → Y} (hF : Measurable F) :
    Measurable (fun x => μ.map (fun w => F (x, w))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h (x : X) : μ.map (fun w => F (x, w)) s = μ (Prod.mk x ⁻¹' (F ⁻¹' s)) :=
    Measure.map_apply (hF.comp measurable_prodMk_left) hs
  simp_rw [h]
  exact measurable_measure_prodMk_left (hF hs)

/-- The quotient of the average in Euclidean coordinates. -/
private def fd_quot (P : Chart k m) (hq : q ≤ k) (t : Mat k m × Ortho k) : Measure (E (m+q)) :=
  (P.avg.map (proj hq t.1 t.2)).map (glueMK m q)

private theorem fd_quot_finite (P : Chart k m) (hq : q ≤ k) (t : Mat k m × Ortho k) :
    IsFiniteMeasure (fd_quot P hq t) := by
  unfold fd_quot
  infer_instance

private theorem fd_measurable_glued (hq : q ≤ k) :
    Measurable (fun p : (Mat k m × Ortho k) × Z k m => glueMK m q (proj hq p.1.1 p.1.2 p.2)) := by
  have h₁ : Measurable (fun p : (Mat k m × Ortho k) × Z k m => ((p.1.2, p.1.1), p.2)) :=
    (measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd
  have h₂ := (measurable_proj_joint (m := m) hq).comp h₁
  have h₃ := (glueMK m q).continuous.measurable.comp h₂
  exact h₃

private theorem fd_measurable_quot (P : Chart k m) (hq : q ≤ k) :
    Measurable (fun t : Mat k m × Ortho k => fd_quot P hq t) := by
  have h := fd_measurable_map P.avg (fd_measurable_glued (m := m) hq)
  have he (t : Mat k m × Ortho k) : fd_quot P hq t =
      P.avg.map (fun w : Z k m => glueMK m q (proj hq t.1 t.2 w)) := by
    unfold fd_quot
    rw [Measure.map_map (glueMK m q).continuous.measurable (continuous_proj hq t.1 t.2).measurable]
    rfl
  simp_rw [he]
  exact h

/-! Geometric sums of powers of the side. -/

private theorem fd_side_rpow (δ : ℝ) (n : ℕ) : side n ^ δ = (2:ℝ) ^ (-(δ*n)) := by
  rw [side, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

private theorem fd_ratio_lt {δ : ℝ} (hδ : 0 < δ) : ENNReal.ofReal ((2:ℝ)^(-δ)) < 1 := by
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr ?_
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hδ)

private theorem fd_geometric_ne_top {δ : ℝ} (hδ : 0 < δ) :
    ∑' n : ℕ, ENNReal.ofReal ((2:ℝ)^(-δ)) ^ n ≠ ∞ := by
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (fd_ratio_lt hδ)).ne'

private theorem fd_side_pow (δ : ℝ) (n : ℕ) :
    ENNReal.ofReal (side n ^ δ) = ENNReal.ofReal ((2:ℝ)^(-δ)) ^ n := by
  rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by norm_num), fd_side_rpow]
  congr 2
  ring

private def fd_weight (u v : ℕ) : ℝ≥0∞ := ENNReal.ofReal (min 1 ((2:ℝ)^(2*((u:ℝ)-v))))

private theorem fd_term_high (δ : ℝ) (n v : ℕ) :
    fd_weight (n+v) v * ENNReal.ofReal (side (n+v) ^ δ) ≤
      ENNReal.ofReal (side v ^ δ) * ENNReal.ofReal ((2:ℝ)^(-δ)) ^ n := by
  have h₁ : fd_weight (n+v) v ≤ 1 := by
    rw [fd_weight, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  refine (mul_le_of_le_one_left' h₁).trans_eq ?_
  rw [fd_side_pow, fd_side_pow, ← pow_add, add_comm]

private theorem fd_term_low {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (u j : ℕ) :
    fd_weight u (u+j+1) * ENNReal.ofReal (side u ^ δ) ≤
      ENNReal.ofReal (side (u+j+1) ^ δ) * ENNReal.ofReal ((2:ℝ)^(-δ)) ^ j := by
  rw [← fd_side_pow, fd_weight, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (side_pos _).le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [fd_side_rpow]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_nonneg hj (sub_nonneg.mpr hδ')]

private theorem fd_weight_sum {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ S : ℝ≥0∞, S ≠ ∞ ∧ ∀ v : ℕ,
      ∑' u : ℕ, fd_weight u v * ENNReal.ofReal (side u ^ δ) ≤ S * ENNReal.ofReal (side v ^ δ) := by
  let R := ∑' n : ℕ, ENNReal.ofReal ((2:ℝ)^(-δ)) ^ n
  have hR : R ≠ ∞ := fd_geometric_ne_top hδ
  refine ⟨R+R, ENNReal.add_ne_top.mpr ⟨hR, hR⟩, fun v => ?_⟩
  let F (u : ℕ) := fd_weight u v * ENNReal.ofReal (side u ^ δ)
  have hlow : ∑ u ∈ Finset.range v, F u ≤ ENNReal.ofReal (side v ^ δ) * R := by
    rw [← Finset.sum_range_reflect]
    calc
      _ ≤ ∑ j ∈ Finset.range v,
          ENNReal.ofReal (side v ^ δ) * ENNReal.ofReal ((2:ℝ)^(-δ)) ^ j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hv : v = (v-1-j)+j+1 := by
          have := Finset.mem_range.mp hj
          omega
        have h := fd_term_low hδ hδ' (v-1-j) j
        rwa [← hv] at h
      _ ≤ _ := (ENNReal.sum_le_tsum _).trans_eq ENNReal.tsum_mul_left
  have hhigh : ∑' n, F (n+v) ≤ ENNReal.ofReal (side v ^ δ) * R := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => fd_term_high δ n v
  have hsum : ∑ u ∈ Finset.range v, F u + ∑' n, F (n+v) = ∑' u, F u :=
    ENNReal.summable.sum_add_tsum_nat_add'
  change ∑' u, F u ≤ _
  rw [← hsum, add_mul, mul_comm R]
  exact add_le_add hlow hhigh

/-! Two integral bounds in abstract form. -/

private theorem fd_sum_integral {X : Type} [MeasurableSpace X] (π : Measure X)
    {a : ℕ → X → ℝ≥0∞} (ha : ∀ u, Measurable (a u)) {δ C : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hC : 0 < C) (hb : ∀ u, ∫⁻ t, a u t ∂π ≤ ENNReal.ofReal (C*side u^δ)) (c : ℝ≥0∞) (L : ℕ) :
    ∃ S : ℝ≥0∞, S ≠ ∞ ∧ ∀ i : ℕ,
      ∫⁻ t, ∑ l ∈ Finset.range L, c * ∑' u : ℕ, fd_weight u (i+l) * a u t ∂π ≤
        (L : ℝ≥0∞) * (c * (ENNReal.ofReal C * (S * ENNReal.ofReal (side i ^ δ)))) := by
  obtain ⟨S, hS, hw⟩ := fd_weight_sum hδ hδ'
  refine ⟨S, hS, fun i => ?_⟩
  have hm (l : ℕ) : Measurable (fun t => ∑' u : ℕ, fd_weight u (i+l) * a u t) := by fun_prop
  have hl (l : ℕ) : ∫⁻ t, ∑' u : ℕ, fd_weight u (i+l) * a u t ∂π ≤
      ENNReal.ofReal C * (S * ENNReal.ofReal (side i ^ δ)) := by
    rw [lintegral_tsum fun u => ((ha u).const_mul _).aemeasurable]
    calc
      _ ≤ ∑' u : ℕ, ENNReal.ofReal C * (fd_weight u (i+l) * ENNReal.ofReal (side u ^ δ)) := by
        refine ENNReal.tsum_le_tsum fun u => ?_
        rw [lintegral_const_mul _ (ha u)]
        refine (mul_le_mul_right (hb u) _).trans_eq ?_
        rw [ENNReal.ofReal_mul hC.le]
        ring
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ((hw (i+l)).trans (mul_le_mul_right ?_ _)) _
        rw [fd_side_pow, fd_side_pow]
        exact pow_le_pow_right_of_le_one' (fd_ratio_lt hδ).le (Nat.le_add_right i l)
  rw [lintegral_finsetSum _ fun l _ => (hm l).const_mul _]
  refine (Finset.sum_le_sum fun l _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  rw [lintegral_const_mul _ (hm l)]
  exact mul_le_mul_right (hl l) _

private theorem fd_swap_bound {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ μ' : Measure X) (ν : Measure Y) [SFinite μ] [SFinite μ'] [SFinite ν]
    {f G : X × Y → ℝ≥0∞} (hf : Measurable f) (hG : Measurable G) (c : ℝ≥0∞)
    (h : ∀ᵐ y ∂ν, ∫⁻ x, f (x, y) ∂μ ≤ c * ∫⁻ x, G (x, y) ∂μ') :
    ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ ≤ c * ∫⁻ t, G t ∂μ'.prod ν := by
  have hs : ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν :=
    lintegral_lintegral_swap (f := fun x y => f (x, y)) hf.aemeasurable
  rw [hs, lintegral_prod_symm _ hG.aemeasurable, ← lintegral_const_mul _ hG.lintegral_prod_left']
  exact lintegral_mono_ae h

private theorem fd_ae_swap {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {p : X × Y → Prop}
    (h : ∀ᵐ t ∂μ.prod ν, p t) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

/-! The quotient densities. -/

private theorem fd_quot_integral (P : Chart k m) (hm : 1 ≤ m) (hq : q < k) {g B M : ℝ}
    (hqg : (q:ℝ) < g) (hB : 0 < B) (hM : 0 < M) (hmass : P.avg univ ≤ ENNReal.ofReal M)
    (ha : AllScaleBallBound P.avg ((m:ℝ)+g) M) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ∫⁻ t, freqSquare (fd_quot P hq.le t) i
      ∂(matrixLaw k m B).prod (frameLaw k) ≤ ENNReal.ofReal (C*side i^(g-q)) := by
  obtain ⟨C, hC, h⟩ := quotient_square k m q hm hq g B M hqg hB hM
  refine ⟨C, hC, fun i => ?_⟩
  rw [lintegral_prod _ (fd_measurable_square (fd_measurable_quot P hq.le)
    (fd_quot_finite P hq.le) i).aemeasurable]
  exact h P.avg hmass ha i

private theorem fd_quot_summable (P : Chart k m) (hm : 1 ≤ m) (hq : q < k) {g B M : ℝ}
    (hqg : (q:ℝ) < g) (hB : 0 < B) (hM : 0 < M) (hmass : P.avg univ ≤ ENNReal.ofReal M)
    (ha : AllScaleBallBound P.avg ((m:ℝ)+g) M) :
    ∀ᵐ t ∂(matrixLaw k m B).prod (frameLaw k), ∑' i, freqSquare (fd_quot P hq.le t) i ≠ ∞ := by
  obtain ⟨C, hC, h⟩ := fd_quot_integral P hm hq hqg hB hM hmass ha
  have hmeas (i : ℕ) := fd_measurable_square (fd_measurable_quot P hq.le)
    (fd_quot_finite P hq.le) i
  have hfin : ∫⁻ t, ∑' i, freqSquare (fd_quot P hq.le t) i
      ∂(matrixLaw k m B).prod (frameLaw k) ≠ ∞ := by
    rw [lintegral_tsum fun i => (hmeas i).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    simp_rw [ENNReal.ofReal_mul hC.le, fd_side_pow]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fd_geometric_ne_top (sub_pos.mpr hqg))
  have hm' : Measurable (fun t => ∑' i, freqSquare (fd_quot P hq.le t) i) := by
    fun_prop
  exact (ae_lt_top hm' hfin).mono fun t ht => ht.ne

private theorem fd_ae_draws {P : Chart k m} {p : Mat k m × Ortho k → Prop}
    (h : ∀ᵐ t ∂P.ξ.prod (frameLaw k), p t) : ∀ᵐ ω ∂draws P, p (ω.1.1, ω.2) := by
  have hfst : P.joint.map Prod.fst ≪ P.ξ := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hzero ↦ ?_
    rw [Measure.map_apply measurable_fst hS, Chart.joint,
      jointSpatialMeasure_apply _ _ (measurable_fst hS)]
    apply lintegral_eq_zero_of_ae_eq_zero
    have hout : ∀ᵐ A ∂P.ξ, A ∉ S := by simpa [ae_iff] using hzero
    filter_upwards [hout] with A hA
    have hempty : Prod.mk A ⁻¹' (Prod.fst ⁻¹' S : Set (Sample k m)) = ∅ := by
      ext x
      simp [hA]
    exact hempty ▸ measure_empty
  have h₁ : Measure.QuasiMeasurePreserving Prod.fst P.joint P.ξ :=
    ⟨measurable_fst.aemeasurable, hfst⟩
  have h₂ := h₁.prodMap (Measure.QuasiMeasurePreserving.id (frameLaw k))
  exact h₂.ae h

/-- The truncated output at a matrix with new free columns, averaged over these columns. -/
private theorem fd_inner (P : Chart k m) (hq : q ≤ k) {Cs Ct Br : ℝ} {L : ℕ}
    (hs : ∀ (τ : Measure (Z q m)) [IsFiniteMeasure τ], ∀ i : ℕ, 1 ≤ i →
      ∫⁻ F, freqSquare (τ.map (PA F)) i ∂matrixLaw q m Br ≤
        ENNReal.ofReal (Cs*side i^(q:ℝ)) *
          ∑ l ∈ Finset.range (L+1), freqSquare (τ.map (glueMK m q)) (i+l))
    (ht : ∀ (ρ : Measure (E (m+q))) [IsFiniteMeasure ρ],
      (∑' i, freqSquare ρ i) ≠ ∞ → ρ ≪ volume ∧ ∀ r i : ℕ,
        freqSquare (volume.withDensity (fun x => min (ρ.rnDeriv volume x) r)) i ≤
          ENNReal.ofReal Ct * ∑' l : ℕ,
            ENNReal.ofReal (min 1 ((2:ℝ)^(2*((l:ℝ)-i)))) * freqSquare ρ l)
    (r i : ℕ) (hi : 1 ≤ i) (A : Mat k m) (U : Ortho k)
    (hsum : ∑' j, freqSquare (fd_quot P hq (A, U)) j ≠ ∞) :
    ∫⁻ F, freqSquare ((flagTrunc P hq r (replaceColumns A U F) U).map Prod.fst) i
        ∂matrixLaw q m Br ≤
      ENNReal.ofReal (Cs*side i^(q:ℝ)) * ∑ l ∈ Finset.range (L+1),
        ENNReal.ofReal Ct * ∑' u : ℕ, fd_weight u (i+l) * freqSquare (fd_quot P hq (A, U)) u := by
  have := fd_quot_finite P hq (A, U)
  let D := (volume : Measure (E (m+q))).withDensity
    (fun x => min ((fd_quot P hq (A, U)).rnDeriv volume x) r)
  have hD : IsFiniteMeasure D := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top
      (measure_ne_top (fd_quot P hq (A, U)) univ) ?_)
    exact (lintegral_mono fun y => min_le_left _ _).trans Measure.lintegral_rnDeriv_le
  have hg : Measurable (glueMK m q) := (glueMK m q).continuous.measurable
  have hg' : Measurable (glueMK m q).symm := (glueMK m q).symm.continuous.measurable
  have hback : (D.map (glueMK m q).symm).map (glueMK m q) = D := by
    rw [Measure.map_map hg hg']
    convert Measure.map_id
    funext x
    exact (glueMK m q).apply_symm_apply x
  have hout (F : Mat q m) : (flagTrunc P hq r (replaceColumns A U F) U).map Prod.fst =
      (D.map (glueMK m q).symm).map (PA F) := by
    rw [flagTrunc_output, proj_replaceColumns, freeColumns_replaceColumns]
    rfl
  simp_rw [hout]
  refine (hs (D.map (glueMK m q).symm) i hi).trans ?_
  rw [hback]
  gcongr with l hl
  exact (ht (fd_quot P hq (A, U)) hsum).2 r (i+l)

private theorem fd_measurable_output (P : Chart k m) (hq : q ≤ k)
    (hT : ∀ r, Measurable fun x : Mat k m × Ortho k => flagTrunc P hq r x.1 x.2) (r i : ℕ) :
    Measurable (fun t : Mat k m × Ortho k =>
      freqSquare ((flagTrunc P hq r t.1 t.2).map Prod.fst) i) := by
  refine fd_measurable_square ((Measure.measurable_map Prod.fst measurable_fst).comp (hT r))
    (fun t => ?_) i
  have := flagTrunc_finite P hq r t.1 t.2
  exact inferInstanceAs (IsFiniteMeasure ((flagTrunc P hq r t.1 t.2).map Prod.fst))

/-- The bound on the annuli of positive index, uniform in the truncation height. -/
private theorem fd_energy_high (P : Chart k m) (hm : 1 ≤ m) (hq : q < k) {g B M : ℝ}
    (hqg : (q:ℝ) < g) (hgq : g ≤ (q:ℝ)+1) (hB : 0 < B) (hM : 0 < M)
    (hmass : P.avg univ ≤ ENNReal.ofReal M) (ha : AllScaleBallBound P.avg ((m:ℝ)+g) M)
    (hT : ∀ r, Measurable fun x : Mat k m × Ortho k => flagTrunc P hq.le r x.1 x.2) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ r i : ℕ, 1 ≤ i →
      ∫⁻ A, ∫⁻ U, freqSquare ((flagTrunc P hq.le r A U).map Prod.fst) i ∂frameLaw k
        ∂matrixLaw k m B ≤ K * ENNReal.ofReal (side i ^ g) := by
  obtain ⟨Cr, Br, hCr, hBr, hr⟩ := replace_integral_le k m q hq.le B hB
  obtain ⟨Cs, L, hCs, hs⟩ := shear_average m q hm Br hBr
  obtain ⟨Ct, hCt, ht⟩ := truncate_square (m+q)
  obtain ⟨Cq, hCq, hcq⟩ := fd_quot_integral P hm hq hqg hBr hM hmass ha
  have hmq (u : ℕ) := fd_measurable_square (fd_measurable_quot P hq.le)
    (fd_quot_finite P hq.le) u
  obtain ⟨S, hS, hsum⟩ := fd_sum_integral _ hmq (sub_pos.mpr hqg) (by linarith) hCq hcq
    (ENNReal.ofReal Ct) (L+1)
  have hae := fd_ae_swap (fd_quot_summable P hm hq hqg hBr hM hmass ha)
  refine ⟨ENNReal.ofReal Cr * (ENNReal.ofReal Cs * (((L+1 : ℕ) : ℝ≥0∞) *
    (ENNReal.ofReal Ct * (ENNReal.ofReal Cq * S)))), by finiteness, fun r i hi => ?_⟩
  let H (t : Mat k m × Ortho k) : ℝ≥0∞ := ∑ l ∈ Finset.range (L+1),
    ENNReal.ofReal Ct * ∑' u : ℕ, fd_weight u (i+l) * freqSquare (fd_quot P hq.le t) u
  have hH : Measurable H := by
    unfold H
    fun_prop
  have hfm := fd_measurable_output P hq.le hT r i
  have hbound : ∀ᵐ U ∂frameLaw k,
      ∫⁻ A, freqSquare ((flagTrunc P hq.le r A U).map Prod.fst) i ∂matrixLaw k m B ≤
        ENNReal.ofReal Cr * ∫⁻ A, ENNReal.ofReal (Cs*side i^(q:ℝ)) * H (A, U)
          ∂matrixLaw k m Br := by
    filter_upwards [hae] with U hU
    have hfU : Measurable (fun A : Mat k m => (A, U)) := measurable_prodMk_right
    have hfm' := hfm.comp hfU
    have hstep := hr U _ hfm'
    have hinner : ∀ᵐ A ∂matrixLaw k m Br, ∫⁻ F, freqSquare
        ((flagTrunc P hq.le r (replaceColumns A U F) U).map Prod.fst) i ∂matrixLaw q m Br ≤
          ENNReal.ofReal (Cs*side i^(q:ℝ)) * H (A, U) := by
      filter_upwards [hU] with A hA
      exact fd_inner P hq.le hs ht r i hi A U hA
    exact hstep.trans (mul_le_mul_right (lintegral_mono_ae hinner) _)
  refine (fd_swap_bound (matrixLaw k m B) (matrixLaw k m Br) (frameLaw k) hfm
    (hH.const_mul _) _ hbound).trans ?_
  rw [lintegral_const_mul _ hH]
  refine (mul_le_mul_right (mul_le_mul_right (hsum i) _) _).trans_eq ?_
  have hg : side i ^ g = side i ^ (q:ℝ) * side i ^ (g-q) := by
    rw [← Real.rpow_add (side_pos i)]
    congr 1
    ring
  rw [hg, ENNReal.ofReal_mul (Real.rpow_nonneg (side_pos i).le _), ENNReal.ofReal_mul hCs.le]
  ring

/-- The bound on the lowest annulus. -/
private theorem fd_energy_low (P : Chart k m) (hq : q ≤ k) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ r : ℕ,
      ∫⁻ A, ∫⁻ U, freqSquare ((flagTrunc P hq r A U).map Prod.fst) 0 ∂frameLaw k ∂P.ξ ≤ K := by
  obtain ⟨C, hC, h⟩ := low_square m
  refine ⟨ENNReal.ofReal C * (P.avg univ)^2 * P.ξ univ, by finiteness, fun r => ?_⟩
  have hb (A : Mat k m) (U : Ortho k) :
      freqSquare ((flagTrunc P hq r A U).map Prod.fst) 0 ≤
        ENNReal.ofReal C * (P.avg univ)^2 := by
    have := flagTrunc_finite P hq r A U
    refine (h _).trans ?_
    gcongr
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, flagTrunc,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine ((lintegral_mono fun y => min_le_left _ _).trans Measure.lintegral_rnDeriv_le).trans ?_
    have hf : Measurable (flagMap hq A U) :=
      ((continuous_PA.comp (continuous_const.prodMk continuous_id)).prodMk
        (continuous_proj hq A U).fst).measurable
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ]
  calc
    _ ≤ ∫⁻ _A, ∫⁻ _U, ENNReal.ofReal C * (P.avg univ)^2 ∂frameLaw k ∂P.ξ :=
      lintegral_mono fun A => lintegral_mono fun U => hb A U
    _ = _ := by simp

/-- The bound for the individual output measures. -/
private theorem fd_energy_out (P : Chart k m) {h M : ℝ} (hh : 0 ≤ h) (hM : 0 < M)
    (hb : ∀ᵐ A ∂P.ξ, P.σ A univ ≤ ENNReal.ofReal M)
    (ho : ∀ᵐ A ∂P.ξ, AllScaleBallBound (P.out A) ((m:ℝ)-h) M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ i : ℕ,
      ∫⁻ A, freqSquare (P.out A) i ∂P.ξ ≤ K * ENNReal.ofReal (side i ^ (-h)) := by
  obtain ⟨C, hC, hc⟩ := out_square m h M hh hM
  refine ⟨ENNReal.ofReal C * P.ξ univ, by finiteness, fun i => ?_⟩
  calc
    _ ≤ ∫⁻ _A, ENNReal.ofReal (C*side i^(-h)) ∂P.ξ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hb, ho] with A hA hoA
      refine hc (P.out A) ?_ hoA i
      have hPA : Measurable (PA A) :=
        (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
      change (P.σ A).map (PA A) univ ≤ _
      rwa [Measure.map_apply hPA MeasurableSet.univ, preimage_univ]
    _ = _ := by
      rw [lintegral_const, ENNReal.ofReal_mul hC.le]
      ring

private theorem fd_absorb {K : ℝ≥0∞} (hK : K ≠ ∞) {C x : ℝ} (hC : K.toReal ≤ C) (hx : 0 ≤ x) :
    K * ENNReal.ofReal x ≤ ENNReal.ofReal (C*x) := by
  rw [ENNReal.ofReal_mul (ENNReal.toReal_nonneg.trans hC)]
  gcongr
  exact (ENNReal.ofReal_toReal hK).symm.le.trans (ENNReal.ofReal_le_ofReal hC)

/-- FlagSource holds: the truncated projected densities satisfy the integrated square estimates.
Section 5 of the paper refers for them to the proof of Lemma 3.1 of the companion Packing
dimension and affine sections of zero Hausdorff measure. -/
theorem flag_source : FlagSource := by
  intro k m q P g h B M hm hq hqg hgq hh _ hB hM hK hon hξ ha hb ho
  let M₁ := max M (P.avg univ).toReal
  have hM₁ : 0 < M₁ := hM.trans_le (le_max_left _ _)
  have hmass : P.avg univ ≤ ENNReal.ofReal M₁ :=
    (ENNReal.ofReal_toReal (measure_ne_top P.avg univ)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have ha₁ : AllScaleBallBound P.avg ((m:ℝ)+g) M₁ := by
    intro t ht ht1 x
    exact (ha t ht ht1 x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  obtain ⟨Ct, _, htr⟩ := truncate_square (m+q)
  have hac : ∀ᵐ ω ∂draws P, P.avg.map (flagMap hq.le ω.1.1 ω.2) ≪ volume.prod volume := by
    have hs := fd_quot_summable P hm hq hqg hB hM₁ hmass ha₁
    rw [← hξ] at hs
    filter_upwards [fd_ae_draws hs] with ω hω
    have := fd_quot_finite P hq.le (ω.1.1, ω.2)
    exact flag_absolutelyContinuous P hq.le ω.1.1 ω.2 (htr _ hω).1
  have hT := flagTrunc_truncations P hq.le hK hon hac
  refine ⟨flagTrunc P hq.le, hT, flagTrunc_finite P hq.le, ?_⟩
  obtain ⟨K₀, hK₀, h₀⟩ := fd_energy_low P hq.le
  obtain ⟨K₁, hK₁, h₁⟩ := fd_energy_high P hm hq hqg hgq hB hM₁ hmass ha₁ hT.measurable
  obtain ⟨K₂, hK₂, h₂⟩ := fd_energy_out P hh hM hb ho
  rw [← hξ] at h₁
  have p₀ := ENNReal.toReal_nonneg (a := K₀)
  have p₁ := ENNReal.toReal_nonneg (a := K₁)
  have p₂ := ENNReal.toReal_nonneg (a := K₂)
  refine ⟨K₀.toReal + K₁.toReal + K₂.toReal + 1, by positivity, fun r i => ⟨?_, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hside : side 0 ^ g = 1 := by simp [side]
      refine (h₀ r).trans ?_
      have h := fd_absorb hK₀ (C := K₀.toReal + K₁.toReal + K₂.toReal + 1) (x := side 0 ^ g)
        (by linarith) (Real.rpow_nonneg (side_pos 0).le _)
      simpa only [hside, ENNReal.ofReal_one, mul_one] using h
    · exact (h₁ r i hi).trans (fd_absorb hK₁ (by linarith) (Real.rpow_nonneg (side_pos i).le _))
  · exact (h₂ i).trans (fd_absorb hK₂ (by linarith) (Real.rpow_nonneg (side_pos i).le _))

end NullSections
