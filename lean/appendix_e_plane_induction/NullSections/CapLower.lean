-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.SphereCap
public import NullSections.Disintegration
public import NullSections.CapGeometry
public import NullSections.ShellSum
public import NullSections.Rates
public import NullSections.Joint
public import NullSections.TailGain
public import NullSections.Horizontal
public import NullSections.Hypotheses
public import NullSections.Tube

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m l j : ℕ} {d s F B M : ℝ} {P : Chart k m}

private theorem cl_side (n : ℕ) : side n = ((2 : ℝ) ^ n)⁻¹ := by
  simp [side, zpow_neg, one_div, inv_pow, Real.rpow_natCast,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem cl_pos (n : ℕ) : 0 < side n := by
  rw [cl_side]
  positivity

private theorem cl_tendsto : Tendsto side atTop (𝓝 0) := by
  have he : side = fun n : ℕ => ((2 : ℝ)⁻¹) ^ n := by
    funext n
    rw [cl_side, inv_pow]
  rw [he]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem cl_count (N : ℕ) (D z : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((n + N + 1 : ℕ) : ℝ) * (D * side n ^ z) ≤
      side n ^ (z - δ) := by
  let q := ((2 : ℝ)⁻¹) ^ δ
  have hq : 0 < q := by
    unfold q
    positivity
  have hq₁ : q < 1 := by
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  have hp (n : ℕ) : side n ^ δ = q ^ n := by
    calc
      side n ^ δ = (((2 : ℝ)⁻¹) ^ n) ^ δ := by rw [cl_side, inv_pow]
      _ = ((2 : ℝ)⁻¹) ^ ((n : ℝ) * δ) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), Real.rpow_natCast]
      _ = q ^ n := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
          Real.rpow_natCast]
  have ht₁ : Tendsto (fun n : ℕ => (n : ℝ) * q ^ n) atTop (𝓝 0) := by
    simpa only [pow_one] using
      tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
        (show |q| < 1 by rw [abs_of_pos hq]; exact hq₁)
  have ht₂ : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁
  have ht : Tendsto
      (fun n : ℕ => ((n : ℝ) * q ^ n + ((N : ℝ) + 1) * q ^ n) * D)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_mul] using
      (ht₁.add (ht₂.const_mul ((N : ℝ) + 1))).mul_const D
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  have hc : ((n + N + 1 : ℕ) : ℝ) * D * side n ^ δ ≤ 1 := by
    calc
      _ = ((n : ℝ) * q ^ n + ((N : ℝ) + 1) * q ^ n) * D := by
        rw [hp]
        push_cast
        ring
      _ ≤ 1 := le_of_lt hn
  have ht' := cl_pos n
  calc
    _ = (((n + N + 1 : ℕ) : ℝ) * D * side n ^ δ) * side n ^ (z - δ) := by
      rw [mul_assoc (((n + N + 1 : ℕ) : ℝ) * D), ← Real.rpow_add ht',
        show δ + (z - δ) = z by ring, mul_assoc]
    _ ≤ side n ^ (z - δ) := mul_le_of_le_one_left (by positivity) hc

private theorem cl_small_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hg : AllScaleBallBound μ s M) (x : X) {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) :
    μ (Metric.closedBall x r) ≤ ENNReal.ofReal (M * r ^ s) := by
  first
  | exact hg r hr hr₁ x
  | exact hg x r hr hr₁
  | exact hg r ⟨hr, hr₁⟩ x
  | exact hg x r ⟨hr, hr₁⟩
  | exact hg r hr hr₁ x r le_rfl hr₁
  | exact hg r hr hr₁ r le_rfl hr₁ x
  | apply hg <;> first | assumption | exact ⟨hr, hr₁⟩ | exact le_rfl

private theorem cl_ball_all {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hs : 0 ≤ s) (hM : 0 < M)
    (hm : μ univ ≤ ENNReal.ofReal M) (hg : AllScaleBallBound μ s M)
    (x : X) {r : ℝ} (hr : 0 < r) :
    μ (Metric.closedBall x r) ≤ ENNReal.ofReal (M * r ^ s) := by
  by_cases hr₁ : r ≤ 1
  · exact cl_small_ball hg x hr hr₁
  · have hr' : 1 ≤ r := le_of_not_ge hr₁
    exact (measure_mono (subset_univ _)).trans
      (hm.trans (ENNReal.ofReal_le_ofReal
        (le_mul_of_one_le_right hM.le (Real.one_le_rpow hr' hs))))

private theorem cl_blend {u : ℝ≥0∞} {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hua : u ≤ ENNReal.ofReal a) (hub : u ≤ ENNReal.ofReal b) :
    u ≤ ENNReal.ofReal (a ^ (1 - t) * b ^ t) := by
  rcases le_total a b with hab | hba
  · refine hua.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      a = a ^ (1 - t) * a ^ t := by
        rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one]
      _ ≤ a ^ (1 - t) * b ^ t :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hab ht) (by positivity)
  · refine hub.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      b = b ^ (1 - t) * b ^ t := by
        rw [← Real.rpow_add hb, sub_add_cancel, Real.rpow_one]
      _ ≤ a ^ (1 - t) * b ^ t :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hb.le hba (sub_nonneg.mpr ht₁)) (by positivity)

private def clRegion (A : Mat k m) (x : Z k m) (W : ℝ) (n i : ℕ) : Set (Z k m) :=
  Metric.closedBall x (side n * (2 : ℝ) ^ i) ∩
    PA A ⁻¹' Metric.closedBall (PA A x) (W * side n)

private def clEstimate (μ : Measure (Z k m)) (A : Mat k m) (z q : ℝ) : Prop :=
  ∀ W : ℝ, 0 < W → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (x : Z k m) (i : ℕ), μ (clRegion A x W n i) ≤
      ENNReal.ofReal (C * side n ^ z * ((2 : ℝ) ^ i) ^ q)

private theorem cl_meas_pa (A : Mat k m) : Measurable (PA A) :=
  (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable

private theorem cl_region_meas (A : Mat k m) (x : Z k m) (W : ℝ) (n i : ℕ) :
    MeasurableSet (clRegion A x W n i) := by
  unfold clRegion
  exact Metric.isClosed_closedBall.measurableSet.inter
    (cl_meas_pa A Metric.isClosed_closedBall.measurableSet)

private theorem cl_spatial (A : Mat k m) {μ : Measure (Z k m)}
    (hs : 0 ≤ s) (hM : 0 < M) (hm : μ univ ≤ ENNReal.ofReal M)
    (hg : AllScaleBallBound μ s M) :
    clEstimate μ A s s := by
  intro W _
  refine ⟨M, hM, Eventually.of_forall ?_⟩
  intro n x i
  have hn := cl_pos n
  have hb := cl_ball_all hs hM hm hg x
    (show 0 < side n * (2 : ℝ) ^ i by positivity)
  rw [Real.mul_rpow hn.le (by positivity), ← mul_assoc] at hb
  exact (measure_mono inter_subset_left).trans hb

private theorem cl_horizontal (A : Mat k m) {μ : Measure (Z k m)}
    [IsFiniteMeasure μ] (hs : 0 ≤ s) (hM : 0 < M)
    (hm : μ univ ≤ ENNReal.ofReal M) (hg : AllScaleBallBound μ s M) :
    clEstimate μ A s (k : ℝ) := by
  intro W hW
  obtain ⟨C, hC, hc⟩ := horizontal_cover A μ hs hM hm hg W hW
  refine ⟨C, hC, Eventually.of_forall ?_⟩
  intro n x i
  rw [Real.rpow_natCast, ← pow_mul]
  refine (measure_mono ?_).trans (hc x n i)
  intro y hy
  exact ⟨Metric.mem_closedBall.mp hy.1, Metric.mem_closedBall.mp hy.2⟩

private theorem cl_interpolate {A : Mat k m} {q t : ℝ}
    (hM : 0 < M) (hout : AllScaleBallBound (P.out A) F M)
    (hb : clEstimate (P.σ A) A s q) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    clEstimate (P.σ A) A (F * (1 - t) + s * t) (q * t) := by
  intro W hW
  obtain ⟨C, hC, hc⟩ := hb W hW
  let D := M * W ^ F
  have hD : 0 < D := by
    unfold D
    positivity
  refine ⟨D ^ (1 - t) * C ^ t, by positivity, ?_⟩
  have hlim : Tendsto (fun n => W * side n) atTop (𝓝 0) := by
    simpa only [mul_zero] using cl_tendsto.const_mul W
  filter_upwards [hc, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with n hn hr
  intro x i
  have hsn := cl_pos n
  have ha : P.σ A (clRegion A x W n i) ≤ ENNReal.ofReal (D * side n ^ F) := by
    have ho := cl_small_ball hout (PA A x)
      (show 0 < W * side n by positivity) (le_of_lt hr)
    change ((P.σ A).map (PA A)) (Metric.closedBall (PA A x) (W * side n)) ≤
      ENNReal.ofReal (M * (W * side n) ^ F) at ho
    rw [Measure.map_apply (cl_meas_pa A) Metric.isClosed_closedBall.measurableSet,
      Real.mul_rpow hW.le hsn.le, ← mul_assoc] at ho
    exact (measure_mono inter_subset_right).trans ho
  have hmix := cl_blend
    (show 0 < D * side n ^ F by positivity)
    (show 0 < C * side n ^ s * ((2 : ℝ) ^ i) ^ q by positivity)
    ht ht₁ ha (hn x i)
  refine hmix.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Real.mul_rpow hD.le (by positivity),
    Real.mul_rpow (by positivity : 0 ≤ C * side n ^ s) (by positivity),
    Real.mul_rpow hC.le (by positivity),
    ← Real.rpow_mul hsn.le, ← Real.rpow_mul hsn.le,
    ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ) ^ i),
    Real.rpow_add hsn]
  ring

private theorem cl_term {z q C K : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hq : q ≤ (l : ℝ)) (n i : ℕ) :
    K * side i ^ l * (C * side n ^ z * ((2 : ℝ) ^ i) ^ q) ≤
      K * C * side n ^ z := by
  have hi := cl_pos i
  have hn := cl_pos n
  have hbase : 1 ≤ (2 : ℝ) ^ i :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpow : ((2 : ℝ) ^ i) ^ q ≤ ((2 : ℝ) ^ i) ^ l := by
    calc
      _ ≤ ((2 : ℝ) ^ i) ^ (l : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase hq
      _ = ((2 : ℝ) ^ i) ^ l := Real.rpow_natCast _ _
  calc
    _ ≤ K * side i ^ l * (C * side n ^ z * ((2 : ℝ) ^ i) ^ l) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = K * C * side n ^ z := by
      rw [cl_side i, inv_pow]
      have hne : ((2 : ℝ) ^ i) ^ l ≠ 0 := by positivity
      field_simp
      <;> ring

private theorem cl_cell_event (hl : l ≤ k) (A : Mat k m) (x : Z k m) (n : ℕ) :
    MeasurableSet {p : Ortho k × Z k m | p.2 ∈ cellPre hl ((A, x), p.1) n} := by
  have hg : Measurable
      (fun p : Ortho k × Z k m => (((A, x), p.1), p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact hg (measurableSet_cellPre hl n)

private theorem cl_shell_sum (P : Chart k m) (A : Mat k m) (x : Z k m)
    (hlk : l < k) {W K C z q : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hq : q ≤ (l : ℝ))
    (hout : ∀ (x y : Z k m) (n : ℕ) (U : Ortho k),
      y ∈ cellPre hlk.le ((A, x), U) n →
      dist (PA A y) (PA A x) ≤ W * side n)
    (hcap : ∀ (x y : Z k m) (n i : ℕ),
      (i = 0 ∨ side n * (2 : ℝ) ^ (i - 1) < dist y x) →
      frameLaw k {U | y ∈ cellPre hlk.le ((A, x), U) n} ≤
        ENNReal.ofReal (K * side i ^ l))
    (hon : P.σ A P.Kᶜ = 0) (N n : ℕ)
    (hN : ∀ y ∈ P.K, dist y x ≤ (2 : ℝ) ^ N)
    (hb : ∀ (x : Z k m) (i : ℕ), P.σ A (clRegion A x W n i) ≤
      ENNReal.ofReal (C * side n ^ z * ((2 : ℝ) ^ i) ^ q)) :
    (∫⁻ U, ENNReal.ofReal (Fcell P ((A, x), U) l n) ∂frameLaw k) ≤
      ENNReal.ofReal (((n + N + 1 : ℕ) : ℝ) * (K * C * side n ^ z)) := by
  let E := {p : Ortho k × Z k m | p.2 ∈ cellPre hlk.le ((A, x), p.1) n}
  let S : ℕ → Set (Z k m) := fun i =>
    clRegion A x W n i ∩ {y | i = 0 ∨ side n * (2 : ℝ) ^ (i - 1) < dist y x}
  let w : ℕ → ℝ := fun i => K * side i ^ l
  let v : ℕ → ℝ := fun i => C * side n ^ z * ((2 : ℝ) ^ i) ^ q
  have hE : MeasurableSet E := cl_cell_event hlk.le A x n
  have hS : ∀ i ∈ Finset.range (n + N + 1), MeasurableSet (S i) := by
    intro i _
    have hr := cl_region_meas A x W n i
    by_cases hi : i = 0
    · simpa [S, hi] using hr
    · simp only [S, hi, false_or]
      exact hr.inter (measurableSet_lt measurable_const
        (measurable_id.dist measurable_const))
  have hw : ∀ i ∈ Finset.range (n + N + 1), 0 ≤ w i := by
    intro i _
    have hi := cl_pos i
    dsimp [w]
    positivity
  have hv : ∀ i ∈ Finset.range (n + N + 1), 0 ≤ v i := by
    intro i _
    have hn := cl_pos n
    dsimp [v]
    positivity
  have hμ : ∀ i ∈ Finset.range (n + N + 1),
      P.σ A (S i) ≤ ENNReal.ofReal (v i) := by
    intro i _
    exact (measure_mono inter_subset_left).trans (hb x i)
  have hν : ∀ i ∈ Finset.range (n + N + 1), ∀ y ∈ S i,
      frameLaw k {U | (U, y) ∈ E} ≤ ENNReal.ofReal (w i) := by
    intro i _ y hy
    exact hcap x y n i hy.2
  have hcover : ∀ᵐ y ∂P.σ A, ∀ U, (U, y) ∈ E →
      ∃ i ∈ Finset.range (n + N + 1), y ∈ S i := by
    have hmem : ∀ᵐ y ∂P.σ A, y ∈ P.K := by
      rw [ae_iff]
      exact hon
    filter_upwards [hmem] with y hy
    intro U hU
    obtain ⟨i, hi, hir, hil⟩ := shell_index dist_nonneg (hN y hy) n
    refine ⟨i, hi, ⟨?_, ?_⟩, hil⟩
    · exact Metric.mem_closedBall.mpr hir
    · exact Metric.mem_closedBall.mpr (hout x y n U hU)
  have heq : (fun U => ENNReal.ofReal (Fcell P ((A, x), U) l n)) =
      (fun U => P.σ A {y | (U, y) ∈ E}) := by
    funext U
    rw [Fcell, dif_pos hlk]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [heq]
  refine (shell_sum (frameLaw k) (P.σ A) E (n + N + 1) S w v
    hE hS hw hv hμ hν hcover).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ ∑ _i ∈ Finset.range (n + N + 1), K * C * side n ^ z := by
      apply Finset.sum_le_sum
      intro i _
      exact cl_term hC hK hq n i
    _ = ((n + N + 1 : ℕ) : ℝ) * (K * C * side n ^ z) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem cl_sample_mean (P : Chart k m) (A : Mat k m) (x : Z k m)
    {z q : ℝ} (hl : 1 ≤ l) (hlk : l < k) (hq : q ≤ (l : ℝ))
    (hcompact : IsCompact P.K) (hon : P.σ A P.Kᶜ = 0)
    (hb : clEstimate (P.σ A) A z q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫⁻ U, ENNReal.ofReal (Fcell P ((A, x), U) l n) ∂frameLaw k) ≤
        ENNReal.ofReal (side n ^ (z - ε)) := by
  obtain ⟨W, K, hW, hK, hout, hcap⟩ :=
    cap_geometry hlk (sphere_cap k l hl hlk.le) A
  obtain ⟨C, hC, hc⟩ := hb W hW
  obtain ⟨R, hR⟩ := hcompact.isBounded.subset_closedBall x
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
  have hdist : ∀ y ∈ P.K, dist y x ≤ (2 : ℝ) ^ N := by
    intro y hy
    exact (Metric.mem_closedBall.mp (hR hy)).trans hN.le
  intro ε hε
  filter_upwards [hc, cl_count N (K * C) z hε] with n hn hcount
  exact (cl_shell_sum P A x hlk hK hC hq hout hcap hon N n hdist hn).trans
    (ENNReal.ofReal_le_ofReal hcount)

private theorem cl_ae_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {p : X × Y → Prop}
    (hp : MeasurableSet {v | p v})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p (x, y)) :
    ∀ᵐ v ∂μ.prod ν, p v := by
  rw [ae_iff, Measure.prod_apply (show MeasurableSet {v | ¬p v} from hp.compl)]
  calc
    _ = ∫⁻ _x, (0 : ℝ≥0∞) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [h] with x hx
      exact ae_iff.mp hx
    _ = 0 := by simp

private theorem cl_lift {p : Mat k m → Prop} (h : ∀ᵐ A ∂P.ξ, p A) :
    (∀ᵐ x ∂P.joint, p x.1) ∧ (∀ᵐ ω ∂draws P, p ω.1.1) := by
  let T := toMeasurable P.ξ {A | ¬p A}
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hnull : P.ξ T = 0 := by
    unfold T
    rw [measure_toMeasurable]
    exact ae_iff.mp h
  have hA : ∀ᵐ A ∂P.ξ, A ∈ Tᶜ := by
    rw [ae_iff]
    simpa only [mem_compl_iff, not_not, setOf_mem_eq] using hnull
  have hx : ∀ᵐ x ∂P.joint, x.1 ∈ Tᶜ := by
    apply (joint_ae_iff P (f := fun x => x.1 ∈ Tᶜ)
      (measurable_fst hT.compl)).2
    filter_upwards [hA] with A ha
    exact Eventually.of_forall fun _ => ha
  have hω : ∀ᵐ ω ∂draws P, ω.1.1 ∈ Tᶜ := by
    apply cl_ae_prod (μ := P.joint) (ν := frameLaw k)
      (p := fun ω => ω.1.1 ∈ Tᶜ)
      (measurable_fst (measurable_fst hT.compl))
    filter_upwards [hx] with x hx'
    exact Eventually.of_forall fun _ => hx'
  have hgood : ∀ A ∈ Tᶜ, p A := by
    intro A ha
    by_contra hbad
    exact ha (subset_toMeasurable P.ξ {A | ¬p A} hbad)
  exact ⟨hx.mono fun x hx' => hgood x.1 hx',
    hω.mono fun ω hω' => hgood ω.1.1 hω'⟩

private theorem cl_markov {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Measurable f) {a b : ℝ} (ha : 0 < a)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (a * b)) :
    μ {x | a < f x} ≤ ENNReal.ofReal b := by
  let S := {x | a < f x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  have hm : ENNReal.ofReal a * μ S ≤ ENNReal.ofReal a * ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_mul ha.le]
    calc
      _ = ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal a) x ∂μ := by
        rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
        · rw [Set.indicator_of_notMem hx]
          exact bot_le
      _ ≤ _ := h
  have ha₀ : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hm' := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (ENNReal.ofReal a)⁻¹ from bot_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel ha₀ ENNReal.ofReal_ne_top,
    one_mul, S] using hm'

private theorem cl_positive (P : Chart k m) (hlk : l ≤ k) :
    ∀ᵐ ω ∂draws P, ∀ n : ℕ, 0 < Fcell P ω l n := by
  first
  | exact Fcell_pos_ae_all P hlk
  | exact Fcell_pos_ae_all P l
  | exact Fcell_pos_ae_all P l hlk
  | exact (Fcell_pos_ae_all P).mono fun _ h => h l
  | exact (Fcell_pos_ae_all P).mono fun _ h => h l hlk
  | exact ae_all_iff.mpr fun n => Fcell_pos_ae_all P hlk n
  | exact ae_all_iff.mpr fun n => Fcell_pos_ae_all P l n
  | exact ae_all_iff.mpr fun n => Fcell_pos_ae_all P l hlk n

private theorem cl_event_meas (P : Chart k m) (hlk : l < k) (z : ℝ) :
    MeasurableSet {ω : Draw k m | ∀ᶠ n : ℕ in atTop,
      Fcell P ω l n ≤ side n ^ z} := by
  have he : {ω : Draw k m | ∀ᶠ n : ℕ in atTop, Fcell P ω l n ≤ side n ^ z} =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {ω : Draw k m | Fcell P ω l n ≤ side n ^ z} := by
    ext ω
    simp only [mem_setOf_eq, eventually_atTop, mem_iUnion, mem_iInter]
  rw [he]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_Fcell P hlk n) measurable_const

private theorem cl_lower_of_mean (P : Chart k m) (hlk : l < k) (z : ℝ)
    (hmean : ∀ᵐ x ∂P.joint, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫⁻ U, ENNReal.ofReal (Fcell P (x, U) l n) ∂frameLaw k) ≤
        ENNReal.ofReal (side n ^ (z - ε))) :
    ∀ᵐ ω ∂draws P, Lower (fRate P ω l) z := by
  have hfixed (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂draws P, ∀ᶠ n : ℕ in atTop, z - ε ≤ fRate P ω l n := by
    have hpow : ∀ᵐ ω ∂draws P, ∀ᶠ n : ℕ in atTop,
        Fcell P ω l n ≤ side n ^ (z - ε) := by
      apply cl_ae_prod (μ := P.joint) (ν := frameLaw k)
        (p := fun ω => ∀ᶠ n : ℕ in atTop, Fcell P ω l n ≤ side n ^ (z - ε))
        (cl_event_meas P hlk (z - ε))
      filter_upwards [hmean] with x hx
      let E : ℕ → Set (Ortho k) := fun n =>
        {U | side n ^ (z - ε) < Fcell P (x, U) l n}
      have hbc : ∀ᵐ U ∂frameLaw k, ∀ᶠ n : ℕ in atTop, U ∉ E n := by
        apply ae_avoid_power_tail (c := ε / 2) (C := 1)
          (by positivity) ENNReal.one_ne_top
        filter_upwards [hx (ε / 2) (by positivity)] with n hn
        rw [mul_one]
        have hmeas : Measurable (fun U : Ortho k => Fcell P (x, U) l n) :=
          (measurable_Fcell P hlk n).comp measurable_prodMk_left
        have hsn := cl_pos n
        refine cl_markov (frameLaw k) hmeas
          (show 0 < side n ^ (z - ε) by positivity) ?_
        rw [← Real.rpow_add hsn, show z - ε + ε / 2 = z - ε / 2 by ring]
        exact hn
      filter_upwards [hbc] with U hU
      filter_upwards [hU] with n hn
      exact le_of_not_gt hn
    filter_upwards [hpow, cl_positive P hlk.le] with ω hω hpos
    filter_upwards [hω, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
    exact (le_rate_iff hn₀ (hpos n)).mpr hn
  have hall : ∀ᵐ ω ∂draws P, ∀ r : ℕ, ∀ᶠ n : ℕ in atTop,
      z - 1 / ((r : ℝ) + 1) ≤ fRate P ω l n := by
    rw [ae_all_iff]
    intro r
    exact hfixed _ (by positivity)
  filter_upwards [hall] with ω hω
  intro ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω r] with n hn
  exact (sub_le_sub_left hr.le z).trans hn

private theorem cl_project {z q : ℝ} (hl : 1 ≤ l) (hlk : l < k)
    (hq : q ≤ (l : ℝ)) (hcompact : IsCompact P.K)
    (hon : ∀ᵐ A ∂P.ξ, P.σ A P.Kᶜ = 0)
    (hb : ∀ᵐ A ∂P.ξ, clEstimate (P.σ A) A z q) :
    ∀ᵐ ω ∂draws P, Lower (fRate P ω l) z := by
  apply cl_lower_of_mean P hlk z
  filter_upwards [(cl_lift (P := P) (hon.and hb)).1] with x hx
  exact cl_sample_mean P x.1 x.2 hl hlk hq hcompact hx.1 hx.2

private theorem cl_full (hs : 0 ≤ s) (hM : 0 < M)
    (hm : ∀ᵐ A ∂P.ξ, P.σ A univ ≤ ENNReal.ofReal M)
    (hg : ∀ᵐ A ∂P.ξ, AllScaleBallBound (P.σ A) s M) :
    ∀ᵐ ω ∂draws P, Lower (fRate P ω k) s := by
  let D := Real.sqrt (max k m) + 1
  have hD : 0 < D := by
    unfold D
    positivity
  filter_upwards [(cl_lift (P := P) (hm.and hg)).2,
    cl_positive P (le_refl k)] with ω hω hpos
  intro ε hε
  filter_upwards [cl_count 0 (M * D ^ s) s hε, eventually_gt_atTop (0 : ℕ)]
    with n hn hn₀
  have hsn := cl_pos n
  have hsub : spatialCube n (spatialCell n ω.1.2) ⊆
      Metric.closedBall ω.1.2 (D * side n) := by
    intro y hy
    apply Metric.mem_closedBall.mpr
    have hd := spatialCube_dist_le hy
      (show ω.1.2 ∈ spatialCube n (spatialCell n ω.1.2) from rfl)
    have he : (2 : ℝ) ^ (-(n : ℤ)) = side n := by
      rw [cl_side, zpow_neg, zpow_natCast]
    rw [he] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (show Real.sqrt (max k m) ≤ D by unfold D; linarith) hsn.le)
  have hb := cl_ball_all hs hM hω.1 hω.2 ω.1.2
    (show 0 < D * side n by positivity)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hsub).trans hb)
  rw [ENNReal.toReal_ofReal (by positivity), Real.mul_rpow hD.le hsn.le,
    ← mul_assoc] at hreal
  apply (le_rate_iff hn₀ (hpos n)).mpr
  rw [Fcell, dif_neg (lt_irrefl k)]
  refine hreal.trans (le_trans ?_ hn)
  exact le_mul_of_one_le_left (by positivity) (by
    exact_mod_cast (show 1 ≤ n + 0 + 1 by omega))

/-- Lemma 3.1. The projected individual measure has lower exponent S(l) = B + (1-d/k) l at almost
every draw, for every number 1 ≤ l ≤ k of retained coordinates. Here B = m + 2d - k, so S(l) = m +
ind k l d. -/
theorem cap_lower (hm : 1 ≤ m) (hd : 0 ≤ d) (family : Family P j d) (hl : 1 ≤ l) (hlk : l ≤ k) :
    ∀ᵐ ω ∂draws P, Lower (fRate P ω l) ((m:ℝ)+ind k l d) := by
  obtain ⟨B₀, M₀, s₀, _, hM₀, hs₀, _, hv, _, _, _, hout⟩ := family.chart
  have hs : 0 ≤ (m : ℝ) + d := add_nonneg (Nat.cast_nonneg _) hd
  have hg : ∀ᵐ A ∂P.ξ, AllScaleBallBound (P.σ A) ((m : ℝ) + d) M₀ := by
    filter_upwards [hv.growth] with A hA
    exact AllScaleBallBound.mono_exp hM₀.le hs₀.le hA
  have hk : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  rcases lt_or_eq_of_le hlk with hlt | he
  · let t := (l : ℝ) / k
    have ht : 0 ≤ t := by
      unfold t
      positivity
    have ht₁ : t ≤ 1 := by
      apply (div_le_iff₀ hk).mpr
      rw [one_mul]
      exact_mod_cast hlk
    have hq : (k : ℝ) * t ≤ (l : ℝ) := by
      unfold t
      exact le_of_eq (by field_simp)
    have hz : (m : ℝ) + ind k l d =
        ((m : ℝ) - loss k d) * (1 - t) + ((m : ℝ) + d) * t := by
      unfold ind loss t
      field_simp
      <;> ring
    rw [hz]
    apply cl_project hl hlt hq hv.compact hv.onK
    filter_upwards [hv.bounded, hg, hout] with A hA hgA hoA
    exact cl_interpolate hM₀ hoA
      (cl_horizontal A hs hM₀ hA hgA) ht ht₁
  · subst l
    have he' : ind k k d = d := by
      unfold ind loss
      field_simp
      <;> ring
    rw [he']
    exact cl_full hs hM₀ hv.bounded hg

/-- The exponent (3.2), from the individual exponent s and the output exponent F alone, for 0 < F
< s and 1 ≤ l < s with l < k. -/
theorem whole_lower (hs : 0 < s) (hB : 0 < B) (hM : 0 < M) (hv : P.Valid j s B M)
    (hout : ∀ᵐ A ∂P.ξ, AllScaleBallBound (P.out A) F M) (hF : 0 < F) (hFs : F < s)
    (hl : 1 ≤ l) (hlk : l < k) (hls : (l:ℝ) < s) :
    ∀ᵐ ω ∂draws P, Lower (fRate P ω l) (l+(1-(l:ℝ)/s)*F) := by
  let t := (l : ℝ) / s
  have ht : 0 ≤ t := by
    unfold t
    positivity
  have ht₁ : t ≤ 1 := by
    apply (div_le_iff₀ hs).mpr
    rw [one_mul]
    exact hls.le
  have he : s * t = (l : ℝ) := by
    unfold t
    field_simp
  have hz : (l : ℝ) + (1 - (l : ℝ) / s) * F = F * (1 - t) + s * t := by
    rw [he]
    unfold t
    ring
  rw [hz]
  apply cl_project hl hlk he.le hv.compact hv.onK
  filter_upwards [hv.bounded, hv.growth, hout] with A hA hgA hoA
  exact cl_interpolate hM hoA (cl_spatial A hs.le hM hA hgA) ht ht₁

/-- An individual exponent s below the number l < k of retained coordinates is preserved by the
projection. -/
theorem energy_lower (hs : 0 < s) (hB : 0 < B) (hM : 0 < M) (hv : P.Valid j s B M)
    (hl : 1 ≤ l) (hlk : l < k) (hls : s < (l:ℝ)) :
    ∀ᵐ ω ∂draws P, Lower (fRate P ω l) s := by
  apply cl_project hl hlk hls.le hv.compact hv.onK
  filter_upwards [hv.bounded, hv.growth] with A hA hgA
  exact cl_spatial A hs.le hM hA hgA

end NullSections
