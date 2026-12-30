-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.Exhaust
public import NullSections.OneColumn
public import NullSections.FrameAE
public import NullSections.Profiles
public import NullSections.Spatial
public import NullSections.Projection
public import NullSections.Rates
public import NullSections.Dimension
public import NullSections.Tube

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {m l j : ℕ} {h σ D : ℝ}

/-- Theorem 7.1 of the first companion, the paper on singleton sections, in the quotient
coordinates of a chart with l free columns. The last column of the uniform frame is the discarded
direction. Proved from LineInput in LinePrinted.lean, theorem line_projection. -/
def LineProjection : Prop :=
  ∀ (m l : ℕ) (R : Chart l m) (s D B M : ℝ), 1 ≤ m → 3 ≤ l → 0 < s → s ≤ D → 0 < B → 0 < M →
    IsCompact R.K → R.ξ = matrixLaw l m B → (∀ A ∉ matBox l m B, R.σ A = 0) →
    (∀ᵐ A ∂R.ξ, R.σ A R.Kᶜ = 0) → (∀ᵐ A ∂R.ξ, R.σ A univ ≤ ENNReal.ofReal M) →
    (∀ᵐ A ∂R.ξ, AllScaleBallBound (R.σ A) s M) → AllScaleBallBound R.avg D M →
    ∀ᵐ ω ∂draws R, Lower (qRate R ω (l-1)) (min ((m:ℝ)+l-1) (s+((l:ℝ)-2)*((D-s)/l)))

/-- A test of two conditional averages with the same free columns follows from the
corresponding test on every pair of quotient charts with the same law. -/
private theorem cc_fixed {b : ℕ} (Q R : Chart l m) (hb : b < l) {B : ℝ} (hB : 0 < B)
    (hξ : Q.ξ = matrixLaw l m B) (hz : ∀ A ∉ matBox l m B, R.σ A = 0)
    (hQR : ∀ A, R.σ A = 0 → Q.σ A = 0) (T : Set ((ℕ → ℝ) × (ℕ → ℝ))) (hT : MeasurableSet T)
    (h : ∀ Q' R' : Chart b m, ∀ᵐ x ∂Q'.joint, (fun n => Q'.q n x, fun n => R'.q n x) ∈ T)
    (U : Ortho l) :
    ∀ᵐ x ∂Q.joint, (Qcell Q (x,U) b, Qcell R (x,U) b) ∈ T := by
  obtain ⟨D,hD,hsupp⟩ := replace_support R hb.le B hB hz
  have hsQ : ∀ (A : Mat l m) (U : Ortho l), ∀ C ∉ matBox b m D,
      Q.σ (replaceColumns A U C) = 0 := fun A U C hC => hQR _ (hsupp A U C hC)
  have hpair : Measurable (fun ω : Draw l m => (Qcell Q ω b, Qcell R ω b)) :=
    (measurable_fst.comp (measurable_frameMasses Q hb)).prodMk
      (measurable_fst.comp (measurable_frameMasses R hb))
  have hm : MeasurableSet {x : Sample l m | (Qcell Q (x,U) b, Qcell R (x,U) b) ∈ T} :=
    measurable_prodMk_right (hpair hT)
  apply (joint_full_iff Q hξ (fun A hA => hQR A (hz A hA)) hm).2
  apply (replace_ae_iff hb.le U (measurable_fiber_ae Q hm)).1
  refine ae_of_all _ fun A => ?_
  let Q' := quotientChart Q hb.le A U D
  let R' := quotientChart R hb.le A U D
  have hzero : ∀ C ∉ matBox b m D, Q'.σ C = 0 := by
    intro C hC
    change (Q.σ (replaceColumns A U C)).map _ = 0
    rw [hsQ A U C hC,Measure.map_zero]
  have hm' : MeasurableSet {x : Sample b m |
      ((fun n => Q'.q n x, fun n => R'.q n x) : (ℕ → ℝ) × (ℕ → ℝ)) ∈ T} :=
    ((measurable_fst.comp (measurable_chartMasses Q')).prodMk
      (measurable_fst.comp (measurable_chartMasses R'))) hT
  have hr := (joint_full_iff Q' (B := D) rfl hzero hm').1 (h Q' R')
  filter_upwards [hr] with C hC
  have hu : ∀ᵐ y ∂(Q.σ (replaceColumns A U C)).map (proj hb.le A U),
      ((fun n => Q'.q n (C,y), fun n => R'.q n (C,y)) : (ℕ → ℝ) × (ℕ → ℝ)) ∈ T := hC
  filter_upwards [ae_of_ae_map (continuous_proj hb.le A U).measurable.aemeasurable hu] with x hx
  have heq : ((fun n => Q'.q n (C,proj hb.le A U x), fun n => R'.q n (C,proj hb.le A U x)) :
      (ℕ → ℝ) × (ℕ → ℝ)) = (Qcell Q ((replaceColumns A U C,x),U) b,
        Qcell R ((replaceColumns A U C,x),U) b) :=
    Prod.ext (funext fun n => quotientChart_q Q hb A U D C x n (hsQ A U))
      (funext fun n => quotientChart_q R hb A U D C x n (hsupp A U))
  exact heq ▸ hx

/-- Pairs of mass sequences that are positive in the first entry, with the second
entry larger by at most an arbitrarily small power. -/
private def cc_close : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {z | (∀ n, 0 < z.1 n) ∧ ∀ δ : {q : ℚ // 0 < (q : ℝ)}, ∀ᶠ n in atTop,
    side n ^ (δ.val : ℝ) * z.2 n ≤ z.1 n}

private theorem cc_measurable_close : MeasurableSet cc_close := by
  have h1 (n : ℕ) : Measurable (fun z : (ℕ → ℝ) × (ℕ → ℝ) => z.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  have h2 (n : ℕ) : Measurable (fun z : (ℕ → ℝ) × (ℕ → ℝ) => z.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  have heq : cc_close = (⋂ n : ℕ, {z : (ℕ → ℝ) × (ℕ → ℝ) | 0 < z.1 n}) ∩
      ⋂ δ : {q : ℚ // 0 < (q : ℝ)}, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {z : (ℕ → ℝ) × (ℕ → ℝ) | side n ^ (δ.val : ℝ) * z.2 n ≤ z.1 n} := by
    ext z
    simp only [cc_close, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, eventually_atTop]
  rw [heq]
  exact (MeasurableSet.iInter fun n => measurableSet_lt measurable_const (h1 n)).inter
    (MeasurableSet.iInter fun δ => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_const.mul (h2 n)) (h1 n))

private theorem cc_close_ae {b : ℕ} (Q R : Chart b m) :
    ∀ᵐ x ∂Q.joint, ((fun n => Q.q n x, fun n => R.q n x) : (ℕ → ℝ) × (ℕ → ℝ)) ∈ cc_close := by
  have hδ : ∀ δ : {q : ℚ // 0 < (q : ℝ)}, ∀ᵐ x ∂Q.joint, ∀ᶠ n in atTop,
      x ∉ {x | Q.q n x ≤ side n ^ (δ.val : ℝ) * R.q n x} := fun δ =>
    ae_avoid_power_tail δ.property (measure_ne_top R.joint univ)
      (Eventually.of_forall fun n =>
        Q.measure_q_le R n (Real.rpow_nonneg (side_pos n).le (δ.val : ℝ)))
  filter_upwards [Q.q_pos_ae_all, ae_all_iff.mpr hδ] with x hpos hx
  exact ⟨hpos, fun δ => (hx δ).mono fun n hn => (lt_of_not_ge hn).le⟩

/-- A lower exponent for the conditional averages of a restriction also holds
for the original chart. -/
private theorem cc_restore {b : ℕ} (R : Chart l m) (hb : b < l) (hz : Extended R)
    (S : Set (Sample l m)) (hS : MeasurableSet S) (c : ℝ)
    (h : ∀ᵐ ω ∂draws (R.cut S hS), Lower (qRate (R.cut S hS) ω b) c) :
    ∀ᵐ ω ∂draws R, ω.1 ∈ S → Lower (qRate R ω b) c := by
  obtain ⟨B,hB,hξ,hzero⟩ := hz
  have hpair (Q P : Chart l m) : Measurable (fun ω : Draw l m => (Qcell Q ω b, Qcell P ω b)) :=
    (measurable_fst.comp (measurable_frameMasses Q hb)).prodMk
      (measurable_fst.comp (measurable_frameMasses P hb))
  have hclose : ∀ᵐ ω ∂draws (R.cut S hS),
      (Qcell (R.cut S hS) ω b, Qcell R ω b) ∈ cc_close :=
    draws_ae (R.cut S hS) _ (hpair _ _ cc_measurable_close)
      (cc_fixed (R.cut S hS) R hb hB hξ hzero (fun A hA => by
        change (R.σ A).restrict _ = 0
        rw [hA, Measure.restrict_zero]) cc_close cc_measurable_close cc_close_ae)
  have hpos : ∀ᵐ ω ∂draws R, (Qcell R ω b, Qcell R ω b) ∈ cc_close :=
    draws_ae R _ (hpair _ _ cc_measurable_close)
      (cc_fixed R R hb hB hξ hzero (fun _ hA => hA) cc_close cc_measurable_close cc_close_ae)
  have hcut : draws (R.cut S hS) = (draws R).restrict (Prod.fst ⁻¹' S) := by
    have hj : (R.cut S hS).joint = R.joint.restrict S :=
      jointSpatialMeasure_restrictSpatialKernel R.ξ R.σ S hS
    rw [draws, draws, hj, ← Set.prod_univ, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hcut, ae_restrict_iff' (measurable_fst hS)] at h hclose
  filter_upwards [h, hclose, hpos] with ω h1 h2 h3 hω
  have hu := h1 hω
  obtain ⟨hup, hclose⟩ := h2 hω
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn (half_pos hε)
  filter_upwards [hu _ (half_pos hε), hclose ⟨δ, hδ⟩, eventually_gt_atTop 0] with n hn hn' hn0
  change c - ε ≤ rate n (Qcell R ω b n)
  rw [le_rate_iff hn0 (h3.1 n)]
  have hn1 := ((le_rate_iff hn0 (hup n)).1 hn)
  have hs := side_pos n
  have hd := Real.rpow_pos_of_pos hs (δ : ℝ)
  refine le_of_mul_le_mul_left ?_ hd
  refine (hn'.trans hn1).trans ?_
  rw [← Real.rpow_add hs]
  exact Real.rpow_le_rpow_of_exponent_ge hs (side_le_one n) (by linarith)

/-- The estimate for samples starting at a fixed level with a fixed loss. -/
private theorem cc_start (line : LineProjection) (hm : 1 ≤ m) (hl : 3 ≤ l) (hσD : σ ≤ D)
    (hD : (1-2/(l:ℝ))*D+2/(l:ℝ)*σ ≤ (l:ℝ)-1) (R : Chart l m) (hR : SliceLaw R j h)
    (hz : Extended R) {e : ℝ} (he : 0 < e) (heσ : e < σ) (N : ℕ) :
    ∀ᵐ ω ∂draws R, ω.1 ∈ startSet R (σ-e) (D-e) N →
      Lower (qRate R ω (l-1)) ((m:ℝ)+((1-2/(l:ℝ))*D+2/(l:ℝ)*σ)-e) := by
  obtain ⟨B,M,hB,hM,hv,hξ,-⟩ := hR
  obtain ⟨M',-,hc,havg⟩ := startSet_cut hv hB hM (sub_pos.mpr heσ)
    (sub_pos.mpr (heσ.trans_le hσD)) N
  obtain ⟨B',hB',hξ',hz'⟩ := hz
  refine cc_restore R (by omega) ⟨B',hB',hξ',hz'⟩ _ (measurableSet_startSet R (σ-e) (D-e) N) _ ?_
  have hval := hc.valid 0 _ rfl
  have hl0 : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hline := line m l (R.cut _ (measurableSet_startSet R (σ-e) (D-e) N))
    ((m:ℝ)+(σ-e)) ((m:ℝ)+(D-e)) B' M' hm hl (by linarith) (by linarith) hB' hc.pos
    hval.compact hξ' (fun A hA => by
      change (R.σ A).restrict _ = 0
      rw [hz' A hA, Measure.restrict_zero]) hval.onK hval.bounded hval.growth havg
  filter_upwards [hline] with ω hω
  refine hω.mono (le_min (by linarith) (le_of_eq ?_))
  field_simp
  ring

/-- Samples with the two limiting exponents start at some level, for each loss. -/
private theorem cc_mem_start (R : Chart l m) {x : Sample l m} (hq : ∀ n, 0 < R.q n x)
    (hf : ∀ n, 0 < R.f n x) (h1 : Lower (massRate (chartMasses R x).1) ((m:ℝ)+D))
    (h2 : Lower (massRate (chartMasses R x).2.1) ((m:ℝ)+σ)) {e : ℝ} (he : 0 < e) :
    ∃ N, x ∈ startSet R (σ-e) (D-e) N := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1 e he).and ((h2 e he).and (eventually_gt_atTop 0)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨ha, hb, h0⟩ := hN n hn
  rw [← add_sub_assoc, ← add_sub_assoc]
  exact ⟨(le_rate_iff h0 (hq n)).1 ha, (le_rate_iff h0 (hf n)).1 hb⟩

/-- One more projected column on one chart. Lower exponents m + D of the average and m + σ of the
individual measures give the lower exponent m + (1-2/l) D + (2/l) σ of the average over l - 1 free
columns. The proof exhausts the chart by restrictions with ball bounds and compares their
projected masses with those of the full average. -/
theorem chart_column (line : LineProjection) (hm : 1 ≤ m) (hl : 3 ≤ l) (hσ : 0 < σ) (hσD : σ ≤ D)
    (hD : (1-2/(l:ℝ))*D+2/(l:ℝ)*σ ≤ (l:ℝ)-1) (R : Chart l m) (hR : SliceLaw R j h)
    (hz : Extended R) :
    ∀ᵐ ω ∂draws R, Lower (massRate (chartMasses R ω.1).1) ((m:ℝ)+D) →
      Lower (massRate (chartMasses R ω.1).2.1) ((m:ℝ)+σ) →
      Lower (qRate R ω (l-1)) ((m:ℝ)+((1-2/(l:ℝ))*D+2/(l:ℝ)*σ)) := by
  have hstart := ae_all_iff.mpr fun e : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ) < σ} => ae_all_iff.mpr fun N =>
    cc_start line hm hl hσD hD R hR hz e.property.1 e.property.2 N
  filter_upwards [hstart, lift_draw R.q_pos_ae_all, lift_draw R.f_pos_ae_all]
    with ω hω hq hf h1 h2 ε hε
  obtain ⟨e, he, heε⟩ := exists_rat_btwn (lt_min (half_pos hε) hσ)
  obtain ⟨N, hN⟩ := cc_mem_start R hq hf h1 h2 he
  filter_upwards [hω ⟨e, he, heε.trans_le (min_le_right _ _)⟩ N hN _ (half_pos hε)] with n hn
  have := heε.trans_le (min_le_left _ _)
  linarith

end NullSections
