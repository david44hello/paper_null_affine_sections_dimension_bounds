-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GraphBands
public import NullSections.SlopeSphere
public import NullSections.LineReproduction
public import NullSections.LineEnergy
public import NullSections.LineSupport

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.PowerMoment

/-! ### Power moments of graph-line projections

We keep the full cylinder moment of order `m + 1` through reproduction.
The amplitude and energy bounds together cost `K ^ m`. Covering the
central part of each line costs another `K ^ (m + 1)` in the moment.
The spatial tail only needs the total mass of the parameter space.
-/

open FlagShear.Plan

universe u

variable {m : ℕ}

/-! ### From directions on the sphere to slopes in the unit box -/

private theorem box_mass (m : ℕ) : matrixLaw 1 m 1 univ = ENNReal.ofReal (2 ^ m) := by
  rw [FlagShear.matrixLaw_univ, mul_one, mul_one, ENNReal.ofReal_pow (by norm_num)]

private def slopeCost (m : ℕ) : ℝ := (2 * Real.sqrt (m + 1 : ℝ)) ^ (m + 1)

private theorem slopeCost_pos (m : ℕ) : 0 < slopeCost m := by
  unfold slopeCost
  positivity

private theorem cylinder_slope_moment {f : E (m + 1) → ℝ≥0∞}
    (hf : Measurable f) (t : ℝ) :
    (∫⁻ v, Tube.maximal (Tube.cylinder t) f (slopeDir v) ^ (m + 1) ∂matrixLaw 1 m 1) ≤
      ENNReal.ofReal (slopeCost m) * Tube.moment (Tube.cylinder t) f := by
  have hm : Measurable (Tube.maximal (Tube.cylinder t) f) :=
    Tube.measurable_maximal (F := fun _ : Tube.Direction (m + 1) ↦ f)
      (Tube.isOpen_cylinder t) measurable_id (hf.comp measurable_snd)
  rw [← lintegral_map (hm.pow_const (m + 1)) measurable_slopeDir]
  refine (lintegral_mono' (matrixLaw_map_slopeDir_le_surface m) le_rfl).trans_eq ?_
  rw [lintegral_smul_measure]
  rfl

private theorem cylinder_cost (hm : 1 ≤ m)
    {S A B K M t : ℝ} (hS : 0 < S) (hA : 0 < A) (hB : 0 < B)
    (hK : 1 ≤ K) (hM : 1 ≤ M) (ht : 0 < t) (r ε : ℝ) :
    S * (A * (B * (K * M)) ^ (m + 1 - 2) * t ^ (-ε)) * (K * t ^ r) ≤
      S * A * B ^ (m + 1 - 2) * K ^ m * (M * t ^ ((r - ε) / (m + 1 : ℝ))) ^ (m + 1) := by
  have hk := zero_lt_one.trans_le hK
  have hM' := zero_lt_one.trans_le hM
  have hpow : (K * M) ^ (m + 1 - 2) * K ≤ K ^ m * M ^ (m + 1) := by
    rw [mul_pow, mul_right_comm, ← pow_succ, show m + 1 - 2 + 1 = m by omega]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by omega)) (by positivity)
  rw [mul_pow M, ← Real.rpow_mul_natCast ht.le, Nat.cast_add, Nat.cast_one,
    div_mul_cancel₀ _ (by positivity), sub_eq_add_neg r ε, Real.rpow_add ht, mul_pow B]
  calc
    _ = S * A * B ^ (m + 1 - 2) * (((K * M) ^ (m + 1 - 2) * K) * (t ^ r * t ^ (-ε))) := by
      ring
    _ ≤ S * A * B ^ (m + 1 - 2) * ((K ^ m * M ^ (m + 1)) * (t ^ r * t ^ (-ε))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity))
        (by positivity)
    _ = _ := by ring

/-- Integrate the cylinder estimate section by section. No joint
measurability of the parameterized lift is required. -/
private theorem cylinder_power (wave : Tube.WaveKakeya (m + 1)) (hm : 1 ≤ m)
    {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type u} [MeasurableSpace Y] (μ : Measure Y),
      ∀ (K M t r : ℝ), 1 ≤ K → 1 ≤ M → 0 < t → t ≤ 1 →
      ∀ F : Y → E (m + 1) → ℝ≥0∞, (∀ᵐ a ∂μ, Measurable (F a)) →
        (∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal (B * (K * M))) →
        (∫⁻ a, ∫⁻ x, F a x ^ 2 ∂volume ∂μ) ≤ ENNReal.ofReal (K * t ^ r) →
        (∫⁻ a, ∫⁻ v, Tube.maximal (Tube.cylinder t) (F a) (slopeDir v) ^ (m + 1)
            ∂matrixLaw 1 m 1 ∂μ) ≤
          ENNReal.ofReal (C * K ^ m * (M * t ^ ((r - ε) / (m + 1 : ℝ))) ^ (m + 1)) := by
  have hp : 2 ≤ m + 1 := by omega
  obtain ⟨A, hA, h⟩ := wave.energy_moment hp hε
  have hS := slopeCost_pos m
  refine ⟨slopeCost m * A * B ^ (m + 1 - 2), by positivity, ?_⟩
  intro Y _ μ K M t r hK hM ht ht' F hf hb he
  have hk := zero_lt_one.trans_le hK
  have hm' := zero_lt_one.trans_le hM
  let L := A * (B * (K * M)) ^ (m + 1 - 2) * t ^ (-ε)
  have hL : 0 < L := by unfold L; positivity
  calc
    _ ≤ ENNReal.ofReal (slopeCost m * L) * ∫⁻ a, ∫⁻ x, F a x ^ 2 ∂volume ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [hb, hf] with a ha hfa
      refine (cylinder_slope_moment hfa t).trans ?_
      rw [ENNReal.ofReal_mul hS.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (h t (B * (K * M)) ht ht' (by positivity) (F a) hfa ha) bot_le
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left he bot_le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact cylinder_cost hm hS hA hB hK hM ht r ε

/-! ### The band and its spatial tail -/

/-- A graph band is controlled by the full line integral supremum at its slope. -/
private theorem bandSize_le_lineMaximal (ν : Measure (E m × E 1)) [IsFiniteMeasure ν]
    {v : Mat 1 m} (hv : v ∈ matBox 1 m 1) (n : ℕ) :
    ENNReal.ofReal (bandSize (ν.map (FlagShear.project v)) n) ≤
      Tube.lineMaximal (fun x ↦ ‖LineKernel.lift ν n x‖ₑ) (slopeDir v) := by
  refine ENNReal.ofReal_toReal_le.trans (iSup_le fun i ↦ ?_)
  let x := TopologicalSpace.denseSeq (E m) i
  refine (ENNReal.ofReal_le_ofReal (LineLift.abs_dyadicBands_project_le ν hv n x)).trans ?_
  rw [ofReal_integral_norm_eq_lintegral_eNorm (LineLift.integrable_band_line ν v n x)]
  have h := slope_lintegral_le_lineMaximal v x (g := fun y ↦ ‖LineKernel.lift ν n y‖ₑ)
    (LineKernel.continuous_lift ν n).measurable.eNorm
  simpa only [LineKernel.lift, flagCoords, ContinuousLinearEquiv.symm_apply_apply,
    Prod.swap_swap] using h

private theorem finite_of_mass {ν : Measure (E m × E 1)} {K : ℝ}
    (hν : ν univ ≤ ENNReal.ofReal K) : IsFiniteMeasure ν :=
  ⟨lt_of_le_of_lt hν ENNReal.ofReal_lt_top⟩

/-- The length of the central part of each line costs one power of K.
The decay order is fixed before choosing K and the input measure. -/
private theorem band_estimates (m : ℕ) (β : ℝ) :
    ∃ B L : ℝ, 0 < B ∧ 0 < L ∧ ∀ (K M : ℝ) (n : ℕ), 1 ≤ K → 1 ≤ M → 1 ≤ n →
      ∀ ν : Measure (E m × E 1), ν ≤ ENNReal.ofReal (K * M) • volume →
        ν univ ≤ ENNReal.ofReal K → (∀ᵐ p ∂ν, ‖flagCoords p‖ ≤ K) →
        (∀ x, ‖LineKernel.lift ν n x‖ₑ ≤ ENNReal.ofReal (B * (K * M))) ∧
        ∀ v ∈ matBox 1 m 1, ENNReal.ofReal (bandSize (ν.map (FlagShear.project v)) n) ≤
          ENNReal.ofReal (L * K) *
            Tube.maximal (Tube.cylinder (side n)) (fun x ↦ ‖LineKernel.lift ν n x‖ₑ) (slopeDir v) +
          ENNReal.ofReal (B * Real.pi * (K * M * side n ^ β)) := by
  let D := ⌈β⌉₊
  obtain ⟨B, hB, hb⟩ := LineKernel.exists_lift_bounds m D
  obtain ⟨R, hR, hr⟩ := LineKernel.exists_lift_reproduced m
  let J := R * (Real.pi * Tube.segmentConstant (m + 1))
  have hJ : 0 < J := mul_pos hR (mul_pos Real.pi_pos (Tube.segmentConstant_pos _))
  refine ⟨B, 11 * J, hB, by positivity, ?_⟩
  intro K M n hK hM hn ν hν hm hs
  have := finite_of_mass hm
  have hk := zero_lt_one.trans_le hK
  have hm' := zero_lt_one.trans_le hM
  have ht := side_pos n
  have h := hb ν (by positivity) hν hs n hn
  constructor
  · intro x
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h x).1
  intro v hv
  let N := ⌈2 * K + 2⌉₊
  have hN : 2 * (N : ℝ) + 1 ≤ 11 * K := by
    have hN' : (N : ℝ) < 2 * K + 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hmass : ν.real univ ≤ K * M := by
    refine le_trans ?_ (le_mul_of_one_le_right hk.le hM)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hk.le)
  have htD : side n ^ D ≤ side n ^ β := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht (side_le_one n) (Nat.le_ceil _)
  have hdec : ∀ x : E (m + 1), (N : ℝ) < ‖x‖ → ‖LineKernel.lift ν n x‖ₑ ≤
      ENNReal.ofReal (B * (K * M * side n ^ β) * (1 + ‖x‖ ^ 2)⁻¹) := by
    intro x hx
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    refine ((h x).2 (lt_of_le_of_lt (Nat.le_ceil _) hx)).trans ?_
    rw [div_eq_mul_inv, ← mul_assoc B (K * M)]
    gcongr
  refine (bandSize_le_lineMaximal ν hv n).trans ?_
  refine ((hr ν n hn).line_le ht (side_le_one n) hR
    (LineKernel.continuous_lift ν n).measurable.eNorm
    (Tube.lineTail_of_decay (by positivity) hdec (slopeDir v))).trans ?_
  rw [mul_right_comm B _ Real.pi]
  refine add_le_add (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le) le_rfl
  exact (mul_le_mul_of_nonneg_right hN hJ.le).trans_eq (mul_right_comm _ _ _)

private theorem pow_sum_bound (x y : ℝ≥0∞) (n : ℕ) :
    (x + y) ^ n ≤ (2 * x) ^ n + (2 * y) ^ n := by
  rcases le_total x y with h | h
  · refine le_trans ?_ le_add_self
    rw [two_mul]
    gcongr
  · refine le_trans ?_ le_self_add
    rw [two_mul]
    gcongr

private theorem integrate_majorant {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U K d A L H : ℝ}
    (hU : 0 ≤ U) (hμ : μ univ ≤ ENNReal.ofReal U) (hK : 1 ≤ K)
    (hd : 0 < d) (hA : 0 < A) (hL : 0 < L) (hH : 0 < H)
    {G S : X → Mat 1 m → ℝ≥0∞}
    (hg : (∫⁻ a, ∫⁻ v, G a v ^ (m + 1) ∂matrixLaw 1 m 1 ∂μ) ≤
      ENNReal.ofReal (A * K ^ m * d ^ (m + 1)))
    (hs : ∀ᵐ a ∂μ, ∀ᵐ v ∂matrixLaw 1 m 1, S a v ≤
      ENNReal.ofReal (L * K) * G a v + ENNReal.ofReal (H * (K * d))) :
    (∫⁻ a, ∫⁻ v, S a v ^ (m + 1) ∂matrixLaw 1 m 1 ∂μ) ≤
      ENNReal.ofReal (((2 * L) ^ (m + 1) * A + (2 * H) ^ (m + 1) * 2 ^ m * U) *
        K ^ (2 * m + 1) * d ^ (m + 1)) := by
  have hk := zero_lt_one.trans_le hK
  calc
    _ ≤ ∫⁻ a, ∫⁻ v, ENNReal.ofReal ((2 * (L * K)) ^ (m + 1)) * G a v ^ (m + 1) +
        ENNReal.ofReal ((2 * (H * (K * d))) ^ (m + 1)) ∂matrixLaw 1 m 1 ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hs] with a ha
      apply lintegral_mono_ae
      filter_upwards [ha] with v hv
      refine (pow_le_pow_left₀ bot_le hv (m + 1)).trans ((pow_sum_bound _ _ _).trans_eq ?_)
      rw [← mul_assoc, mul_pow (2 * ENNReal.ofReal (L * K)),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    _ ≤ _ := by
      simp only [lintegral_add_right _ measurable_const, lintegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, box_mass]
      rw [← mul_assoc _ _ (μ univ)]
      refine (add_le_add (mul_le_mul_of_nonneg_left hg bot_le)
        (mul_le_mul_of_nonneg_left hμ bot_le)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hkm : 1 ≤ K ^ m := one_le_pow₀ hK
      refine (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hkm)).trans_eq ?_
      rw [show 2 * m + 1 = (m + 1) + m by omega, pow_add K (m + 1)]
      simp only [mul_pow]
      ring

/-- The full `(m + 1)`st moment with the hypotheses of `LineMoment.first_moment`.
The constant is uniform in the parameter space, the measures, the band and
both bounds `K` and `M`. The family need not be measurable in the parameter. -/
theorem power_moment (wave : Tube.WaveKakeya (m + 1)) (hm : 1 ≤ m)
    (s : ℝ) {ε U : ℝ} (hε : 0 < ε) (hU : 1 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type u} [MeasurableSpace Y] (μ : Measure Y),
      μ univ ≤ ENNReal.ofReal U →
      ∀ (K M : ℝ) (n : ℕ), 1 ≤ K → 1 ≤ M → 1 ≤ n →
      ∀ ν : Y → Measure (E m × E 1),
        (∀ᵐ a ∂μ, ν a ≤ ENNReal.ofReal (K * M) • volume) →
        (∀ᵐ a ∂μ, ν a univ ≤ ENNReal.ofReal K) →
        (∀ᵐ a ∂μ, ∀ᵐ p ∂ν a, ‖flagCoords p‖ ≤ K) →
        (∫⁻ a, ∫⁻ x, ‖LineKernel.lift (ν a) n x‖ₑ ^ 2 ∂volume ∂μ) ≤
          ENNReal.ofReal (K * side n ^ (s - (m + 1 : ℝ))) →
        (∫⁻ a, ∫⁻ v, ENNReal.ofReal (bandSize ((ν a).map (FlagShear.project v)) n) ^ (m + 1)
            ∂matrixLaw 1 m 1 ∂μ) ≤
          ENNReal.ofReal (C * K ^ (2 * m + 1) * M ^ (m + 1) *
            side n ^ (s - (m + 1 : ℝ) - ε)) := by
  let β := (s - (m + 1 : ℝ) - ε) / (m + 1 : ℝ)
  obtain ⟨B, L, hB, hL, hb⟩ := band_estimates m β
  have hu := zero_le_one.trans hU
  obtain ⟨A, hA, hc⟩ := cylinder_power.{u} wave hm hε hB
  have hH := mul_pos hB Real.pi_pos
  refine ⟨(2 * L) ^ (m + 1) * A + (2 * (B * Real.pi)) ^ (m + 1) * 2 ^ m * U,
    by positivity, ?_⟩
  intro Y _ μ hμ K M n hK hM hn ν hν hmass hs he
  let F := fun a x ↦ ‖LineKernel.lift (ν a) n x‖ₑ
  have hf : ∀ᵐ a ∂μ, Measurable (F a) := by
    filter_upwards [hmass] with a ha
    have := finite_of_mass ha
    exact (LineKernel.continuous_lift (ν a) n).measurable.eNorm
  have hbound : ∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal (B * (K * M)) := by
    filter_upwards [hν, hmass, hs] with a ha hb' hc'
    exact ae_of_all _ (hb K M n hK hM hn (ν a) ha hb' hc').1
  have hg := hc μ K M (side n) (s - (m + 1 : ℝ)) hK hM (side_pos n) (side_le_one n)
    F hf hbound he
  have hd : 0 < M * side n ^ β :=
    mul_pos (zero_lt_one.trans_le hM) (Real.rpow_pos_of_pos (side_pos n) _)
  refine (integrate_majorant hu hμ hK hd hA hL hH hg ?_).trans_eq ?_
  · filter_upwards [hν, hmass, hs] with a ha hb' hc'
    filter_upwards [ae_iff.mpr (matrixLaw_compl_matBox 1 m 1)] with v hv
    simpa only [mul_assoc K M] using (hb K M n hK hM hn (ν a) ha hb' hc').2 v hv
  · congr 1
    unfold β
    rw [mul_pow M, ← Real.rpow_mul_natCast (side_pos n).le, Nat.cast_add, Nat.cast_one,
      div_mul_cancel₀ _ (by positivity), ← mul_assoc _ (M ^ (m + 1))]

/-! ### Averaging over intermediate projections

As in `LineSum`, apply the graph-line estimate with the intermediate
matrix included in the parameter. To return to iterated lower integrals
we verify measurability of the slope integral of the powered band.
-/

open ProbabilityTheory LineSupport

attribute [local instance] matrixLaw_isFinite

variable {h : ℕ}

private theorem measurable_band_map {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T]
    (κ : Kernel Y T) [IsSFiniteKernel κ] {P : Y → T → E m}
    (hp : Measurable (Function.uncurry P)) (n : ℕ) :
    Measurable (fun a ↦ bandSize ((κ a).map (P a)) n) := by
  apply measurable_bandSize
  let F (x ξ : E m) := Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have he (p : Y × E m) : charFun ((κ p.1).map (P p.1)) p.2 =
      ∫ y, F (P p.1 y) p.2 ∂κ p.1 := by
    have hP : Measurable (P p.1) := hp.comp measurable_prodMk_left
    have hF : Measurable (fun x ↦ F x p.2) := hc.measurable.comp measurable_prodMk_right
    rw [charFun_apply]
    exact integral_map hP.aemeasurable hF.aestronglyMeasurable
  simp_rw [he]
  have hf : Measurable (fun z : (Y × E m) × T ↦ F (P z.1.1 z.2) z.1.2) :=
    hc.measurable.comp ((hp.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      measurable_fst.snd)
  exact (hf.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Kernel.prodMkRight (E m) κ)).measurable

private theorem measurable_project {q d : ℕ} :
    Measurable (fun z : Mat q d × (E d × E q) ↦ FlagShear.project z.1 z.2) :=
  continuous_PA.measurable.comp (measurable_fst.prodMk (measurable_swap.comp measurable_snd))

private theorem measurable_average {Y : Type} [MeasurableSpace Y]
    (κ : Kernel Y (E m × E (h+1))) [IsSFiniteKernel κ] (n : ℕ) :
    Measurable (fun z : Y × Mat h (m+1) ↦ ∫⁻ v,
      ENNReal.ofReal (bandSize ((projected (κ z.1) z.2).map (FlagShear.project v)) n) ^ (m + 1)
        ∂matrixLaw 1 m 1) := by
  let P (a : (Y × Mat h (m+1)) × Mat 1 m) (y : E m × E (h+1)) :=
    FlagShear.project a.2 (unflag m 1 (FlagShear.project a.1.2 (SplitLines.regroup y)))
  have hp : Measurable (Function.uncurry P) :=
    measurable_project.comp (measurable_fst.snd.prodMk ((unflag m 1).measurable.comp
      (measurable_project.comp (measurable_fst.fst.snd.prodMk
        (SplitLines.continuous_regroup.measurable.comp measurable_snd)))))
  have he (a : (Y × Mat h (m+1)) × Mat 1 m) :
      (projected (κ a.1.1) a.1.2).map (FlagShear.project a.2) = (κ a.1.1).map (P a) := by
    change ((((κ a.1.1).map SplitLines.regroup).map
      (FlagShear.project a.1.2)).map (unflag m 1)).map (FlagShear.project a.2) = _
    have hw := (FlagShear.continuous_project a.1.2).measurable
    have hv := (FlagShear.continuous_project a.2).measurable
    have hu := (unflag m 1).measurable
    rw [Measure.map_map hv hu, Measure.map_map (hv.comp hu) hw,
      Measure.map_map ((hv.comp hu).comp hw) SplitLines.continuous_regroup.measurable]
    rfl
  suffices Measurable (fun a : (Y × Mat h (m+1)) × Mat 1 m ↦
      bandSize ((projected (κ a.1.1) a.1.2).map (FlagShear.project a.2)) n) from
    (this.ennreal_ofReal.pow_const (m + 1)).lintegral_prod_right'
  simp_rw [he]
  exact measurable_band_map
    (Kernel.prodMkRight (Mat 1 m) (Kernel.prodMkRight (Mat h (m+1)) κ)) hp n

variable {X : Type u} [MeasurableSpace X] {ρ : Measure X}
    {μ : X → Measure (E m × E (h+1))} {K H U s : ℝ} {n : ℕ}

/-- Use a bounded kernel on the space of measures. The mass cutoff changes
the input only on an exceptional set, and works for parameter spaces in any universe. -/
private theorem aemeasurable_average (hμ : Measurable μ)
    (hmass : ∀ᵐ x ∂ρ, μ x univ ≤ ENNReal.ofReal K) (n : ℕ) :
    AEMeasurable (fun z : X × Mat h (m+1) ↦ ∫⁻ v,
      ENNReal.ofReal (bandSize ((projected (μ z.1) z.2).map (FlagShear.project v)) n) ^ (m + 1)
        ∂matrixLaw 1 m 1) (ρ.prod (matrixLaw h (m+1) 2)) := by
  classical
  let S := {ν : Measure (E m × E (h+1)) | ν univ ≤ ENNReal.ofReal K}
  have hS : MeasurableSet S :=
    measurableSet_le (Measure.measurable_coe MeasurableSet.univ) measurable_const
  let κ : Kernel (Measure (E m × E (h+1))) (E m × E (h+1)) :=
    ⟨S.indicator id, measurable_id.indicator hS⟩
  have : IsFiniteKernel κ := by
    refine ⟨ENNReal.ofReal K, ENNReal.ofReal_lt_top, fun ν ↦ ?_⟩
    change S.indicator id ν univ ≤ _
    by_cases hν : ν ∈ S
    · rw [indicator_of_mem hν]
      exact hν
    · simp [hν]
  refine ((measurable_average κ n).comp
    ((hμ.comp measurable_fst).prodMk measurable_snd)).aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmass] with z hz
  have he : κ (μ z.1) = μ z.1 := indicator_of_mem (s := S) hz id
  simp only [Function.comp_apply, he]

/-! ### The energy after regrouping and projecting -/

private theorem energy_scale {t A : ℝ} (ht : 0 < t)
    (hA : (LineEnergy.boxConst h (m+1)).toReal ≤ A) :
    LineEnergy.boxConst h (m+1) * ENNReal.ofReal (t ^ h) *
        ENNReal.ofReal (K * t ^ (s - (m : ℝ) - (h + 1 : ℝ))) ≤
      ENNReal.ofReal (A * K * t ^ (s - (m + 1 : ℝ))) := by
  have ha := ENNReal.toReal_nonneg.trans hA
  have hb : LineEnergy.boxConst h (m+1) ≤ ENNReal.ofReal A :=
    (ENNReal.ofReal_toReal (LineEnergy.boxConst_ne_top _ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hA)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb bot_le) bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show s - (m + 1 : ℝ) = (h : ℝ) + (s - m - (h + 1 : ℝ)) by ring,
    Real.rpow_add ht, Real.rpow_natCast]
  ring

/-- The product lower integral is bounded by the iterated one, so the
energy step requires only the mass and annular bounds on the family. -/
private theorem averaged_energy {A : ℝ} (hA : (LineEnergy.boxConst h (m+1)).toReal ≤ A)
    (hn : 1 ≤ n) (hmass : ∀ᵐ x ∂ρ, μ x univ ≤ ENNReal.ofReal K)
    (he : (∫⁻ x, ∫⁻ ζ in {ζ : E (m+(h+1)) | 1/2 ≤ side n * ‖ζ‖ ∧
        side n * ‖ζ‖ ≤ LineEnergy.radius m h},
      ENNReal.ofReal (‖charFun ((μ x).map flagCoords) ζ‖ ^ 2) ∂volume ∂ρ) ≤
        ENNReal.ofReal (K * side n ^ (s - (m : ℝ) - (h + 1 : ℝ)))) :
    (∫⁻ z : X × Mat h (m+1), ∫⁻ y, ‖LineKernel.lift (projected (μ z.1) z.2) n y‖ₑ ^ 2
        ∂volume ∂ρ.prod (matrixLaw h (m+1) 2)) ≤
      ENNReal.ofReal (A * K * side n ^ (s - (m + 1 : ℝ))) := by
  refine (lintegral_prod_le _).trans ?_
  refine le_trans ?_ (energy_scale (side_pos n) hA)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he bot_le)
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
    (LineEnergy.boxConst_ne_top _ _) ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [hmass] with x hx
  have : IsFiniteMeasure (μ x) := ⟨lt_of_le_of_lt hx ENNReal.ofReal_lt_top⟩
  have hb := LineEnergy.volume_square_le ((μ x).map (SplitLines.regroup (h := h))) hn
  rw [annulus_regroup] at hb
  exact hb

/-! ### Uniform bounds on the product space -/

private theorem product_mass (m h : ℕ) (hU : 1 ≤ U) (hρ : ρ univ ≤ ENNReal.ofReal U) :
    ρ.prod (matrixLaw h (m+1) 2) univ ≤ ENNReal.ofReal (U * (2 * 2) ^ ((m+1) * h)) := by
  rw [← univ_prod_univ, Measure.prod_prod, FlagShear.matrixLaw_univ,
    ENNReal.ofReal_mul (zero_le_one.trans hU), ENNReal.ofReal_pow (by norm_num)]
  exact mul_le_mul_of_nonneg_right hρ bot_le

private theorem projected_mass (ν : Measure (E m × E (h+1))) (W : Mat h (m+1)) :
    projected ν W univ = ν univ := by
  change (((ν.map SplitLines.regroup).map (FlagShear.project W)).map (unflag m 1)) univ = _
  rw [Measure.map_apply (unflag m 1).measurable MeasurableSet.univ, preimage_univ,
    Measure.map_apply (FlagShear.continuous_project W).measurable MeasurableSet.univ,
    preimage_univ, Measure.map_apply SplitLines.continuous_regroup.measurable MeasurableSet.univ,
    preimage_univ]

private theorem density_le {A : ℝ} (hd : densityConst h ≤ A) (hK : 1 ≤ K) (hH : 1 ≤ H) :
    ENNReal.ofReal (densityConst h * K ^ h * H) • (volume : Measure (E m × E 1)) ≤
      ENNReal.ofReal (A * K * (K ^ (h - 1) * H)) • volume := by
  have ha := (densityConst_pos h).le.trans hd
  have hk := zero_le_one.trans hK
  have hh := zero_le_one.trans hH
  refine Measure.le_iff.mpr fun T _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ A * K ^ (h - 1 + 1) * H := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hd (pow_le_pow_right₀ hK (by omega)) (by positivity) ha) hh
    _ = _ := by rw [pow_succ]; ring

/-- The full power moment with the hypotheses of `LineSum.first_moment`.
Passing from `H` to the projected density bound contributes the extra
power `(h - 1) * (m + 1)` of `K`, with natural subtraction also covering
the case `h = 0`. -/
theorem projected_power_moment (wave : Tube.WaveKakeya (m + 1)) (hm : 1 ≤ m) (h : ℕ)
    (s : ℝ) {ε U : ℝ} (hε : 0 < ε) (hU : 1 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} [MeasurableSpace X] (ρ : Measure X),
      ρ univ ≤ ENNReal.ofReal U →
      ∀ (K H : ℝ) (n : ℕ), 1 ≤ K → 1 ≤ H → 1 ≤ n →
      ∀ μ : X → Measure (E m × E (h+1)), Measurable μ →
        (∀ᵐ x ∂ρ, μ x ≤ ENNReal.ofReal H • volume) →
        (∀ᵐ x ∂ρ, μ x univ ≤ ENNReal.ofReal K) →
        (∀ᵐ x ∂ρ, ∀ᵐ y ∂μ x, ‖flagCoords y‖ ≤ K) →
        (∫⁻ x, ∫⁻ ζ in {ζ : E (m+(h+1)) | 1/2 ≤ side n * ‖ζ‖ ∧
            side n * ‖ζ‖ ≤ LineEnergy.radius m h},
          ENNReal.ofReal (‖charFun ((μ x).map flagCoords) ζ‖ ^ 2) ∂volume ∂ρ) ≤
            ENNReal.ofReal (K * side n ^ (s - (m : ℝ) - (h + 1 : ℝ))) →
        (∫⁻ x, ∫⁻ W : Mat h (m+1), ∫⁻ v,
          ENNReal.ofReal (bandSize ((projected (μ x) W).map (FlagShear.project v)) n) ^ (m + 1)
            ∂matrixLaw 1 m 1 ∂matrixLaw h (m+1) 2 ∂ρ) ≤
          ENNReal.ofReal (C * K ^ (2 * m + 1 + (h - 1) * (m + 1)) * H ^ (m + 1) *
            side n ^ (s - (m + 1 : ℝ) - ε)) := by
  let A := max (supportConst m h) (max (densityConst h) (LineEnergy.boxConst h (m+1)).toReal)
  have hsA : supportConst m h ≤ A := le_max_left _ _
  have hdA : densityConst h ≤ A := le_max_of_le_right (le_max_left _ _)
  have heA : (LineEnergy.boxConst h (m+1)).toReal ≤ A := le_max_of_le_right (le_max_right _ _)
  have hA := (one_le_supportConst m h).trans hsA
  have ha := zero_lt_one.trans_le hA
  have hU' : 1 ≤ U * (2 * 2) ^ ((m+1) * h) :=
    one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ (by norm_num))
  obtain ⟨C, hC, hc⟩ := power_moment.{u} wave hm s hε hU'
  refine ⟨C * A ^ (2 * m + 1), by positivity, ?_⟩
  intro X _ ρ hρ K H n hK hH hn μ hμ hd hmass hs he
  let ν := fun z : X × Mat h (m+1) ↦ projected (μ z.1) z.2
  have hk := zero_le_one.trans hK
  have hbox : ∀ᵐ W ∂matrixLaw h (m+1) 2, W ∈ matBox h (m+1) 2 :=
    ae_iff.mpr (matrixLaw_compl_matBox _ _ _)
  have hd' : ∀ᵐ z ∂ρ.prod (matrixLaw h (m+1) 2),
      ν z ≤ ENNReal.ofReal (A * K * (K ^ (h - 1) * H)) • volume := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd,
      Measure.quasiMeasurePreserving_fst.ae hs] with z hdz hsz
    exact (projected_le hdz hsz hk z.2).trans (density_le hdA hK hH)
  have hm' : ∀ᵐ z ∂ρ.prod (matrixLaw h (m+1) 2), ν z univ ≤ ENNReal.ofReal (A * K) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmass] with z hz
    exact (projected_mass _ _).le.trans (hz.trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hk hA)))
  have hs' : ∀ᵐ z ∂ρ.prod (matrixLaw h (m+1) 2), ∀ᵐ y ∂ν z, ‖flagCoords y‖ ≤ A * K := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae hbox] with z hsz hz
    exact (ae_projected hsz hz).mono fun _ hy ↦ hy.trans (mul_le_mul_of_nonneg_right hsA hk)
  have hb := hc _ (product_mass m h hU hρ) (A * K) (K ^ (h - 1) * H) n
    (one_le_mul_of_one_le_of_one_le hA hK)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) hH) hn ν hd' hm' hs'
    (averaged_energy heA hn hmass he)
  rw [lintegral_prod _ (aemeasurable_average hμ hmass n)] at hb
  refine hb.trans_eq ?_
  congr 1
  rw [mul_pow A K, mul_pow (K ^ (h - 1)) H, pow_add K (2 * m + 1), pow_mul K (h - 1)]
  ring

end NullSections.PowerMoment
