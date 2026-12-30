-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GraphBands
public import NullSections.SlopeSphere
public import NullSections.LineReproduction

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.LineMoment

/-! ### First moment of graph-line projections

Reproduction reduces the band to a cylinder average plus a spatial tail.
The average costs one power of K from the amplitude and energy estimates.
Covering the central part of a line by unit segments costs a second power.
-/

open FlagShear.Plan

universe u

variable {m : ℕ}

/-- A graph band is controlled by the full line integral supremum at its slope. -/
theorem bandSize_le_lineMaximal (ν : Measure (E m × E 1)) [IsFiniteMeasure ν]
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

/-! ### Passing from cylinder moments to slope averages

The splitting threshold is the target size of the cylinder average. This
lets us keep the finite parameter measure unnormalized, including at zero
mass. Only the spatial sections of the family need to be measurable.
-/

private theorem split_bound {d : ℝ} (hd : 0 < d) (x : ℝ≥0∞) (m : ℕ) :
    x ≤ ENNReal.ofReal d + ENNReal.ofReal ((d ^ m)⁻¹) * x ^ (m + 1) := by
  rcases le_total x (ENNReal.ofReal d) with h | h
  · exact h.trans le_self_add
  refine le_trans ?_ le_add_self
  calc
    x = ENNReal.ofReal ((d ^ m)⁻¹) * (ENNReal.ofReal d ^ m * x) := by
      rw [← mul_assoc, ← ENNReal.ofReal_pow hd.le, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bot_le h m) bot_le) bot_le

variable {X : Type*} [MeasurableSpace X]

private theorem box_mass (m : ℕ) : matrixLaw 1 m 1 univ = ENNReal.ofReal (2 ^ m) := by
  rw [FlagShear.matrixLaw_univ, mul_one, mul_one, ENNReal.ofReal_pow (by norm_num)]

private theorem first_of_power {μ : Measure X} {U d A : ℝ}
    (hU : 0 ≤ U) (hμ : μ univ ≤ ENNReal.ofReal U) (hd : 0 < d) (hA : 0 < A)
    {G : X → Mat 1 m → ℝ≥0∞}
    (hg : (∫⁻ a, ∫⁻ v, G a v ^ (m + 1) ∂matrixLaw 1 m 1 ∂μ) ≤
      ENNReal.ofReal (A * d ^ (m + 1))) :
    (∫⁻ a, ∫⁻ v, G a v ∂matrixLaw 1 m 1 ∂μ) ≤ ENNReal.ofReal ((2 ^ m * U + A) * d) := by
  calc
    _ ≤ ∫⁻ a, ∫⁻ v, ENNReal.ofReal d + ENNReal.ofReal ((d ^ m)⁻¹) * G a v ^ (m + 1)
        ∂matrixLaw 1 m 1 ∂μ :=
      lintegral_mono fun a ↦ lintegral_mono fun v ↦ split_bound hd (G a v) m
    _ ≤ _ := by
      simp only [lintegral_add_left measurable_const, lintegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, box_mass]
      rw [← mul_assoc _ _ (μ univ)]
      refine (add_le_add (mul_le_mul_of_nonneg_left hμ bot_le)
        (mul_le_mul_of_nonneg_left hg bot_le)).trans_eq ?_
      rw [← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [pow_succ]
      field_simp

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

private theorem cost_le_power {p : ℕ} (hp : 2 ≤ p)
    {S A B K M t : ℝ} (hS : 0 < S) (hA : 0 < A) (hB : 0 < B)
    (hK : 1 ≤ K) (hM : 1 ≤ M) (ht : 0 < t) (r ε : ℝ) :
    S * (A * (B * (K * M)) ^ (p - 2) * t ^ (-ε)) * (K * t ^ r) ≤
      S * A * B ^ (p - 2) * (K * M * t ^ ((r - ε) / (p : ℝ))) ^ p := by
  have hKM := one_le_mul_of_one_le_of_one_le hK hM
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hpow : (K * M) ^ (p - 2) * K ≤ (K * M) ^ p := by
    calc
      _ ≤ (K * M) ^ (p - 2) * (K * M) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hk.le hM) (by positivity)
      _ ≤ _ := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hKM (by omega)
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [mul_pow (K * M) (t ^ _), ← Real.rpow_mul_natCast ht.le, div_mul_cancel₀ _ hp',
    sub_eq_add_neg r ε, Real.rpow_add ht, mul_pow B]
  calc
    _ = S * A * B ^ (p - 2) * (((K * M) ^ (p - 2) * K) * (t ^ r * t ^ (-ε))) := by ring
    _ ≤ _ := by gcongr

/-- First moment of the translated cylinder average pulled back to the
matrix box. The upper bound on the parameter mass is uniform in the family. -/
private theorem cylinder_first (wave : Tube.WaveKakeya (m + 1)) (hm : 1 ≤ m)
    {ε B U : ℝ} (hε : 0 < ε) (hB : 0 < B) (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type u} [MeasurableSpace Y] (μ : Measure Y),
      μ univ ≤ ENNReal.ofReal U →
      ∀ (K M t r : ℝ), 1 ≤ K → 1 ≤ M → 0 < t → t ≤ 1 →
      ∀ F : Y → E (m + 1) → ℝ≥0∞, (∀ᵐ a ∂μ, Measurable (F a)) →
        (∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal (B * (K * M))) →
        (∫⁻ a, ∫⁻ x, F a x ^ 2 ∂volume ∂μ) ≤ ENNReal.ofReal (K * t ^ r) →
        (∫⁻ a, ∫⁻ v, Tube.maximal (Tube.cylinder t) (F a) (slopeDir v) ∂matrixLaw 1 m 1 ∂μ) ≤
          ENNReal.ofReal (C * (K * M * t ^ ((r - ε) / (m + 1 : ℝ)))) := by
  have hp : 2 ≤ m + 1 := by omega
  obtain ⟨A, hA, h⟩ := wave.energy_moment hp hε
  have hS := slopeCost_pos m
  let P := slopeCost m * A * B ^ (m + 1 - 2)
  have hP : 0 < P := by unfold P; positivity
  refine ⟨2 ^ m * U + P, by positivity, ?_⟩
  intro Y _ μ hμ K M t r hK hM ht ht' F hf hb he
  have hk := zero_lt_one.trans_le hK
  have hm' := zero_lt_one.trans_le hM
  refine first_of_power hU hμ (by positivity) hP ?_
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
      simpa only [Nat.cast_add, Nat.cast_one] using cost_le_power hp hS hA hB hK hM ht r ε

/-! ### The actual lifted and projected bands -/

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

private theorem integrate_majorant {μ : Measure X} {U K d A L H : ℝ}
    (hU : 0 ≤ U) (hμ : μ univ ≤ ENNReal.ofReal U) (hK : 1 ≤ K)
    (hd : 0 < d) (hA : 0 < A) (hL : 0 < L) (hH : 0 < H)
    {G S : X → Mat 1 m → ℝ≥0∞}
    (hg : (∫⁻ a, ∫⁻ v, G a v ∂matrixLaw 1 m 1 ∂μ) ≤ ENNReal.ofReal (A * d))
    (hs : ∀ᵐ a ∂μ, ∀ᵐ v ∂matrixLaw 1 m 1, S a v ≤
      ENNReal.ofReal (L * K) * G a v + ENNReal.ofReal (H * d)) :
    (∫⁻ a, ∫⁻ v, S a v ∂matrixLaw 1 m 1 ∂μ) ≤
      ENNReal.ofReal ((L * A + H * 2 ^ m * U) * K * d) := by
  have hk := zero_lt_one.trans_le hK
  calc
    _ ≤ ∫⁻ a, ∫⁻ v, ENNReal.ofReal (L * K) * G a v + ENNReal.ofReal (H * d)
        ∂matrixLaw 1 m 1 ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hs] with a ha
      exact lintegral_mono_ae ha
    _ ≤ _ := by
      simp only [lintegral_add_right _ measurable_const, lintegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, box_mass]
      rw [← mul_assoc _ _ (μ univ)]
      refine (add_le_add (mul_le_mul_of_nonneg_left hg bot_le)
        (mul_le_mul_of_nonneg_left hμ bot_le)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hK)).trans_eq ?_
      ring

/-- First moment of the projected dyadic band over graph-line directions.

The constant is uniform over parameter spaces, measures of mass at most U,
and all families satisfying the density, mass, support and energy bounds.
No measurability in the parameter is needed for these iterated lower
integrals. The exponent is positive when 0 < ε < s - (m + 1). -/
theorem first_moment (wave : Tube.WaveKakeya (m + 1)) (hm : 1 ≤ m)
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
        (∫⁻ a, ∫⁻ v, ENNReal.ofReal (bandSize ((ν a).map (FlagShear.project v)) n)
            ∂matrixLaw 1 m 1 ∂μ) ≤
          ENNReal.ofReal (C * K ^ 2 * M * side n ^ ((s - (m + 1 : ℝ) - ε) / (m + 1 : ℝ))) := by
  let β := (s - (m + 1 : ℝ) - ε) / (m + 1 : ℝ)
  obtain ⟨B, L, hB, hL, hb⟩ := band_estimates m β
  have hu := zero_le_one.trans hU
  obtain ⟨A, hA, hc⟩ := cylinder_first.{u} wave hm hε hB hu
  have hH := mul_pos hB Real.pi_pos
  refine ⟨L * A + B * Real.pi * 2 ^ m * U, by positivity, ?_⟩
  intro Y _ μ hμ K M n hK hM hn ν hν hmass hs he
  let F := fun a x ↦ ‖LineKernel.lift (ν a) n x‖ₑ
  have hf : ∀ᵐ a ∂μ, Measurable (F a) := by
    filter_upwards [hmass] with a ha
    have := finite_of_mass ha
    exact (LineKernel.continuous_lift (ν a) n).measurable.eNorm
  have hbound : ∀ᵐ a ∂μ, ∀ᵐ x ∂volume, F a x ≤ ENNReal.ofReal (B * (K * M)) := by
    filter_upwards [hν, hmass, hs] with a ha hb' hc'
    exact ae_of_all _ (hb K M n hK hM hn (ν a) ha hb' hc').1
  have hg := hc μ hμ K M (side n) (s - (m + 1 : ℝ)) hK hM (side_pos n) (side_le_one n)
    F hf hbound he
  have hd : 0 < K * M * side n ^ β :=
    mul_pos (mul_pos (zero_lt_one.trans_le hK) (zero_lt_one.trans_le hM))
      (Real.rpow_pos_of_pos (side_pos n) _)
  refine (integrate_majorant hu hμ hK hd hA hL hH hg ?_).trans_eq ?_
  · filter_upwards [hν, hmass, hs] with a ha hb' hc'
    filter_upwards [ae_iff.mpr (matrixLaw_compl_matBox 1 m 1)] with v hv
    exact (hb K M n hK hM hn (ν a) ha hb' hc').2 v hv
  · unfold β
    congr 1
    ring

end NullSections.LineMoment
