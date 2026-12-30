-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.CutoffBand

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

-- Reproduction and directional estimates for dyadic bands.
/-! ### A real Schwartz kernel with a plateau on the rescaled frequency ball -/

open scoped RealInnerProductSpace FourierTransform ContDiff Real

variable {d : ℕ}

/-- Mathlib measures frequency in cycles. Multiplication by π here gives the
multiplier `cutoffChi ((t / 2) • ξ)` at angular frequency `ξ` and scale `t`. -/
def cutoffReproduceSymbol : SchwartzMap (E d) ℂ :=
  ((hasCompactSupport_cutoffChi.comp_smul Real.pi_ne_zero).comp_left
    (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_cutoffChi.comp (f := fun ξ : E d ↦ π • ξ) (by fun_prop)))

/-- Fixed real Schwartz kernel for all scales, including the low pass. -/
def cutoffReproduceKernel : SchwartzMap (E d) ℝ :=
  (𝓕⁻ (cutoffReproduceSymbol (d := d))).postcompCLM Complex.reCLM

/-- Evenness of the real cutoff makes its inverse Fourier transform real. -/
theorem cutoffReproduceKernel_complex (z : E d) :
    (↑(cutoffReproduceKernel z) : ℂ) = 𝓕⁻ (cutoffReproduceSymbol (d := d)) z := by
  change (↑((𝓕⁻ (cutoffReproduceSymbol (d := d)) z).re) : ℂ) = _
  apply Complex.conj_eq_iff_re.mp
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ ↦ ?_
  have hs : cutoffReproduceSymbol (-ξ) = cutoffReproduceSymbol ξ := by
    change (↑(cutoffChi (π • -ξ)) : ℂ) = ↑(cutoffChi (π • ξ))
    rw [cutoffChi_radial (ξ := π • -ξ) (η := π • ξ) (by simp)]
  have hr : starRingEnd ℂ (cutoffReproduceSymbol ξ) = cutoffReproduceSymbol ξ :=
    Complex.conj_ofReal _
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, hr, hs, inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul]

/-- Fourier transform in the characteristic-function convention. -/
theorem integral_cutoffReproduceKernel (t : ℝ) (ξ : E d) :
    (∫ z : E d, (↑(cutoffReproduceKernel z) : ℂ) *
      Complex.exp (↑(-⟪t • z, ξ⟫) * Complex.I)) = ↑(cutoffChi ((t / 2) • ξ)) := by
  let K := 𝓕⁻ (cutoffReproduceSymbol (d := d))
  calc
    _ = 𝓕 (K : E d → ℂ) ((t / (2 * π)) • ξ) := by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      refine ae_of_all _ fun z ↦ ?_
      have h : -2 * π * (t / (2 * π) * ⟪z, ξ⟫) = -(t * ⟪z, ξ⟫) := by
        field_simp
      dsimp only
      rw [real_inner_smul_left, inner_smul_right, h, smul_eq_mul, mul_comm,
        cutoffReproduceKernel_complex]
    _ = cutoffReproduceSymbol ((t / (2 * π)) • ξ) := by
      rw [← SchwartzMap.fourier_coe]
      simp [K]
    _ = _ := by
      change (↑(cutoffChi (π • (t / (2 * π)) • ξ)) : ℂ) = _
      rw [smul_smul, show π * (t / (2 * π)) = t / 2 by field_simp]

/-- The multiplier is one wherever the band amplitude can be nonzero. -/
theorem cutoffChi_mul_bandAmplitude (ν : Measure (E d)) (n : ℕ) (ξ : E d) :
    (↑(cutoffChi ((side n / 2) • ξ)) : ℂ) * bandAmplitude ν n ξ =
      bandAmplitude ν n ξ := by
  by_cases h : 2 ^ (n + 1) ≤ ‖ξ‖
  · simp [bandAmplitude, dyadicCutoff_zero_of_le_norm n h]
  have hnorm : ‖(side n / 2) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by unfold side; positivity), side,
      zpow_neg, zpow_natCast]
    rw [pow_succ] at h
    field_simp
    linarith
  rw [cutoffChi_one hnorm, Complex.ofReal_one, one_mul]

/-! ### Reproduction by Fourier inversion and Fubini -/

private lemma integral_kernel_phase (ν : Measure (E d)) (n : ℕ) (x ξ : E d) :
    (∫ z : E d, (↑(cutoffReproduceKernel z) : ℂ) *
      (bandAmplitude ν n ξ * Complex.exp (↑⟪x - side n • z, ξ⟫ * Complex.I))) =
      bandAmplitude ν n ξ * Complex.exp (↑⟪x, ξ⟫ * Complex.I) := by
  calc
    _ = (∫ z : E d, (↑(cutoffReproduceKernel z) : ℂ) *
          Complex.exp (↑(-⟪side n • z, ξ⟫) * Complex.I)) *
        (bandAmplitude ν n ξ * Complex.exp (↑⟪x, ξ⟫ * Complex.I)) := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      refine ae_of_all _ fun z ↦ ?_
      dsimp only
      rw [inner_sub_left, sub_eq_add_neg, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    _ = _ := by rw [integral_cutoffReproduceKernel, ← mul_assoc, cutoffChi_mul_bandAmplitude]

/-- Reproduction in the scale-free integration variable. -/
theorem dyadicBands_reproduce_unit (ν : Measure (E d)) [IsFiniteMeasure ν] (n : ℕ) (x : E d) :
    dyadicBands ν n x =
      ∫ z : E d, cutoffReproduceKernel z * dyadicBands ν n (x - side n • z) := by
  let G (z ξ : E d) := (↑(cutoffReproduceKernel z) : ℂ) *
    (bandAmplitude ν n ξ * Complex.exp (↑⟪x - side n • z, ξ⟫ * Complex.I))
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry G) := by
      have hk := (cutoffReproduceKernel (d := d)).continuous
      have ha := continuous_bandAmplitude ν n
      unfold Function.uncurry G
      fun_prop
    refine ((cutoffReproduceKernel (d := d)).integrable.norm.mul_prod
      (integrable_bandAmplitude ν n).norm).mono' hc.aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, G, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  calc
    _ = (∫ ξ, ∫ z, G z ξ).re := by
      simp only [G, integral_kernel_phase, dyadicBands]
    _ = (∫ z, ∫ ξ, G z ξ).re := by rw [← integral_integral_swap hi]
    _ = ∫ z, (∫ ξ, G z ξ).re := (Complex.reCLM.integral_comp_comm hi.integral_prod_left).symm
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun z ↦ ?_
      simp only [G, integral_const_mul, Complex.re_ofReal_mul, dyadicBands]

private lemma rescale_reproduction (K f : E d → ℝ) (x : E d) {t : ℝ} (ht : 0 < t) :
    (∫ z, K z * f (x - t • z)) =
      ∫ y, t ^ (-(d : ℝ)) * K (t⁻¹ • (x - y)) * f y := by
  let g (z : E d) := K z * f (x - t • z)
  calc
    _ = t ^ (-(d : ℝ)) * ∫ y, g (t⁻¹ • y) := by
      rw [Measure.integral_comp_inv_smul_of_nonneg _ g ht.le, finrank_euclideanSpace_fin,
        smul_eq_mul, Real.rpow_neg ht.le, Real.rpow_natCast, inv_mul_cancel_left₀ (by positivity)]
    _ = _ := by
      rw [← integral_sub_left_eq_self (fun y ↦ g (t⁻¹ • y)) volume x, ← integral_const_mul]
      simp only [g, smul_inv_smul₀ ht.ne', sub_sub_cancel, mul_assoc]

/-- At scale `side n`, convolution with the rescaled real Schwartz kernel fixes the band. -/
theorem dyadicBands_reproduce (ν : Measure (E d)) [IsFiniteMeasure ν] (n : ℕ) (x : E d) :
    dyadicBands ν n x = ∫ y, side n ^ (-(d : ℝ)) *
      cutoffReproduceKernel ((side n)⁻¹ • (x - y)) * dyadicBands ν n y := by
  exact (dyadicBands_reproduce_unit ν n x).trans
    (rescale_reproduction _ _ _ (by unfold side; positivity))

/-! ### Uniform decay and integrable majorants -/

private def reproWeight (z : E d) : ℝ := ((1 + ‖z‖ ^ 2) ^ (d + 1))⁻¹

private lemma reproWeight_eq (z : E d) :
    reproWeight z = (1 + ‖z‖ ^ 2) ^ (-((d : ℝ) + 1)) := by
  rw [Real.rpow_neg (by positivity), ← Nat.cast_add_one, Real.rpow_natCast]
  rfl

private lemma integrable_reproWeight : Integrable (reproWeight (d := d)) := by
  have h : (Module.finrank ℝ (E d) : ℝ) < 2 * ((d : ℝ) + 1) := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := volume) h
  rw [show -(2 * ((d : ℝ) + 1)) / 2 = -((d : ℝ) + 1) by ring] at hi
  exact hi.congr (ae_of_all _ fun z ↦ (reproWeight_eq z).symm)

/-- A single Schwartz seminorm bound suffices simultaneously for all orders up to `l`. -/
private lemma schwartz_repro_decay (K : SchwartzMap (E d) ℝ) (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ l, ∀ z : E d,
      ‖iteratedFDeriv ℝ j K z‖ ≤ C * reproWeight z := by
  let m : ℕ × ℕ := (2 * (d + 1), l)
  let A : ℝ := 2 ^ m.1 * (Finset.Iic m).sup (fun i ↦ SchwartzMap.seminorm ℝ i.1 i.2) K
  refine ⟨max 1 A, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun j hj z ↦ ?_⟩
  rw [reproWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := m)
    (k := 2 * (d + 1)) le_rfl hj K z)
  rw [pow_mul]
  gcongr
  nlinarith [norm_nonneg z]

/-- A shift of length at most one costs a dimension-dependent factor.
This supplies a fixed majorant when differentiating in the translation parameter. -/
private lemma reproWeight_shift (a b : E d) (hab : ‖a - b‖ ≤ 1) :
    reproWeight a ≤ 3 ^ (d + 1) * reproWeight b := by
  have hb : ‖b‖ ≤ ‖a‖ + 1 := by
    calc
      _ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right hab _
  have hh : 1 + ‖b‖ ^ 2 ≤ 3 * (1 + ‖a‖ ^ 2) := by
    nlinarith [norm_nonneg b, sq_nonneg (‖a‖ - 1), pow_le_pow_left₀ (norm_nonneg b) hb 2]
  unfold reproWeight
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
    mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hh _

/-! ### Differentiating translated Schwartz kernels against a bounded function -/

open LineDeriv

private lemma hasDerivAt_repro_integral (K : SchwartzMap (E d) ℝ)
    {f : E d → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B)
    (v : E d) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ z, K (r • v + z) * f z)
      (∫ z, (∂_{v} K) (s • v + z) * f z) s := by
  let D := ∂_{v} K
  obtain ⟨C, hC, hdec⟩ := schwartz_repro_decay D 0
  have hd (z : E d) : ‖D z‖ ≤ C * reproWeight z := by
    simpa only [norm_iteratedFDeriv_zero] using hdec 0 le_rfl z
  have hloc : {r : ℝ | ‖r • v - s • v‖ < 1} ∈ 𝓝 s :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  have hi := (((integrable_reproWeight (d := d)).comp_add_left (s • v)).const_mul
    ((3 : ℝ) ^ (d + 1))).const_mul C
  have hF (P : SchwartzMap (E d) ℝ) (r : ℝ) :
      Integrable (fun z ↦ P (r • v + z) * f z) :=
    (P.integrable.comp_add_left _).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r z ↦ K (r • v + z) * f z) (F' := fun r z ↦ D (r • v + z) * f z)
    hloc (Eventually.of_forall fun r ↦ (hF K r).aestronglyMeasurable)
    (hF K s) (hF D s).aestronglyMeasurable ?_ (hi.mul_const B) ?_).2
  · refine ae_of_all _ fun z r hr ↦ ?_
    have hshift : ‖(r • v + z) - (s • v + z)‖ ≤ 1 := by
      rw [add_sub_add_right_eq_sub]
      exact le_of_lt hr
    rw [norm_mul]
    exact mul_le_mul ((hd _).trans (mul_le_mul_of_nonneg_left
      (reproWeight_shift _ _ hshift) hC.le)) (hb z) (norm_nonneg _)
        (by unfold reproWeight; positivity)
  · refine ae_of_all _ fun z r _ ↦ ?_
    have hp : HasDerivAt (fun u : ℝ ↦ u • v + z) v r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const v).add_const z
    exact ((K.hasFDerivAt _).comp_hasDerivAt r hp).mul_const (f z)

private lemma iteratedDeriv_repro_integral (K : SchwartzMap (E d) ℝ)
    {f : E d → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B)
    (v : E d) (j : ℕ) :
    iteratedDeriv j (fun r : ℝ ↦ ∫ z, K (r • v + z) * f z) =
      fun r ↦ ∫ z, (∂^{fun _ : Fin j ↦ v} K) (r • v + z) * f z := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    exact (hasDerivAt_repro_integral (∂^{fun _ : Fin j ↦ v} K) hf hb v s).deriv

/-! ### Reproduction and uniform estimates for directional derivatives -/

/-- Move the variation of the base point to the kernel by translation.
Each of the `j` arguments in its Fréchet derivative is `(side n)⁻¹ • e`. -/
theorem iteratedDeriv_dyadicBands_reproduce (ν : Measure (E d)) [IsFiniteMeasure ν]
    (n j : ℕ) (x e : E d) :
    iteratedDeriv j (fun r : ℝ ↦ dyadicBands ν n (x + r • e)) 0 =
      ∫ y, side n ^ (-(d : ℝ)) *
        iteratedFDeriv ℝ j (cutoffReproduceKernel (d := d)) ((side n)⁻¹ • (x - y))
          (fun _ ↦ (side n)⁻¹ • e) * dyadicBands ν n y := by
  have ht : 0 < side n := by unfold side; positivity
  let v := (side n)⁻¹ • e
  let f (z : E d) := dyadicBands ν n (x - side n • z)
  have hf : Continuous f := (continuous_dyadicBands ν n).comp (by fun_prop)
  obtain ⟨B, hB⟩ := dyadicBands_bounded ν n
  have hb (z : E d) : ‖f z‖ ≤ B := by rw [Real.norm_eq_abs]; exact hB _
  have heq : (fun r : ℝ ↦ dyadicBands ν n (x + r • e)) =
      fun r : ℝ ↦ ∫ z, cutoffReproduceKernel (r • v + z) * f z := by
    funext r
    rw [dyadicBands_reproduce_unit ν n (x + r • e), ← integral_add_left_eq_self _ (r • v)]
    have hs : side n • (r • v) = r • e := by
      rw [smul_comm, show side n • v = e from smul_inv_smul₀ ht.ne' e]
    simp only [smul_add, hs, add_comm (r • e) (side n • _), add_sub_add_right_eq_sub, f]
  rw [heq, iteratedDeriv_repro_integral _ hf hb v j]
  simp only [zero_smul, zero_add, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  exact rescale_reproduction (fun z ↦ iteratedFDeriv ℝ j (cutoffReproduceKernel (d := d))
    z (fun _ ↦ v)) (dyadicBands ν n) x ht

/-- The weighted absolute band in the reproduction estimate is integrable. -/
theorem integrable_dyadicBands_reproduction (ν : Measure (E d)) [IsFiniteMeasure ν]
    (n : ℕ) (x : E d) :
    Integrable (fun y ↦ side n ^ (-(d : ℝ)) *
      (1 + ‖(side n)⁻¹ • (x - y)‖ ^ 2) ^ (-((d : ℝ) + 1)) * |dyadicBands ν n y|) := by
  have ht : 0 < side n := by unfold side; positivity
  obtain ⟨B, hB⟩ := dyadicBands_bounded ν n
  simp_rw [← reproWeight_eq]
  refine ((((integrable_reproWeight (d := d)).comp_smul
    (inv_ne_zero ht.ne')).comp_sub_left x).const_mul _).mul_bdd
      (continuous_dyadicBands ν n).abs.aestronglyMeasurable (c := B) (ae_of_all _ fun y ↦ ?_)
  simpa only [Real.norm_eq_abs, abs_abs] using hB y

/-- The fixed reproducing kernel and every derivative through order `l` are
bounded by a common multiple of the polynomial weight. -/
theorem cutoffReproduceKernel_decay (d l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ l, ∀ z : E d,
      ‖iteratedFDeriv ℝ j (cutoffReproduceKernel (d := d)) z‖ ≤
        C * (1 + ‖z‖ ^ 2) ^ (-((d : ℝ) + 1)) := by
  simpa only [reproWeight_eq] using
    schwartz_repro_decay (cutoffReproduceKernel (d := d)) l

/-- The constant depends only on dimension and the largest derivative order.
The estimate includes `j = 0` and the initial low-frequency band `n = 0`. -/
theorem dyadicBands_reproduction_estimate (d l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (E d)) [IsFiniteMeasure ν] (n j : ℕ), j ≤ l →
      ∀ x e : E d, ‖e‖ ≤ 1 →
        |iteratedDeriv j (fun r : ℝ ↦ dyadicBands ν n (x + r • e)) 0| ≤
          C * (side n)⁻¹ ^ j * ∫ y, side n ^ (-(d : ℝ)) *
            (1 + ‖(side n)⁻¹ • (x - y)‖ ^ 2) ^ (-((d : ℝ) + 1)) * |dyadicBands ν n y| := by
  obtain ⟨C, hC, hdec⟩ := cutoffReproduceKernel_decay d l
  refine ⟨C, hC, ?_⟩
  intro ν hν n j hj x e he
  have ht : 0 < side n := by unfold side; positivity
  have hv : ‖(side n)⁻¹ • e‖ ≤ (side n)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) he
  have hdir (z : E d) :
      ‖iteratedFDeriv ℝ j (cutoffReproduceKernel (d := d)) z (fun _ ↦ (side n)⁻¹ • e)‖ ≤
        C * (1 + ‖z‖ ^ 2) ^ (-((d : ℝ) + 1)) * (side n)⁻¹ ^ j := by
    refine le_trans ((iteratedFDeriv ℝ j (cutoffReproduceKernel (d := d)) z).le_opNorm _) ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hdec j hj z) (pow_le_pow_left₀ (norm_nonneg _) hv j)
      (by positivity) (by positivity)
  rw [iteratedDeriv_dyadicBands_reproduce, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_dyadicBands_reproduction ν n x).const_mul _) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ side n ^ (-(d : ℝ))),
    Real.norm_eq_abs (dyadicBands ν n y)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hdir _) (by positivity)) (abs_nonneg _)).trans_eq ?_
  ring

end NullSections
