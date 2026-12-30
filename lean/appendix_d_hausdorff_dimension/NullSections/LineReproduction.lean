-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.LineKernel
public import NullSections.CutoffReproduce
public import NullSections.Tube

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.LineKernel

/-! ### Reproduction of the complex rectangular line band

Enclose the fixed frequency rectangle in a ball of radius `R > 1`.
At scale `side n / R` the plateau of the radial reproducer then contains
the entire dilated rectangle. The factor `R` costs only a fixed Jacobian
in the comparison with the tube kernel at scale `side n`.
-/

open scoped RealInnerProductSpace

variable {m p : ℕ}

private theorem lift_eq_band_integral (ν : Measure (E m × E 1)) (n : ℕ) (x : E (m + 1)) :
    lift ν n x = ∫ w, LineLift.amplitude ν n w *
      Complex.exp (↑⟪x, flagCoords w⟫ * Complex.I) := by
  have hx : flagCoords ((glueMK m 1).symm x).swap = x :=
    (glueMK m 1).apply_symm_apply _
  rw [lift, LineLift.band, hx]

/-- Continuity holds also for the initial low-frequency band. -/
theorem continuous_lift (ν : Measure (E m × E 1)) [IsFiniteMeasure ν] (n : ℕ) :
    Continuous (lift ν n) := by
  rw [funext (lift_eq_band_integral ν n)]
  refine continuous_of_dominated (fun x ↦ ?_) (fun x ↦ ae_of_all _ fun w ↦ ?_)
    (LineLift.integrable_amplitude ν n).norm (ae_of_all _ fun w ↦ ?_)
  · have ha := LineLift.continuous_amplitude ν n
    have hf := continuous_flagCoords (m := m) (q := 1)
    fun_prop
  · simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  · fun_prop

private theorem plateau_mul_amplitude {R : ℝ} (hR : 1 < R)
    (hball : tsupport (rectangle m) ⊆ Metric.closedBall 0 R)
    (ν : Measure (E m × E 1)) {n : ℕ} (hn : 1 ≤ n) (w : E m × E 1) :
    (↑(cutoffChi ((side n / R / 2) • flagCoords w)) : ℂ) * LineLift.amplitude ν n w =
      LineLift.amplitude ν n w := by
  by_cases hw : rectangle m (side n • flagCoords w) = 0
  · rw [rectangle_dilate hn] at hw
    rw [LineLift.amplitude, mul_assoc _ (dyadicCutoff n w.1), hw]
    simp
  have hb : ‖side n • flagCoords w‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hball (subset_closure hw))
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hp : ‖(side n / R / 2) • flagCoords w‖ ≤ 1 := by
    rw [show side n / R / 2 = (R * 2)⁻¹ * side n by field_simp,
      mul_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    linarith
  rw [cutoffChi_one hp, Complex.ofReal_one, one_mul]

private theorem integral_kernel_wave {t : ℝ} (a : ℂ) (x ξ : E p)
    (ha : (↑(cutoffChi ((t / 2) • ξ)) : ℂ) * a = a) :
    (∫ z : E p, (↑(cutoffReproduceKernel z) : ℂ) *
      (a * Complex.exp (↑⟪x - t • z, ξ⟫ * Complex.I))) =
      a * Complex.exp (↑⟪x, ξ⟫ * Complex.I) := by
  calc
    _ = (∫ z : E p, (↑(cutoffReproduceKernel z) : ℂ) *
          Complex.exp (↑(-⟪t • z, ξ⟫) * Complex.I)) *
        (a * Complex.exp (↑⟪x, ξ⟫ * Complex.I)) := by
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [inner_sub_left, sub_eq_add_neg, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    _ = _ := by rw [integral_cutoffReproduceKernel, ← mul_assoc, ha]

/-- Reproduce the complex band before taking its norm. -/
theorem lift_reproduce_unit {R : ℝ} (hR : 1 < R)
    (hball : tsupport (rectangle m) ⊆ Metric.closedBall 0 R)
    (ν : Measure (E m × E 1)) [IsFiniteMeasure ν] {n : ℕ} (hn : 1 ≤ n) (x : E (m + 1)) :
    lift ν n x = ∫ z : E (m + 1), (↑(cutoffReproduceKernel z) : ℂ) *
      lift ν n (x - (side n / R) • z) := by
  let G (z : E (m + 1)) (w : E m × E 1) := (↑(cutoffReproduceKernel z) : ℂ) *
    (LineLift.amplitude ν n w * Complex.exp (↑⟪x - (side n / R) • z, flagCoords w⟫ * Complex.I))
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry G) := by
      have hk := (cutoffReproduceKernel (d := m + 1)).continuous
      have ha := LineLift.continuous_amplitude ν n
      have hf := continuous_flagCoords (m := m) (q := 1)
      unfold Function.uncurry G
      fun_prop
    refine ((cutoffReproduceKernel (d := m + 1)).integrable.norm.mul_prod
      (LineLift.integrable_amplitude ν n).norm).mono' hc.aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, G, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  calc
    _ = ∫ w, ∫ z, G z w := by
      rw [lift_eq_band_integral]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      exact (integral_kernel_wave _ x _ (plateau_mul_amplitude hR hball ν hn w)).symm
    _ = ∫ z, ∫ w, G z w := (integral_integral_swap hi).symm
    _ = _ := by simp only [G, integral_const_mul, lift_eq_band_integral]

/-! ### Comparison with the positive tube kernel -/

private def scaledReproducer (t : ℝ) (z : E p) : ℂ :=
  (t ^ p)⁻¹ • (↑(cutoffReproduceKernel (t⁻¹ • z)) : ℂ)

private theorem rescale_reproducer {t : ℝ} (ht : 0 < t) (F : E p → ℂ) (x : E p) :
    (∫ z : E p, (↑(cutoffReproduceKernel z) : ℂ) * F (x - t • z)) =
      ∫ y, scaledReproducer t (x - y) * F y := by
  let g (z : E p) := (↑(cutoffReproduceKernel z) : ℂ) * F (x - t • z)
  calc
    _ = (t ^ p)⁻¹ • ∫ y, g (t⁻¹ • y) := by
      rw [Measure.integral_comp_inv_smul_of_nonneg _ g ht.le, finrank_euclideanSpace_fin,
        inv_smul_smul₀ (by positivity)]
    _ = _ := by
      rw [← integral_sub_left_eq_self (fun y ↦ g (t⁻¹ • y)) volume x, ← integral_smul]
      simp only [g, smul_inv_smul₀ ht.ne', sub_sub_cancel, scaledReproducer, smul_mul_assoc]

-- Use exactly the power p + 3 in Tube.kernel, even in dimension one.
private theorem reproducer_decay (p : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : E p,
      ‖cutoffReproduceKernel z‖ ≤ A * (1 / (1 + ‖z‖)) ^ (p + 3) := by
  let b : ℕ × ℕ := (p + 3, 0)
  let K := cutoffReproduceKernel (d := p)
  let S : ℝ := 2 ^ b.1 * (Finset.Iic b).sup (fun i ↦ SchwartzMap.seminorm ℝ i.1 i.2) K
  refine ⟨max 1 S, zero_lt_one.trans_le (le_max_left _ _), fun z ↦ ?_⟩
  rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (le_max_right _ _)
  simpa only [norm_iteratedFDeriv_zero] using
    (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := b)
      (k := p + 3) (n := 0) le_rfl le_rfl K z)

private theorem scaledReproducer_le {A R s : ℝ} (hA : 0 < A)
    (hdec : ∀ z : E p, ‖cutoffReproduceKernel z‖ ≤ A * (1 / (1 + ‖z‖)) ^ (p + 3))
    (hR : 1 < R) (hs : 0 < s) (z : E p) :
    ‖scaledReproducer (s / R) z‖ₑ ≤ ENNReal.ofReal (A * R ^ p) * Tube.kernel s z 0 := by
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hd : ‖z‖ / s ≤ ‖(s / R)⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) hR.le) hs.le
  have hw : (1 / (1 + ‖(s / R)⁻¹ • z‖)) ^ (p + 3) ≤ (1 / (1 + ‖z‖ / s)) ^ (p + 3) :=
    pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by positivity) (add_le_add_right hd _)) _
  rw [← ofReal_norm, Tube.kernel, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [scaledReproducer, norm_smul, Real.norm_of_nonneg (by positivity), Complex.norm_real]
  refine (mul_le_mul_of_nonneg_left ((hdec _).trans (mul_le_mul_of_nonneg_left hw hA.le))
    (by positivity)).trans_eq ?_
  rw [div_pow, inv_div]
  ring

/-- A single positive reproduction constant works for every finite input
measure and every positive band index in the given dimension. -/
theorem exists_lift_reproduced (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (E m × E 1)) [IsFiniteMeasure ν] (n : ℕ), 1 ≤ n →
      Tube.Reproduced (side n) C (fun x ↦ ‖lift ν n x‖ₑ) := by
  obtain ⟨R, hR, hball⟩ :=
    (hasCompactSupport_rectangle m).isCompact.isBounded.subset_closedBall_lt 1 0
  obtain ⟨A, hA, hdec⟩ := reproducer_decay (m + 1)
  have hR₀ := zero_lt_one.trans hR
  refine ⟨A * R ^ (m + 1), by positivity, ?_⟩
  intro ν _ n hn
  refine Tube.reproduced_of_convolution (F := lift ν n)
    (ψ := scaledReproducer (side n / R)) (fun x ↦ ?_)
    (scaledReproducer_le hA hdec hR (side_pos n))
  exact (lift_reproduce_unit hR hball ν hn x).trans
    (rescale_reproducer (div_pos (side_pos n) hR₀) (lift ν n) x)

end NullSections.LineKernel
