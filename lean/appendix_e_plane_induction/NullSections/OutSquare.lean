-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Frequencies

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

/-- The product of the transform with its conjugate as an integral over pairs of points. -/
private lemma os_phase {m : ℕ} (ν : Measure (E m)) [IsFiniteMeasure ν] (ξ : E m) :
    (∫ z : E m × E m,
      Complex.exp ((2 * Real.pi * Complex.I) * (inner ℝ (z.1 - z.2) ξ : ℝ)) ∂ν.prod ν) =
    ((‖charFun ν ((2 * Real.pi) • ξ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← charFun_neg, charFun_apply, charFun_apply,
    ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← Complex.exp_add, inner_sub_left, inner_neg_right,
    real_inner_smul_right, real_inner_smul_right]
  congr 1
  push_cast
  ring

/-- The Gaussian average of the squared transform is a Gaussian energy. -/
private lemma os_gauss {m : ℕ} (ν : Measure (E m)) [IsFiniteMeasure ν] {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : E m => Real.exp (-b * ‖ξ‖ ^ 2) *
      ‖charFun ν ((2 * Real.pi) • ξ)‖ ^ 2) ∧
    (∫ ξ : E m, Real.exp (-b * ‖ξ‖ ^ 2) * ‖charFun ν ((2 * Real.pi) • ξ)‖ ^ 2) =
      (Real.pi / b) ^ ((m : ℝ) / 2) *
        ∫ z : E m × E m, Real.exp (-(Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2 / b)) ∂ν.prod ν := by
  let G (ξ : E m) (z : E m × E m) : ℂ :=
    Complex.exp (-(b : ℂ) * ‖ξ‖ ^ 2 + (2 * Real.pi * Complex.I) * (inner ℝ (z.1 - z.2) ξ : ℝ))
  have hF : Integrable (fun ξ : E m => Real.exp (-b * ‖ξ‖ ^ 2)) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E m)
      (b := (b : ℂ)) (by simpa using hb) 0 0
    refine h.norm.congr (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  have hnorm (ξ : E m) (z : E m × E m) : ‖G ξ z‖ = Real.exp (-b * ‖ξ‖ ^ 2) := by
    simp only [G, Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  have hG : Integrable (Function.uncurry G) (volume.prod (ν.prod ν)) := by
    refine (hF.comp_fst (ν.prod ν)).mono' (Continuous.aestronglyMeasurable ?_)
      (ae_of_all _ ?_)
    · unfold Function.uncurry G
      fun_prop
    · rintro ⟨ξ, z⟩
      exact (hnorm ξ z).le
  have he (ξ : E m) : (∫ z, G ξ z ∂ν.prod ν) =
      ((Real.exp (-b * ‖ξ‖ ^ 2) * ‖charFun ν ((2 * Real.pi) • ξ)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [G, Complex.exp_add]
    rw [integral_const_mul, os_phase]
    push_cast
    rfl
  have hz (z : E m × E m) : (∫ ξ, G ξ z) =
      (((Real.pi / b) ^ ((m : ℝ) / 2) *
        Real.exp (-(Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2 / b)) : ℝ) : ℂ) := by
    simp only [G]
    rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simpa using hb)]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    congr 1
    · simp
    · congr 1
      push_cast
      have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
      field_simp
      rw [Complex.I_sq]
      ring
  have hi : Integrable (fun ξ : E m => ((Real.exp (-b * ‖ξ‖ ^ 2) *
      ‖charFun ν ((2 * Real.pi) • ξ)‖ ^ 2 : ℝ) : ℂ)) :=
    hG.integral_prod_left.congr (ae_of_all _ he)
  refine ⟨hi.re.congr (ae_of_all _ fun ξ => Complex.ofReal_re _), ?_⟩
  rw [← Complex.ofReal_inj, ← integral_complex_ofReal]
  calc
    _ = ∫ ξ, ∫ z, G ξ z ∂ν.prod ν := integral_congr_ae (ae_of_all _ fun ξ => (he ξ).symm)
    _ = ∫ z, ∫ ξ, G ξ z ∂volume ∂ν.prod ν := integral_integral_swap hG
    _ = ∫ z : E m × E m, (((Real.pi / b) ^ ((m : ℝ) / 2) *
        Real.exp (-(Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2 / b)) : ℝ) : ℂ) ∂ν.prod ν :=
      integral_congr_ae (ae_of_all _ hz)
    _ = _ := by rw [integral_complex_ofReal, integral_const_mul]

/-- The mass of a ball of radius t 2^l, also when the radius exceeds one. -/
private lemma os_ball {m : ℕ} {ν : Measure (E m)} {u M t : ℝ} (hM : 0 < M)
    (hm : ν univ ≤ ENNReal.ofReal M) (hg : AllScaleBallBound ν u M) (ht : 0 < t) (ht1 : t ≤ 1)
    (x : E m) (l : ℕ) :
    ν (Metric.closedBall x (t * 2 ^ l)) ≤ ENNReal.ofReal (M * t ^ u * ((2:ℝ) ^ |u|) ^ l) := by
  have h2 : ((2:ℝ) ^ |u|) ^ l = ((2:ℝ) ^ l) ^ |u| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hl : (1:ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  rw [h2]
  rcases le_total (t * 2 ^ l) 1 with h | h
  · refine (hg _ (by positivity) h x).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow ht.le (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (le_abs_self u))
      (by positivity)
  · refine (measure_mono (subset_univ _)).trans (hm.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_assoc]
    refine le_mul_of_one_le_right hM.le ?_
    calc (1:ℝ) ≤ (t * 2 ^ l) ^ |u| := Real.one_le_rpow h (abs_nonneg u)
      _ = t ^ |u| * (2 ^ l) ^ |u| := Real.mul_rpow ht.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge ht ht1 (le_abs_self u)) (by positivity)

/-- The Gaussian lies below a sum of indicators of the dyadic balls. -/
private lemma os_kernel (N : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    ∃ l : ℕ, r ≤ t * 2 ^ l ∧ Real.exp (-(Real.pi ^ 2 * r ^ 2 / t ^ 2)) ≤
      (N.factorial * 2 ^ N : ℝ) * ((1/2 : ℝ) ^ N) ^ l := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (r / t) (show (1 : ℝ) < 2 by norm_num)
  have hex : ∃ l : ℕ, r ≤ t * 2 ^ l := ⟨L, by rw [mul_comm]; exact ((div_lt_iff₀ ht).mp hL).le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hf : (1:ℝ) ≤ N.factorial := by exact_mod_cast N.factorial_pos
  rcases h : Nat.find hex with _ | l
  · rw [pow_zero, mul_one]
    refine (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans ?_
    exact one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ (by norm_num))
  · have hlt : t * 2 ^ l < r := lt_of_not_ge (Nat.find_min hex (by omega))
    have hs : (2:ℝ) ^ l < r / t := by rw [lt_div_iff₀ ht, mul_comm]; exact hlt
    have h1 : (1:ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
    have hq : (2:ℝ) ^ l ≤ Real.pi ^ 2 * r ^ 2 / t ^ 2 := by
      rw [mul_div_assoc, ← div_pow]
      have hp : (1:ℝ) ≤ Real.pi ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
      nlinarith [mul_self_nonneg (r / t)]
    have hp0 : (0:ℝ) < 2 ^ l := by positivity
    refine (Real.exp_le_exp.mpr (neg_le_neg hq)).trans ?_
    have he := Real.pow_div_factorial_le_exp ((2:ℝ) ^ l) hp0.le N
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) he).trans (le_of_eq ?_)
    rw [inv_div, one_div, inv_pow, inv_pow, pow_succ, ← pow_mul, ← pow_mul, mul_comm N l]
    field_simp

/-- Uniform bound for the Gaussian potential. -/
private lemma os_potential {m : ℕ} (u M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : Measure (E m), ν univ ≤ ENNReal.ofReal M → AllScaleBallBound ν u M →
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : E m,
      (∫⁻ y, ENNReal.ofReal (Real.exp (-(Real.pi ^ 2 * ‖x - y‖ ^ 2 / t ^ 2))) ∂ν) ≤
        ENNReal.ofReal (C * t ^ u) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (|u| + 1)
  let D : ℝ := N.factorial * 2 ^ N
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * M * 2, by positivity, fun ν hm hg t ht ht1 x => ?_⟩
  have htu : 0 < t ^ u := Real.rpow_pos_of_pos ht u
  calc
    _ ≤ ∫⁻ y, ∑' l : ℕ, (Metric.closedBall x (t * 2 ^ l)).indicator
        (fun _ => ENNReal.ofReal (D * ((1/2 : ℝ) ^ N) ^ l)) y ∂ν := by
      refine lintegral_mono fun y => ?_
      obtain ⟨l, hl, hb⟩ := os_kernel N ht (norm_nonneg (x - y))
      refine (ENNReal.ofReal_le_ofReal hb).trans ?_
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum l)
      rw [indicator_of_mem]
      rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    _ = ∑' l : ℕ, ENNReal.ofReal (D * ((1/2 : ℝ) ^ N) ^ l) *
        ν (Metric.closedBall x (t * 2 ^ l)) := by
      rw [lintegral_tsum fun l => (measurable_const.indicator
        Metric.isClosed_closedBall.measurableSet).aemeasurable]
      refine tsum_congr fun l => ?_
      rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    _ ≤ ∑' l : ℕ, ENNReal.ofReal (D * M * t ^ u * (1/2 : ℝ) ^ l) := by
      refine ENNReal.tsum_le_tsum fun l => ?_
      refine (mul_le_mul_right (os_ball hM hm hg ht ht1 x l) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb : (1/2 : ℝ) ^ N * (2:ℝ) ^ |u| ≤ 1/2 := by
        have h1 : (2:ℝ) ^ |u| * 2 ≤ 2 ^ N := by
          rw [← Real.rpow_natCast, ← Real.rpow_add_one (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hN
        rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
        linarith
      calc _ = D * M * t ^ u * ((1/2 : ℝ) ^ N * (2:ℝ) ^ |u|) ^ l := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb l)
          (by positivity)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity)
        (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
      congr 1
      ring

/-- A ball bound on a finite measure controls its Fourier square on each annulus. -/
theorem out_square (m : ℕ) (h M : ℝ) (hh : 0 ≤ h) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : Measure (E m), ν univ ≤ ENNReal.ofReal M →
      AllScaleBallBound ν ((m:ℝ)-h) M → ∀ i : ℕ, freqSquare ν i ≤ ENNReal.ofReal (C*side i^(-h)) := by
  obtain ⟨C, hC, hpot⟩ := os_potential (m := m) ((m:ℝ)-h) M hM
  let p : ℝ := Real.pi ^ ((m:ℝ)/2)
  have hp : 0 < p := by unfold p; positivity
  refine ⟨Real.exp 1 * (p * (C * M)), by positivity, fun ν hm hg i => ?_⟩
  have : IsFiniteMeasure ν := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  let t := side i
  have ht : 0 < t := by unfold t side; positivity
  have hti : t = ((2:ℝ) ^ i)⁻¹ := by unfold t side; rw [zpow_neg, zpow_natCast]
  have ht1 : t ≤ 1 := by rw [hti]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨hint, heq⟩ := os_gauss ν (b := t ^ 2) (by positivity)
  have hconst : (Real.pi / t ^ 2) ^ ((m:ℝ)/2) = p * t ^ (-(m:ℝ)) := by
    rw [Real.div_rpow Real.pi_pos.le (by positivity), ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht.le, Real.rpow_neg ht.le, div_eq_mul_inv]
    congr 3
    push_cast
    ring
  have hE : ENNReal.ofReal (∫ z : E m × E m,
      Real.exp (-(Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2 / t ^ 2)) ∂ν.prod ν) ≤
      ENNReal.ofReal (C * t ^ ((m:ℝ)-h) * M) := by
    have hc : Continuous (fun z : E m × E m =>
        Real.exp (-(Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2 / t ^ 2))) := by fun_prop
    have hi : Integrable (fun z : E m × E m =>
        Real.exp (-(Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2 / t ^ 2))) (ν.prod ν) := by
      refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
      lintegral_prod _ hc.measurable.ennreal_ofReal.aemeasurable]
    refine (lintegral_mono fun x => hpot ν hm hg t ht ht1 x).trans ?_
    rw [lintegral_const, ENNReal.ofReal_mul (p := C * t ^ ((m:ℝ)-h)) (by positivity)]
    exact mul_le_mul_right hm _
  calc
    freqSquare ν i ≤ ∫⁻ ξ in shell m i, ENNReal.ofReal (Real.exp 1 *
        (Real.exp (-t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun ν ((2 * Real.pi) • ξ)‖ ^ 2)) := by
      unfold freqSquare magnitude
      have hS : MeasurableSet (shell m i) :=
        (measurableSet_le measurable_id.norm measurable_const).inter
          ((MeasurableSet.const _).union (measurableSet_lt measurable_const measurable_id.norm))
      refine setLIntegral_mono' hS fun ξ hξ => ?_
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← mul_assoc, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) ?_)
      refine Real.one_le_exp ?_
      have h1 : t * ‖ξ‖ ≤ 1 := by
        rw [hti, inv_mul_le_iff₀ (by positivity), mul_one]
        exact hξ.1
      have h2 : (t * ‖ξ‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1
      nlinarith
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (Real.exp 1 *
        (Real.exp (-t ^ 2 * ‖ξ‖ ^ 2) * ‖charFun ν ((2 * Real.pi) • ξ)‖ ^ 2)) :=
      setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp 1 * (p * t ^ (-(m:ℝ)))) * ENNReal.ofReal (∫ z : E m × E m,
        Real.exp (-(Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2 / t ^ 2)) ∂ν.prod ν) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
        (ae_of_all _ fun _ => by positivity), integral_const_mul, heq, hconst,
        ← ENNReal.ofReal_mul (by positivity), mul_assoc (Real.exp 1)]
    _ ≤ ENNReal.ofReal (Real.exp 1 * (p * t ^ (-(m:ℝ)))) *
        ENNReal.ofReal (C * t ^ ((m:ℝ)-h) * M) := mul_le_mul_right hE _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hr : t ^ (-(m:ℝ)) * t ^ ((m:ℝ)-h) = t ^ (-h) := by
        rw [← Real.rpow_add ht]
        congr 1
        ring
      change _ = _ * t ^ (-h)
      rw [← hr]
      ring

/-- The lowest band is bounded by the square of the mass. -/
theorem low_square (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (E m)) [IsFiniteMeasure ν],
    freqSquare ν 0 ≤ ENNReal.ofReal C * (ν univ)^2 := by
  have hv : volume (Metric.closedBall (0 : E m) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  refine ⟨(volume (Metric.closedBall (0 : E m) 1)).toReal + 1, by positivity, fun ν _ => ?_⟩
  have hsub : shell m 0 ⊆ Metric.closedBall (0 : E m) 1 := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using hξ.1
  have hb (ξ : E m) : magnitude ν ξ ≤ ν univ := by
    refine (ENNReal.ofReal_le_ofReal (norm_charFun_le _)).trans ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  calc
    freqSquare ν 0 ≤ ∫⁻ _ in shell m 0, (ν univ) ^ 2 :=
      lintegral_mono fun ξ => pow_le_pow_left' (hb ξ) 2
    _ = (ν univ) ^ 2 * volume (shell m 0) := by rw [setLIntegral_const]
    _ ≤ (ν univ) ^ 2 * ENNReal.ofReal ((volume (Metric.closedBall (0 : E m) 1)).toReal + 1) := by
      refine mul_le_mul_right ((measure_mono hsub).trans ?_) _
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hv]
      exact le_self_add
    _ = _ := mul_comm _ _

end NullSections
