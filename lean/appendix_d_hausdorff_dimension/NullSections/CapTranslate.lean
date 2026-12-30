-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.CapSpectrum
public import NullSections.CapQuotient
public import NullSections.ProjectFlag

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.CapTranslate

/-! ### Fourier gain for a cap, via coordinate translations -/

open CapSpectrum (transform continuous_transform memLp_transform integral_norm_sq)
open CapQuotient

variable {d : ℕ} {g : E d → ℝ} {H L t : ℝ}

/-- Subtracting the two quotients cancels their mixed term. -/
theorem cap_contraction (hH : 0 < H) (hg : ∀ x, 0 ≤ g x) (x y : E d) :
    ‖cap H g g x - cap H g g y‖ ≤ ‖g x - g y‖ := by
  have hx := denom_pos hH (hg x)
  have hy := denom_pos hH (hg y)
  have he : cap H g g x - cap H g g y =
      (g x - g y) / ((1 + g x / H) * (1 + g y / H)) := by
    rw [cap, cap, div_sub_div _ _ hx.ne' hy.ne']
    congr 1
    ring
  rw [he, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hx hy), Real.norm_eq_abs]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (div_nonneg (hg x) hH.le))
    (le_add_of_nonneg_right (div_nonneg (hg y) hH.le)))

private def diff (g : E d → ℝ) (v x : E d) := g (x - v) - g x

private theorem integrable_diff (h₁ : Integrable g) (v : E d) : Integrable (diff g v) :=
  ((measurePreserving_sub_right volume v).integrable_comp_of_integrable h₁).sub h₁

private theorem memLp_diff (h₂ : MemLp g 2) (v : E d) : MemLp (diff g v) 2 :=
  (h₂.comp_measurePreserving (measurePreserving_sub_right volume v)).sub h₂

private def energy (g : E d → ℝ) (ξ : E d) :=
  ENNReal.ofReal (‖transform g ξ‖ ^ 2)

private theorem measurable_energy (h₁ : Integrable g) : Measurable (energy g) :=
  ((continuous_transform h₁).measurable.norm.pow_const 2).ennreal_ofReal

private theorem total_energy (h₁ : Integrable g) (h₂ : MemLp g 2) :
    (∫⁻ ξ, energy g ξ) =
      ENNReal.ofReal ((2 * Real.pi) ^ d * ∫ x, ‖g x‖ ^ 2) := by
  rw [← integral_norm_sq h₁ h₂]
  exact (ofReal_integral_eq_lintegral_ofReal (memLp_transform h₁ h₂).norm.integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

/-- Plancherel transfers contraction of physical differences to their Fourier energies. -/
private theorem diff_contraction (hH : 0 < H) (hg : ∀ x, 0 ≤ g x)
    (h₁ : Integrable g) (h₂ : MemLp g 2) (v : E d) :
    (∫⁻ ξ, energy (diff (cap H g g) v) ξ) ≤ ∫⁻ ξ, energy (diff g v) ξ := by
  have hc₁ := integrable_cap hH h₁ h₁.aestronglyMeasurable (ae_of_all _ hg)
  have hc₂ := memLp_cap hH h₂ h₁.aestronglyMeasurable (ae_of_all _ hg)
  rw [total_energy (integrable_diff hc₁ v) (memLp_diff hc₂ v),
    total_energy (integrable_diff h₁ v) (memLp_diff h₂ v)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact integral_mono (memLp_diff hc₂ v).norm.integrable_sq
    (memLp_diff h₂ v).norm.integrable_sq fun x ↦
      pow_le_pow_left₀ (norm_nonneg _) (cap_contraction hH hg (x - v) x) 2

private def phase (u : ℝ) : ℂ := Complex.exp (Complex.I * u) - 1

private theorem integrable_phase (h₁ : Integrable g) (ξ : E d) :
    Integrable (fun x ↦ (g x : ℂ) * Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)) := by
  apply h₁.ofReal.mul_bdd (c := 1) (by fun_prop)
  exact ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le

private theorem transform_diff (h₁ : Integrable g) (v ξ : E d) :
    transform (diff g v) ξ = phase (inner ℝ v ξ) * transform g ξ := by
  have hv : Integrable (fun x ↦ g (x - v)) :=
    (measurePreserving_sub_right volume v).integrable_comp_of_integrable h₁
  unfold transform diff phase
  simp_rw [Complex.ofReal_sub, sub_mul]
  rw [integral_sub (integrable_phase hv ξ) (integrable_phase h₁ ξ), one_mul,
    ← integral_add_right_eq_self (fun x ↦ (g (x - v) : ℂ) *
      Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)) v, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [add_sub_cancel_right, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add,
    mul_comm Complex.I]
  ring

private def step (t L : ℝ) (j : Fin d) : E d :=
  (t / L) • EuclideanSpace.single j 1

private theorem norm_sq_step (h₁ : Integrable g) (t L : ℝ) (j : Fin d) (ξ : E d) :
    ‖transform (diff g (step t L j)) ξ‖ ^ 2 =
      ‖phase (t / L * ξ j)‖ ^ 2 * ‖transform g ξ‖ ^ 2 := by
  rw [transform_diff h₁, norm_mul, mul_pow]
  simp only [step, real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul]

private theorem phase_lower {u : ℝ} (hu : |u| ≤ 1) : u ^ 2 ≤ 4 * ‖phase u‖ ^ 2 := by
  have hs : |u| ≤ 2 * ‖phase u‖ := by
    have hp : (1 : ℝ) / 2 ≤ 2 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    have hu' : |u / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.two_le_pi]
    have hb := (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans
      (Real.mul_abs_le_abs_sin hu')
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
    rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rwa [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h

private theorem coord_bound (ht : 0 < t) (hL : 1 ≤ L) (ξ : E d) (j : Fin d) :
    |t / L * ξ j| ≤ t / L * ‖ξ‖ := by
  have hp := div_nonneg ht.le (zero_le_one.trans hL)
  rw [abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ j) hp

/-- On the annulus every phase argument lies in the unit interval in absolute
value. Summing the squared coordinate bounds recovers the full Euclidean norm. -/
private theorem annulus_lower (ht : 0 < t) (hL : 1 ≤ L) (ξ : E d)
    (hlo : 1 / 2 ≤ t * ‖ξ‖) (hhi : t * ‖ξ‖ ≤ L) :
    1 ≤ 16 * L ^ 2 * ∑ j : Fin d, ‖phase (t / L * ξ j)‖ ^ 2 := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hunit : t / L * ‖ξ‖ ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp, one_mul]
    exact hhi
  calc
    1 ≤ 4 * (t * ‖ξ‖) ^ 2 := by
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hlo 2]
    _ = 4 * L ^ 2 * ∑ j, (t / L * ξ j) ^ 2 := by
      simp_rw [mul_pow (t / L) (ξ _), ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      field_simp
    _ ≤ 4 * L ^ 2 * ∑ j, 4 * ‖phase (t / L * ξ j)‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun j _ ↦ phase_lower ((coord_bound ht hL ξ j).trans hunit)
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem annulus_energy (ht : 0 < t) (hL : 1 ≤ L) (h₁ : Integrable g)
    (ξ : E d) (hlo : 1 / 2 ≤ t * ‖ξ‖) (hhi : t * ‖ξ‖ ≤ L) :
    energy g ξ ≤ ENNReal.ofReal (16 * L ^ 2) *
      ∑ j : Fin d, energy (diff g (step t L j)) ξ := by
  unfold energy
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [norm_sq_step h₁]
  rw [← Finset.sum_mul, ← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (annulus_lower ht hL ξ hlo hhi)

private theorem annulus_integral (ht : 0 < t) (hL : 1 ≤ L) (h₁ : Integrable g) :
    (∫⁻ ξ in {ξ : E d | 1 / 2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ L}, energy g ξ) ≤
      ENNReal.ofReal (16 * L ^ 2) *
        ∑ j : Fin d, ∫⁻ ξ, energy (diff g (step t L j)) ξ := by
  have hm : Measurable (fun ξ : E d ↦ t * ‖ξ‖) := by fun_prop
  have hs : MeasurableSet {ξ : E d | 1 / 2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ L} :=
    (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  rw [← lintegral_finsetSum _ (f := fun j ↦ energy (diff g (step t L j)))
      (fun _ _ ↦ measurable_energy (integrable_diff h₁ _)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (setLIntegral_mono' hs fun ξ hξ ↦
    annulus_energy ht hL h₁ ξ hξ.1 hξ.2).trans (setLIntegral_le_lintegral _ _)

private theorem phase_upper (u : ℝ) : ‖phase u‖ ^ 2 ≤ 4 := by
  have h : ‖phase u‖ ≤ 2 := by
    unfold phase
    refine (norm_sub_le _ _).trans ?_
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

private theorem phase_low (ht : 0 < t) (hL : 1 ≤ L) (ξ : E d)
    (hξ : t * ‖ξ‖ ^ 2 ≤ 1) (j : Fin d) : ‖phase (t / L * ξ j)‖ ^ 2 ≤ t := by
  have h : ‖phase (t / L * ξ j)‖ ≤ t * ‖ξ‖ := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs]
    exact (coord_bound ht hL ξ j).trans
      (mul_le_mul_of_nonneg_right (div_le_self ht.le hL) (norm_nonneg _))
  calc
    _ ≤ (t * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = t * (t * ‖ξ‖ ^ 2) := by ring
    _ ≤ t := mul_le_of_le_one_right ht.le hξ

/-- A single translated difference costs at most four times the tail
plus the low frequency contribution of order `t`. -/
private theorem diff_upper (ht : 0 < t) (hL : 1 ≤ L) (h₁ : Integrable g)
    (j : Fin d) :
    (∫⁻ ξ, energy (diff g (step t L j)) ξ) ≤ ENNReal.ofReal 4 *
      (ENNReal.ofReal t * (∫⁻ ξ, energy g ξ) +
        ∫⁻ ξ in {ξ : E d | 1 ≤ t * ‖ξ‖ ^ 2}, energy g ξ) := by
  let S := {ξ : E d | 1 ≤ t * ‖ξ‖ ^ 2}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (show Measurable (fun ξ : E d ↦ t * ‖ξ‖ ^ 2) by fun_prop)
  have hm : Measurable (fun ξ ↦ ENNReal.ofReal t * energy g ξ) :=
    measurable_const.mul (measurable_energy h₁)
  rw [← lintegral_indicator hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ξ
  dsimp only
  have he : energy (diff g (step t L j)) ξ =
      ENNReal.ofReal (‖phase (t / L * ξ j)‖ ^ 2) * energy g ξ := by
    rw [energy, norm_sq_step h₁, ENNReal.ofReal_mul (sq_nonneg _)]
    rfl
  rw [he]
  by_cases hξ : ξ ∈ S
  · rw [Set.indicator_of_mem hξ]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (phase_upper _)) le_add_self
  · have hl : t * ‖ξ‖ ^ 2 ≤ 1 := le_of_not_ge hξ
    have hb : ‖phase (t / L * ξ j)‖ ^ 2 ≤ 4 * t := by
      linarith [phase_low ht hL ξ hl j]
    rw [Set.indicator_of_notMem hξ, add_zero, ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _

/-- Uniform Fourier gain for the simple cap `g / (1 + g / H)`. The estimate
holds for every positive translation scale, including `t > 1`. -/
theorem gain (hL : 1 ≤ L) (ht : 0 < t) (hH : 0 < H)
    (hg : ∀ x, 0 ≤ g x) (h₁ : Integrable g) (h₂ : MemLp g 2) :
    (∫⁻ ξ in {ξ : E d | 1 / 2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ L},
      ENNReal.ofReal (‖transform (cap H g g) ξ‖ ^ 2)) ≤
    ENNReal.ofReal (64 * d * L ^ 2) *
      (ENNReal.ofReal t * (∫⁻ ξ, ENNReal.ofReal (‖transform g ξ‖ ^ 2)) +
        ∫⁻ ξ in {ξ : E d | 1 ≤ t * ‖ξ‖ ^ 2}, ENNReal.ofReal (‖transform g ξ‖ ^ 2)) := by
  have hc := integrable_cap hH h₁ h₁.aestronglyMeasurable (ae_of_all _ hg)
  refine (annulus_integral ht hL hc).trans ?_
  have hj (j : Fin d) := (diff_contraction hH hg h₁ h₂ (step t L j)).trans
    (diff_upper ht hL h₁ j)
  refine (mul_le_mul_right (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hj j)) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ← mul_assoc, show (64 : ℝ) * d * L ^ 2 = 16 * L ^ 2 * d * 4 by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * L ^ 2 * d),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * L ^ 2), ENNReal.ofReal_natCast]
  rfl

/-- The constant can be fixed before choosing the density, scale and cap height. -/
theorem exists_gain (hd : 1 ≤ d) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : E d → ℝ), (∀ x, 0 ≤ g x) → Integrable g → MemLp g 2 →
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ H : ℝ, 0 < H →
        (∫⁻ ξ in {ξ : E d | 1 / 2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ L},
          ENNReal.ofReal (‖transform (cap H g g) ξ‖ ^ 2)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal t * (∫⁻ ξ, ENNReal.ofReal (‖transform g ξ‖ ^ 2)) +
            ∫⁻ ξ in {ξ : E d | 1 ≤ t * ‖ξ‖ ^ 2}, ENNReal.ofReal (‖transform g ξ‖ ^ 2)) := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hd' : 0 < d := hd
  exact ⟨64 * d * L ^ 2, by positivity,
    fun _ hg h₁ h₂ _ ht _ _ hH ↦ gain hL ht hH hg h₁ h₂⟩

/-- The characteristic function of a density uses precisely this angular frequency. -/
theorem charFun_withDensity_eq_transform (hm : Measurable g) (hg : ∀ x, 0 ≤ g x) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) = transform g := by
  funext ξ
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), transform]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hg x), Complex.real_smul]

/-- The same gain in the measure convention of `flagFourierSquare`. -/
theorem charFun_gain (hL : 1 ≤ L) (ht : 0 < t) (hH : 0 < H)
    (hg : ∀ x, 0 ≤ g x) (hm : Measurable g) (h₁ : Integrable g) (h₂ : MemLp g 2) :
    (∫⁻ ξ in {ξ : E d | 1 / 2 ≤ t * ‖ξ‖ ∧ t * ‖ξ‖ ≤ L},
      ENNReal.ofReal (‖charFun
        (volume.withDensity fun x ↦ ENNReal.ofReal (cap H g g x)) ξ‖ ^ 2)) ≤
    ENNReal.ofReal (64 * d * L ^ 2) *
      (ENNReal.ofReal t * flagFourierSquare (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) +
        ∫⁻ ξ in {ξ : E d | 1 ≤ t * ‖ξ‖ ^ 2},
          ENNReal.ofReal (‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ξ‖ ^ 2)) := by
  have hc : ∀ x, 0 ≤ cap H g g x := fun x ↦ (cap_bounds hH (hg x) le_rfl).1
  rw [flagFourierSquare, charFun_withDensity_eq_transform (measurable_cap H hm hm) hc,
    charFun_withDensity_eq_transform hm hg]
  exact gain hL ht hH hg h₁ h₂

end NullSections.CapTranslate
