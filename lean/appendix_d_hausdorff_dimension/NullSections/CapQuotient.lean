-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections.CapQuotient

/-! ### Fractional density cap and loss of mass -/

variable {X : Type*} {M : ℝ} {g D : X → ℝ}

/-- The same cap applies to signed partial sums and to the limiting density. -/
def cap (M : ℝ) (g D : X → ℝ) (x : X) : ℝ := g x / (1 + D x / M)

theorem denom_pos (hM : 0 < M) {d : ℝ} (hd : 0 ≤ d) : 0 < 1 + d / M := by
  positivity

theorem cap_mul (hM : 0 < M) {x : X} (hD : 0 ≤ D x) :
    cap M g D x * (1 + D x / M) = g x :=
  div_mul_cancel₀ _ (denom_pos hM hD).ne'

theorem abs_cap_le (hM : 0 < M) {x : X} (hD : 0 ≤ D x) :
    |cap M g D x| ≤ |g x| := by
  rw [cap, abs_div, abs_of_pos (denom_pos hM hD)]
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (div_nonneg hD hM.le))

theorem abs_cap_le_M (hM : 0 < M) {x : X} (hle : |g x| ≤ D x) :
    |cap M g D x| ≤ M := by
  have hp := denom_pos hM ((abs_nonneg _).trans hle)
  rw [cap, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_add, mul_one,
    mul_div_cancel₀ _ hM.ne']
  exact hle.trans (le_add_of_nonneg_left hM.le)

theorem cap_bounds (hM : 0 < M) {x : X} (hg : 0 ≤ g x) (hle : g x ≤ D x) :
    0 ≤ cap M g D x ∧ cap M g D x ≤ min (g x) M := by
  have hD := hg.trans hle
  refine ⟨div_nonneg hg (denom_pos hM hD).le, le_min ?_ ?_⟩
  · exact (le_abs_self _).trans ((abs_cap_le hM hD).trans_eq (abs_of_nonneg hg))
  · exact (le_abs_self _).trans (abs_cap_le_M hM ((abs_of_nonneg hg).trans_le hle))

theorem support_cap_subset (M : ℝ) (g D : X → ℝ) :
    Function.support (cap M g D) ⊆ Function.support g := by
  intro x hx h
  exact hx (by simp [cap, h])

theorem support_cap (hM : 0 < M) (g : X → ℝ) (hD : ∀ x, 0 ≤ D x) :
    Function.support (cap M g D) = Function.support g := by
  refine (support_cap_subset _ _ _).antisymm ?_
  exact fun x hx ↦ div_ne_zero hx (denom_pos hM (hD x)).ne'

theorem tsupport_cap [TopologicalSpace X] (hM : 0 < M) (g : X → ℝ) (hD : ∀ x, 0 ≤ D x) :
    tsupport (cap M g D) = tsupport g := by
  simp only [tsupport, support_cap hM g hD]

theorem loss_bound (hM : 0 < M) {x : X} (hg : 0 ≤ g x) (hle : g x ≤ D x) :
    0 ≤ g x - cap M g D x ∧ g x - cap M g D x ≤ g x * D x / M := by
  have hh := (cap_bounds hM hg hle).2.trans (min_le_left _ _)
  refine ⟨sub_nonneg.mpr hh, ?_⟩
  calc
    g x - cap M g D x = cap M g D x * (D x / M) := by
      have he := cap_mul (g := g) hM (hg.trans hle)
      rw [mul_add, mul_one] at he
      exact sub_eq_of_eq_add' he.symm
    _ ≤ g x * (D x / M) := mul_le_mul_of_nonneg_right hh (div_nonneg (hg.trans hle) hM.le)
    _ = _ := (mul_div_assoc _ _ _).symm

/-- The increment formula uses the new denominator and the previous capped value. -/
theorem cap_sub (hM : 0 < M) {G A : X → ℝ} {x : X} (hA : 0 ≤ A x) (hD : 0 ≤ D x) :
    cap M g D x - cap M G A x =
      (1 + D x / M)⁻¹ * (g x - G x) -
      (1 + D x / M)⁻¹ * (D x - A x) * cap M G A x / M := by
  rw [cap, cap]
  have hp := (denom_pos hM hD).ne'
  have hq := (denom_pos hM hA).ne'
  field_simp
  ring

section Measure

variable [MeasurableSpace X] {μ : Measure X}

theorem measurable_cap (M : ℝ) (hg : Measurable g) (hD : Measurable D) :
    Measurable (cap M g D) := by
  unfold cap
  fun_prop

theorem aestronglyMeasurable_cap (M : ℝ) (hg : AEStronglyMeasurable g μ)
    (hD : AEStronglyMeasurable D μ) : AEStronglyMeasurable (cap M g D) μ :=
  hg.div₀ (aestronglyMeasurable_const.add (hD.div₀ aestronglyMeasurable_const))

theorem ae_support_cap (M : ℝ) (D : X → ℝ) {s : Set X} (hg : ∀ᵐ x ∂μ, x ∉ s → g x = 0) :
    ∀ᵐ x ∂μ, x ∉ s → cap M g D x = 0 := by
  filter_upwards [hg] with x hx hxs
  simp [cap, hx hxs]

theorem cap_bounds_ae (hM : 0 < M) (h0 : 0 ≤ᵐ[μ] g) (hle : g ≤ᵐ[μ] D) :
    ∀ᵐ x ∂μ, 0 ≤ cap M g D x ∧ cap M g D x ≤ min (g x) M := by
  filter_upwards [h0, hle] with x hx hxd
  exact cap_bounds hM hx hxd

theorem memLp_cap {p : ℝ≥0∞} (hM : 0 < M) (hg : MemLp g p μ)
    (hD : AEStronglyMeasurable D μ) (h0 : 0 ≤ᵐ[μ] D) : MemLp (cap M g D) p μ := by
  refine hg.of_le (aestronglyMeasurable_cap M hg.aestronglyMeasurable hD) ?_
  filter_upwards [h0] with x hx
  exact abs_cap_le hM hx

theorem integrable_cap (hM : 0 < M) (hg : Integrable g μ)
    (hD : AEStronglyMeasurable D μ) (h0 : 0 ≤ᵐ[μ] D) : Integrable (cap M g D) μ :=
  memLp_one_iff_integrable.mp (memLp_cap hM (memLp_one_iff_integrable.mpr hg) hD h0)

/-- Even when the density is only in L² on an infinite measure space, the loss is in L¹. -/
theorem integrable_loss (hM : 0 < M) (hg : MemLp g 2 μ) (hD : MemLp D 2 μ)
    (h0 : 0 ≤ᵐ[μ] g) (hle : g ≤ᵐ[μ] D) : Integrable (fun x ↦ g x - cap M g D x) μ := by
  refine ((hg.integrable_mul hD).div_const M).mono'
    (hg.aestronglyMeasurable.sub
      (aestronglyMeasurable_cap M hg.aestronglyMeasurable hD.aestronglyMeasurable)) ?_
  filter_upwards [h0, hle] with x hx hxd
  obtain ⟨ha, hb⟩ := loss_bound hM hx hxd
  rwa [Real.norm_of_nonneg ha]

theorem integral_loss_le (hM : 0 < M) (hg : MemLp g 2 μ) (hD : MemLp D 2 μ)
    (h0 : 0 ≤ᵐ[μ] g) (hle : g ≤ᵐ[μ] D) :
    (∫ x, g x - cap M g D x ∂μ) ≤
      Real.sqrt (∫ x, g x ^ 2 ∂μ) * Real.sqrt (∫ x, D x ^ 2 ∂μ) / M := by
  calc
    _ ≤ ∫ x, g x * D x / M ∂μ := by
      refine integral_mono_ae (integrable_loss hM hg hD h0 hle)
        ((hg.integrable_mul hD).div_const M) ?_
      filter_upwards [h0, hle] with x hx hxd
      exact (loss_bound hM hx hxd).2
    _ = (∫ x, g x * D x ∂μ) / M := integral_div _ _
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hM.le
      have hp : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hp h0 (h0.trans hle)
        (by simpa using hg) (by simpa using hD)
      simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hcs

theorem eLpNorm_two_eq {f : X → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, one_div]

/-- L¹ form of the loss estimate, also valid for the joint measure on planes and points. -/
theorem lpNorm_loss_le (hM : 0 < M) (hg : MemLp g 2 μ) (hD : MemLp D 2 μ)
    (h0 : 0 ≤ᵐ[μ] g) (hle : g ≤ᵐ[μ] D) :
    lpNorm (g - cap M g D) 1 μ ≤ lpNorm g 2 μ * lpNorm D 2 μ / M := by
  have hi : Integrable (g - cap M g D) μ := integrable_loss hM hg hD h0 hle
  rw [lpNorm_one_eq_integral_norm hi.aestronglyMeasurable, ← toReal_eLpNorm,
    ← toReal_eLpNorm, eLpNorm_two_eq hg, eLpNorm_two_eq hD,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_loss_le hM hg hD h0 hle)
  filter_upwards [h0, hle] with x hx hxd
  exact Real.norm_of_nonneg (loss_bound hM hx hxd).1

/-! ### Dominated convergence for signed partial sums -/

/-- Apply dominated convergence to the squared errors, with majorant `(2 * D)²`. -/
theorem tendsto_sq_of_dominated {F : ℕ → X → ℝ} {f : X → ℝ} (hD : MemLp D 2 μ)
    (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ D x) (hb' : ∀ᵐ x ∂μ, |f x| ≤ D x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ ∫ x, (F n x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero X ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (F := fun n x ↦ (F n x - f x) ^ 2)
    (f := fun _ ↦ (0 : ℝ)) (fun x ↦ (2 * D x) ^ 2)
    (fun n ↦ ((hF n).sub hf).integrable_sq.aestronglyMeasurable)
    (hD.const_mul 2).integrable_sq ?_ ?_
  · intro n
    filter_upwards [hb n, hb'] with x hx hx'
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add hx hx')
  · filter_upwards [hl] with x hx
    simpa using (hx.sub (tendsto_const_nhds (x := f x))).pow 2

/-- No measurability or L² hypothesis on the limiting numerator is needed.
It follows from convergence and domination, as does the bound on the limiting cap. -/
theorem tendsto_cap_L2 {G A : ℕ → X → ℝ} (hM : 0 < M) (hD : MemLp D 2 μ)
    (hG : ∀ n, AEStronglyMeasurable (G n) μ) (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |G n x| ≤ A n x ∧ A n x ≤ D x)
    (hgl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x)))
    (hdl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ A n x) atTop (𝓝 (D x))) :
    (∀ n, MemLp (cap M (G n) (A n)) 2 μ) ∧ MemLp (cap M g D) 2 μ ∧
      Tendsto (fun n ↦ eLpNorm (cap M (G n) (A n) - cap M g D) 2 μ) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂μ, |g x| ≤ D x := by
    filter_upwards [hgl, ae_all_iff.mpr hb] with x hx hbx
    exact le_of_tendsto hx.abs (.of_forall fun n ↦ (hbx n).1.trans (hbx n).2)
  have hbd (n : ℕ) : ∀ᵐ x ∂μ, |cap M (G n) (A n) x| ≤ D x := by
    filter_upwards [hb n] with x hx
    exact (abs_cap_le hM ((abs_nonneg _).trans hx.1)).trans (hx.1.trans hx.2)
  have hbd' : ∀ᵐ x ∂μ, |cap M g D x| ≤ D x := by
    filter_upwards [hlim] with x hx
    exact (abs_cap_le hM ((abs_nonneg _).trans hx)).trans hx
  have hF n : MemLp (cap M (G n) (A n)) 2 μ :=
    hD.mono' (aestronglyMeasurable_cap M (hG n) (hA n)) (hbd n)
  have hf : MemLp (cap M g D) 2 μ :=
    hD.mono' (aestronglyMeasurable_cap M (aestronglyMeasurable_of_tendsto_ae atTop hG hgl)
      hD.aestronglyMeasurable) hbd'
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ cap M (G n) (A n) x) atTop (𝓝 (cap M g D x)) := by
    filter_upwards [hgl, hdl, hlim] with x hx hy hz
    exact hx.div (tendsto_const_nhds.add (hy.div_const M))
      (denom_pos hM ((abs_nonneg _).trans hz)).ne'
  refine ⟨hF, hf, ?_⟩
  simp_rw [fun n ↦ eLpNorm_two_eq ((hF n).sub hf), Pi.sub_apply]
  simpa using ENNReal.tendsto_ofReal (tendsto_sq_of_dominated hD hF hf hbd hbd' hl).sqrt

/-- Convergence as elements of Mathlib's normed space `Lp ℝ 2 μ`. -/
theorem tendsto_cap_toLp {G A : ℕ → X → ℝ} (hM : 0 < M) (hD : MemLp D 2 μ)
    (hG : ∀ n, AEStronglyMeasurable (G n) μ) (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |G n x| ≤ A n x ∧ A n x ≤ D x)
    (hgl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x)))
    (hdl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ A n x) atTop (𝓝 (D x))) :
    ∃ hi : ∀ n, MemLp (cap M (G n) (A n)) 2 μ, ∃ hf : MemLp (cap M g D) 2 μ,
      Tendsto (fun n ↦ (hi n).toLp (cap M (G n) (A n))) atTop (𝓝 (hf.toLp (cap M g D))) := by
  obtain ⟨hi, hf, hl⟩ := tendsto_cap_L2 hM hD hG hA hb hgl hdl
  exact ⟨hi, hf, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hi _ hf).mpr hl⟩

end Measure

/-! ### Derivatives on the real line

Write `R` for the inverse length scale. We differentiate the identity `F * P = H`,
keeping the undifferentiated positive denominator on the left. This gives the
same estimate for the reciprocal, the normalized previous cap and the increment.
-/

section Derivatives

variable {n : ℕ} {R C B x : ℝ} {F P H : ℝ → ℝ}

private theorem leibniz_sum_le (k t : ℕ) (ht : t ≤ k + 1)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : ∀ i < t, |iteratedDeriv i F x| ≤ B * R ^ i)
    (hp : ∀ i < t, |iteratedDeriv (k - i) P x| ≤ C * R ^ (k - i)) :
    |∑ i ∈ Finset.range t, (k.choose i : ℝ) * iteratedDeriv i F x *
      iteratedDeriv (k - i) P x| ≤ 2 ^ k * B * C * R ^ k := by
  calc
    _ ≤ ∑ i ∈ Finset.range t, |(k.choose i : ℝ) * iteratedDeriv i F x *
          iteratedDeriv (k - i) P x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range t, (k.choose i : ℝ) * (B * C * R ^ k) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hik : i ≤ k := by omega
      rw [abs_mul, abs_mul, Nat.abs_cast]
      calc
        _ ≤ (k.choose i : ℝ) * (B * R ^ i) * (C * R ^ (k - i)) := by
          gcongr
          · exact hf i hi'
          · exact hp i hi'
        _ = _ := by
          rw [show R ^ k = R ^ i * R ^ (k - i) by rw [← pow_add, Nat.add_sub_of_le hik]]
          ring
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (B * C * R ^ k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) fun _ _ _ ↦ by positivity
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- A uniform constant for all derivative orders through `n` in the quotient rule. -/
def quotientFactor (n : ℕ) (C : ℝ) : ℝ := (1 + 2 ^ n * C) ^ n

theorem quotientFactor_nonneg (n : ℕ) (hC : 0 ≤ C) : 0 ≤ quotientFactor n C := by
  unfold quotientFactor
  positivity

theorem iteratedDeriv_quotient_le (hR : 0 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hF : ContDiff ℝ n F) (hP : ContDiff ℝ n P) (heq : F * P = H) (hp : 0 < P x)
    (hdP : ∀ j, 0 < j → j ≤ n → |iteratedDeriv j P x| ≤ C * P x * R ^ j)
    (hdH : ∀ j ≤ n, |iteratedDeriv j H x| ≤ B * R ^ j) :
    ∀ j ≤ n, |iteratedDeriv j F x| ≤ quotientFactor n C * (B / P x) * R ^ j := by
  let T : ℝ := 1 + 2 ^ n * C
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  suffices aux : ∀ j ≤ n, |iteratedDeriv j F x| ≤ T ^ j * (B / P x) * R ^ j by
    intro j hj
    refine (aux j hj).trans ?_
    change T ^ j * _ * _ ≤ T ^ n * _ * _
    gcongr
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    cases j with
    | zero =>
      have hh := hdH 0 hj
      rw [← heq, iteratedDeriv_zero, Pi.mul_apply, abs_mul, abs_of_pos hp, pow_zero, mul_one] at hh
      simpa only [iteratedDeriv_zero, pow_zero, one_mul, mul_one] using (le_div_iff₀ hp).mpr hh
    | succ k =>
      have hs := leibniz_sum_le (F := F) (P := P) (x := x) (k + 1) (k + 1)
        (Nat.le_succ _) hR (show 0 ≤ T ^ k * (B / P x) by positivity)
        (mul_nonneg hC hp.le)
        (fun i hi ↦ by
          have hik : i ≤ k := Nat.le_of_lt_succ hi
          refine (ih i hi (hi.le.trans hj)).trans ?_
          gcongr)
        (fun i hi ↦ hdP _ (Nat.sub_pos_of_lt hi) ((Nat.sub_le _ _).trans hj))
      have he := iteratedDeriv_mul (x := x) (n := k + 1)
        (hF.contDiffAt.of_le (by exact_mod_cast hj)) (hP.contDiffAt.of_le (by exact_mod_cast hj))
      rw [heq, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, iteratedDeriv_zero] at he
      apply (mul_le_mul_iff_left₀ hp).mp
      have he' := sub_eq_of_eq_add' he
      calc
        _ = |iteratedDeriv (k + 1) F x * P x| := by rw [abs_mul, abs_of_pos hp]
        _ = _ := congrArg abs he'.symm
        _ ≤ _ := (abs_sub _ _).trans (add_le_add (hdH _ hj) hs)
        _ = (1 + 2 ^ (k + 1) * C * T ^ k) * (B * R ^ (k + 1)) := by
          field_simp
        _ ≤ (T ^ k + 2 ^ n * C * T ^ k) * (B * R ^ (k + 1)) := by
          have htk := one_le_pow₀ hT (n := k)
          gcongr
          norm_num
        _ = T ^ (k + 1) * (B / P x) * R ^ (k + 1) * P x := by
          rw [pow_succ T]
          dsimp [T]
          field_simp

variable {G A g D : ℝ → ℝ}

theorem contDiff_cap (hM : 0 < M) (hg : ContDiff ℝ n g) (hD : ContDiff ℝ n D)
    (h0 : ∀ y, 0 ≤ D y) : ContDiff ℝ n (cap M g D) :=
  hg.div (contDiff_const.add (hD.div_const M)) fun y ↦ (denom_pos hM (h0 y)).ne'

private theorem denom_deriv_le (hM : 0 < M) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hd : ∀ j, 0 < j → j ≤ n → |iteratedDeriv j D x| ≤ C * D x * R ^ j)
    (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    |iteratedDeriv j (fun y ↦ 1 + D y / M) x| ≤ C * (1 + D x / M) * R ^ j := by
  rw [iteratedDeriv_const_add hj, iteratedDeriv_div_const, abs_div, abs_of_pos hM]
  calc
    _ ≤ C * D x * R ^ j / M := div_le_div_of_nonneg_right (hd j hj hjn) hM.le
    _ = C * (D x / M) * R ^ j := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

/-- The derivative bound retains the full reciprocal factor, even at large densities. -/
theorem iteratedDeriv_cap_le (hM : 0 < M) (hR : 0 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hg : ContDiff ℝ n g) (hD : ContDiff ℝ n D) (h0 : ∀ y, 0 ≤ D y)
    (hd : ∀ j, 0 < j → j ≤ n → |iteratedDeriv j D x| ≤ C * D x * R ^ j)
    (hnum : ∀ j ≤ n, |iteratedDeriv j g x| ≤ B * R ^ j) :
    ∀ j ≤ n, |iteratedDeriv j (cap M g D) x| ≤
      quotientFactor n C * (B / (1 + D x / M)) * R ^ j := by
  refine iteratedDeriv_quotient_le (P := fun y ↦ 1 + D y / M) hR hC hB
    (contDiff_cap hM hg hD h0) (contDiff_const.add (hD.div_const M)) ?_
    (denom_pos hM (h0 x)) (denom_deriv_le hM hR hC hd) hnum
  exact funext fun y ↦ cap_mul hM (h0 y)

theorem iteratedDeriv_reciprocal_le (hM : 0 < M) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hD : ContDiff ℝ n D) (h0 : ∀ y, 0 ≤ D y)
    (hd : ∀ j, 0 < j → j ≤ n → |iteratedDeriv j D x| ≤ C * D x * R ^ j) :
    ∀ j ≤ n, |iteratedDeriv j (fun y ↦ (1 + D y / M)⁻¹) x| ≤
      quotientFactor n C * (1 + D x / M)⁻¹ * R ^ j := by
  have hone : ∀ j ≤ n, |iteratedDeriv j (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 * R ^ j := by
    intro j _
    rw [iteratedDeriv_const]
    split
    · subst j; simp
    · rw [abs_zero]; positivity
  rw [show (fun y ↦ (1 + D y / M)⁻¹) = cap M (fun _ ↦ 1) D from
    funext fun _ ↦ (one_div _).symm]
  simpa only [one_div] using iteratedDeriv_cap_le hM hR hC zero_le_one
    contDiff_const hD h0 hd hone

theorem iteratedDeriv_cap_div_le (hM : 0 < M) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hG : ContDiff ℝ n G) (hA : ContDiff ℝ n A) (h0 : ∀ y, 0 ≤ A y)
    (hd : ∀ j, 0 < j → j ≤ n → |iteratedDeriv j A x| ≤ C * A x * R ^ j)
    (hnum : ∀ j ≤ n, |iteratedDeriv j G x| ≤ C * A x * R ^ j) :
    ∀ j ≤ n, |iteratedDeriv j (fun y ↦ cap M G A y / M) x| ≤
      quotientFactor n C * C * R ^ j := by
  intro j hj
  rw [iteratedDeriv_div_const, abs_div, abs_of_pos hM, div_le_iff₀ hM]
  have ha : A x / (1 + A x / M) ≤ M :=
    (le_abs_self _).trans (abs_cap_le_M (g := A) hM (abs_of_nonneg (h0 x)).le)
  have hq := quotientFactor_nonneg n hC
  calc
    _ ≤ _ := iteratedDeriv_cap_le hM hR hC (mul_nonneg hC (h0 x)) hG hA h0 hd hnum j hj
    _ = quotientFactor n C * C * R ^ j * (A x / (1 + A x / M)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

/-- A form of the increment identity suitable for iterating the quotient estimate. -/
theorem cap_sub_eq_cap (hM : 0 < M) (g G : X → ℝ) {D A : X → ℝ}
    (hD : ∀ y, 0 ≤ D y) (hA : ∀ y, 0 ≤ A y) :
    cap M g D - cap M G A =
      cap M ((g - G) - (D - A) * (fun y ↦ cap M G A y / M)) D := by
  funext y
  rw [Pi.sub_apply, cap_sub hM (hA y) (hD y)]
  simp only [cap, Pi.sub_apply, Pi.mul_apply, div_eq_mul_inv]
  ring

private theorem increment_num_le {U : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hg : ContDiff ℝ n g) (hd : ContDiff ℝ n D) (hf : ContDiff ℝ n F)
    (hgb : ∀ i ≤ n, |iteratedDeriv i g x| ≤ B * R ^ i)
    (hdb : ∀ i ≤ n, |iteratedDeriv i D x| ≤ B * R ^ i)
    (hfb : ∀ i ≤ n, |iteratedDeriv i F x| ≤ U * R ^ i) :
    ∀ j ≤ n, |iteratedDeriv j (g - D * F) x| ≤ (1 + 2 ^ n * U) * B * R ^ j := by
  intro j hj
  have hdj := hd.contDiffAt (x := x) |>.of_le (m := ↑j) (by exact_mod_cast hj)
  have hfj := hf.contDiffAt (x := x) |>.of_le (m := ↑j) (by exact_mod_cast hj)
  rw [iteratedDeriv_sub (g := D * F) (hg.contDiffAt.of_le (by exact_mod_cast hj)) (hdj.mul hfj),
    iteratedDeriv_mul hdj hfj]
  have hs := leibniz_sum_le (F := D) (P := F) (x := x) j (j + 1) le_rfl hR hB hU
    (fun i hi ↦ hdb i ((Nat.le_of_lt_succ hi).trans hj))
    (fun i _ ↦ hfb _ ((Nat.sub_le _ _).trans hj))
  calc
    _ ≤ _ := (abs_sub _ _).trans (add_le_add (hgb j hj) hs)
    _ ≤ B * R ^ j + 2 ^ n * B * U * R ^ j := by gcongr; norm_num
    _ = _ := by ring

/-- The pointwise constant for the difference uses only the order and the
relative derivative bounds on the partial sums. -/
def incrementFactor (n : ℕ) (C : ℝ) : ℝ :=
  quotientFactor n C * (1 + 2 ^ n * (quotientFactor n C * C))

theorem incrementFactor_nonneg (n : ℕ) (hC : 0 ≤ C) : 0 ≤ incrementFactor n C := by
  have hq := quotientFactor_nonneg n hC
  unfold incrementFactor
  positivity

/-- `G,A` are the previous partial sums and `g,D` the current ones.
Only the increments and the previous numerator require numerator estimates. -/
theorem iteratedDeriv_cap_sub_le (hM : 0 < M) (hR : 0 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hg : ContDiff ℝ n g) (hD : ContDiff ℝ n D) (hG : ContDiff ℝ n G) (hA : ContDiff ℝ n A)
    (hD0 : ∀ y, 0 ≤ D y) (hA0 : ∀ y, 0 ≤ A y)
    (hd : ∀ j, 0 < j → j ≤ n → |iteratedDeriv j D x| ≤ C * D x * R ^ j)
    (ha : ∀ j, 0 < j → j ≤ n → |iteratedDeriv j A x| ≤ C * A x * R ^ j)
    (hnum : ∀ j ≤ n, |iteratedDeriv j G x| ≤ C * A x * R ^ j)
    (hgb : ∀ j ≤ n, |iteratedDeriv j (g - G) x| ≤ B * R ^ j)
    (hdb : ∀ j ≤ n, |iteratedDeriv j (D - A) x| ≤ B * R ^ j) :
    |iteratedDeriv n (cap M g D - cap M G A) x| ≤ incrementFactor n C * B * R ^ n := by
  rw [cap_sub_eq_cap hM g G hD0 hA0]
  have hq := quotientFactor_nonneg n hC
  have hf := (contDiff_cap hM hG hA hA0).div_const M
  have hu := iteratedDeriv_cap_div_le hM hR hC hG hA hA0 ha hnum
  have hb := increment_num_le hR hB (mul_nonneg hq hC) (hg.sub hG) (hD.sub hA) hf hgb hdb hu
  have hN : 0 ≤ (1 + (2 : ℝ) ^ n * (quotientFactor n C * C)) * B := by positivity
  refine (iteratedDeriv_cap_le hM hR hC hN ((hg.sub hG).sub ((hD.sub hA).mul hf))
    hD hD0 hd hb n le_rfl).trans ?_
  unfold incrementFactor
  rw [mul_assoc (quotientFactor n C) _ B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_self hN (le_add_of_nonneg_right (div_nonneg (hD0 x) hM.le))) hq)
    (pow_nonneg hR _)

end Derivatives

section L2

variable {n : ℕ} {R L : ℝ}

private theorem lpNorm_scale [MeasurableSpace X] {c : ℝ} (hc : 0 ≤ c)
    (f : X → ℝ) (μ : Measure X) :
    lpNorm (c • f) 2 μ = c * lpNorm f 2 μ := by
  rw [lpNorm_const_smul]
  simp [Real.norm_eq_abs, abs_of_nonneg hc]

/-- The sum of the scaled absolute values is a common pointwise majorant.
Its L² norm is controlled by the sum of the individual L² bounds. -/
theorem exists_scaled_majorant [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}
    (hR : 0 < R)
    (hf : ∀ j ≤ n, MemLp (f j) 2 μ ∧ lpNorm (f j) 2 μ ≤ L * R ^ j) :
    ∃ b : X → ℝ, MemLp b 2 μ ∧ lpNorm b 2 μ ≤ (n + 1 : ℝ) * L ∧
      (∀ x, 0 ≤ b x) ∧ ∀ x j, j ≤ n → |f j x| ≤ b x * R ^ j := by
  let s := Finset.range (n + 1)
  let u : ℕ → X → ℝ := fun j ↦ (R ^ j)⁻¹ • (fun x ↦ ‖f j x‖)
  have hu (j : ℕ) (hj : j ∈ s) : MemLp (u j) 2 μ :=
    (hf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1.norm.const_smul _
  have hu0 (x : X) (j : ℕ) : 0 ≤ u j x := by
    change 0 ≤ (R ^ j)⁻¹ * ‖f j x‖
    positivity
  refine ⟨∑ j ∈ s, u j, memLp_finsetSum' s hu, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ j ∈ s, lpNorm (u j) 2 μ := lpNorm_sum_le hu (by norm_num)
      _ ≤ ∑ _j ∈ s, L := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨hm, hl⟩ := hf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        unfold u
        rw [lpNorm_scale (by positivity), lpNorm_norm hm.aestronglyMeasurable,
          inv_mul_le_iff₀ (by positivity), mul_comm]
        exact hl
      _ = _ := by simp [s]
  · intro x
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ ↦ hu0 x j
  · intro x j hj
    rw [Finset.sum_apply, mul_comm, ← inv_mul_le_iff₀ (pow_pos hR j)]
    exact Finset.single_le_sum (f := fun i ↦ u i x) (fun i _ ↦ hu0 x i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- The one-dimensional L² estimate for consecutive caps. Take `R = 1 / u`
and `L` equal to a uniform constant times the L² norm of the new band.
The prefactor is independent of the cap height and the length scale. -/
theorem lpNorm_iteratedDeriv_cap_sub_le {μ : Measure ℝ} {g D G A : ℝ → ℝ} {C : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hC : 0 ≤ C)
    (hg : ContDiff ℝ n g) (hD : ContDiff ℝ n D) (hG : ContDiff ℝ n G) (hA : ContDiff ℝ n A)
    (hD0 : ∀ x, 0 ≤ D x) (hA0 : ∀ x, 0 ≤ A x)
    (hd : ∀ x j, 0 < j → j ≤ n → |iteratedDeriv j D x| ≤ C * D x * R ^ j)
    (ha : ∀ x j, 0 < j → j ≤ n → |iteratedDeriv j A x| ≤ C * A x * R ^ j)
    (hnum : ∀ x j, j ≤ n → |iteratedDeriv j G x| ≤ C * A x * R ^ j)
    (hgb : ∀ j ≤ n, MemLp (iteratedDeriv j (g - G)) 2 μ ∧
      lpNorm (iteratedDeriv j (g - G)) 2 μ ≤ L * R ^ j)
    (hdb : ∀ j ≤ n, MemLp (iteratedDeriv j (D - A)) 2 μ ∧
      lpNorm (iteratedDeriv j (D - A)) 2 μ ≤ L * R ^ j) :
    MemLp (iteratedDeriv n (cap M g D - cap M G A)) 2 μ ∧
      lpNorm (iteratedDeriv n (cap M g D - cap M G A)) 2 μ ≤
        2 * (n + 1 : ℝ) * incrementFactor n C * L * R ^ n := by
  obtain ⟨b, hb, hbl, hb0, hbj⟩ :=
    exists_scaled_majorant (f := fun j ↦ iteratedDeriv j (g - G)) hR hgb
  obtain ⟨d, hd', hdl, hd0, hdj⟩ :=
    exists_scaled_majorant (f := fun j ↦ iteratedDeriv j (D - A)) hR hdb
  have hc := mul_nonneg (incrementFactor_nonneg n hC) (pow_nonneg hR.le n)
  have hmaj := (hb.add hd').const_smul (incrementFactor n C * R ^ n)
  have hm : ∀ x, ‖iteratedDeriv n (cap M g D - cap M G A) x‖ ≤
      ((incrementFactor n C * R ^ n) • (b + d)) x := by
    intro x
    have h1 : b x ≤ b x + d x := le_add_of_nonneg_right (hd0 x)
    have h2 : d x ≤ b x + d x := le_add_of_nonneg_left (hb0 x)
    rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Pi.add_apply, mul_right_comm]
    exact iteratedDeriv_cap_sub_le hM hR.le hC (add_nonneg (hb0 x) (hd0 x)) hg hD hG hA
      hD0 hA0 (hd x) (ha x) (hnum x)
      (fun j hj ↦ (hbj x j hj).trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hR.le _)))
      (fun j hj ↦ (hdj x j hj).trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hR.le _)))
  have hdiff : ContDiff ℝ n (cap M g D - cap M G A) :=
    (contDiff_cap hM hg hD hD0).sub (contDiff_cap hM hG hA hA0)
  refine ⟨hmaj.mono' (hdiff.continuous_iteratedDeriv' n).aestronglyMeasurable
    (.of_forall hm), (lpNorm_mono_real hmaj hm).trans ?_⟩
  rw [lpNorm_scale hc]
  calc
    _ ≤ incrementFactor n C * R ^ n * ((n + 1 : ℝ) * L + (n + 1 : ℝ) * L) :=
      mul_le_mul_of_nonneg_left ((lpNorm_add_le hb (by norm_num)).trans (add_le_add hbl hdl)) hc
    _ = _ := by ring

end L2

end NullSections.CapQuotient
