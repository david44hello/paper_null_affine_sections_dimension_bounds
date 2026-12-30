-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Iteration

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Summation of the signed Taylor bands -/

/-- Sum of the dyadic powers of exponent `δ > 0`, starting at side one. -/
def dyadicPowerConst (δ : ℝ) : ℝ := (1 - (2⁻¹ : ℝ) ^ δ)⁻¹

theorem dyadicPowerConst_pos {δ : ℝ} (hδ : 0 < δ) : 0 < dyadicPowerConst δ :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hδ))

theorem hasSum_side_rpow {δ : ℝ} (hδ : 0 < δ) :
    HasSum (fun n : ℕ ↦ side n ^ δ) (dyadicPowerConst δ) := by
  have heq : (fun n : ℕ ↦ side n ^ δ) = fun n : ℕ ↦ ((2⁻¹ : ℝ) ^ δ) ^ n := by
    funext n
    rw [side, zpow_neg, zpow_natCast, ← inv_pow,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num)]
  rw [heq]
  exact hasSum_geometric_of_lt_one (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) hδ)

private theorem side_sub_eq_div {i j : ℕ} (h : i ≤ j) : side (j - i) = side j / side i := by
  apply (eq_div_iff (side_pos i).ne').mpr
  simp only [side, zpow_neg, zpow_natCast, ← inv_pow, ← pow_add, Nat.sub_add_cancel h]

private theorem sum_le_dyadicPowerConst {ι : Type*} {s : Finset ι} {g : ι → ℕ} {f : ι → ℝ}
    {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hg : InjOn g s)
    (hf : ∀ i ∈ s, f i ≤ K * side (g i) ^ δ) :
    ∑ i ∈ s, f i ≤ dyadicPowerConst δ * K := by
  calc
    _ ≤ ∑ i ∈ s, K * side (g i) ^ δ := Finset.sum_le_sum hf
    _ = K * ∑ n ∈ s.image g, side n ^ δ := by rw [Finset.sum_image hg, Finset.mul_sum]
    _ ≤ K * dyadicPowerConst δ := mul_le_mul_of_nonneg_left
      (sum_le_hasSum _ (fun n _ ↦ Real.rpow_nonneg (side_pos n).le _) (hasSum_side_rpow hδ)) hK
    _ = _ := mul_comm _ _

/-- Geometric constants on the two sides of the comparison scale. -/
def taylorBandConst (β : ℝ) (l : ℕ) : ℝ :=
  dyadicPowerConst ((l : ℝ) + 1 - β) + dyadicPowerConst (β - l)

theorem taylorBandConst_pos {β : ℝ} {l : ℕ} (hl : (l : ℝ) < β) (hu : β < (l : ℝ) + 1) :
    0 < taylorBandConst β l :=
  add_pos (dyadicPowerConst_pos (sub_pos.mpr hu)) (dyadicPowerConst_pos (sub_pos.mpr hl))

private theorem taylor_term_le {α β W T t : ℝ} (p : ℕ) (hα : β ≤ α) (hW : 0 ≤ W)
    (hT : 0 < T) (ht : 0 < t) (ht1 : t ≤ 1) :
    W * t ^ α * (T / t) ^ p ≤ W * T ^ β * (T / t) ^ ((p : ℝ) - β) := by
  calc
    _ ≤ W * t ^ β * (T / t) ^ p := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht1 hα) hW) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub (div_pos hT ht), Real.rpow_natCast, Real.div_rpow hT.le ht.le]
      have := Real.rpow_pos_of_pos hT β
      have := Real.rpow_pos_of_pos ht β
      field_simp

/-- Any finite selection of bands, including the low ball at level zero. Lowering
`α` to `β` first gives a bound uniform even as `α` decreases to `β`. -/
theorem sum_taylorBand_le {α β W : ℝ} {l N : ℕ} {s : Finset ℕ} {f : ℕ → ℝ}
    (hl : (l : ℝ) < β) (hu : β < (l : ℝ) + 1) (hα : β ≤ α) (hW : 0 ≤ W)
    (hf : ∀ i ∈ s, f i ≤ W * side i ^ α * (side N / side i) ^ (if i ≤ N then l + 1 else l)) :
    ∑ i ∈ s, f i ≤ taylorBandConst β l * W * side N ^ β := by
  have hband (i : ℕ) (hi : i ∈ s) := (hf i hi).trans
    (taylor_term_le _ hα hW (side_pos N) (side_pos i) (side_le_one i))
  have hK := mul_nonneg hW (Real.rpow_nonneg (side_pos N).le β)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ i ≤ N) f, taylorBandConst,
    mul_assoc, add_mul]
  apply add_le_add
  · refine sum_le_dyadicPowerConst (g := fun i ↦ N - i) (sub_pos.mpr hu) hK ?_ ?_
    · intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
      change N - i = N - j at heq
      omega
    · intro i hi
      obtain ⟨hi, hiN⟩ := Finset.mem_filter.mp hi
      simpa only [ite_eq_left hiN, Nat.cast_add, Nat.cast_one, ← side_sub_eq_div hiN]
        using hband i hi
  · refine sum_le_dyadicPowerConst (g := fun i ↦ i - N) (sub_pos.mpr hl) hK ?_ ?_
    · intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
      change i - N = j - N at heq
      omega
    · intro i hi
      obtain ⟨hi, hiN⟩ := Finset.mem_filter.mp hi
      have h := hband i hi
      have hq := (div_pos (side_pos N) (side_pos i)).le
      rw [ite_eq_right hiN, ← neg_sub, Real.rpow_neg hq, ← Real.inv_rpow hq, inv_div,
        ← side_sub_eq_div (le_of_not_ge hiN)] at h
      exact h

/-- Norm version for signed or complex contributions. -/
theorem norm_sum_taylorBand_le {V : Type*} [SeminormedAddCommGroup V]
    {α β W : ℝ} {l N : ℕ} {s : Finset ℕ} {f : ℕ → V}
    (hl : (l : ℝ) < β) (hu : β < (l : ℝ) + 1) (hα : β ≤ α) (hW : 0 ≤ W)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ W * side i ^ α * (side N / side i) ^ (if i ≤ N then l + 1 else l)) :
    ‖∑ i ∈ s, f i‖ ≤ taylorBandConst β l * W * side N ^ β :=
  (norm_sum_le s f).trans (sum_taylorBand_le (f := fun i ↦ ‖f i‖) hl hu hα hW hf)

/-! ### Rapid decay below the last retained side -/

private theorem rapid_term_eq {t T : ℝ} (ht : 0 < t) (hT : 0 < T) (m D : ℝ) :
    t ^ (-m) * (t / T) ^ D = t ^ (D - m) * T ^ (-D) := by
  rw [Real.div_rpow ht.le hT.le, Real.rpow_sub ht, Real.rpow_neg ht.le, Real.rpow_neg hT.le]
  ring

/-- The full sequence of rapid-decay majorants is summable for every positive `T`. -/
theorem summable_rapidTail {m D T : ℝ} (hD : m < D) (hT : 0 < T) :
    Summable (fun i : ℕ ↦ side i ^ (-m) * (side i / T) ^ D) := by
  refine ((hasSum_side_rpow (sub_pos.mpr hD)).summable.mul_right (T ^ (-D))).congr ?_
  exact fun i ↦ (rapid_term_eq (side_pos i) hT m D).symm

/-- Finite selection of levels strictly finer than `side J`. -/
theorem sum_rapidTail_le {m D T : ℝ} {J : ℕ} {s : Finset ℕ}
    (hD : m < D) (hT : 0 < T) (hs : ∀ i ∈ s, J < i) :
    ∑ i ∈ s, side i ^ (-m) * (side i / T) ^ D ≤
      dyadicPowerConst (D - m) * side J ^ (D - m) * T ^ (-D) := by
  have hJ := side_pos J
  rw [mul_assoc]
  refine sum_le_dyadicPowerConst (g := fun i ↦ i - J) (sub_pos.mpr hD) (by positivity) ?_ ?_
  · intro i hi j hj heq
    have hi' := hs i hi
    have hj' := hs j hj
    change i - J = j - J at heq
    omega
  · intro i hi
    have h := (eq_div_iff hJ.ne').mp (side_sub_eq_div (hs i hi).le)
    rw [rapid_term_eq (side_pos i) hT, ← h, Real.mul_rpow (side_pos _).le hJ.le]
    exact le_of_eq (by ring)

/-- Sum over *all* `i > J`, with constant depending only on the positive gap `D - m`. -/
theorem tsum_rapidTail_le {m D T : ℝ} (hD : m < D) (hT : 0 < T) (J : ℕ) :
    ∑' i : Ioi J, side i ^ (-m) * (side i / T) ^ D ≤
      dyadicPowerConst (D - m) * side J ^ (D - m) * T ^ (-D) := by
  refine ((summable_rapidTail hD hT).subtype (fun i ↦ i ∈ Ioi J)).tsum_le_of_sum_le fun s ↦ ?_
  have hs : ∀ i ∈ s.image Subtype.val, J < i := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  simpa only [Function.comp_apply, Finset.sum_image Subtype.val_injective.injOn]
    using sum_rapidTail_le hD hT hs

/-! ### Absorption at a moving comparison side -/

/-- Pointwise exponent budget for an error of size `ℓ ^ δ * T ^ (-D)`. This also
covers the Taylor polynomial error by taking `D = 0`. A nonpositive `D` costs
no powers when `T ≤ 1`, and for `D ≥ 0` the upper bound on `T` is unnecessary. -/
theorem powerTail_div_le {r ℓ T w A B C D δ P : ℝ} (hδ : 0 < δ)
    (hB : P + A * max D 0 + C ≤ B * δ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hℓ : 0 ≤ ℓ) (hℓB : ℓ ≤ r ^ B)
    (hT : r ^ A ≤ T) (hT1 : T ≤ 1 ∨ 0 ≤ D) (hw : r ^ C ≤ w) :
    ℓ ^ δ * T ^ (-D) / w ≤ r ^ P := by
  have hA := Real.rpow_pos_of_pos hr A
  have hT0 := hA.trans_le hT
  have hcomp : T ^ (-D) ≤ (r ^ A) ^ (-(max D 0)) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hA hT (neg_nonpos.mpr (le_max_right D 0)))
    rcases hT1 with hT1 | hD
    · exact Real.rpow_le_rpow_of_exponent_ge hT0 hT1 (neg_le_neg (le_max_left D 0))
    · rw [max_eq_left hD]
  calc
    _ ≤ (r ^ B) ^ δ * (r ^ A) ^ (-(max D 0)) / r ^ C :=
      div_le_div₀ (by positivity)
        (mul_le_mul (Real.rpow_le_rpow hℓ hℓB hδ.le) hcomp (by positivity) (by positivity))
        (Real.rpow_pos_of_pos hr C) hw
    _ = r ^ (B * δ + A * (-(max D 0)) - C) := by
      rw [Real.rpow_sub hr, Real.rpow_add hr, Real.rpow_mul hr.le, Real.rpow_mul hr.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)

variable {ι : Type*} {F : Filter ι} {B : ι → ℝ}

/-- For every fixed target power, a single threshold for `B` works uniformly in
`0 < r ≤ 1`, the cutoff (including dyadic rounding down), the side and the weight. -/
theorem eventually_powerTail_div_le (hB : Tendsto B F atTop) {δ : ℝ} (hδ : 0 < δ)
    (A C D P : ℝ) :
    ∀ᶠ x in F, ∀ r ℓ T w : ℝ, 0 < r → r ≤ 1 → 0 ≤ ℓ → ℓ ≤ r ^ B x →
      r ^ A ≤ T → (T ≤ 1 ∨ 0 ≤ D) → r ^ C ≤ w → ℓ ^ δ * T ^ (-D) / w ≤ r ^ P := by
  filter_upwards [(hB.atTop_mul_const hδ).eventually (eventually_ge_atTop (P + A * max D 0 + C))]
    with x hx
  exact fun _ _ _ _ ↦ powerTail_div_le hδ hx

/-- Uniform absorption of the infinite tail up to its geometric constant.
At `r = 1` the sum can exceed one, independently of `B`. -/
theorem eventually_tsum_rapidTail_div_le (hB : Tendsto B F atTop) {m D : ℝ} (hD : m < D)
    (A C P : ℝ) :
    ∀ᶠ x in F, ∀ (r T w : ℝ) (J : ℕ), 0 < r → r ≤ 1 → side J ≤ r ^ B x →
      r ^ A ≤ T → (T ≤ 1 ∨ 0 ≤ D) → r ^ C ≤ w →
      (∑' i : Ioi J, side i ^ (-m) * (side i / T) ^ D) / w ≤
        dyadicPowerConst (D - m) * r ^ P := by
  filter_upwards [eventually_powerTail_div_le hB (sub_pos.mpr hD) A C D P] with x hx
  intro r T w J hr hr1 hJ hT hT1 hw
  have hw0 := (Real.rpow_pos_of_pos hr C).trans_le hw
  refine (div_le_div_of_nonneg_right
    (tsum_rapidTail_le hD ((Real.rpow_pos_of_pos hr A).trans_le hT) J) hw0.le).trans ?_
  rw [mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hx r _ T w hr hr1 (side_pos J).le hJ hT hT1 hw)
    (dyadicPowerConst_pos (sub_pos.mpr hD)).le

/-- Reserving a fixed number of extra powers absorbs any prefactor uniformly
for `r ≤ ρ < 1`. One may use `ρ = 1/2` for every positive dyadic level. -/
theorem eventually_mul_powerTail_div_le (hB : Tendsto B F atTop) {δ K ρ : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (A C D P : ℝ) :
    ∀ᶠ x in F, ∀ r ℓ T w : ℝ, 0 < r → r ≤ ρ → 0 ≤ ℓ → ℓ ≤ r ^ B x →
      r ^ A ≤ T → (T ≤ 1 ∨ 0 ≤ D) → r ^ C ≤ w →
      K * ℓ ^ δ * T ^ (-D) / w ≤ r ^ P := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).const_mul K
  rw [mul_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
  filter_upwards [eventually_powerTail_div_le hB hδ A C D (P + n)] with x hx
  intro r ℓ T w hr hrρ hℓ hℓB hT hT1 hw
  have hKr : K * r ^ n ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrρ n) hK).trans hn.le
  rw [mul_assoc, mul_div_assoc]
  calc
    _ ≤ K * r ^ (P + n) := mul_le_mul_of_nonneg_left
      (hx r ℓ T w hr (hrρ.trans hρ1.le) hℓ hℓB hT hT1 hw) hK
    _ = (K * r ^ n) * r ^ P := by rw [Real.rpow_add hr, Real.rpow_natCast]; ring
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hr.le _) hKr

/-- The complete rapid remainder, including a fixed per-band constant `K` and
division by the record weight, is eventually at most any prescribed power of `r`. -/
theorem eventually_mul_tsum_rapidTail_div_le (hB : Tendsto B F atTop) {m D K ρ : ℝ}
    (hD : m < D) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (A C P : ℝ) :
    ∀ᶠ x in F, ∀ (r T w : ℝ) (J : ℕ), 0 < r → r ≤ ρ → side J ≤ r ^ B x →
      r ^ A ≤ T → (T ≤ 1 ∨ 0 ≤ D) → r ^ C ≤ w →
      K * (∑' i : Ioi J, side i ^ (-m) * (side i / T) ^ D) / w ≤ r ^ P := by
  have hδ := sub_pos.mpr hD
  filter_upwards [eventually_mul_powerTail_div_le hB hδ
    (mul_nonneg hK (dyadicPowerConst_pos hδ).le) hρ hρ1 A C D P] with x hx
  intro r T w J hr hrρ hJ hT hT1 hw
  have hw0 := (Real.rpow_pos_of_pos hr C).trans_le hw
  have ht := tsum_rapidTail_le hD ((Real.rpow_pos_of_pos hr A).trans_le hT) J
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hK) hw0.le).trans ?_
  simpa only [mul_assoc] using hx r _ T w hr hrρ (side_pos J).le hJ hT hT1 hw

end NullSections
