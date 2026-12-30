-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Gains
public import NullSections.MaxRank
public import NullSections.TaylorBand

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Second moments of finite sums and dyadic gauges -/

variable {X W : Type*} [MeasurableSpace X] {J : ℕ → ℕ} {μ : ℕ → Measure X}
  {F G : ℕ → W → X → ℝ} {C : ℕ → ℝ}

namespace MaxRank.SlowSquare

/-- A slow upper bound for the lower integral also gives square integrability. -/
theorem of_lintegral (hm : ∀ i w, Measurable (G i w)) (hC : Slow J C)
    (h : ∀ᶠ i in atTop, ∀ w,
      (∫⁻ x, ENNReal.ofReal (G i w x ^ 2) ∂μ i) ≤ ENNReal.ofReal (C i)) :
    SlowSquare J μ G := by
  apply of_slow hC.abs
  filter_upwards [h] with i hi w
  have hm' := ((hm i w).pow_const (2 : ℕ)).aestronglyMeasurable (μ := μ i)
  have h0 : 0 ≤ᵐ[μ i] (fun x ↦ G i w x ^ 2) := ae_of_all _ fun _ ↦ sq_nonneg _
  have hb := (hi w).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm' h0).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm']
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (abs_nonneg _))

theorem mono_ae (hG : SlowSquare J μ G) (hm : ∀ i w, Measurable (F i w))
    (hle : ∀ᶠ i in atTop, ∀ w, ∀ᵐ x ∂μ i, |F i w x| ≤ G i w x) :
    SlowSquare J μ F := by
  intro ε hε
  filter_upwards [hG ε hε, hle] with i hi h w
  have hb : ∀ᵐ x ∂μ i, F i w x ^ 2 ≤ G i w x ^ 2 := by
    filter_upwards [h w] with x hx
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hint := (hi w).1.mono_nonneg ((hm i w).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ sq_nonneg _) hb
  exact ⟨hint, (integral_mono_ae hint (hi w).1 hb).trans (hi w).2⟩

theorem slow_mul (hG : SlowSquare J μ G) (hC : Slow J C) :
    SlowSquare J μ (fun i w x ↦ C i * G i w x) := by
  intro ε hε
  filter_upwards [hG _ (half_pos hε), (hC.pow 2).absorb
    (show -ε < -(ε / 2) by linarith)] with i hi hc w
  simp only [mul_pow]
  refine ⟨(hi w).1.const_mul _, ?_⟩
  rw [integral_const_mul]
  rw [abs_of_nonneg (sq_nonneg _)] at hc
  exact (mul_le_mul_of_nonneg_left (hi w).2 (sq_nonneg _)).trans hc

theorem mul_slow (hG : SlowSquare J μ G) (hC : Slow J C) :
    SlowSquare J μ (fun i w x ↦ G i w x * C i) := by
  simpa only [mul_comm] using hG.slow_mul hC

variable {ι : Type*} [Fintype ι] {u : ι → ℕ → W → X → ℝ}

/-- Individual squares do not determine the signs. Eventual measurability
of the square of the total is the exact additional condition for a finite sum. -/
theorem sum_iff (hJ : Tendsto J atTop atTop) (hu : ∀ j, SlowSquare J μ (u j)) :
    SlowSquare J μ (fun i w x ↦ ∑ j, u j i w x) ↔
      ∀ᶠ i in atTop, ∀ w, AEStronglyMeasurable (fun x ↦ (∑ j, u j i w x) ^ 2) (μ i) := by
  constructor
  · intro h
    filter_upwards [h 1 one_pos] with i hi w using (hi w).1.aestronglyMeasurable
  intro hm ε hε
  filter_upwards [eventually_all.mpr (fun j ↦ hu j _ (half_pos hε)), hm,
    hJ.eventually (absorb_constant (C := (Fintype.card ι : ℝ) ^ 2)
      (show -ε < -(ε / 2) by linarith))] with i hi hmi hc w
  have hint : ∀ j ∈ (Finset.univ : Finset ι),
      Integrable (fun x ↦ u j i w x ^ 2) (μ i) := fun j _ ↦ (hi j w).1
  have hsum := (integrable_finsetSum _ hint).const_mul (Fintype.card ι : ℝ)
  have hb : ∀ᵐ x ∂μ i, (∑ j, u j i w x) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ j, u j i w x ^ 2 := by
    refine ae_of_all _ fun x ↦ ?_
    simpa only [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ u j i w x))
  have hi' := hsum.mono_nonneg (hmi w) (ae_of_all _ fun _ ↦ sq_nonneg _) hb
  refine ⟨hi', (integral_mono_ae hi' hsum hb).trans (le_trans ?_ hc)⟩
  rw [integral_const_mul, integral_finsetSum _ hint, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hi j w).2)

theorem sum (hJ : Tendsto J atTop atTop) (hu : ∀ j, SlowSquare J μ (u j))
    (hm : ∀ j i w, Measurable (u j i w)) :
    SlowSquare J μ (fun i w x ↦ ∑ j, u j i w x) := by
  refine (sum_iff hJ hu).mpr (Eventually.of_forall fun i w ↦ ?_)
  exact ((Finset.measurable_fun_sum _ fun j _ ↦ hm j i w).pow_const 2).aestronglyMeasurable

/-- For nonnegative gauges measurability follows almost everywhere from
integrability of their squares. -/
theorem sum_of_nonneg (hJ : Tendsto J atTop atTop) (hu : ∀ j, SlowSquare J μ (u j))
    (h0 : ∀ j i w x, 0 ≤ u j i w x) :
    SlowSquare J μ (fun i w x ↦ ∑ j, u j i w x) := by
  apply (sum_iff hJ hu).mpr
  filter_upwards [eventually_all.mpr (fun j ↦ hu j 1 one_pos)] with i hi w
  have hm (j : ι) : AEMeasurable (u j i w) (μ i) := by
    simpa only [Real.sqrt_sq (h0 j i w _)] using (hi j w).1.aemeasurable.sqrt
  exact ((Finset.aemeasurable_fun_sum _ fun j _ ↦ hm j).pow_const 2).aestronglyMeasurable

end MaxRank.SlowSquare

/-! ### The weighted sum before taking a real square root -/

namespace GaugeSum

variable {a b : ℝ} {u : ℕ → X → ℝ} {ν : Measure X}

private def energy (b : ℝ) (u : ℕ → X → ℝ) (x : X) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (side n ^ (-(2 * b))) * ENNReal.ofReal (u n x)

private theorem measurable_energy (b : ℝ) (hm : ∀ n, Measurable (u n)) :
    Measurable (energy b u) :=
  Measurable.tsum fun n ↦ measurable_const.mul (hm n).ennreal_ofReal

private theorem lintegral_energy_le {K : ℝ} (hba : b < a) (hm : ∀ n, Measurable (u n))
    (h : ∀ n, (∫⁻ x, ENNReal.ofReal (u n x) ∂ν) ≤ ENNReal.ofReal (K * side n ^ (2 * a))) :
    (∫⁻ x, energy b u x ∂ν) ≤ ENNReal.ofReal (|K| * dyadicPowerConst (2 * a - 2 * b)) := by
  have hs := hasSum_side_rpow (show 0 < 2 * a - 2 * b by linarith)
  unfold energy
  rw [lintegral_tsum
      (f := fun n x ↦ ENNReal.ofReal (side n ^ (-(2 * b))) * ENNReal.ofReal (u n x))
      (fun n ↦ (measurable_const.mul (hm n).ennreal_ofReal).aemeasurable),
    ENNReal.ofReal_mul (abs_nonneg _), ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ Real.rpow_nonneg (side_pos n).le _) hs.summable, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (h n) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (side_pos n).le _),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm, mul_comm (side n ^ (-(2 * b))), ← Real.rpow_add (side_pos n),
    ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (side_pos n).le _)

omit [MeasurableSpace X] in
private theorem term_le {x : X} (h0 : ∀ n, 0 ≤ u n x) (hx : energy b u x ≠ ∞) (n : ℕ) :
    u n x ≤ (Real.sqrt (energy b u x).toReal * side n ^ b) ^ 2 := by
  have hl : ENNReal.ofReal (side n ^ (-(2 * b))) * ENNReal.ofReal (u n x) ≤ energy b u x :=
    le_tsum (fun j ↦
      ENNReal.ofReal (side j ^ (-(2 * b))) * ENNReal.ofReal (u j x)) n
  have h := ENNReal.toReal_mono hx hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (side_pos n).le _),
    ENNReal.toReal_ofReal (h0 n), Real.rpow_neg (side_pos n).le,
    inv_mul_le_iff₀' (Real.rpow_pos_of_pos (side_pos n) _)] at h
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq (side n ^ b),
    ← Real.rpow_add (side_pos n), ← two_mul]
  exact h

end GaugeSum

open GaugeSum

variable {a b : ℝ} {f g : ℕ → W → ℕ → X → ℝ}
  (hJ : Tendsto J atTop atTop) (hba : b < a)
  (hm : ∀ i w n, Measurable (f i w n)) (h0 : ∀ i w n x, 0 ≤ f i w n x)
  (hbound : ∃ C, Slow J C ∧ ∀ᶠ i in atTop, ∀ w n,
    (∫⁻ x, ENNReal.ofReal (f i w n x) ∂μ i) ≤ ENNReal.ofReal (C i * side n ^ (2 * a)))

include hJ hba hm h0 hbound

/-- The sentinel gives a pointwise implication at every index, including
before the integral estimates start. Eventually the same bounds hold almost
everywhere for each weight, with no threshold on the gauge. -/
theorem exists_gauge_of_lintegral_ae :
    ∃ G : ℕ → W → X → ℝ, (∀ i w, Measurable (G i w)) ∧ (∀ i w x, 0 ≤ G i w x) ∧
      MaxRank.SlowSquare J μ G ∧
      (∀ i w x, G i w x < (side (J i))⁻¹ → ∀ n, f i w n x ≤ (G i w x * side n ^ b) ^ 2) ∧
      ∀ᶠ i in atTop, ∀ w, ∀ᵐ x ∂μ i, ∀ n, f i w n x ≤ (G i w x * side n ^ b) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := hbound
  let S := fun i w ↦ energy b (f i w)
  let G := fun i w x ↦ if S i w x = ∞ then (side (J i))⁻¹ else Real.sqrt (S i w x).toReal
  have hS (i w) : Measurable (S i w) := measurable_energy b (hm i w)
  have hG (i w) : Measurable (G i w) :=
    Measurable.ite (measurableSet_eq_fun (hS i w) measurable_const) measurable_const
      (hS i w).ennreal_toReal.sqrt
  have hI : ∀ᶠ i in atTop, ∀ w, (∫⁻ x, S i w x ∂μ i) ≤
      ENNReal.ofReal (|C i| * dyadicPowerConst (2 * a - 2 * b)) := by
    filter_upwards [hc] with i hi w using lintegral_energy_le hba (hm i w) (hi w)
  have hfin : ∀ᶠ i in atTop, ∀ w, ∀ᵐ x ∂μ i, S i w x ≠ ∞ := by
    filter_upwards [hI] with i hi w
    exact (ae_lt_top (hS i w) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hi w))).mono
      fun _ hx ↦ hx.ne
  have hterm (i w x) (hx : S i w x ≠ ∞) (n : ℕ) : f i w n x ≤ (G i w x * side n ^ b) ^ 2 := by
    rw [show G i w x = Real.sqrt (S i w x).toReal from ite_eq_right hx]
    exact term_le (fun j ↦ h0 i w j x) hx n
  refine ⟨G, hG, ?_, ?_, ?_, ?_⟩
  · intro i w x
    unfold G
    split
    · exact inv_nonneg.mpr (side_pos _).le
    · exact Real.sqrt_nonneg _
  · apply MaxRank.SlowSquare.of_lintegral hG
      (hC.abs.mul (Slow.const hJ (dyadicPowerConst (2 * a - 2 * b))))
    filter_upwards [hI, hfin] with i hi hfi w
    refine le_trans (lintegral_congr_ae ?_).le (hi w)
    filter_upwards [hfi w] with x hx
    simp only [G, ite_eq_right hx, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  · intro i w x hx
    apply hterm
    intro he
    rw [show G i w x = (side (J i))⁻¹ from ite_eq_left he] at hx
    exact lt_irrefl _ hx
  · filter_upwards [hfin] with i hi w
    exact (hi w).mono fun x hx ↦ hterm i w x hx

/-- A measurable nonnegative gauge with a subpower second moment at every
strictly smaller exponent. Neither exponent needs to be positive. -/
theorem exists_gauge_of_lintegral :
    ∃ G : ℕ → W → X → ℝ, (∀ i w, Measurable (G i w)) ∧ (∀ i w x, 0 ≤ G i w x) ∧
      MaxRank.SlowSquare J μ G ∧
      ∀ i w x, G i w x < (side (J i))⁻¹ → ∀ n, f i w n x ≤ (G i w x * side n ^ b) ^ 2 := by
  obtain ⟨G, hG, hG0, hs, hcut, _⟩ := exists_gauge_of_lintegral_ae hJ hba hm h0 hbound
  exact ⟨G, hG, hG0, hs, hcut⟩

/-- Dominate a signed series on the full-measure set where the weighted
energy is finite. No measurability of the individual signed terms is needed. -/
theorem MaxRank.SlowSquare.of_hasSum (hb : 0 < b)
    (hF : ∀ i w, Measurable (F i w))
    (hs : ∀ i w x, HasSum (fun n ↦ g i w n x) (F i w x))
    (hg : ∀ᶠ i in atTop, ∀ w n x, |g i w n x| ^ 2 ≤ f i w n x) :
    MaxRank.SlowSquare J μ F := by
  obtain ⟨G, _, hG0, hG, _, hae⟩ := exists_gauge_of_lintegral_ae hJ hba hm h0 hbound
  apply (hG.mul_slow (Slow.const hJ (dyadicPowerConst b))).mono_ae hF
  filter_upwards [hae, hg] with i hi hgi w
  filter_upwards [hi w] with x hx
  rw [← Real.norm_eq_abs]
  refine (hs i w x).norm_le_of_bounded ((hasSum_side_rpow hb).mul_left (G i w x)) ?_
  intro n
  rw [Real.norm_eq_abs]
  exact le_of_sq_le_sq ((hgi w n x).trans (hx n))
    (mul_nonneg (hG0 i w x) (Real.rpow_nonneg (side_pos n).le _))

end NullSections
