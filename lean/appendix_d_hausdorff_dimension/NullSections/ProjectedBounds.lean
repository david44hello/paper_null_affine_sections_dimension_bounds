-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.CapMatch
public import NullSections.DeepParams

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### Projected bands of the localized successive differences, (2.4)

The restriction may take values in a different space at each depth. Only
continuity and the triangle inequality are needed after localization.
-/

variable {s d L K : ℝ} {J n : ℕ} {A Q : ℕ → ℝ}

/-- Ordinary convergence of the telescoping partial sums suffices when the
unrestricted differences obey the same size bound. The zero-order cap
majorizes the norms and gives absolute convergence. -/
theorem projected_hasSum_of_tendsto {H : Type*} [NormedAddCommGroup H]
    {Δ : ℕ → H} {h : H} (hs : d < s)
    (hlim : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, Δ i) atTop (𝓝 h))
    (hbase : ∀ i, ‖Δ i‖ ≤ A i)
    (hA : ∀ i, A i ≤ K * side i ^ (-d / 2) *
      √(if i ≤ J then min (side i ^ s) (Q i) else side i ^ s)) :
    HasSum Δ h := by
  refine (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr hlim
  refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg (Δ i)) ?_
    ((capTerm_summable hs 0 J Q 0).mul_left K)
  intro i
  simpa only [capTerm, Real.rpow_zero, min_self, one_mul, mul_assoc] using
    (hbase i).trans (hA i)

/-- Sum the better of the two difference estimates at a fixed output depth.
The record only enters through the bound for `A`. -/
theorem projected_sqrt_le_cap {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup H'] [NormedSpace ℝ H'] {Δ : ℕ → H} {h : H}
    (T : H →L[ℝ] H') (hs : d < s) (hsum : HasSum Δ h)
    (hbase : ∀ i, ‖T (Δ i)‖ ≤ A i)
    (hderiv : ∀ i, ‖T (Δ i)‖ ≤ (side n / side i) ^ L * A i)
    (hA : ∀ i, A i ≤ K * side i ^ (-d / 2) *
      √(if i ≤ J then min (side i ^ s) (Q i) else side i ^ s)) :
    √(‖T h‖ ^ 2) ≤ K * ∑' i, capTerm s d L J Q n i := by
  rw [Real.sqrt_sq (norm_nonneg _)]
  refine (T.hasSum hsum).norm_le_of_bounded
    ((capTerm_summable hs L J Q n).hasSum.mul_left K) fun i ↦ ?_
  have hAi := (norm_nonneg _).trans (hbase i)
  have ht := side_pos n
  have hu := side_pos i
  calc
    _ ≤ min 1 ((side n / side i) ^ L) * A i := by
      rw [min_mul_of_nonneg _ _ hAi, one_mul]
      exact le_min (hbase i) (hderiv i)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (hA i) (by positivity :
        0 ≤ min 1 ((side n / side i) ^ L))).trans_eq ?_
      unfold capTerm
      ring

/-! ### Uniform decay from the two geometric series -/

private theorem projected_coarse_le {i : ℕ} (hi : i ≤ n) :
    capTerm s d L J Q n i ≤ side n ^ ((s - d) / 2) *
      side (n - i) ^ (L - (s - d) / 2) := by
  have hu := side_pos i
  have ht := side_pos n
  have hr := side_pos (n - i)
  have hdiv : side n / side i = side (n - i) := by
    unfold side
    rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_sub hi, neg_sub_neg, neg_sub]
  have hmul := (div_eq_iff hu.ne').mp hdiv
  have hq : (if i ≤ J then min (side i ^ s) (Q i) else side i ^ s) ≤ side i ^ s := by
    split
    · exact min_le_left _ _
    · exact le_rfl
  calc
    _ ≤ (side n / side i) ^ L * (side i ^ (-d / 2) * √(side i ^ s)) := by
      rw [capTerm, mul_assoc]
      exact mul_le_mul (min_le_right _ _)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by positivity))
        (by positivity) (by positivity)
    _ = side (n - i) ^ L * side i ^ ((s - d) / 2) := by
      rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, ← Real.rpow_add hu,
        show -d / 2 + s * (1 / 2) = (s - d) / 2 by ring]
    _ = _ := by
      rw [hmul, Real.mul_rpow hr.le hu.le, mul_right_comm (side (n - i) ^ ((s - d) / 2)),
        ← Real.rpow_add hr, show (s - d) / 2 + (L - (s - d) / 2) = L by ring]

/-- The two ratios correspond to the derivative gain for coarser inputs
and the ball estimate for inputs at or finer than the output. -/
def projectedFactor (s d L : ℝ) : ℝ :=
  capGeom (L - (s - d) / 2) + capGeom ((s - d) / 2)

theorem projectedFactor_pos (hs : d < s) (hL : (s - d) / 2 < L) :
    0 < projectedFactor s d L := by
  have hpos {a : ℝ} (ha : 0 < a) : 0 < capGeom a :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha))
  exact add_pos (hpos (sub_pos.mpr hL)) (hpos (by linarith))

/-- Geometric bound for (2.4) with no dependence on the record or output depth. -/
theorem projected_cap_series_le (hs : d < s) (hL : (s - d) / 2 < L)
    (J : ℕ) (Q : ℕ → ℝ) (n : ℕ) :
    ∑' i, capTerm s d L J Q n i ≤ projectedFactor s d L * side n ^ ((s - d) / 2) := by
  let a := (s - d) / 2
  have ha : 0 < a := by unfold a; linarith
  have hhead : HasSum (fun i ↦ side i ^ (L - a)) (capGeom (L - a)) := by
    simpa [capGeom, side] using deep_tail_hasSum (sub_pos.mpr hL) 1 0
  have htail : HasSum (fun i ↦ side (i + n) ^ a) (side n ^ a * capGeom a) := by
    simpa only [one_mul, Nat.cast_one, Nat.add_comm n, capGeom] using deep_tail_hasSum ha 1 n
  have hf := capTerm_summable hs L J Q n
  rw [← hf.sum_add_tsum_nat_add n, projectedFactor, mul_comm, mul_add]
  refine add_le_add ?_ (hasSum_le (fun i ↦ capTerm_le s d L J Q n (i + n))
    ((summable_nat_add_iff n).mpr hf).hasSum htail)
  let g := fun i ↦ n - i
  have hg : Set.InjOn g ↑(Finset.range n) := by
    intro i hi j hj
    exact tsub_inj_right (Finset.mem_range.mp hi).le (Finset.mem_range.mp hj).le
  have hb := sum_le_hasSum ((Finset.range n).image g)
    (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (side_pos n).le a)
      (Real.rpow_nonneg (side_pos i).le (L - a))) (hhead.mul_left (side n ^ a))
  rw [Finset.sum_image hg] at hb
  exact (Finset.sum_le_sum fun i hi ↦ projected_coarse_le
    (s := s) (d := d) (L := L) (J := J) (Q := Q) (Finset.mem_range.mp hi).le).trans hb

/-- Squaring the root estimate costs a constant depending only on the exponents. -/
theorem projected_sq_le_of_cap {B : ℝ} (hs : d < s) (hL : (s - d) / 2 < L) (hK : 0 ≤ K)
    (hcap : √B ≤ K * ∑' i, capTerm s d L J Q n i) :
    B ≤ projectedFactor s d L ^ 2 * K ^ 2 * side n ^ (s - d) := by
  have hroot := hcap.trans (mul_le_mul_of_nonneg_left (projected_cap_series_le hs hL J Q n) hK)
  refine (Real.sqrt_le_iff.mp hroot).2.trans_eq ?_
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (side_pos n).le,
    show (s - d) / 2 * ((2 : ℕ) : ℝ) = s - d by norm_num]
  ring

/-- The all-depth estimate with the same input bounds and one fixed constant. -/
theorem projected_sq_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {H' : ℕ → Type*} [∀ n, NormedAddCommGroup (H' n)] [∀ n, NormedSpace ℝ (H' n)]
    {Δ : ℕ → H} {h : H} (T : ∀ n, H →L[ℝ] H' n)
    (hs : d < s) (hL : (s - d) / 2 < L) (hK : 0 ≤ K) (hsum : HasSum Δ h)
    (hbase : ∀ n i, ‖T n (Δ i)‖ ≤ A i)
    (hderiv : ∀ n i, ‖T n (Δ i)‖ ≤ (side n / side i) ^ L * A i)
    (hA : ∀ i, A i ≤ K * side i ^ (-d / 2) *
      √(if i ≤ J then min (side i ^ s) (Q i) else side i ^ s)) :
    ∀ n, ‖T n h‖ ^ 2 ≤ projectedFactor s d L ^ 2 * K ^ 2 * side n ^ (s - d) :=
  fun n ↦ projected_sq_le_of_cap hs hL hK
    (projected_sqrt_le_cap (T n) hs hsum (hbase n) (hderiv n) hA)

/-! ### Restriction of complex frequency functions

`μ` can include both the plane parameter and its frequency variable.
The band energy is the real integral for the restricted measure.
-/

section Frequency

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}

/-- Restriction to a band as a bounded real-linear map on complex L². -/
def projectedRestriction (μ : Measure X) (S : Set X) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 (μ.restrict S) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by rw [one_smul]; exact Measure.restrict_le_self)

theorem projectedRestriction_sq {f : X → ℂ} (hf : MemLp f 2 μ) (S : Set X) :
    ‖projectedRestriction μ S (hf.toLp f)‖ ^ 2 = ∫ x in S, ‖f x‖ ^ 2 ∂μ := by
  have hcoe : projectedRestriction μ S (hf.toLp f) =ᵐ[μ.restrict S] hf.toLp f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by rw [one_smul]; exact Measure.restrict_le_self) _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hcoe.trans (ae_restrict_of_ae hf.coeFn_toLp)] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

/-- The unweighted estimate follows from the total square integral. -/
theorem projectedRestriction_le {f : X → ℂ} {B : ℝ} (hf : MemLp f 2 μ) (S : Set X)
    (hB : 0 ≤ B) (h : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ B ^ 2) :
    ‖projectedRestriction μ S (hf.toLp f)‖ ≤ B := by
  apply le_of_sq_le_sq _ hB
  rw [projectedRestriction_sq]
  exact (setIntegral_le_integral hf.norm.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).trans h

/-- On a band where the frequency `ω` is at least `1 / side n`, the weighted
square integral gives the full derivative gain. Integrability is explicit
so that the real integral cannot vanish by the undefined-integral convention. -/
theorem projectedRestriction_le_of_weighted {f : X → ℂ} {ω : X → ℝ} {B : ℝ} {i : ℕ}
    (hf : MemLp f 2 μ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hband : ∀ᵐ x ∂μ.restrict S, (side n)⁻¹ ≤ ω x)
    (hint : Integrable (fun x ↦ (ω x ^ L * ‖f x‖) ^ 2) μ)
    (h : (∫ x, (ω x ^ L * ‖f x‖) ^ 2 ∂μ) ≤ (side i ^ (-L) * B) ^ 2) :
    ‖projectedRestriction μ S (hf.toLp f)‖ ≤ (side n / side i) ^ L * B := by
  have ht := side_pos n
  have hu := side_pos i
  apply le_of_sq_le_sq _ (by positivity)
  rw [projectedRestriction_sq]
  calc
    _ ≤ ∫ x in S, (side n ^ L) ^ 2 * (ω x ^ L * ‖f x‖) ^ 2 ∂μ := by
      refine integral_mono_ae hf.norm.integrable_sq.restrict (hint.const_mul _).restrict ?_
      filter_upwards [hband] with x hx
      have hω := (inv_pos.mpr ht).trans_le hx
      have hone := Real.one_le_rpow ((inv_le_iff_one_le_mul₀' ht).mp hx) hL
      rw [← mul_pow, ← mul_assoc, ← Real.mul_rpow ht.le hω.le]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hone) _
    _ ≤ ∫ x, (side n ^ L) ^ 2 * (ω x ^ L * ‖f x‖) ^ 2 ∂μ :=
      setIntegral_le_integral (hint.const_mul _) (ae_of_all _ fun _ ↦
        mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ (side n ^ L) ^ 2 * (side i ^ (-L) * B) ^ 2 := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by
      rw [← mul_pow, ← mul_assoc, Real.rpow_neg hu.le, Real.div_rpow ht.le hu.le, div_eq_mul_inv]

variable {f : ℕ → X → ℂ} {g : X → ℂ} {ω : X → ℝ}

/-- Integral form of (2.4) for an L² sum of frequency functions. The band
at depth zero can include the origin, since it needs no derivative gain. -/
theorem projected_integral_sqrt_le_cap (hs : d < s) (hL : 0 ≤ L)
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : MemLp g 2 μ)
    (hsum : HasSum (fun i ↦ (hf i).toLp (f i)) (hg.toLp g))
    (hband : 0 < n → ∀ᵐ x ∂μ.restrict S, (side n)⁻¹ ≤ ω x)
    (hint : ∀ i, Integrable (fun x ↦ (ω x ^ L * ‖f i x‖) ^ 2) μ)
    (hbase : ∀ i, (∫ x, ‖f i x‖ ^ 2 ∂μ) ≤ A i ^ 2)
    (hderiv : ∀ i, (∫ x, (ω x ^ L * ‖f i x‖) ^ 2 ∂μ) ≤ (side i ^ (-L) * A i) ^ 2)
    (hA₀ : ∀ i, 0 ≤ A i)
    (hA : ∀ i, A i ≤ K * side i ^ (-d / 2) *
      √(if i ≤ J then min (side i ^ s) (Q i) else side i ^ s)) :
    √(∫ x in S, ‖g x‖ ^ 2 ∂μ) ≤ K * ∑' i, capTerm s d L J Q n i := by
  have hb (i : ℕ) := projectedRestriction_le (hf i) S (hA₀ i) (hbase i)
  rw [← projectedRestriction_sq hg S]
  refine projected_sqrt_le_cap (projectedRestriction μ S) hs hsum hb ?_ hA
  intro i
  by_cases hn : 0 < n
  · exact projectedRestriction_le_of_weighted (hf i) hL (hA₀ i) (hband hn) (hint i) (hderiv i)
  · have h1 : 1 ≤ side n / side i := by
      rw [one_le_div₀ (side_pos i), show n = 0 by omega, show side 0 = 1 by simp [side]]
      exact side_le_one i
    exact (hb i).trans (le_mul_of_one_le_left (hA₀ i) (Real.one_le_rpow h1 hL))

/-- Uniform decay of the real band energies, including the low ball. -/
theorem projected_integral_le {bands : ℕ → Set X}
    (hs : d < s) (hL : (s - d) / 2 < L) (hK : 0 ≤ K)
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : MemLp g 2 μ)
    (hsum : HasSum (fun i ↦ (hf i).toLp (f i)) (hg.toLp g))
    (hband : ∀ n, 0 < n → ∀ᵐ x ∂μ.restrict (bands n), (side n)⁻¹ ≤ ω x)
    (hint : ∀ i, Integrable (fun x ↦ (ω x ^ L * ‖f i x‖) ^ 2) μ)
    (hbase : ∀ i, (∫ x, ‖f i x‖ ^ 2 ∂μ) ≤ A i ^ 2)
    (hderiv : ∀ i, (∫ x, (ω x ^ L * ‖f i x‖) ^ 2 ∂μ) ≤ (side i ^ (-L) * A i) ^ 2)
    (hA₀ : ∀ i, 0 ≤ A i)
    (hA : ∀ i, A i ≤ K * side i ^ (-d / 2) *
      √(if i ≤ J then min (side i ^ s) (Q i) else side i ^ s)) :
    ∀ n, (∫ x in bands n, ‖g x‖ ^ 2 ∂μ) ≤
      projectedFactor s d L ^ 2 * K ^ 2 * side n ^ (s - d) :=
  fun n ↦ projected_sq_le_of_cap hs hL hK
    (projected_integral_sqrt_le_cap hs (by linarith : 0 ≤ L) hf hg hsum
      (hband n) hint hbase hderiv hA₀ hA)

end Frequency

end NullSections
