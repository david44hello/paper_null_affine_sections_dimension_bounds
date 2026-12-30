-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.Iteration

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-! ### The dyadic matched square estimate (2.5)

All sequences are indexed by depth, so `Q i` is the record at scale `side i`.
The record ends at `J`. Higher frequencies use only the all-scale ball bound.
-/

/-- One summand of the square-root estimate (2.4) at output depth `n`. -/
def capTerm (s d L : ℝ) (J : ℕ) (Q : ℕ → ℝ) (n i : ℕ) : ℝ :=
  min 1 ((side n / side i) ^ L) * side i ^ (-d / 2) *
    √(if i ≤ J then min (side i ^ s) (Q i) else side i ^ s)

/-- Sum of the dyadic powers with positive exponent `a`, starting at depth zero. -/
def capGeom (a : ℝ) : ℝ := (1 - ((2 : ℝ)⁻¹) ^ a)⁻¹

private theorem capGeom_hasSum {a : ℝ} (ha : 0 < a) :
    HasSum (fun i ↦ side i ^ a) (capGeom a) := by
  have hr : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  simpa only [capGeom, side, zpow_neg, zpow_natCast, ← inv_pow, Real.rpow_pow_comm hr]
    using hasSum_geometric_of_lt_one (Real.rpow_nonneg hr a)
      (Real.rpow_lt_one hr (by norm_num) ha)

private theorem cap_side_div {i j : ℕ} (h : i ≤ j) : side j / side i = side (j - i) := by
  unfold side
  rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_sub h, neg_sub_neg, neg_sub]

private theorem cap_sqrt_pow {u : ℝ} (hu : 0 < u) (a : ℝ) :
    √(u ^ a) = u ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, mul_one_div]

private theorem cap_scale {u : ℝ} (hu : 0 < u) (a d : ℝ) :
    u ^ (-d / 2) * √(u ^ a) = u ^ ((a - d) / 2) := by
  rw [cap_sqrt_pow hu, ← Real.rpow_add hu, show -d / 2 + a / 2 = (a - d) / 2 by ring]

variable {s d m z L A C : ℝ} {J n i : ℕ} {Q : ℕ → ℝ}

theorem capTerm_nonneg (s d L : ℝ) (J : ℕ) (Q : ℕ → ℝ) (n i : ℕ) :
    0 ≤ capTerm s d L J Q n i := by
  have ht := side_pos n
  have hu := side_pos i
  unfold capTerm
  positivity

/-- The all-scale estimate also controls the part beyond the record. -/
theorem capTerm_le (s d L : ℝ) (J : ℕ) (Q : ℕ → ℝ) (n i : ℕ) :
    capTerm s d L J Q n i ≤ side i ^ ((s - d) / 2) := by
  have hu := side_pos i
  have hq : (if i ≤ J then min (side i ^ s) (Q i) else side i ^ s) ≤ side i ^ s := by
    split
    · exact min_le_left _ _
    · exact le_rfl
  unfold capTerm
  rw [← cap_scale hu s d]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) (min_le_left _ _))
    (Real.sqrt_le_sqrt hq) (Real.sqrt_nonneg _) (by positivity)

/-- Absolute convergence of (2.4), independent of the record and the output depth. -/
theorem capTerm_summable (hs : d < s) (L : ℝ) (J : ℕ) (Q : ℕ → ℝ) (n : ℕ) :
    Summable (capTerm s d L J Q n) :=
  Summable.of_nonneg_of_le (capTerm_nonneg s d L J Q n) (capTerm_le s d L J Q n)
    (capGeom_hasSum (by linarith : 0 < (s - d) / 2)).summable

private theorem cap_factor {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (a b : ℝ) :
    u ^ a * (t / u) ^ b = t ^ a * (t / u) ^ (b - a) := by
  calc
    _ = u ^ a * ((t / u) ^ a * (t / u) ^ (b - a)) := by
      rw [← Real.rpow_add (div_pos ht hu), show a + (b - a) = b by ring]
    _ = _ := by
      rw [← mul_assoc, ← Real.mul_rpow hu.le (div_pos ht hu).le, mul_div_cancel₀ _ hu.ne']

/-- At recorded frequencies the loss from (2.3) occurs only for `n < i`.
The derivative gain is used on the opposite side. -/
private theorem capTerm_record_le {N : ℝ} (hm : 0 ≤ m) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (hN : 0 ≤ N) (hi : i ≤ J)
    (hrec : Q i * N ≤ A ^ 2 * side i ^ z * max 1 ((side n / side i) ^ m)) :
    √N * capTerm s d L J Q n i ≤ A * side n ^ ((z - d) / 2) *
      (if i ≤ n then side (n - i) ^ (L - (z - d) / 2)
       else side (i - n) ^ ((z - d - m) / 2)) := by
  have hu := side_pos i
  have ht := side_pos n
  have hr := div_pos ht hu
  have hq := (mul_le_mul_of_nonneg_left (min_le_right (side i ^ s) (Q i)) hN).trans
    ((mul_comm N (Q i)).le.trans hrec)
  unfold capTerm
  rw [ite_eq_left hi]
  calc
    _ = min 1 ((side n / side i) ^ L) * side i ^ (-d / 2) *
        √(N * min (side i ^ s) (Q i)) := by rw [Real.sqrt_mul hN]; ring
    _ ≤ min 1 ((side n / side i) ^ L) * side i ^ (-d / 2) *
        √(A ^ 2 * side i ^ z * max 1 ((side n / side i) ^ m)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by positivity)
    _ = A * (side i ^ ((z - d) / 2) *
        (min 1 ((side n / side i) ^ L) * √(max 1 ((side n / side i) ^ m)))) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ A ^ 2 * side i ^ z),
        Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA, ← cap_scale hu z d]
      ring
    _ = _ := by
      by_cases hin : i ≤ n
      · have hr₁ : side n / side i ≤ 1 := (cap_side_div hin).trans_le (side_le_one _)
        rw [ite_eq_left hin, max_eq_left (Real.rpow_le_one hr.le hr₁ hm), Real.sqrt_one,
          mul_one, min_eq_right (Real.rpow_le_one hr.le hr₁ hL), cap_factor ht hu,
          cap_side_div hin, mul_assoc]
      · have hni := le_of_not_ge hin
        have hr₁ : 1 ≤ side n / side i := by
          rw [one_le_div₀ hu, ← div_le_one₀ ht, cap_side_div hni]
          exact side_le_one _
        rw [ite_eq_right hin, max_eq_right (Real.one_le_rpow hr₁ hm), cap_sqrt_pow hr,
          min_eq_left (Real.one_le_rpow hr₁ hL), one_mul, cap_factor ht hu,
          show m / 2 - (z - d) / 2 = -((z - d - m) / 2) by ring,
          Real.rpow_neg_eq_inv_rpow, inv_div, cap_side_div hni, mul_assoc]

/-- Past the record the depth condition pays for the first term of the tail. -/
private theorem capTerm_tail_le {N : ℝ} (hA : 1 ≤ A) (hC : N ≤ C) (hi : J ≤ i)
    (hmatch : side J ^ (s - d) ≤ side n ^ (z - d)) :
    √N * capTerm s d L J Q n i ≤
      A * side n ^ ((z - d) / 2) * √C * side (i - J) ^ ((s - d) / 2) := by
  have ht := side_pos n
  have hu := side_pos J
  have hscale := Real.sqrt_le_sqrt hmatch
  rw [cap_sqrt_pow hu, cap_sqrt_pow ht] at hscale
  have hbase := hscale.trans (le_mul_of_one_le_left (by positivity) hA)
  calc
    _ ≤ √C * side i ^ ((s - d) / 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hC) (capTerm_le s d L J Q n i)
        (capTerm_nonneg s d L J Q n i) (Real.sqrt_nonneg _)
    _ = side J ^ ((s - d) / 2) * √C * side (i - J) ^ ((s - d) / 2) := by
      rw [mul_comm _ (√C), mul_assoc, ← Real.mul_rpow hu.le (side_pos _).le,
        ← cap_side_div hi, mul_div_cancel₀ _ hu.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbase (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (side_pos _).le _)

/-- Reindex a finite collection of terms by their distances from a fixed depth.
Injectivity keeps each geometric term from being counted twice. -/
private theorem cap_sum_le {a M : ℝ} {f : ℕ → ℝ} {S : Finset ℕ}
    (ha : 0 < a) (hM : 0 ≤ M) (g : ℕ → ℕ) (hg : Set.InjOn g ↑S)
    (h : ∀ i ∈ S, f i ≤ M * side (g i) ^ a) :
    ∑ i ∈ S, f i ≤ M * capGeom a := by
  have hb := sum_le_hasSum (S.image g)
    (fun i _ ↦ mul_nonneg hM (Real.rpow_nonneg (side_pos i).le a))
    ((capGeom_hasSum ha).mul_left M)
  rw [Finset.sum_image hg] at hb
  exact (Finset.sum_le_sum h).trans hb

/-- Split each finite sum at the record cutoff and then at the output depth.
The distances are injective on their respective ranges, even with natural subtraction. -/
private theorem cap_tsum_le {a b c X Y : ℝ} {f : ℕ → ℝ} (hf : Summable f)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hrec : ∀ i ≤ J, f i ≤ X *
      (if i ≤ n then side (n - i) ^ a else side (i - n) ^ b))
    (htail : ∀ i, J ≤ i → f i ≤ Y * side (i - J) ^ c) :
    ∑' i, f i ≤ X * capGeom a + X * capGeom b + Y * capGeom c := by
  apply hf.tsum_le_of_sum_le
  intro S
  rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ J),
    ← Finset.sum_filter_add_sum_filter_not (S.filter (· ≤ J)) (· ≤ n)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine cap_sum_le ha hX (fun i ↦ n - i) ?_ ?_
    · intro i hi j hj
      exact tsub_inj_right (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    · intro i hi
      obtain ⟨hiJ, hin⟩ := Finset.mem_filter.mp hi
      simpa only [ite_eq_left hin] using hrec i (Finset.mem_filter.mp hiJ).2
  · refine cap_sum_le hb hX (fun i ↦ i - n) ?_ ?_
    · intro i hi j hj
      exact tsub_inj_left (le_of_not_ge (Finset.mem_filter.mp hi).2)
        (le_of_not_ge (Finset.mem_filter.mp hj).2)
    · intro i hi
      obtain ⟨hiJ, hin⟩ := Finset.mem_filter.mp hi
      simpa only [ite_eq_right hin] using hrec i (Finset.mem_filter.mp hiJ).2
  · refine cap_sum_le hc hY (fun i ↦ i - J) ?_ ?_
    · intro i hi j hj
      exact tsub_inj_left (le_of_not_ge (Finset.mem_filter.mp hi).2)
        (le_of_not_ge (Finset.mem_filter.mp hj).2)
    · intro i hi
      exact htail i (le_of_not_ge (Finset.mem_filter.mp hi).2)

/-- The coarse, fine and unrecorded geometric sums in the square-root bound. -/
def capMatchFactor (s d m z L C : ℝ) : ℝ :=
  capGeom (L - (z - d) / 2) + capGeom ((z - d - m) / 2) + √C * capGeom ((s - d) / 2)

/-- The matched series bound uses only the row of (2.3) at the chosen depth.
Here `N` denotes the single value at that depth. -/
theorem cap_match_series {N : ℝ} (hs : d < s) (hm : 0 ≤ m) (hz : d + m < z)
    (hL : (z - d) / 2 < L) (hA : 1 ≤ A) (hN : 0 ≤ N) (hC : N ≤ C)
    (hrec : ∀ i ≤ J, Q i * N ≤ A ^ 2 * side i ^ z * max 1 ((side n / side i) ^ m))
    (hmatch : side J ^ (s - d) ≤ side n ^ (z - d)) :
    √N * (∑' i, capTerm s d L J Q n i) ≤
      capMatchFactor s d m z L C * A * side n ^ ((z - d) / 2) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hL₀ : 0 ≤ L := by linarith
  have hX := mul_nonneg hA₀ (Real.rpow_nonneg (side_pos n).le ((z - d) / 2))
  have hf := capTerm_summable hs L J Q n
  rw [← hf.tsum_mul_left]
  refine (cap_tsum_le (n := n) (J := J) (hf.mul_left (√N))
    (by linarith : 0 < L - (z - d) / 2) (by linarith : 0 < (z - d - m) / 2)
    (by linarith : 0 < (s - d) / 2) hX (mul_nonneg hX (Real.sqrt_nonneg C))
    (fun i hi ↦ capTerm_record_le hm hL₀ hA₀ hN hi (hrec i hi))
    (fun _ hi ↦ capTerm_tail_le hA hC hi hmatch)).trans_eq ?_
  unfold capMatchFactor
  ring

/-- Matched square bound at a single output depth, with the constant `K` of (2.4)
kept separate from the mass bound `C`. The record is needed only at this output. -/
theorem matched_square_of_cap {K : ℝ} {N B : ℕ → ℝ}
    (hs : d < s) (hm : 0 ≤ m) (hz : d + m < z) (hL : (z - d) / 2 < L)
    (hA : 1 ≤ A) (hK : 0 ≤ K) (hN : 0 ≤ N n) (hC : N n ≤ C)
    (hrec : ∀ i ≤ J, Q i * N n ≤ A ^ 2 * side i ^ z * max 1 ((side n / side i) ^ m))
    (hcap : √(B n) ≤ K * ∑' i, capTerm s d L J Q n i)
    (hmatch : side J ^ (s - d) ≤ side n ^ (z - d)) :
    N n * B n ≤ (K * capMatchFactor s d m z L C) ^ 2 * A ^ 2 * side n ^ (z - d) := by
  have hseries := cap_match_series hs hm hz hL hA hN hC hrec hmatch
  have hroot : √(N n * B n) ≤ K * (capMatchFactor s d m z L C * A *
      side n ^ ((z - d) / 2)) := by
    rw [Real.sqrt_mul hN]
    refine (mul_le_mul_of_nonneg_left hcap (Real.sqrt_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hseries hK
  refine (Real.sqrt_le_iff.mp hroot).2.trans_eq ?_
  rw [← cap_sqrt_pow (side_pos n) (z - d), mul_pow, mul_pow,
    Real.sq_sqrt (Real.rpow_nonneg (side_pos n).le _)]
  ring

/-- The uniform matched square estimate (2.5) from (2.3) and (2.4).
Take `C` to bound both the masses and the fixed implicit constant in (2.4).
The resulting `C'` is chosen before the depths, loss and sequences. -/
theorem matched_square (hs : d < s) (hm : 0 ≤ m) (hz : d + m < z)
    (hL : (z - d) / 2 < L) (C : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (J n : ℕ) (A : ℝ) (Q N B : ℕ → ℝ), n ≤ J → 1 ≤ A →
      (∀ j ≤ J, 0 ≤ N j ∧ N j ≤ C) →
      (∀ i ≤ J, ∀ j ≤ J, Q i * N j ≤
        A ^ 2 * side i ^ z * max 1 ((side j / side i) ^ m)) →
      √(B n) ≤ C * (∑' i, capTerm s d L J Q n i) →
      side J ^ (s - d) ≤ side n ^ (z - d) →
      N n * B n ≤ C' * A ^ 2 * side n ^ (z - d) := by
  refine ⟨(C * capMatchFactor s d m z L C) ^ 2 + 1, by positivity, ?_⟩
  intro J n A Q N B hn hA hN hrec hcap hmatch
  obtain ⟨hN₀, hNC⟩ := hN n hn
  have h := matched_square_of_cap hs hm hz hL hA (hN₀.trans hNC) hN₀ hNC
    (fun i hi ↦ hrec i hi n hn) hcap hmatch
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
    (Real.rpow_nonneg (side_pos n).le _))

end NullSections
