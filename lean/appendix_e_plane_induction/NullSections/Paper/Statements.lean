-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Assembly
public import NullSections.Sharp

/-!
# The statements of the paper

Three results of earlier papers enter as named hypotheses: ComparisonInput, LineInput and CutoffPrinted.
All definitions are in NullSections/Definitions.lean.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

/-- Theorem 1.1, given ComparisonInput. Let m >= 1 and k >= 2 be integers and K compact in ℝ^(m+k). For almost every
k-plane V the points of K on sections of zero length form a set of dimension at most
min(m+αk+2/3, φm+8φ/3-3). For an integer 2 <= j < k and zero j-dimensional measure the bound is m+max(j, αk+j/2). -/
theorem theorem_1_1 (cmp : ComparisonInput) (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (K : Set (E (m+k))) (hK : IsCompact K) :
    (∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K 1 V) ≤ ENNReal.ofReal (min (m+alpha*k+2/3) (phi*m+8*phi/3-3))) ∧
    ∀ j : ℕ, 2 ≤ j → j < k → ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (m+max (j:ℝ) (alpha*k+(j:ℝ)/2)) := by
  have base := golden_base_bound cmp
  refine ⟨?_,fun j hj hjk => other_orders (B := Bound) bound_mono (half_bound cmp) (simple_step cmp) base
    m k j hm hj hjk K hK⟩
  filter_upwards [base m k hm hk K hK,
    golden_uniform (B := Bound) bound_mono bound_closed (energy cmp) (whole_ball cmp) base m k hm hk K hK] with V h1 h2
  rcases min_choice ((m:ℝ)+alpha*k+2/3) (phi*m+8*phi/3-3) with h|h <;> rw [h] <;> assumption

/-- Theorem 1.2, given ComparisonInput, LineInput and CutoffPrinted. Let 0.39 <= a <= 0.55, let m >= 1
and 1 <= j < k be integers, and j <= J₀k or t <= J₀. Then the bound is m+max(j, tk+0.7) for every compact K and
almost every k-plane V. -/
theorem theorem_1_2 (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted) (a : ℝ) (ha : 0.39 ≤ a) (ha' : a ≤ 0.55)
    (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (h : (j:ℝ) ≤ J0 a*k ∨ tval a ≤ J0 a) (K : Set (E (m+k))) (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal (m+max (j:ℝ) (tval a*k+0.7)) :=
  orders_of_step (B := Bound) bound_mono (half_bound cmp) (higher_step cmp line cutoff)
    a ha ha' m k j hm hj hjk h K hK

/-- The bound m+max(j, 0.417k+0.7) of the abstract for integers m >= 1 and 1 <= j < k, every compact K
and almost every k-plane V, given ComparisonInput, LineInput and CutoffPrinted. -/
theorem all_orders_bound (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted) (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) :
    Bound m k j (m+max (j:ℝ) (0.417*k+0.7)) := by
  have h := orders_of_step (B := Bound) bound_mono (half_bound cmp) (higher_step cmp line cutoff)
    (217/400) (by norm_num) (by norm_num) m k j hm hj hjk (Or.inr parameter_all.1.le)
  refine bound_mono h ?_
  have := mul_le_mul_of_nonneg_right parameter_all.2.le (Nat.cast_nonneg (α := ℝ) k)
  gcongr

/-- The bound m+j for integers m >= 1 and 1 <= j < k with j >= min(k/2, 0.417k+0.7), every compact K
and almost every k-plane V, as in the abstract, given ComparisonInput, LineInput and CutoffPrinted. -/
theorem sharp_range (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted) (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (h : min ((k:ℝ)/2) (0.417*k+0.7) ≤ j) : Bound m k j ((m:ℝ)+j) := by
  rcases min_le_iff.mp h with h|h
  · simpa [max_eq_left h] using half_bound cmp m k j hm hj hjk
  · simpa [max_eq_left h] using all_orders_bound cmp line cutoff m k j hm hj hjk

/-- The bound m+j cannot be lowered. For integers m >= 1 and 1 <= j < k there is a compact set of dimension m+j
such that for almost every k-plane V all its points lie on sections of zero j-dimensional measure.
No cited result is used. -/
theorem sharp_example (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) :
    ∃ K : Set (E (m+k)), IsCompact K ∧ dimH K = (m:ℝ≥0∞)+j ∧
      ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m), nullSet K j V = K :=
  sharp_set m k j hm hj hjk

/-- Proposition 2.1. Let k >= 3, m >= 1, 1 <= j <= d and 1 <= b < k with integers k, m, j, b, and let
s = m+d <= U, for a family as in
Section 2 with equation (2.1) for the exponent H. If U bounds the dimension of the null sections of
order max(1, j-1) by almost every (k-1)-plane, for the compact set of this family alone, then
H >= min(s, m+b) + 2(s-U). No cited result is used. -/
theorem proposition_2_1 {k m b j : ℕ} {d U H : ℝ} (P : Chart k m) (hm : 1 ≤ m) (hk : 3 ≤ k)
    (hj : 1 ≤ j) (hjd : (j:ℝ) ≤ d) (hb : 1 ≤ b) (hbk : b < k) (family : SourceFamily P j d)
    (hU : (m:ℝ)+d ≤ U) (prev : Previous P j U) (tube : Tube P hbk.le H) :
    min ((m:ℝ)+d) ((m:ℝ)+b) + 2*((m:ℝ)+d-U) ≤ H :=
  induction_step hm hk hj hjd hb hbk family hU prev tube

/-- Corollary 6.1, given ComparisonInput, LineInput and CutoffPrinted. For integers m >= 1 and 1 <= j < k,
compact K and almost every k-plane V the bound is m+j if 583j >= 417m+700 and (m+0.7)/0.583+0.204 otherwise. -/
theorem corollary_6_1 (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted) (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (K : Set (E (m+k))) (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian (m+k) k (Nat.le_add_left k m),
      dimH (nullSet K j V) ≤ ENNReal.ofReal
        (if 417*m+700 ≤ 583*j then (m:ℝ)+j else (m+0.7)/0.583+0.204) := by
  obtain ⟨h1,h2⟩ := uniform_orders (B := Bound) bound_mono bound_closed (energy cmp) (whole_ball cmp)
    (all_orders_bound cmp line cutoff) m k j hm hj hjk
  split_ifs with h
  · exact h1 h K hK
  · exact h2 (not_le.mp h) K hK

/-- Points of K whose section parallel to V is the point alone lie on sections of zero length.
No cited result is used. -/
theorem singleton_sections {n k : ℕ} (K : Set (E n)) (V : Gr n k) :
    {x ∈ K | sectionAt K V.1 x = {x}} ⊆ nullSet K 1 V := by
  rintro x ⟨hx, hs⟩
  have := Measure.nullSingletonClass_hausdorff (E n) (d := (((1:ℕ):ℝ≥0):ℝ)) (by norm_num)
  refine ⟨hx, ?_⟩
  rw [hs]
  exact measure_singleton x

/-- Theorem 1.2 with a = 1/2: the bound m+max(j, 9k/22+0.7) for j <= 4k/11 and integers m >= 1 and
1 <= j < k, every compact K and almost every k-plane V, given the three cited results. -/
theorem half_parameter (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted)
    (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (h : (j:ℝ) ≤ 4*k/11) :
    Bound m k j (m+max (j:ℝ) (9/22*k+0.7)) := by
  have h1 := orders_of_step (B := Bound) bound_mono (half_bound cmp) (higher_step cmp line cutoff)
    (1/2) (by norm_num) (by norm_num) m k j hm hj hjk
    (Or.inl (by rw [parameter_half.2]; linarith))
  rwa [parameter_half.1] at h1

/-- Theorem 1.2 with a = 0.39: the bound m+max(j, 0.390k+0.7) for j <= 0.22k and integers m >= 1
and 1 <= j < k, every compact K and almost every k-plane V, given the three cited results. -/
theorem low_parameter (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted)
    (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) (h : (j:ℝ) ≤ 0.22*k) :
    Bound m k j (m+max (j:ℝ) (0.390*k+0.7)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h0 := mul_le_mul_of_nonneg_right parameter_low.2.le hk
  have h1 := orders_of_step (B := Bound) bound_mono (half_bound cmp) (higher_step cmp line cutoff)
    0.39 le_rfl (by norm_num) m k j hm hj hjk (Or.inl (h.trans h0))
  refine bound_mono h1 ?_
  have h2 := mul_le_mul_of_nonneg_right parameter_low.1.le hk
  gcongr

/-- The example after Theorem 1.2: for k = 19 and j = 9 the bound is m+9 for every integer m >= 1,
every compact K and almost every 19-plane V, given the three cited results. -/
theorem example_nineteen (cmp : ComparisonInput) (line : LineInput) (cutoff : CutoffPrinted)
    (m : ℕ) (hm : 1 ≤ m) : Bound m 19 9 ((m:ℝ)+9) := by
  have h := sharp_range cmp line cutoff m 19 9 hm (by norm_num) (by norm_num)
    ((min_le_right _ _).trans (by norm_num))
  simpa using h

end NullSections
