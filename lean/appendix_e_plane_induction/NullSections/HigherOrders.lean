-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private lemma den_pos (a : ℝ) : 0 < 3-a+a^2 := by nlinarith [sq_nonneg (a-1/2)]

private lemma tval_eq (a : ℝ) : tval a*(3-a+a^2) = 1+a^2/2 := by
  unfold tval
  exact div_mul_cancel₀ _ (den_pos a).ne'

private lemma tval_bounds {a : ℝ} (ha : 0.39 ≤ a) (ha' : a ≤ 0.55) :
    0.389 < tval a ∧ tval a < 0.42 ∧ tval a ≤ a ∧ 0.22 < J0 a ∧ J0 a < 1 := by
  have hP := den_pos a
  have h1 : 0.389 < tval a := by
    unfold tval; rw [lt_div_iff₀ hP]; nlinarith
  have h2 : tval a < 0.42 := by
    unfold tval; rw [div_lt_iff₀ hP]; nlinarith
  have h3 : tval a ≤ a := by
    unfold tval; rw [div_le_iff₀ hP]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg a), mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')]
  have h4 : tval a < (0.78+2*a)/4 := by
    unfold tval; rw [div_lt_iff₀ hP]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg a), mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')]
  exact ⟨h1, h2, h3, by unfold J0; linarith, by unfold J0; linarith⟩

/-- The estimates in the paragraph on rounding the dimension, with x = d/k and y = b/k. -/
private lemma round_core {a t K x y : ℝ} (ha : 0.39 ≤ a) (ha' : a ≤ 0.55)
    (ht : t*(3-a+a^2) = 1+a^2/2) (ht1 : 0.389 < t) (hta : t ≤ a) (hK : 7 ≤ K)
    (hx : t*K+0.7 ≤ x*K) (hx' : x < 1/2) (hy : a ≤ y) (hyK : y*K < a*K+1) (hy1 : y < 1) :
    (1+2*a-4*t) + 3/2*(x-t) ≤ 2*x-1+2*(1-x)*y-(1-2*x)*y^2 ∧
    2*(1-t) < K*((2*x-1+2*(1-x)*y-(1-2*x)*y^2+2*x-1)/2) ∧
    2*(1-t)+(y-x)*K < K*((2*x-1+2*(1-x)*y-(1-2*x)*y^2+2*x-1)/2) := by
  have hK0 : 0 < K := by linarith
  have hxt : 0.7 ≤ K*(x-t) := by linarith
  have hxt0 : 0 ≤ x-t := by
    by_contra h
    have := mul_neg_of_pos_of_neg hK0 (not_le.mp h)
    linarith
  have hya : 0 ≤ y-a := by linarith
  have hyK' : K*(y-a) ≤ 1 := by linarith
  have h2x : 0 ≤ 1-2*x := by linarith
  have hb1 : 0 ≤ 2*(1-x)-(1-2*x)*(y+a) := by
    nlinarith [mul_nonneg h2x (show 0 ≤ 2-(y+a) by linarith)]
  have p1 := mul_nonneg hya hb1
  have p2 := mul_nonneg hxt0 (sq_nonneg (a-1/2))
  have e1 : (1+2*a-4*t) + 3/2*(x-t) ≤ 2*x-1+2*(1-x)*y-(1-2*x)*y^2 := by
    linarith
  refine ⟨e1, ?_, ?_⟩
  · have q1 := mul_nonneg hK0.le (sub_nonneg.mpr e1)
    have q2 := mul_nonneg hK0.le (sub_nonneg.mpr hta)
    linarith
  · have hy7 : y-a ≤ 1/7 := by
      by_contra h
      have h' := not_le.mp h
      nlinarith
    have hb2 : x+(1-2*x)*((y+a)/2) ≤ 0.6 := by
      nlinarith [mul_nonneg h2x (show 0 ≤ 0.63-(y+a)/2 by linarith)]
    have q1 := mul_nonneg (mul_nonneg hK0.le hya) (sub_nonneg.mpr hb2)
    have q2 := mul_nonneg (mul_nonneg hK0.le hxt0) (sq_nonneg (a-1/2))
    have q3 : K*(t*(3-a+a^2)) = K*(1+a^2/2) := by rw [ht]
    linarith

private lemma dens_ge {k b : ℕ} (hk : 2 ≤ k) (hbk : b ≤ k) {x : ℝ} (hx : x ≤ 1/2) :
    (k:ℝ)*(2*x-1+2*(1-x)*((b:ℝ)/k)-(1-2*x)*((b:ℝ)/k)^2) ≤ dens k b (x*k) := by
  have hK : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0:ℝ) < k := by linarith
  have hb : (b:ℝ) ≤ k := by exact_mod_cast hbk
  have hb0 : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : (b:ℝ)*(b-1)/((k:ℝ)-1) ≤ (b:ℝ)^2/k := by
    rw [div_le_div_iff₀ (by linarith) hK0]
    nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb)]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-2*x by linarith)
  unfold dens loss
  have e1 : x*(k:ℝ)/k = x := by field_simp
  have e2 : 2*(x*(k:ℝ))/k = 2*x := by field_simp
  rw [e1, e2]
  have e3 : (k:ℝ)*(2*x-1+2*(1-x)*((b:ℝ)/k)-(1-2*x)*((b:ℝ)/k)^2) =
      -(k-2*(x*k)) + 2*(1-x)*b - (1-2*x)*((b:ℝ)^2/k) := by
    field_simp
    ring
  rw [e3]
  linarith

/-- Section 5, the choice of dimensions and the induction, for every parameter 0.39 ≤ a ≤ 0.55.
This is Theorem 1.2 for any family of bounds that satisfies MonoBound, HalfBound and HigherStep.
-/
theorem orders_of_step {B : Bounds} (mono : MonoBound B) (half : HalfBound B)
    (step : HigherStep B) (a : ℝ) (ha : 0.39 ≤ a) (ha' : a ≤ 0.55)
    (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k)
    (h : (j:ℝ) ≤ J0 a*k ∨ tval a ≤ J0 a) :
    B m k j (m + max (j:ℝ) (tval a*k+0.7)) := by
  obtain ⟨ht1,ht2,hta,hJ1,hJ2⟩ := tval_bounds ha ha'
  have hteq := tval_eq a
  have hJ : J0 a = 1+2*a-4*tval a := rfl
  generalize tval a = t at *
  generalize J0 a = J at *
  induction k using Nat.strongRecOn generalizing m j with
  | ind k ih =>
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hjk' : (j:ℝ) < k := by exact_mod_cast hjk
    have hK0 : (0:ℝ) < k := by linarith
    set d := max (j:ℝ) (t*k+0.7) with hd
    have hjd : (j:ℝ) ≤ d := le_max_left _ _
    have htd : t*k+0.7 ≤ d := le_max_right _ _
    by_cases hdk : (k:ℝ)/2 ≤ d
    · exact mono (half m k j hm hj hjk) (add_le_add le_rfl (max_le hjd hdk))
    have hdk' := not_le.mp hdk
    have hk7 : 7 ≤ k := by
      by_contra hc
      have h6 : (k:ℝ) ≤ 6 := by exact_mod_cast (by omega : k ≤ 6)
      nlinarith
    have hK7 : (7:ℝ) ≤ k := by exact_mod_cast hk7
    have hjk2 : 2*j < k := by
      have : 2*(j:ℝ) < k := by linarith
      exact_mod_cast this
    have hck : ((k-1:ℕ):ℝ) = k-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hj' : ((max 1 (j-1) : ℕ):ℝ) ≤ d - t ∧
        (((max 1 (j-1) : ℕ):ℝ) ≤ J*((k-1:ℕ):ℝ) ∨ t ≤ J) := by
      rw [hck]
      by_cases hj2 : 2 ≤ j
      · rw [max_eq_right (by omega : 1 ≤ j-1), Nat.cast_sub hj, Nat.cast_one]
        refine ⟨by linarith, h.imp_left fun h => by linarith⟩
      · have : j = 1 := by omega
        subst j
        norm_num
        refine ⟨by nlinarith, Or.inl (by nlinarith)⟩
    have hprev : B (m+1) (k-1) (max 1 (j-1)) ((m:ℝ)+d+(1-t)) := by
      refine mono (ih (k-1) (by omega) (m+1) (max 1 (j-1)) (by omega) (le_max_left _ _)
        (by omega) hj'.2) ?_
      have : max ((max 1 (j-1) : ℕ):ℝ) (t*((k-1:ℕ):ℝ)+0.7) ≤ d - t :=
        max_le hj'.1 (by rw [hck]; linarith)
      push_cast at this ⊢
      linarith
    have haK : 0 ≤ a*(k:ℝ) := by positivity
    have hceil := Nat.le_ceil (a*(k:ℝ))
    have hceil' := Nat.ceil_lt_add_one haK
    generalize ⌈a*(k:ℝ)⌉₊ = b at hceil hceil'
    have hb : 3 ≤ b := by
      have : (2:ℝ) < b := by nlinarith
      have : 2 < b := by exact_mod_cast this
      omega
    have hbk : b < k := by
      have : (b:ℝ) < k := by nlinarith
      exact_mod_cast this
    have hbk' : (b:ℝ) < k := by exact_mod_cast hbk
    set x := d/(k:ℝ) with hxdef
    set y := (b:ℝ)/k with hydef
    have hxK : x*k = d := div_mul_cancel₀ _ hK0.ne'
    have hyK : y*k = b := div_mul_cancel₀ _ hK0.ne'
    have hx2 : x < 1/2 := by rw [hxdef, div_lt_iff₀ hK0]; linarith
    have hay : a ≤ y := by rw [hydef, le_div_iff₀ hK0]; exact hceil
    have hy1 : y < 1 := by rw [hydef, div_lt_one hK0]; exact hbk'
    obtain ⟨r1,r2,r3⟩ := round_core ha ha' hteq ht1 hta hK7 (by rw [hxK]; exact htd) hx2 hay
      (by rw [hyK]; exact hceil') hy1
    have hdens : (k:ℝ)*(2*x-1+2*(1-x)*y-(1-2*x)*y^2) ≤ dens k b d := by
      have := dens_ge (b := b) (by omega : 2 ≤ k) hbk.le hx2.le
      rwa [hxK] at this
    have hxt : t < x := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.mp hc) hK0.le
      linarith
    have hloss : loss k d = k - 2*(x*k) := by rw [hxK]; rfl
    have hgap : gap m b d ((m:ℝ)+d+(1-t)) < (dens k b d - loss k d)/2 := by
      unfold gap
      rw [hloss]
      have hbd : (b:ℝ)-d = (y-x)*k := by rw [sub_mul, hyK, hxK]
      rw [hbd]
      rcases le_total ((y-x)*(k:ℝ)) 0 with h0 | h0
      · rw [max_eq_right h0]; linarith
      · rw [max_eq_left h0]; linarith
    refine step m k j b d ((m:ℝ)+d+(1-t)) hm hj hjk (by omega) hb hbk hjd hdk' (by linarith)
      hprev ?_ (max_lt ?_ ?_) hgap
    · have he : ind k b d = k*(2*x-1+(1-x)*y) := by
        unfold ind
        rw [hloss, ← hxdef, ← hyK]
        ring
      rw [he]
      refine mul_pos hK0 ?_
      nlinarith [mul_pos (sub_pos.mpr hxt) (show 0 < 2-y by linarith),
        mul_nonneg (show 0 ≤ 1-t by linarith) (sub_nonneg.mpr hay)]
    · refine lt_of_lt_of_le ?_ hdens
      have hKx := mul_pos hK0 (sub_pos.mpr hxt)
      have hq := mul_le_mul_of_nonneg_left r1 hK0.le
      rcases h with h | h
      · rw [hJ] at h
        linarith
      · have hq' := mul_nonneg hK0.le (sub_nonneg.mpr h)
        rw [hJ] at hq'
        linarith
    · have h0 := le_max_right ((b:ℝ)-d) 0
      unfold gap at hgap
      linarith

/-- The parameter 217/400 covers all orders with leading coefficient below 0.417. -/
theorem parameter_all : tval (217/400) < J0 (217/400) ∧ tval (217/400) < 0.417 := by
  unfold J0 tval
  norm_num

/-- The values t = 9/22 and J_0 = 4/11 at a = 1/2. -/
theorem parameter_half : tval (1/2) = 9/22 ∧ J0 (1/2) = 4/11 := by
  unfold J0 tval
  norm_num

/-- The bounds t < 0.390 and J_0 > 0.22 at a = 0.39. -/
theorem parameter_low : tval 0.39 < 0.390 ∧ 0.22 < J0 0.39 := by
  unfold J0 tval
  norm_num

end NullSections
