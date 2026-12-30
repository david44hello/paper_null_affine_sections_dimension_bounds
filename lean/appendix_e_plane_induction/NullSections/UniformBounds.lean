-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Plane
public import NullSections.Point

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private lemma ub_alpha : 0.38196 < alpha ∧ alpha < 0.38197 ∧ (1-alpha)^2 = alpha := by
  unfold alpha
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Real.sqrt_nonneg 5]

private lemma ub_alpha_lam : alpha*(1-2*alpha)/(1-alpha)^2 = 1-2*alpha := by
  rw [ub_alpha.2.2]
  have : alpha ≠ 0 := by linarith [ub_alpha.1]
  field_simp

/-- The numerical facts about the two pairs. -/
private lemma pair_facts {t C : ℝ}
    (hc : (t = alpha ∧ C = 2/3) ∨ (t = 0.417 ∧ C = 0.7)) :
    0.38 < t ∧ t < 0.42 ∧ 0.6 < C ∧ C < 1 ∧ 0 < t*(1-2*t)/(1-t)^2 ∧
      0 < C-1+(2-t)*(t*(1-2*t)/(1-t)^2) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ha := ub_alpha
    rw [ub_alpha_lam]
    refine ⟨by linarith, by linarith, by norm_num, by norm_num, by linarith, ?_⟩
    nlinarith
  · norm_num

/-- If m + j is a bound at plane dimension m + j, it is also a bound at m + j + 1, for an abstract
family of bounds. -/
private lemma next_level {B : Bounds}
    (closed : ∀ (m k j : ℕ) (x : ℝ), (∀ y : ℝ, x < y → B m k j y) → B m k j x)
    (whole : WholeBall B) (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (h : B m (m+j) j ((m:ℝ)+j)) : B m (m+j+1) j ((m:ℝ)+j) := by
  apply closed
  intro s hs
  have hs0 : 0 < s := by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hδ : 0 < 2*s-m-((m+j : ℕ):ℝ)-1 := by push_cast; linarith
  obtain ⟨F,hF,hF'⟩ := exists_between (lt_min hs0 hδ)
  have hb : ((m+j : ℕ):ℝ) < s := by simpa using hs
  refine whole m j (m+j) s F _ hm hj (by omega) hs.le hb hF
    (lt_min_iff.mp hF').1 (lt_min_iff.mp hF').2.le ?_ h
  have hc := mul_pos (sub_pos.mpr ((div_lt_one hs0).mpr hb)) hF
  push_cast at hc ⊢
  linarith

/-- Section 6 for a pair (t,C). A bound with leading term t k + C at every plane
dimension gives a bound uniform in the plane dimension. -/
theorem uniform_of_linear {B : Bounds} (mono : MonoBound B)
    (closed : ∀ (m k j : ℕ) (x : ℝ), (∀ y : ℝ, x < y → B m k j y) → B m k j x)
    (energy : Energy B) (whole : WholeBall B) (t C : ℝ)
    (hc : (t = alpha ∧ C = 2/3) ∨ (t = 0.417 ∧ C = 0.7)) (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (h : ∀ k : ℕ, j < k → B m k j (m + max (j:ℝ) (t*k+C))) (k : ℕ) (hjk : j < k) :
    ((m+C)/(1-t) ≤ (m:ℝ)+j → B m k j ((m:ℝ)+j)) ∧
    ((m:ℝ)+j < (m+C)/(1-t) → B m k j ((m+C)/(1-t) + t*(1-2*t)/(1-t)^2)) := by
  obtain ⟨ht0, ht1, hC0, hC1, hlam0, hkey⟩ := pair_facts hc
  have h1t : 0 < 1-t := by linarith
  have hy : (1-t)*((m+C)/(1-t)) = m+C := mul_div_cancel₀ _ h1t.ne'
  have hlam : t*(1-2*t)/(1-t)^2*(1-t)^2 = t*(1-2*t) := div_mul_cancel₀ _ (by positivity)
  generalize (m+C)/(1-t) = y at *
  generalize t*(1-2*t)/(1-t)^2 = lam at *
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  constructor
  · intro hyj
    have low (k : ℕ) (hjk : j < k) (hk : k ≤ m+j) : B m k j ((m:ℝ)+j) := by
      refine mono (h k hjk) (add_le_add le_rfl (max_le le_rfl ?_))
      have hk' : (k:ℝ) ≤ m+j := by exact_mod_cast hk
      have h1 := mul_le_mul_of_nonneg_left hk' (show 0 ≤ t by linarith)
      have h2 := mul_le_mul_of_nonneg_left hyj h1t.le
      linarith
    have next := next_level (B := B) closed whole m j hm hj (low (m+j) (by omega) le_rfl)
    rcases le_or_gt k (m+j) with hk | hk
    · exact low k hjk hk
    rcases eq_or_lt_of_le (show m+j+1 ≤ k by omega) with rfl | hk'
    · exact next
    · exact energy m j (m+j+1) k _ hm hj (by omega) hk' le_rfl (by push_cast; linarith) next
  · intro hyj
    have hy0 : 0 ≤ y := by linarith
    have hq1 : (⌊y⌋₊:ℝ) ≤ y := Nat.floor_le hy0
    have hq2 : y < (⌊y⌋₊:ℝ)+1 := Nat.lt_floor_add_one y
    have hmq : m+j ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; exact hyj.le)
    generalize ⌊y⌋₊ = q at *
    have hmq' : (m:ℝ)+j ≤ q := by exact_mod_cast hmq
    obtain ⟨z, hz⟩ : ∃ z, y = q+z := ⟨y-q, by ring⟩
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z < 1 := by linarith
    have hyq : m+C = (1-t)*q+(1-t)*z := by rw [← hy, hz]; ring
    have low (k : ℕ) (hjk : j < k) (hk : k ≤ q) : B m k j (y+lam) := by
      refine mono (h k hjk) ?_
      have hk' : (k:ℝ) ≤ q := by exact_mod_cast hk
      have h1 := mul_le_mul_of_nonneg_left hk' (show 0 ≤ t by linarith)
      have h2 := mul_nonneg (show 0 ≤ t by linarith) hz0
      have : max (j:ℝ) (t*k+C) ≤ y+lam-m := max_le (by linarith) (by linarith)
      linarith
    rcases le_or_gt k q with hk | hk
    · exact low k hjk hk
    -- one good bound below q+1 at the plane dimension q+1 suffices
    have finish (x : ℝ) (hx1 : (m:ℝ)+j ≤ x) (hx2 : x < (q:ℝ)+1) (hx3 : x ≤ y+lam)
        (hx : B m (q+1) j x) : B m k j (y+lam) := by
      refine mono ?_ hx3
      rcases eq_or_lt_of_le (show q+1 ≤ k by omega) with rfl | hk'
      · exact hx
      · exact energy m j (q+1) k x hm hj (by omega) hk' hx1 (by push_cast; exact hx2) hx
    have ht1z : 0 < t*(1-z) := mul_pos (by linarith) (by linarith)
    have hprod : 0 < (1-t)*(1-z) := mul_pos h1t (by linarith)
    by_cases hcase : t*(1-z) ≤ lam
    · refine finish (y+t*(1-z)) (by linarith) (by linarith) (by linarith) ?_
      refine mono (h (q+1) (by omega)) ?_
      push_cast
      have : max (j:ℝ) (t*(q+1)+C) ≤ y+t*(1-z)-m := max_le (by linarith) (by linarith)
      linarith
    · have hcase' := not_le.mp hcase
      set s := y+lam with hs
      have hsq : (q:ℝ) < s := by linarith
      have hs0 : 0 < s := by linarith
      have hs1 : s < (q:ℝ)+1 := by linarith
      have hF : t*s < 2*s-m-q-1 := by
        have : 2*s-m-q-1-t*s = C-1+(2-t)*lam+z := by
          rw [hs, hz]
          linear_combination -hyq
        linarith
      have hts : 0 < t*s := mul_pos (by linarith) hs0
      refine finish s (by linarith) hs1 le_rfl ?_
      refine whole m j q s (2*s-m-q-1) (m+max (j:ℝ) (t*q+C)) hm hj (by omega) (by linarith) hsq
        (hts.trans hF) (by linarith) le_rfl ?_ (h q (by omega))
      have hr : 0 < 1-(q:ℝ)/s := sub_pos.mpr ((div_lt_one hs0).mpr hsq)
      have h1 := mul_lt_mul_of_pos_left hF hr
      have h2 : (1-(q:ℝ)/s)*(t*s) = t*(s-q) := by field_simp
      rw [h2] at h1
      -- the identity behind the choice of lam
      have hI : t*(t*lam) = (1-2*t)*(t-lam) := by linear_combination hlam
      have h3 : t*((1-2*t)*z) ≤ t*(t*lam) := by
        rw [hI]
        have := mul_le_mul_of_nonneg_left (show t*z ≤ t-lam by linarith)
          (show 0 ≤ 1-2*t by linarith)
        linarith
      have h4 : (1-2*t)*z ≤ t*lam := le_of_mul_le_mul_left h3 (by linarith)
      have h5 : max (j:ℝ) (t*q+C) ≤ (q:ℝ)+t*(s-q)-m := by
        have h6 : 0 < t*(s-q) := mul_pos (by linarith) (by linarith)
        refine max_le (by linarith) ?_
        rw [hs, hz]
        linarith
      linarith

/-- The uniform bound φ m + 8φ/3 - 3 in Theorem 1.1, from the bounds that depend on k. -/
theorem golden_uniform {B : Bounds} (mono : MonoBound B)
    (closed : ∀ (m k j : ℕ) (x : ℝ), (∀ y : ℝ, x < y → B m k j y) → B m k j x)
    (energy : Energy B) (whole : WholeBall B) (base : GoldenBase B)
    (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) : B m k 1 (phi*m+8*phi/3-3) := by
  have ha := ub_alpha
  have hb (k : ℕ) (hk : 1 < k) : B m k 1 (m+max ((1:ℕ):ℝ) (alpha*k+2/3)) := by
    refine mono (base m k hm (by omega)) ?_
    rw [add_assoc]
    exact add_le_add le_rfl (le_max_right _ _)
  have h := (uniform_of_linear (B := B) mono closed energy whole alpha (2/3) (Or.inl ⟨rfl, rfl⟩) m 1 hm
    le_rfl hb k (by omega)).2
  have hphi : phi*(1-alpha) = 1 := by
    unfold phi alpha
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    linear_combination hs/4
  have hphia : phi = 2-alpha := by
    unfold phi alpha
    ring
  have hy : ((m:ℝ)+2/3)/(1-alpha) = (m+2/3)*phi := by
    rw [div_eq_iff (by linarith), mul_assoc, hphi, mul_one]
  rw [hy, ub_alpha_lam] at h
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine mono (h ?_) (le_of_eq ?_)
  · rw [hphia]
    push_cast
    nlinarith
  · rw [hphia]
    ring

/-- The two ranges of Corollary 6.1, from the bounds that depend on k. -/
theorem uniform_orders {B : Bounds} (mono : MonoBound B)
    (closed : ∀ (m k j : ℕ) (x : ℝ), (∀ y : ℝ, x < y → B m k j y) → B m k j x)
    (energy : Energy B) (whole : WholeBall B)
    (h : ∀ m k j : ℕ, 1 ≤ m → 1 ≤ j → j < k → B m k j (m + max (j:ℝ) (0.417*k+0.7)))
    (m k j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjk : j < k) :
    (417*m+700 ≤ 583*j → B m k j ((m:ℝ)+j)) ∧
    (583*j < 417*m+700 → B m k j ((m+0.7)/0.583+0.204)) := by
  obtain ⟨h1, h2⟩ := uniform_of_linear (B := B) mono closed energy whole 0.417 0.7 (Or.inr ⟨rfl, rfl⟩) m j
    hm hj (fun k hk => h m k j hm hj hk) k hjk
  have he : (1:ℝ)-0.417 = 0.583 := by norm_num
  rw [he] at h1 h2
  constructor
  · intro hr
    have hr' : 417*(m:ℝ)+700 ≤ 583*j := by exact_mod_cast hr
    apply h1
    rw [div_le_iff₀ (by norm_num)]
    linarith
  · intro hr
    have hr' : 583*(j:ℝ) < 417*m+700 := by exact_mod_cast hr
    refine mono (h2 ?_) (add_le_add le_rfl (by norm_num))
    rw [lt_div_iff₀ (by norm_num)]
    linarith

end NullSections
