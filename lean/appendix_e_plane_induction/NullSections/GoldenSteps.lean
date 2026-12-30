-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Golden
public import NullSections.Plane

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

private lemma al_bounds : 0.38196 < alpha ∧ alpha < 0.38197 := by
  unfold alpha
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

private lemma al_sq : alpha^2 = 3*alpha - 1 := by
  unfold alpha
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith

private lemma hh_bounds (k : ℕ) : 16/25 ≤ Golden.h k ∧ Golden.h k ≤ 2/3 := by
  dsimp only [Golden.h]
  split <;> norm_num

/-- The rounding loss for a constant c. -/
private def rl (K c : ℝ) : ℝ :=
  min ((1 - (alpha*K+c)/K)*Int.fract (alpha*K+c)) ((alpha*K+c)/K*(1 - Int.fract (alpha*K+c)))

private lemma h_cases (k : ℕ) :
    (9 ≤ k ∧ 1/5 < rl ((k:ℝ)+1) (2/3) ∧ Golden.h k = 16/25) ∨
    (¬ (9 ≤ k ∧ 1/5 < rl ((k:ℝ)+1) (2/3)) ∧ Golden.h k = 2/3) := by
  by_cases hc : 9 ≤ k ∧ 1/5 < rl ((k:ℝ)+1) (2/3)
  · left
    refine ⟨hc.1, hc.2, ?_⟩
    dsimp only [Golden.h]
    exact if_pos hc
  · right
    refine ⟨hc, ?_⟩
    dsimp only [Golden.h]
    exact if_neg hc

/-- The value of the left side of the comparison for the chosen number of columns. -/
private lemma chosen (k : ℕ) (hk : 1 ≤ k) :
    2*(alpha*k+Golden.h k) - k + (Golden.columns k:ℝ)*(1-(alpha*k+Golden.h k)/k) -
      max ((Golden.columns k:ℝ)-(alpha*k+Golden.h k)) 0 =
    3*(alpha*k+Golden.h k) - k - (alpha*k+Golden.h k)*((alpha*k+Golden.h k)/k) -
      rl k (Golden.h k) := by
  have hK : (0:ℝ) < k := by exact_mod_cast hk
  have hd : 0 < alpha*k+Golden.h k := by
    have := mul_pos (show 0 < alpha by linarith [al_bounds.1]) hK
    linarith [(hh_bounds k).1]
  unfold rl
  have hcol : Golden.columns k = if Int.fract (alpha*k+Golden.h k) ≤ (alpha*k+Golden.h k)/k
      then ⌊alpha*k+Golden.h k⌋₊ else ⌈alpha*k+Golden.h k⌉₊ := rfl
  rw [hcol]
  generalize alpha*(k:ℝ)+Golden.h k = d at hd ⊢
  have hv : 0 < d/k := div_pos hd hK
  generalize d/(k:ℝ) = v at hv ⊢
  have hf0 := Int.fract_nonneg d
  have hf1 := Int.fract_lt_one d
  by_cases hf : Int.fract d ≤ v
  · rw [if_pos hf, natCast_floor_eq_intCast_floor hd.le, ← Int.self_sub_fract d,
      max_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  · have hf' := not_le.mp hf
    have hfne : Int.fract d ≠ 0 := by linarith
    rw [if_neg hf, natCast_ceil_eq_intCast_ceil hd.le,
      Int.ceil_eq_add_one_sub_fract hfne,
      max_eq_left (by linarith), min_eq_right (by linarith)]
    ring

/-- The main part after inserting d = alpha k + c. -/
private lemma main_part {K c : ℝ} (hK : 0 < K) :
    3*(alpha*K+c) - K - (alpha*K+c)*((alpha*K+c)/K) = (3-2*alpha)*c - c^2/K := by
  have h := al_sq
  field_simp
  linear_combination (-K^2)*h

private lemma rl_fract {K c e : ℝ} (n : ℤ) (he : 0 ≤ e) (he' : e < 1)
    (h : alpha*K+c = n+e) : Int.fract (alpha*K+c) = e := by
  rw [Int.fract_eq_iff]
  exact ⟨he, he', n, by rw [h]; ring⟩

/-- The rounding loss is at most one quarter. -/
private lemma rl_quarter {K c : ℝ} (hv : 0 ≤ (alpha*K+c)/K) (hv' : (alpha*K+c)/K ≤ 1) :
    rl K c ≤ 1/4 := by
  unfold rl
  generalize (alpha*K+c)/K = v at *
  generalize Int.fract (alpha*K+c) = f at *
  have h1 := mul_le_mul_of_nonneg_left (min_le_left ((1-v)*f) (v*(1-f))) hv
  have h2 := mul_le_mul_of_nonneg_left (min_le_right ((1-v)*f) (v*(1-f))) (sub_nonneg.mpr hv')
  nlinarith [sq_nonneg (v-1/2)]

private lemma ratio {K c : ℝ} (hK : 0 < K) : (alpha*K+c)/K = alpha + c/K := by
  field_simp

private lemma small_six : rl 6 (2/3) < 0.022 := by
  have ha := al_bounds
  have hf : Int.fract (alpha*6+2/3) = alpha*6+2/3-2 :=
    rl_fract 2 (by linarith) (by linarith) (by push_cast; ring)
  refine (min_le_right _ _).trans_lt ?_
  rw [hf]
  nlinarith

private lemma small_seven : rl 7 (2/3) < 0.179 := by
  have ha := al_bounds
  have hf : Int.fract (alpha*7+2/3) = alpha*7+2/3-3 :=
    rl_fract 3 (by linarith) (by linarith) (by push_cast; ring)
  refine (min_le_left _ _).trans_lt ?_
  rw [hf]
  nlinarith

private lemma small_eight : rl 8 (2/3) < 0.130 := by
  have ha := al_bounds
  have hf : Int.fract (alpha*8+2/3) = alpha*8+2/3-3 :=
    rl_fract 3 (by linarith) (by linarith) (by push_cast; ring)
  refine (min_le_right _ _).trans_lt ?_
  rw [hf]
  nlinarith

private lemma small_nine : rl 9 (2/3) < 0.058 := by
  have ha := al_bounds
  have hf : Int.fract (alpha*9+2/3) = alpha*9+2/3-4 :=
    rl_fract 4 (by linarith) (by linarith) (by push_cast; ring)
  refine (min_le_left _ _).trans_lt ?_
  rw [hf]
  nlinarith

/-- After a high loss at the next index the loss for the smaller constant is small. -/
private lemma loss_after {K : ℝ} (hK : 9 ≤ K) (h : 1/5 < rl (K+1) (2/3)) :
    rl K (16/25) < 0.091 := by
  have ha := al_bounds
  have hK0 : 0 < K := by linarith
  have hK1 : 0 < K+1 := by linarith
  have hr1 : (alpha*(K+1)+2/3)/(K+1) = alpha + (2/3)/(K+1) := ratio hK1
  have hr : (alpha*K+16/25)/K = alpha + (16/25)/K := ratio hK0
  have hc1 : (2/3)/(K+1) ≤ (2/3)/10 := by gcongr; linarith
  have hc1' : 0 < (2/3)/(K+1) := by positivity
  have hc : (16/25)/K ≤ (16/25)/9 := by gcongr
  have hc' : 0 < (16/25)/K := by positivity
  have hl := h.trans_le (min_le_left _ _)
  have hu := h.trans_le (min_le_right _ _)
  rw [hr1] at hl hu
  have hf0 := Int.fract_nonneg (alpha*(K+1)+2/3)
  have hf1 := Int.fract_lt_one (alpha*(K+1)+2/3)
  have hfl := Int.floor_add_fract (alpha*(K+1)+2/3)
  generalize Int.fract (alpha*(K+1)+2/3) = f at *
  generalize (2/3)/(K+1) = p at *
  have hflow : 0.323 < f := by nlinarith
  have hfhigh : f < 0.5543 := by nlinarith
  by_cases hs : 0 ≤ f - alpha - 2/75
  · have hf : Int.fract (alpha*K+16/25) = f - alpha - 2/75 :=
      rl_fract ⌊alpha*(K+1)+2/3⌋ hs (by linarith) (by linarith)
    refine (min_le_left _ _).trans_lt ?_
    rw [hf, hr]
    generalize (16/25)/K = z at *
    nlinarith
  · have hs' := not_le.mp hs
    have hf : Int.fract (alpha*K+16/25) = f - alpha - 2/75 + 1 :=
      rl_fract (⌊alpha*(K+1)+2/3⌋ - 1) (by linarith) (by linarith) (by push_cast; linarith)
    refine (min_le_right _ _).trans_lt ?_
    rw [hf, hr]
    generalize (16/25)/K = z at *
    nlinarith

/-- Section 4, zero length, the numerical comparison in every case k ≥ 6. -/
theorem golden_comparison : Golden.Comparison := by
  intro m k hm hk
  dsimp only
  have ha := al_bounds
  have hK6 : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hK : (0:ℝ) < k := by linarith
  rw [gt_iff_lt, chosen k (by omega), main_part hK, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_add,
    Nat.cast_one]
  have hprev := hh_bounds (k-1)
  rcases h_cases k with ⟨hk9,hl,hc⟩ | ⟨hn,hc⟩
  · have hK9 : (9:ℝ) ≤ k := by exact_mod_cast hk9
    have hloss := loss_after hK9 hl
    rw [hc]
    have hq : (16/25:ℝ)^2/k ≤ (16/25)^2/9 := by gcongr
    norm_num at hq
    nlinarith
  · rw [hc]
    by_cases h10 : 10 ≤ k
    · have hK10 : (10:ℝ) ≤ k := by exact_mod_cast h10
      have hq : (2/3:ℝ)^2/k ≤ (2/3)^2/10 := by gcongr
      norm_num at hq
      by_cases hhigh : 1/5 < rl k (2/3)
      · have hsub : ((k-1:ℕ):ℝ)+1 = k := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
        have hp : Golden.h (k-1) = 16/25 := by
          rcases h_cases (k-1) with ⟨_,_,h⟩ | ⟨h,_⟩
          · exact h
          · exact absurd ⟨by omega, by rw [hsub]; exact hhigh⟩ h
        have hr : (alpha*k+2/3)/k = alpha + (2/3)/k := ratio hK
        have hz : (2/3:ℝ)/k ≤ (2/3)/10 := by gcongr
        have hz' : (0:ℝ) < (2/3)/k := by positivity
        have h4 : rl k (2/3) ≤ 1/4 :=
          rl_quarter (by rw [hr]; linarith) (by rw [hr]; linarith)
        rw [hp]
        linarith
      · have hlow := not_lt.mp hhigh
        linarith
    · have hcases : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · have := small_six
        norm_num at this ⊢
        linarith
      · have := small_seven
        norm_num at this ⊢
        linarith
      · have := small_eight
        norm_num at this ⊢
        linarith
      · have := small_nine
        norm_num at this ⊢
        linarith

private lemma columns_range {k : ℕ} (hk : 6 ≤ k)
    (hd : 2 < alpha * k + Golden.h k) (hd' : alpha * k + Golden.h k < k / (2 : ℝ)) :
    2 ≤ Golden.columns k ∧ Golden.columns k < k := by
  let d := alpha * k + Golden.h k
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hlow : (2 : ℝ) ≤ d := hd.le
  have hhigh : d ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    change alpha * k + Golden.h k ≤ _
    linarith only [hd', hk']
  have hlo : 2 ≤ ⌊d⌋₊ := Nat.le_floor (by simpa using hlow)
  have hhi : ⌈d⌉₊ < k := lt_of_le_of_lt (Nat.ceil_le.mpr hhigh) (by omega)
  have hmid := Nat.floor_le_ceil d
  dsimp only [Golden.columns]
  split
  · exact ⟨hlo, hmid.trans_lt hhi⟩
  · exact ⟨hlo.trans hmid, hhi⟩

/-- Section 4, zero length, induction on the plane dimension with the corrected constants h_k. -/
theorem golden_corrected {B : Bounds} (mono : MonoBound B) (half : HalfBound B)
    (step : SimpleStep B) : Golden.Corrected B := by
  intro m k hm hk
  induction k using Nat.strongRecOn generalizing m with
  | ind k ih =>
    have ha := al_bounds
    have hh := hh_bounds k
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hlow := mul_lt_mul_of_pos_right ha.1 (show (0:ℝ) < k by linarith)
    have hupp := mul_lt_mul_of_pos_right ha.2 (show (0:ℝ) < k by linarith)
    rw [add_assoc]
    by_cases hsmall : k ≤ 5
    · have hk5 : (k:ℝ) ≤ 5 := by exact_mod_cast hsmall
      exact mono (half m k 1 hm le_rfl (by omega))
        (add_le_add le_rfl (max_le (by push_cast; linarith [hh.1]) (by linarith [hh.1])))
    have hk6 : 6 ≤ k := by omega
    have hK6 : (6:ℝ) ≤ k := by exact_mod_cast hk6
    have hd2 : 2 < alpha*k+Golden.h k := by linarith [hh.1]
    have hdk : alpha*k+Golden.h k < (k:ℝ)/2 := by linarith [hh.2]
    obtain ⟨hb,hbk⟩ := columns_range hk6 hd2 hdk
    have hU := ih (k-1) (by omega) (m+1) (by omega) (by omega)
    have hcmp := golden_comparison m k hm hk6
    dsimp only at hcmp
    have hprev := hh_bounds (k-1)
    have hs : 1.18 < 2*(((m+1:ℕ):ℝ)+alpha*((k-1:ℕ):ℝ)+Golden.h (k-1)
        - ((m:ℝ)+(alpha*k+Golden.h k))) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_add, Nat.cast_one]
      linarith [hh.2, hprev.1]
    have hgap : gap m (Golden.columns k) (alpha*k+Golden.h k)
        (((m+1:ℕ):ℝ)+alpha*((k-1:ℕ):ℝ)+Golden.h (k-1)) <
        ind k (Golden.columns k) (alpha*k+Golden.h k) := by
      unfold gap ind loss
      linarith
    refine step m k 1 (Golden.columns k) (alpha*k+Golden.h k)
      (((m+1:ℕ):ℝ)+alpha*((k-1:ℕ):ℝ)+Golden.h (k-1)) hm le_rfl (by omega) (by omega)
      (by omega) hbk (by push_cast; linarith) hdk (by linarith) hU ?_ hgap
    have h0 := le_max_right ((Golden.columns k:ℝ)-(alpha*k+Golden.h k)) 0
    unfold gap at hgap
    push_cast at *
    linarith

/-- Section 4, zero length. The bound m + alpha k + 2/3 follows since h_k ≤ 2/3. -/
theorem golden_base {B : Bounds} (mono : MonoBound B) (half : HalfBound B)
    (step : SimpleStep B) : GoldenBase B := by
  intro m k hm hk
  exact mono (golden_corrected (B := B) mono half step m k hm hk)
    (add_le_add le_rfl (hh_bounds k).2)

/-- Section 4, the other orders 2 ≤ j < k. -/
theorem other_orders {B : Bounds} (mono : MonoBound B) (half : HalfBound B)
    (step : SimpleStep B) (base : GoldenBase B) (m k j : ℕ) (hm : 1 ≤ m) (hj : 2 ≤ j) (hjk : j < k) :
    B m k j (m + max (j:ℝ) (alpha*k+(j:ℝ)/2)) := by
  induction k using Nat.strongRecOn generalizing m j with
  | ind k ih =>
    have ha := al_bounds
    have hj2 : (2:ℝ) ≤ j := by exact_mod_cast hj
    have hjk' : (j:ℝ) < k := by exact_mod_cast hjk
    have hK : (0:ℝ) < k := by linarith
    by_cases hsmall : k ≤ 2*j ∨ (k:ℝ)/2 ≤ alpha*k+(j:ℝ)/2
    · refine mono (half m k j hm (by omega) hjk) (add_le_add le_rfl (max_le (le_max_left _ _) ?_))
      rcases hsmall with h | h
      · have h' : (k:ℝ) ≤ 2*j := by exact_mod_cast h
        exact (by linarith : (k:ℝ)/2 ≤ j).trans (le_max_left _ _)
      · exact h.trans (le_max_right _ _)
    obtain ⟨h1,h2⟩ := not_or.mp hsmall
    have hkj : 2*j+1 ≤ k := by omega
    have hkj' : 2*(j:ℝ)+1 ≤ k := by exact_mod_cast hkj
    have hdk := not_le.mp h2
    have hjd : (j:ℝ) < alpha*k+(j:ℝ)/2 := by nlinarith
    rw [max_eq_right hjd.le]
    set d := alpha*(k:ℝ)+(j:ℝ)/2 with hd
    have hprev : B (m+1) (k-1) (max 1 (j-1)) ((m:ℝ)+d+(1-alpha)) := by
      rw [max_eq_right (by omega : 1 ≤ j-1)]
      have hck : ((k-1:ℕ):ℝ) = k-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hcj : ((j-1:ℕ):ℝ) = j-1 := by rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      by_cases hj3 : j = 2
      · subst j
        refine mono (base (m+1) (k-1) (by omega) (by omega)) ?_
        rw [hck]
        push_cast at *
        linarith
      · refine mono (ih (k-1) (by omega) (m+1) (j-1) (by omega) (by omega) (by omega)) ?_
        rw [hck, hcj]
        push_cast
        have : max ((j:ℝ)-1) (alpha*((k:ℝ)-1)+((j:ℝ)-1)/2) ≤ d - alpha :=
          max_le (by linarith) (by linarith)
        linarith
    have hd0 : 0 ≤ d := by linarith
    have hceil := Nat.le_ceil d
    have hceil' := Nat.ceil_lt_add_one hd0
    have hbk : ⌈d⌉₊ < k := by
      have : (⌈d⌉₊:ℝ) < k := by linarith
      exact_mod_cast this
    have hb : 1 ≤ ⌈d⌉₊ := by
      have : (0:ℝ) < (⌈d⌉₊:ℝ) := by linarith
      exact_mod_cast this
    set b := (⌈d⌉₊:ℝ) with hbdef
    set r := d/(k:ℝ) with hr
    have hrK : r*k = d := div_mul_cancel₀ d hK.ne'
    have hr2 : r < 1/2 := by rw [hr, div_lt_iff₀ hK]; linarith
    have hr0 : 0 < r := div_pos (by linarith) hK
    -- the main part is j times a constant above one
    have hrw : r = alpha + (j:ℝ)/k/2 := by rw [hr, hd]; field_simp
    set w := (j:ℝ)/(k:ℝ) with hw
    have hwK : w*k = j := div_mul_cancel₀ _ hK.ne'
    have hQ : 3*d - k - d*r = j*(3/2-alpha) - j*w/4 := by
      have hs := al_sq
      rw [hrw, hd]
      linear_combination (-(k:ℝ))*hs - (alpha/2)*hwK
    have hw2 : w/2 < 1/2 - alpha := by linarith
    have hQ' : (j:ℝ)*1.05 ≤ 3*d - k - d*r := by
      rw [hQ]
      nlinarith
    have hind : ind k ⌈d⌉₊ d = 2*d - k + (1-r)*b := by unfold ind loss; ring
    refine step m k j ⌈d⌉₊ d ((m:ℝ)+d+(1-alpha)) hm (by omega) hjk (by omega) hb hbk hjd.le hdk
      (by linarith) hprev ?_ ?_
    · rw [hind]
      nlinarith
    · rw [hind]
      unfold gap
      rw [max_eq_left (by linarith : 0 ≤ (⌈d⌉₊:ℝ)-d)]
      nlinarith

end NullSections
