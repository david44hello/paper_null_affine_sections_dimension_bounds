-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Recurrent
public import NullSections.PairCost
public import NullSections.PairLower
public import NullSections.GoodScales

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace NullSections

variable {k m b j : ℕ} {d U H : ℝ} {P : Chart k m}

private lemma level_absorb {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (n:ℝ)+1 ≤ K * side n ^ (-δ) := by
  have h2 : (1:ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hδ
  set x := (2:ℝ) ^ δ - 1 with hx
  have hx0 : 0 < x := by linarith
  refine ⟨1/x+1, by positivity, fun n => ?_⟩
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ x by linarith) n
  have he : side n ^ (-δ) = (1+x)^n := by
    rw [hx, add_sub_cancel, side, zpow_neg, zpow_natCast, Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  rw [he]
  have h1 : (1/x)*(1+n*x) = 1/x + n := by field_simp
  have h3 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1/x by positivity)
  have h4 : (1:ℝ) ≤ (1+x)^n := one_le_pow₀ (by linarith)
  have h5 : 0 < 1/x := by positivity
  rw [h1] at h3
  linarith

/-- An individual exponent above m+d gives the exponent m+d. -/
theorem Family.source (family : Family P j d) : SourceFamily P j d := by
  obtain ⟨B, M, s₀, hB, hM, hs, _, hv, hξ, hz, havg, hout⟩ := family.chart
  exact ⟨family.positive, B, M, hB, hM, ⟨hv.compact, hv.chart, hv.onK, hv.bounded,
    hv.growth.mono fun _ ha => AllScaleBallBound.mono_exp hM.le hs.le ha, hv.zero⟩, hξ, hz, havg, hout⟩

/-- The inequality of Proposition 2.1 from the recurrent tests and the two pair counts. -/
theorem transverse_of_recurrent (hm : 1 ≤ m) (hk : 3 ≤ k) (hj : 1 ≤ j) (hjd : (j:ℝ) ≤ d)
    (hb : 1 ≤ b) (hbk : b < k) (family : SourceFamily P j d) (hU : (m:ℝ)+d ≤ U)
    (rec : Recurrent P U) (tube : Tube P hbk.le H) :
    min ((m:ℝ)+d) ((m:ℝ)+b) + 2*((m:ℝ)+d-U) ≤ H := by
  by_contra! hH
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  set s := (m:ℝ)+d with hs
  set p := min s ((m:ℝ)+b) with hp
  have hs0 : 0 < s := by linarith
  have hps : p ≤ s := min_le_left _ _
  obtain ⟨B, M, hB, hM, hv, hξ, hz, _, _⟩ := family.chart
  obtain ⟨C, hC, ht⟩ := tube
  obtain ⟨c, hc, hc1, hlow⟩ := pair_lower (P := P) (by omega : 1 ≤ k) hbk.le hM hC hv.bounded
  obtain ⟨C₁, hC₁, hupp⟩ := pairCost_le (P := P) (by omega : 1 ≤ k) hb hbk hs0 hB hM hv hξ hz
    (Real.sqrt (max b m)+1) (by positivity)
  -- the loss
  let L : ℝ := 2*k+3+s*k + (2*k+3+m*k+3)
  have hL : 0 < L := by positivity
  have hgap1 : 0 < s - H := by linarith
  have hgap2 : 0 < p + 2*(s-U) - H := by linarith
  let g := min (s-H) (p+2*(s-U)-H)
  have hg : 0 < g := lt_min hgap1 hgap2
  let η := g/(2*L)
  have hη : 0 < η := by positivity
  have hηL : L*η < g := by
    have : L*η = g/2 := by simp only [η]; field_simp
    linarith
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hE1 : H + (2*k+3)*η < s - s*k*η := by
    have h1 : g ≤ s-H := min_le_left _ _
    have h2 : 0 ≤ (2*k+3+m*k+3)*η := by positivity
    simp only [L] at hηL
    linarith
  have hE2 : H + (2*k+3)*η < 2*(s-U) + p - (m*k+3)*η := by
    have h1 : g ≤ p+2*(s-U)-H := min_le_right _ _
    have h2 : 0 ≤ s*k*η := by positivity
    have h3 : 0 ≤ (3+2*(k:ℝ))*η := by positivity
    simp only [L] at hηL
    linarith
  obtain ⟨K, hK, hlevel⟩ := level_absorb hη
  have hfreq := good_scales (P := P) hbk.le family.positive rec ht η hη
  have ha1 := absorb_constant (C := 4*(C₁*c^(-s))/c) hE1
  have ha2 := absorb_constant (C := 4*(C₁*K*c^(-(m:ℝ)))/c) hE2
  obtain ⟨n, hn, hn1, hn2⟩ := (hfreq.and_eventually (ha1.and ha2)).exists
  set r := side n with hr
  have hr0 : 0 < r := side_pos n
  have hr1 : r ≤ 1 := side_le_one n
  have ht0 : 0 < r^η := Real.rpow_pos_of_pos hr0 _
  have ht1 : r^η ≤ 1 := Real.rpow_le_one hr0.le hr1 hη.le
  have h1 := hlow n (r^(U+η)) (r^η) (r^(H+η)) (Real.rpow_pos_of_pos hr0 _) ht0 ht1
    (Real.rpow_pos_of_pos hr0 _) hn
  have hδ0 : 0 < c*(r^η)^k := by positivity
  have hδ1 : c*(r^η)^k ≤ 1 := mul_le_one₀ hc1 (by positivity) (pow_le_one₀ ht0.le ht1)
  have h2 := h1.trans (hupp n (r^(U+η)) (c*(r^η)^k) (Real.rpow_pos_of_pos hr0 _) hδ0 hδ1)
  have hleft : c*(r^η)^(2*(k+1))*r^(H+η) = c*r^(H+(2*k+3)*η) := by
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
    congr 2
    push_cast
    ring
  have hpow : (r^η)^k = r^(η*k) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
  have hfirst : C₁*(r/(c*(r^η)^k))^s = C₁*c^(-s)*r^(s-s*k*η) := by
    have e1 : r/(c*(r^η)^k) = c⁻¹*r^(1-η*k) := by
      rw [hpow, Real.rpow_sub hr0, Real.rpow_one]
      field_simp
    rw [e1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr0.le,
      Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, mul_assoc]
    congr 3
    ring
  have hsecond : C₁*(n+1)*(c*(r^η)^k)^(-(m:ℝ))*(r^s/r^(U+η))^2*r^p ≤
      C₁*K*c^(-(m:ℝ))*r^(2*(s-U)+p-(m*k+3)*η) := by
    have e1 : (c*(r^η)^k)^(-(m:ℝ)) = c^(-(m:ℝ))*r^(-(m*k*η)) := by
      rw [Real.mul_rpow hc.le (by positivity), hpow, ← Real.rpow_mul hr0.le]
      congr 2
      ring
    have e2 : (r^s/r^(U+η))^2 = r^(2*(s-U)-2*η) := by
      rw [← Real.rpow_sub hr0, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      congr 1
      push_cast
      ring
    have e3 : r^(-η)*(r^(-(m*k*η))*(r^(2*(s-U)-2*η)*r^p)) = r^(2*(s-U)+p-(m*k+3)*η) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1
      ring
    rw [e1, e2, ← e3]
    have hl := hlevel n
    calc C₁*(n+1)*(c^(-(m:ℝ))*r^(-(m*k*η)))*r^(2*(s-U)-2*η)*r^p
        = (n+1)*(C₁*c^(-(m:ℝ))*(r^(-(m*k*η))*(r^(2*(s-U)-2*η)*r^p))) := by ring
      _ ≤ (K*r^(-η))*(C₁*c^(-(m:ℝ))*(r^(-(m*k*η))*(r^(2*(s-U)-2*η)*r^p))) :=
          mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  rw [hleft, hfirst] at h2
  set X := r^(H+(2*k+3)*η) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hr0 _
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  have h4 : C₁*c^(-s)*r^(s-s*k*η) ≤ c/4*X := by
    have := mul_le_mul_of_nonneg_left hn1 (show 0 ≤ c/4 by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h5 : C₁*K*c^(-(m:ℝ))*r^(2*(s-U)+p-(m*k+3)*η) ≤ c/4*X := by
    have := mul_le_mul_of_nonneg_left hn2 (show 0 ≤ c/4 by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h6 : 0 < c*X := by positivity
  linarith

/-- Proposition 2.1. The bound U on the dimension of the sections by planes of one dimension less
is needed only for the compact set of this family. -/
theorem induction_step (hm : 1 ≤ m) (hk : 3 ≤ k) (hj : 1 ≤ j) (hjd : (j:ℝ) ≤ d)
    (hb : 1 ≤ b) (hbk : b < k) (family : SourceFamily P j d) (hU : (m:ℝ)+d ≤ U)
    (prev : Previous P j U) (tube : Tube P hbk.le H) :
    min ((m:ℝ)+d) ((m:ℝ)+b) + 2*((m:ℝ)+d-U) ≤ H :=
  transverse_of_recurrent hm hk hj hjd hb hbk family hU
    (recurrent hj hk family (add_nonneg (Nat.cast_nonneg m) ((Nat.cast_nonneg j).trans hjd)) hU prev) tube

/-- Proposition 2.1 with a bound U that holds for every compact set, as the inductions use it. -/
theorem transverse : Transverse := by
  intro m k j b d U H P hm hk hj hjd hd hb hbk hP hU hu ht
  exact induction_step hm hk hj hjd hb hbk hP.source hU (previous_of_bound ⟨hm,hk,hj,hjd,hd,hP⟩ hu) ht

end NullSections
