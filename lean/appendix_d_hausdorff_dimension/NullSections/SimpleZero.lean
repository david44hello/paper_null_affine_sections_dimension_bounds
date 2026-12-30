-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.SimpleGain
public import NullSections.SlowSequence

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open FlagShear FlagShear.Plan
variable {k m q j : ℕ} {s z B M C : ℝ} {R : ClassOf k m}
attribute [local instance] matrixLaw_isFinite

/-- When the intermediate projection has at least as many extra coordinates
as output coordinates, the elementary cap gives summability with room to
spare. The proof uses neither a record bound nor a maximal inequality. -/
theorem elementary_deep_zero (hk : 1 ≤ k) (hm : 1 ≤ m) (hmq : m ≤ q)
    (hjq : j ≤ q) (hs : (m:ℝ)+q < s) (hB : 0 < B) (hclass : Common R j s B M)
    (hvol : ∀ n P, R n P → P.ξ = matrixLaw k m B) (z : ℝ) :
    DeepZero R z := by
  intro r
  have hM := hclass.pos
  let D := B + q
  have hq : 1 ≤ q := hm.trans hmq
  have hD : 1 ≤ D := by unfold D; linarith [show (1:ℝ) ≤ q by exact_mod_cast hq]
  let U := matrixLaw q m 1 univ
  have hU : U ≠ ∞ := measure_ne_top _ _
  let δ := min 1 ((s-m-q)/4)
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hs' : ((m+q : ℕ) : ℝ) + 2*δ < s := by
    push_cast
    linarith [show δ ≤ (s-m-q)/4 from min_le_right _ _]
  obtain ⟨Z,hZ,hZ'⟩ := simple_sample_square (j := j) (B := B)
    hk hm hmq hD hδ hδ' hs' M hM.le
  obtain ⟨A,hA,hA'⟩ := center_norm_bound k m q D hs U hU hM.le
  let c := δ/4
  have hc : 0 < c := by unfold c; positivity
  have hc₂ : c ≤ 2 := by unfold c; linarith
  have hcα : c < δ/2 := by unfold c; linarith
  let T := fourierBandDiffConst m 2 * √(Z*(M*M)) * dyadicPowerConst (δ/2-c)
  refine ⟨c/2, half_pos hc,?_⟩
  filter_upwards [r.tendsto_level.eventually (absorb_constant (C := T + A*A)
      (show c/2 < c by linarith))] with i hi
  let Q := r.Q i
  let J := r.level i
  let H := side J ^ (-(m:ℝ)-3)
  let a := ordinary Q.ξ q
  have hH : 0 < H := zero_lt_one.trans_le (one_le_deep_height m J)
  have ht := side_pos J
  have hv : Q.Valid j s B M := r.valid hclass i
  have hξ : Q.ξ = matrixLaw k m B := hvol (r.n i) (r.P i) (r.admissible i)
  have hbox : a.law ≤ boxLaw k m q D := ordinary_le hξ
  have ha : a.CenterBound D U := ordinary_center_le hξ hB hq
  have hlaw : Q.ξ univ ≤ ENNReal.ofReal M := hclass.law (r.n i) (r.P i) (r.admissible i)
  have hmass : Q.mass ≤ ENNReal.ofReal (M*M) := r.mass_le hclass i
  obtain ⟨hg,hn⟩ := hA' Q a B j ha hv hlaw
  have hf := trivialMajorant hg
  have ho := ha.output_mass hv hM.le hs hH hf
  have hμ : Q.avg univ ≤ ENNReal.ofReal (M*M) := Q.mass_eq.symm.le.trans hmass
  have hsq := hZ' Q a hbox hv hlaw hμ (r.avg_growth hclass i) hH ho
  refine (hsq.gaussian_cap hZ (mul_self_nonneg _) hmass ha hv hM.le hs hjq hH hg hf
    J hc.le hc₂ hcα).trans (le_trans ?_ hi)
  have hpow : side J ^ (3:ℝ) ≤ side J ^ c :=
    Real.rpow_le_rpow_of_exponent_ge ht (side_le_one J) (by linarith)
  have hloss : side J ^ (-(m:ℝ)) * (lpNorm (pull (src Q q)) 2 (jointLaw Q a) *
      lpNorm (pull (src Q q)) 2 (jointLaw Q a) / H) ≤ A*A * side J ^ c := by
    rw [show ∀ x : ℝ, side J ^ (-(m:ℝ)) * (x / H) = x * (side J ^ (-(m:ℝ)) / H) by
      intro x; ring, show side J ^ (-(m:ℝ)) / H = side J ^ (3:ℝ) from deep_restore_eq m J]
    exact mul_le_mul (mul_le_mul hn hn lpNorm_nonneg hA) hpow (by positivity) (by positivity)
  have he : fourierBandDiffConst m 2 * √(Z*(M*M)) * side J ^ c *
      dyadicPowerConst (δ/2-c) = T * side J ^ c := by unfold T; ring
  rw [he, add_mul T]
  exact add_le_add le_rfl hloss

theorem elementary_matrix_zero (hk : 1 ≤ k) (hm : 1 ≤ m) (hmq : m ≤ q)
    (hjq : j ≤ q) (hs : (m:ℝ)+q < s) (B M C : ℝ) (hB : 0 < B) (hM : 0 < M) (z : ℝ) :
    DeepZero (largeProblems k m j s B M C) z := by
  obtain ⟨M',h⟩ := large_common k m j s B M C (le_trans (by positivity) hs.le) hM
  exact elementary_deep_zero hk hm hmq hjq hs hB h (fun _ _ hp ↦ hp.1.2.1) z

end NullSections
