-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Endpoints

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {R : ClassOf k m} {θ s B M : ℝ}

theorem side_antitone : Antitone side := by
  intro i l hil
  simp only [side, zpow_neg, zpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hil)

theorem GaussianDifferences.unsigned (h : GaussianDifferences R θ) (H : Common R j s B M)
    (z : ℝ) : PairingBound R z (min m ((z-θ)/2)) := by
  intro ψ hψ _ D _ ε hε
  obtain ⟨A,G,hA,hG,hforward⟩ := gauss_pairing_forward hψ k (mul_pos H.pos H.pos)
  obtain ⟨K,hK,hbound⟩ := h.on_record
  let V := max A K
  have hV : 0 < V := hA.trans_le (le_max_left _ _)
  refine ⟨D,le_rfl,ε,hε,?_⟩
  filter_upwards [absorb_polynomial D (k+m) (G*V)
    (show -ε < -(ε/2) by linarith)] with n hn P hp S hS _ hcross l hl
  let Q := P.cut S hS
  have hr := side_pos n
  have ht := side_pos l
  let b := min (m:ℝ) ((z-θ)/2) - m
  have hb : b ≤ 0 := sub_nonpos.mpr (min_le_left _ _)
  let X := V * side n ^ (-(ε/2)) * side l ^ b
  have hx : A ≤ X := by
    have h₁ : 1 ≤ side n ^ (-(ε/2)) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hr (side_le_one n) (show -(ε/2) ≤ 0 by linarith)
    have h₂ : 1 ≤ side l ^ b := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht (side_le_one l) hb
    exact (show A ≤ V from le_max_left _ _).trans
      ((le_mul_of_one_le_right hV.le h₁).trans (le_mul_of_one_le_right (by positivity) h₂))
  have he : Q.mass = P.joint S := P.cut_mass hS
  have hm : Q.mass ≤ ENNReal.ofReal (M*M) :=
    he.le.trans ((measure_mono (subset_univ _)).trans (H.mass hp))
  have hdop (i : ℕ) (hi : i ≤ l) :
      (∫⁻ A, ENNReal.ofReal |KPlane.dop (k+m) (gaussSeq Q A) i| ∂Q.ξ) ≤
        ENNReal.ofReal X * Q.mass := by
    refine (hbound n P hp S hS (D*n) z ε hcross i (hi.trans hl)).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    have hi' := side_pos i
    have hpow : side i ^ ((z-θ)/2-m) ≤ side l ^ b :=
      (Real.rpow_le_rpow_of_exponent_ge hi' (side_le_one i)
        (sub_le_sub (min_le_right _ _) le_rfl)).trans
        (Real.rpow_le_rpow_of_nonpos ht (side_antitone hi) hb)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      hpow (by positivity) (by positivity)
  refine (hforward Q hm l X hx hdop).trans ?_
  rw [he]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  calc
    G * ((l:ℝ)+2)^(k+m) * X = G*V * ((l:ℝ)+2)^(k+m) * side n ^ (-(ε/2)) * side l ^ b := by
      unfold X
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hn l hl) (by positivity)

end NullSections
