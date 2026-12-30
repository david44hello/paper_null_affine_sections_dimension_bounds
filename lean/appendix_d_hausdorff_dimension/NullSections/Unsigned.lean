-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GaussianForward
public import NullSections.GaussianSum
public import NullSections.BallSup
public import NullSections.Comparison

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {z s B M C : ℝ}

/-- An initial Gaussian bound independent of the extent of the spatial support. -/
theorem cut_mass_bound {P : Chart k m} (hP : P.Valid j s B M)
    (hM : 0 < M) (hξ : P.ξ = matrixLaw k m B) {S : Set (Sample k m)} (hS : MeasurableSet S) :
    (P.cut S hS).mass ≤ ENNReal.ofReal (M * ((matrixLaw k m B univ).toReal+1)) := by
  have he : (P.cut S hS).mass = P.joint S := by
    change jointSpatialMeasure P.ξ (restrictSpatialKernel P.σ S hS) univ = _
    rw [jointSpatialMeasure_restrictSpatialKernel, Measure.restrict_apply_univ]
    rfl
  rw [he]
  refine (measure_mono (subset_univ _)).trans ?_
  change P.mass ≤ _
  rw [P.mass_eq, P.avg_apply MeasurableSet.univ]
  calc
    _ ≤ ∫⁻ _A, ENNReal.ofReal M ∂P.ξ := lintegral_mono_ae hP.bounded
    _ ≤ _ := by
      rw [lintegral_const, ENNReal.ofReal_mul hM.le, ← hξ]
      apply mul_le_mul_of_nonneg_left _ zero_le
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))

/-- Unsigned positive pairing on a record. This proof uses high finite differences
of Gaussian pairings in place of a frequency cutoff. The forward recurrence costs
only a polynomial in the comparison depth. All constants are uniform in the support. -/
theorem unsigned_pairing (hk : 1 ≤ k) (hm : 1 ≤ m) (j : ℕ) (s C z : ℝ)
    (hB : 0 < B) (hM : 0 < M) :
    PairingBound (largeProblems k m j s B M C) z (min (m:ℝ) (z/2)) := by
  intro ψ hψ _ D _ ε hε
  let W := M * ((matrixLaw k m B univ).toReal + 1)
  have hW : 0 < W := by unfold W; positivity
  obtain ⟨A,G,hA,hG,hforward⟩ := gauss_pairing_forward hψ k hW
  obtain ⟨U,hU,hballs⟩ := record_balls k m
  obtain ⟨K,hK,hint⟩ := integrated_dop hk hm hB
  let V := max A (K * Real.sqrt U)
  have hV : 0 < V := hA.trans_le (le_max_left _ _)
  refine ⟨D,le_rfl,ε,hε,?_⟩
  filter_upwards [absorb_polynomial D (k+m) (G*V)
    (show -ε < -(ε/2) by linarith)] with n hn P hp S hS _ hcross l hl
  let Q := P.cut S hS
  have hr := side_pos n
  have ht := side_pos l
  let b := min (m:ℝ) (z/2) - m
  have hb : b ≤ 0 := sub_nonpos.mpr (min_le_left _ _)
  let X := V * side n ^ (-(ε/2)) * side l ^ b
  have hx : A ≤ X := by
    have h₁ : 1 ≤ side n ^ (-(ε/2)) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hr (side_le_one n) (show -(ε/2) ≤ 0 by linarith)
    have h₂ : 1 ≤ side l ^ b := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht (side_le_one l) hb
    exact (show A ≤ V from le_max_left _ _).trans
      ((le_mul_of_one_le_right hV.le h₁).trans (le_mul_of_one_le_right (by positivity) h₂))
  have hmass : Q.mass ≤ ENNReal.ofReal W := cut_mass_bound hp.1.1 hM hp.1.2.1 hS
  have he : Q.mass = P.joint S := by
    change jointSpatialMeasure P.ξ (restrictSpatialKernel P.σ S hS) univ = _
    rw [jointSpatialMeasure_restrictSpatialKernel, Measure.restrict_apply_univ]
    rfl
  have hξ : Q.ξ = matrixLaw k m B := hp.1.2.1
  obtain ⟨Z,Y,hzy,hz,hy,hxy⟩ := hballs P S hS (D*n) (side n ^ (-ε)) z
    (by positivity) hcross
  have hdop (i : ℕ) (hi : i ≤ l) :
      (∫⁻ A, ENNReal.ofReal |KPlane.dop (k+m) (gaussSeq Q A) i| ∂Q.ξ) ≤
        ENNReal.ofReal X * Q.mass := by
    refine (hint Q hξ i (Z i) (Y i) (hzy i).1 (hzy i).2 (hz i) (hy i)).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    have hi' := hxy i (hi.trans hl) i
    rw [div_self (side_pos i).ne', one_pow, max_self, mul_one] at hi'
    have hv : K * Real.sqrt U ≤ V := le_max_right _ _
    have hpow := low_dop_power (m := m) hi hU.le hi'
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hpow hK.le).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity)) (by positivity)
  refine (hforward Q hmass l X hx hdop).trans ?_
  rw [he]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
  calc
    G * ((l:ℝ)+2)^(k+m) * X = G*V * ((l:ℝ)+2)^(k+m) * side n ^ (-(ε/2)) * side l ^ b := by
      unfold X
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hn l hl) (by positivity)

end NullSections
