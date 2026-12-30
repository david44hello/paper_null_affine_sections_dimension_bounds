-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Averaging
public import NullSections.AngularBudget
public import NullSections.SupportBound
public import NullSections.DiffSpectral
public import NullSections.GaussianDop
public import NullSections.Reductions

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m : ℕ} {P : Chart k m} {θ B R : ℝ}

/-- Singular direction estimate. Average the high matrix difference over a
small ball. Its radius is chosen using the strict margin in the direction
growth exponent. The spectral remainder is absorbed by an ordinary covering
of the fixed spatial ball. The result retains the exact mass factor. -/
theorem angular_source (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hθ : 0 < θ) (htk : θ < k) (hg : DirectionGrowth P θ)
    (hb : 0 < B) (hbox : P.ξ (matBox k m B)ᶜ = 0) (hr : 0 < R) :
    ∃ S : ℝ, 0 < S ∧ ∀ (Q : Chart k m), Q.ξ = P.ξ →
      Q.avg (Metric.closedBall 0 R)ᶜ = 0 →
      ∀ t X : ℝ, 0 < t → t ≤ 1 → 0 ≤ X →
      (∀ x, Q.avg (Metric.closedBall x t) ≤ ENNReal.ofReal X) →
      (∫⁻ A, ENNReal.ofReal (KPlane.SE (k+m) t (Q.avg.map (PA A))) ∂Q.ξ) ≤
        ENNReal.ofReal (S * t ^ (-(m : ℝ)-θ) * X) * Q.mass := by
  obtain ⟨u,D,hu,hD,hgrowth⟩ := hg
  have hu0 : 0 ≤ u := by
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [show (0:ℝ) ≤ k by positivity]
  obtain ⟨N,hN,hsc⟩ := angular_budget m k hθ hu
  obtain ⟨K,hK,hshift⟩ := spectral_shift_enn (k := k) (m := m) (k+m) N hN hr
  obtain ⟨a,b,ha,hb',havg⟩ := matrix_averaging P.ξ hb hD hu0 hbox hgrowth N hN hK
  obtain ⟨c,hc,hcover⟩ := support_mass_bound k m hr
  obtain ⟨L,hL,hsource⟩ := volume_source hk hm (show 0 < B+1 by linarith)
  obtain ⟨S,hS,hscale⟩ := hsc (a*(L+1)) b c (by positivity) hb' hc
  refine ⟨S,hS,?_⟩
  intro Q hξ hR t X ht ht1 hX hball
  obtain ⟨δ,hδ,hsize,hbound⟩ := hscale t ht ht1
  let w := (Q.avg univ).toReal
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  have hmass : Q.mass = ENNReal.ofReal w :=
    Q.mass_eq.trans (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  let f := fun A ↦ ENNReal.ofReal (KPlane.SE (k+m) t (Q.avg.map (PA A)))
  let e := w ^ 2 * δ ^ (2*N) * t ^ (-((m:ℝ) + 2*N))
  have he : 0 ≤ e := by unfold e; positivity
  have hf : Measurable f := (dop_measurable_SE Q.avg (k+m) t).ennreal_ofReal
  have hstep := havg δ hδ hsize f hf e he
    (fun A H hH ↦ hshift Q.avg hR A H t δ ht hH)
  have hsrc : (∫⁻ A, f A ∂matrixLaw k m (B+1)) ≤
      ENNReal.ofReal ((L+1) * t ^ (-(m:ℝ)) * X * w) := by
    refine (hsource Q t X ht hX hball).trans ?_
    rw [hmass, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    gcongr
    linarith
  have hc' := hbound w X hw hX (hcover Q.avg hR t X ht ht1 hX hball)
  rw [hξ, hmass, ← ENNReal.ofReal_mul (by positivity)]
  refine hstep.trans ((add_le_add (mul_le_mul_of_nonneg_left hsrc zero_le) le_rfl).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) hc'
  unfold e
  ring

end NullSections
