-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GaussianRecord
public import NullSections.Terminal

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m j : ℕ} {R : ClassOf k m} {s B M C θ z : ℝ}

/-- Endpoint estimates at a depth J between the comparison and record depths.
Only the differences of orders below half the putative decay exponent are needed.
The power requested in r is fixed before choosing the depth and the record loss. -/
def Endpoints (R : ClassOf k m) (z α : ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ A : ℝ, 0 < A →
    ∃ L : ℕ, D ≤ L ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      ∀ P, R n P → ∀ (S : Set (Sample k m)) (hS : MeasurableSet S),
      ENNReal.ofReal (side n ^ η) * P.mass ≤ P.joint S →
      Cross P S (L*n) (side n ^ (-η)) z →
      ∃ J : ℕ, D*n ≤ J ∧ J ≤ L*n ∧
        ∀ j : ℕ, j < k+m → 2*(j:ℝ) < α →
          |KPlane.dop j (P.cut S hS).gaussian J| ≤
          side n ^ A * (P.joint S).toReal * side J ^ (2*j)

theorem Chart.cut_mass (P : Chart k m) {S : Set (Sample k m)} (hS : MeasurableSet S) :
    (P.cut S hS).mass = P.joint S := by
  change jointSpatialMeasure P.ξ (restrictSpatialKernel P.σ S hS) univ = _
  rw [jointSpatialMeasure_restrictSpatialKernel, Measure.restrict_apply_univ]
  rfl

theorem Common.mass (H : Common R j s B M) {n : ℕ} {P : Chart k m} (hp : R n P) :
    P.mass ≤ ENNReal.ofReal (M*M) := by
  rw [P.mass_eq, P.avg_apply MeasurableSet.univ]
  calc
    _ ≤ ∫⁻ _A, ENNReal.ofReal M ∂P.ξ := lintegral_mono_ae (H.valid n P hp).bounded
    _ ≤ _ := by
      rw [lintegral_const, ENNReal.ofReal_mul H.pos.le]
      exact mul_le_mul_of_nonneg_left (H.law n P hp) zero_le

/-- A uniform bound for all initial scales and the top finite difference.
The high difference is tested at an exponent β below the decay rate. -/
theorem record_initial_and_top (H : Common R j s B M) (h : GaussianDifferences R θ) :
    ∃ V : ℝ, 0 < V ∧ ∀ (n : ℕ) (P : Chart k m), R n P →
      ∀ (S : Set (Sample k m)) (hS : MeasurableSet S) (L : ℕ) (z η ε β : ℝ),
      0 < ε → η ≤ ε/2 → β ≤ (z-θ)/2-m →
      Cross P S L (side n ^ (-η)) z →
      let Q := P.cut S hS
      let W := V * side n ^ (-(ε/4)) * (P.joint S).toReal
      (∀ i ≤ k+m, |Q.gaussian i| ≤ W) ∧
      (∀ i ≤ L, |KPlane.dop (k+m) Q.gaussian i| ≤ W * side i ^ β) := by
  obtain ⟨C,hC,hinit⟩ := initial_gaussian k m (mul_pos H.pos H.pos)
  obtain ⟨D,hD,hd⟩ := h.abs_record
  let V := max C D
  have hV : 0 < V := hC.trans_le (le_max_left _ _)
  refine ⟨V,hV,?_⟩
  intro n P hp S hS L z η ε β hε hη hβ hc Q W
  have hm : Q.mass = P.joint S := P.cut_mass hS
  have hmass : Q.mass ≤ ENNReal.ofReal (M*M) :=
    hm.le.trans ((measure_mono (subset_univ _)).trans (H.mass hp))
  have hr := side_pos n
  have h1 : 1 ≤ side n ^ (-(ε/4)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr (side_le_one n) (show -(ε/4) ≤ 0 by linarith)
  constructor
  · intro i hi
    have hga : ENNReal.ofReal |Q.gaussian i| ≤ ENNReal.ofReal C * Q.mass := by
      rw [abs_of_nonneg (Q.gaussian_nonneg i), Q.gaussian_eq]
      refine (lintegral_mono ?_).trans (hinit Q hmass i hi)
      exact fun A ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [hm] at hga
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P.joint S)) hga
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC.le] at hreal
    exact hreal.trans (mul_le_mul_of_nonneg_right
      ((show C ≤ V from le_max_left _ _).trans (le_mul_of_one_le_right hV.le h1))
      ENNReal.toReal_nonneg)
  · intro i hi
    have htop := hd n P hp S hS L z η hc i hi
    change |KPlane.dop (k+m) Q.gaussian i| ≤ D * side n ^ (-(η/2)) * Q.mass.toReal *
      side i ^ ((z-θ)/2-m) at htop
    rw [hm] at htop
    have hi' := side_pos i
    refine htop.trans (mul_le_mul ?_
      (Real.rpow_le_rpow_of_exponent_ge hi' (side_le_one i) hβ)
      (by positivity) (by unfold W; positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow_of_exponent_ge hr (side_le_one n) (by linarith))
        (by positivity) hV.le) ENNReal.toReal_nonneg

end NullSections
