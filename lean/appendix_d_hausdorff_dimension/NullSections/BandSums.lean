-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Resolution
public import NullSections.SpectralMoment

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {m : ℕ}

/-- The total mass of the unnormalized Gaussian is independent of the side. -/
def gaussianMass (m : ℕ) : ℝ := ∫ v : E m, Real.exp (-‖v‖^2/2)

theorem gaussianWeight_integral (J : ℕ) (x : E m) :
    Integrable (fun y ↦ gaussianWeight (side J) (x-y)) ∧
      (∫ y, gaussianWeight (side J) (x-y)) = gaussianMass m := by
  let f := fun y : E m ↦ Real.exp (-‖y‖^2/2)
  have hf : Integrable f := by
    obtain ⟨_,_,h⟩ := spectral_moment m 0 0
    simpa [f,neg_div] using (h 1 one_pos).1
  let r := side J
  have hr : 0 < r := side_pos J
  have he : gaussianWeight r = fun y : E m ↦ r ^ (-(m:ℝ)) * f (r⁻¹ • y) := by
    ext y
    unfold gaussianWeight f
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),mul_pow,inv_pow]
    ring_nf
  have hg : Integrable (gaussianWeight (m := m) r) := by
    rw [he]
    exact (hf.comp_smul (inv_pos.mpr hr).ne').const_mul _
  have htr := (volume : Measure (E m)).measurePreserving_sub_left x
  refine ⟨(htr.integrable_comp hg.aestronglyMeasurable).mpr hg,?_⟩
  calc
    _ = ∫ y : E m, gaussianWeight r y := by
      have hh : Integrable (gaussianWeight (m := m) r)
          ((volume : Measure (E m)).map (fun y ↦ x-y)) := by rw [htr.map_eq]; exact hg
      have heq := integral_map htr.measurable.aemeasurable hh.aestronglyMeasurable
      rw [htr.map_eq] at heq
      exact heq.symm
    _ = gaussianMass m := by
      rw [he,integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f r⁻¹
        (hR := (inv_pos.mpr hr).le),finrank_euclideanSpace_fin,smul_eq_mul,
        Real.rpow_neg hr.le, Real.rpow_natCast,inv_pow,inv_inv,← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]
      rfl

theorem gaussianMass_nonneg (m : ℕ) : 0 ≤ gaussianMass m :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

theorem bandDifference_le {f : E m → ℝ} {M : ℝ}
    (J : ℕ) (x : E m) (_hc : Continuous f) (hf : ∀ y, |f y| ≤ M) :
    |bandDifference J x f| ≤ (2 * gaussianMass m) * M := by
  have hg := gaussianWeight_integral J x
  have hr := side_pos J
  rw [bandDifference, ← hg.2]
  calc
    _ ≤ ∫ y, ‖gaussianWeight (side J) (x-y) * (f y - f x)‖ := by
      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, gaussianWeight (side J) (x-y) * (2 * M) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hg.1.mul_const _) ?_
      refine ae_of_all _ fun y ↦ ?_
      have hpos : 0 ≤ gaussianWeight (side J) (x-y) := by unfold gaussianWeight; positivity
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg hpos, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        ((add_le_add (hf y) (hf x)).trans_eq (two_mul _).symm)) hpos
    _ = _ := by rw [integral_mul_const]; ring

theorem band_recombine {F : ℕ → E m → ℝ} {S : ℕ → ℝ} {ρ : E m → ℝ≥0}
    (J : ℕ) (x : E m) (hc : ∀ n, Continuous (F n)) (hF : ∀ n y, |F n y| ≤ S n)
    (hs : Summable S) (hρ : ∀ y, HasSum (fun n ↦ F n y) (ρ y : ℝ)) (hz : ρ x = 0) :
    HasSum (fun n ↦ bandDifference J x (F n))
      (∫ y, gaussianWeight (side J) (x-y) * (ρ y:ℝ)) := by
  have hg := gaussianWeight_integral J x
  have hr := side_pos J
  let g := fun n y ↦ gaussianWeight (side J) (x-y) * (F n y - F n x)
  let b := fun n y ↦ gaussianWeight (side J) (x-y) * (2 * S n)
  refine hasSum_integral_of_dominated_convergence (F := g)
    (f := fun y ↦ gaussianWeight (side J) (x-y) * (ρ y:ℝ)) b ?_ ?_ ?_ ?_ ?_
  · intro n
    have hn := hc n
    exact (show Continuous (g n) by unfold g gaussianWeight; fun_prop).aestronglyMeasurable
  · refine fun n ↦ ae_of_all _ fun y ↦ ?_
    have hpos : 0 ≤ gaussianWeight (side J) (x-y) := by unfold gaussianWeight; positivity
    unfold g b
    rw [norm_mul, Real.norm_of_nonneg hpos, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      ((add_le_add (hF n y) (hF n x)).trans_eq (two_mul _).symm)) hpos
  · exact ae_of_all _ fun y ↦ (hs.mul_left 2).mul_left _
  · unfold b
    simp_rw [tsum_mul_left]
    exact hg.1.mul_const _
  · refine ae_of_all _ fun y ↦ ?_
    simpa only [hz, NNReal.coe_zero,sub_zero] using
      ((hρ y).sub (hρ x)).mul_left (gaussianWeight (side J) (x-y))

end NullSections
