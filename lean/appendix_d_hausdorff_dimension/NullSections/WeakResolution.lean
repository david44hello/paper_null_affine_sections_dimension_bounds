-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.FlagReduction
public import NullSections.BandVanishing

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


variable {k m q j : ℕ} {s z θ M B : ℝ} {Q : Chart k m}
  {p : DeepParams m q s z θ} {R : ClassOf k m}

namespace Resolution

/-- The candidate density is fixed by the bands. No measurability in the flag
variable is required for this auxiliary version of the density. -/
def completeBands (F : Resolution Q q) : Resolution Q q :=
  { F with density := fun w x ↦ Real.toNNReal (∑' n, F.band w n x) }

/-- Before applying the translated maximal estimate, continuity of the
projected density is unavailable. Only weak convergence on tests is needed. -/
structure Weak (F : Resolution Q q) : Prop where
  aux_lip : ∀ᵐ w ∂F.law, ∃ C : ℝ≥0, LipschitzWith C (F.aux w)
  dominated : ∀ᵐ w ∂F.law, F.capped w ≤ F.source w
  bounded : ∀ᵐ w ∂F.law, ∃ M : ℝ, 0 < M ∧ F.capped w ≤
    ENNReal.ofReal M • (volume.prod volume).restrict
      ((fun y ↦ (PA (F.point w).1 y,F.aux w y)) '' Q.K)
  weak : ∀ᵐ w ∂F.law, BandWeakLimit (F.band w) ((F.capped w).map Prod.fst)
  smooth : ∀ᵐ w ∂F.law, ∀ n, Continuous (F.band w n)
  bounded_band : ∀ᵐ w ∂F.law, ∀ n x, |F.band w n x| ≤ F.size w n
  cap_mass : AEMeasurable (fun w ↦ F.capped w univ) F.law
  measurable_band : ∀ n, Measurable (fun u : F.Ω × E m ↦ F.band u.1 n u.2)
  integrable_size : ∀ n, Integrable (fun w ↦ F.size w n) F.law

variable {F : Resolution Q q}

theorem Weak.ae_source_mass (h : F.Weak) :
    ∀ᵐ w ∂F.law, F.source w univ = Q.avg univ := by
  filter_upwards [h.aux_lip] with w hw
  obtain ⟨_,haux⟩ := hw
  have hpa : Measurable (PA (F.point w).1) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  rw [source, projectedSource, Measure.map_apply (hpa.prodMk haux.continuous.measurable)
    MeasurableSet.univ, preimage_univ]

theorem Weak.integrable_lost (h : F.Weak) : Integrable F.lost F.law := by
  have hm : AEStronglyMeasurable F.lost F.law := by
    have hsrc : AEMeasurable (fun w ↦ F.source w univ) F.law :=
      (aemeasurable_const (b := Q.avg univ)).congr (h.ae_source_mass.mono fun _ hw ↦ hw.symm)
    exact (hsrc.ennreal_toReal.sub h.cap_mass.ennreal_toReal).aestronglyMeasurable
  refine Integrable.of_bound hm (Q.avg univ).toReal ?_
  filter_upwards [h.ae_source_mass,h.dominated] with w hw hle
  have hc := hle univ
  rw [hw] at hc
  rw [lost, hw, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
    (ENNReal.toReal_mono (measure_ne_top _ _) hc))]
  exact sub_le_self _ ENNReal.toReal_nonneg

theorem measurable_loc (F : Resolution Q q) : Measurable F.loc :=
  continuous_PA.measurable.comp F.point_meas

theorem Weak.measurable_diff (h : F.Weak) (J n : ℕ) :
    Measurable (fun w ↦ F.diff J w n) := by
  have ha := h.measurable_band n
  have hb : Measurable (fun w ↦ F.band w n (F.loc w)) :=
    ha.comp (measurable_id.prodMk F.measurable_loc)
  have hg : Continuous (gaussianWeight (m := m) (side J)) := by
    unfold gaussianWeight
    fun_prop
  have hw : Measurable (fun u : F.Ω × E m ↦ gaussianWeight (side J) (F.loc u.1 - u.2)) :=
    hg.measurable.comp ((F.measurable_loc.comp measurable_fst).sub measurable_snd)
  exact ((hw.mul (ha.sub (hb.comp measurable_fst))).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem Weak.integrable_diff (h : F.Weak) (J n : ℕ) :
    Integrable (fun w ↦ F.diff J w n) F.law := by
  refine ((h.integrable_size n).const_mul (2 * gaussianMass m)).mono'
    (h.measurable_diff J n).aestronglyMeasurable ?_
  filter_upwards [h.smooth,h.bounded_band] with w hw hb
  exact bandDifference_le J (F.loc w) (hw n) (hb n)

/-- Summability only needs a bound from some frequency onward. -/
theorem Weak.ae_summable (h : F.Weak) {κ C : ℝ} (hκ : 0 < κ) (N : ℕ)
    (hc : ∀ n, N ≤ n → (∫ w, F.size w n ∂F.law) ≤ C * side n ^ κ) :
    ∀ᵐ w ∂F.law, Summable (F.size w) := by
  have hpos : ∀ᵐ w ∂F.law, ∀ n, 0 ≤ F.size w n :=
    h.bounded_band.mono fun w hw n ↦ (abs_nonneg _).trans (hw n 0)
  have hb (n : ℕ) :
      (∫⁻ w, ENNReal.ofReal (F.size w (n+N)) ∂F.law) ≤ ENNReal.ofReal (C * side n ^ κ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_size _) (hpos.mono fun w hw ↦ hw _)]
    refine ENNReal.ofReal_le_ofReal ((hc _ (Nat.le_add_left N n)).trans ?_)
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
      ((integral_nonneg_of_ae (hpos.mono fun w hw ↦ hw N)).trans (hc N le_rfl))
      (Real.rpow_pos_of_pos (side_pos _) _)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (side_pos _).le ?_ hκ.le) hC
    exact side_antitone (Nat.le_add_right n N)
  have hs := ae_summable_of_band_moments_side (S := fun w n ↦ F.size w (n+N)) hκ
    (fun n ↦ (h.integrable_size _).aemeasurable)
    (hpos.mono fun w hw n ↦ hw _) hb
  filter_upwards [hs] with w hw using (summable_nat_add_iff N).mp hw

theorem Weak.represents (h : F.Weak) (hs : ∀ᵐ w ∂F.law, Summable (F.size w)) :
    F.completeBands.Represents := by
  have hall : ∀ᵐ w ∂F.law, Continuous (F.completeBands.density w) ∧
      (F.capped w).map Prod.fst = volume.withDensity (fun x ↦ (F.completeBands.density w x : ℝ≥0∞)) ∧
      ∀ x, HasSum (fun n ↦ F.band w n x) (F.completeBands.density w x : ℝ) := by
    filter_upwards [h.weak, h.dominated, h.smooth, h.bounded_band, hs] with w hw hd hc hb hsum
    have : IsFiniteMeasure (F.source w) := by unfold source projectedSource; infer_instance
    have : IsFiniteMeasure (F.capped w) := isFiniteMeasure_of_le _ hd
    obtain ⟨g,hg,heq,hproj⟩ := bandSum_density hc hb hsum hw
    have hden : F.completeBands.density w = g := by
      funext x
      change Real.toNNReal (∑' n, F.band w n x) = _
      rw [← heq, Real.toNNReal_coe]
    rw [hden]
    refine ⟨hg,hproj,fun x ↦ ?_⟩
    rw [heq]
    exact (hsum.of_norm_bounded fun n ↦ (Real.norm_eq_abs _).trans_le (hb n x)).hasSum
  exact ⟨h.aux_lip,h.dominated,h.bounded,hall.mono fun _ h ↦ h.1,
    hall.mono fun _ h ↦ h.2.1,hall.mono fun _ h ↦ h.2.2,h.smooth,h.bounded_band,
    hs,h.integrable_lost,h.integrable_diff⟩

end Resolution

end NullSections
