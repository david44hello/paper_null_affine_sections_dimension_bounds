-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GraphCap
public import NullSections.FlagAnnulus

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory

namespace FlagShear.Plan

variable {k m q d j : ℕ} {s B D M H : ℝ} {Q : Chart k m} {U : ℝ≥0∞}

def clippedCenter (Q : Chart k m) (H : ℝ) (f : Envelope k m q) (w : Centers k m q) :=
  (volume : Measure (Space m q)).withDensity fun x ↦
    ENNReal.ofReal (CapQuotient.cap H (src Q q w) (f w) x)

theorem output_eq (Q : Chart k m) (H : ℝ) (f : Envelope k m q) (t : Params k m q) :
    output Q H f t = (clippedCenter Q H f (center t)).map (project t.2.2) :=
  CapTransfer.capped_map_fst _ _ _ _

theorem measurable_cappedDensity (Q : Chart k m) (H : ℝ)
    {f : Envelope k m q} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : Centers k m q × Space m q ↦
      ENNReal.ofReal (CapQuotient.cap H (src Q q p.1) (f p.1) p.2)) :=
  (CapQuotient.measurable_cap H (measurable_src Q q) hf).ennreal_ofReal

/-- The density is clipped before projecting. This formula avoids a
measurable choice of versions of the output density. -/
theorem measurable_charFun_withDensity {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {g : X → Y → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hg' : ∀ a x, g a x < ∞)
    {P : X → Y → E d} (hp : Measurable (Function.uncurry P)) :
    Measurable (fun p : X × E d ↦ charFun ((ν.withDensity (g p.1)).map (P p.1)) p.2) := by
  let F (x ξ : E d) := Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I)
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have he (p : X × E d) :
      charFun ((ν.withDensity (g p.1)).map (P p.1)) p.2 =
        ∫ y, (g p.1 y).toReal • F (P p.1 y) p.2 ∂ν := by
    have hP : Measurable (P p.1) := hp.comp measurable_prodMk_left
    have hF : Measurable (fun x ↦ F x p.2) := hc.measurable.comp measurable_prodMk_right
    have hG : Measurable (g p.1) := hg.comp measurable_prodMk_left
    rw [charFun_apply]
    change (∫ x, F x p.2 ∂(ν.withDensity (g p.1)).map (P p.1)) = _
    rw [integral_map hP.aemeasurable hF.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hG (ae_of_all _ (hg' p.1))]
  simp_rw [he]
  have h₁ : Measurable (fun z : (X × E d) × Y ↦ (z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hi : Measurable (fun z : (X × E d) × Y ↦
      (g z.1.1 z.2).toReal • F (P z.1.1 z.2) z.1.2) :=
    (hg.comp h₁).ennreal_toReal.smul (hc.measurable.comp
      ((hp.comp h₁).prodMk (measurable_snd.comp measurable_fst)))
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem measurable_output_charFun (Q : Chart k m) (H : ℝ) {f : Envelope k m q}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun z : Params k m q × E m ↦ charFun (output Q H f z.1) z.2) := by
  simp_rw [output_eq]
  refine measurable_charFun_withDensity (X := Params k m q) (d := m) (volume : Measure (Space m q))
    (g := fun t x ↦ ENNReal.ofReal (CapQuotient.cap H (src Q q (center t)) (f (center t)) x))
    (P := fun t ↦ project t.2.2) ?_ (fun _ _ ↦ ENNReal.ofReal_lt_top) ?_
  · have hc : Measurable (fun z : Params k m q × Space m q ↦ (center z.1,z.2)) :=
      (measurable_center.comp measurable_fst).prodMk measurable_snd
    have h := (measurable_cappedDensity Q H hf).comp hc
    dsimp only [Function.uncurry, Function.comp_def] at h ⊢
    exact h
  · have hu : Measurable (fun z : Params k m q × Space m q ↦ (z.1.2.2,z.2.swap)) :=
      (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_swap.comp measurable_snd)
    have h := (continuous_PA (k := q) (m := m)).measurable.comp hu
    dsimp only [Function.uncurry, Function.comp_def, PA, project] at h ⊢
    exact h

theorem measurable_center_charFun (Q : Chart k m) (H : ℝ) {f : Envelope k m q}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun z : Centers k m q × E (m+q) ↦
      charFun ((clippedCenter Q H f z.1).map flagCoords) z.2) :=
  measurable_charFun_withDensity (volume : Measure (Space m q))
    (g := fun t x ↦ ENNReal.ofReal (CapQuotient.cap H (src Q q t) (f t) x))
    (P := fun _ ↦ flagCoords) (measurable_cappedDensity Q H hf)
    (fun _ _ ↦ ENNReal.ofReal_lt_top) (continuous_flagCoords.measurable.comp measurable_snd)

def region (d : ℕ) (r t : ℝ) : Set (E d) := {x | 1/2 ≤ t*‖x‖ ∧ t*‖x‖ ≤ r}

theorem region_measurable (d : ℕ) (r t : ℝ) : MeasurableSet (region d r t) :=
  (measurableSet_le measurable_const (measurable_const.mul measurable_id.norm)).inter
    (measurableSet_le (measurable_const.mul measurable_id.norm) measurable_const)

def energyOn (S : Set (E d)) (ν : Measure (E d)) :=
  ∫⁻ ξ in S, ENNReal.ofReal (‖charFun ν ξ‖ ^ 2)

theorem measurable_energyOn {X : Type} [MeasurableSpace X] {ν : X → Measure (E d)}
    (h : Measurable (fun z : X × E d ↦ charFun (ν z.1) z.2)) (S : Set (E d)) :
    Measurable (fun x ↦ energyOn S (ν x)) :=
  (h.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right' (ν := volume.restrict S)

end FlagShear.Plan

end NullSections
