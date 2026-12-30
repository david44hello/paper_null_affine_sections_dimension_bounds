-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GraphDensity
public import NullSections.CapTransfer

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory
namespace FlagShear

variable {k m q j : ℕ} {s B D M H : ℝ} {Q : Chart k m} {U : ℝ≥0∞}

/-- Combine section norms without choosing representatives in an L² space. -/
theorem joint_square {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] {f : X × Y → ℝ} (hf : Measurable f) :
    eLpNorm f 2 (μ.prod ν) ^ 2 =
      ∫⁻ x, eLpNorm (fun y ↦ f (x,y)) 2 ν ^ 2 ∂μ := by
  have hsq {Z : Type} [MeasurableSpace Z] (ρ : Measure Z) {g : Z → ℝ} (hg : Measurable g) :
      eLpNorm g 2 ρ ^ 2 = ∫⁻ z, ‖g z‖ₑ ^ 2 ∂ρ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := ρ) (p := 2) (by norm_num)
      hg.aestronglyMeasurable
    norm_num [ENNReal.rpow_two] at h
    exact h
  rw [hsq _ hf,lintegral_prod _ (hf.eNorm.pow_const 2).aemeasurable]
  exact lintegral_congr fun x ↦ (hsq _ (g := fun y ↦ f (x,y)) (hf.comp measurable_prodMk_left)).symm

namespace Plan

variable {a : Plan Q.ξ q}

abbrev Trial (k m q : ℕ) := Params k m q × Z k m
abbrev Space (m q : ℕ) := E m × E q
abbrev Envelope (k m q : ℕ) := Centers k m q → Space m q → ℝ

def pull (f : Envelope k m q) (x : Trial k m q × Space m q) : ℝ :=
  f (center x.1.1) x.2

theorem measurable_pull {f : Envelope k m q} (hf : Measurable (Function.uncurry f)) :
    Measurable (pull f) :=
  hf.comp ((measurable_center.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)

def src (Q : Chart k m) (q : ℕ) : Envelope k m q := projectFlagDensity Q.avg

theorem measurable_src (Q : Chart k m) (q : ℕ) :
    Measurable (Function.uncurry (src Q q)) := measurable_projectFlagDensity Q.avg

theorem src_nonneg (Q : Chart k m) (p : Centers k m q) (x : Space m q) :
    0 ≤ src Q q p x := projectFlagDensity_nonneg Q.avg p x

def jointLaw (Q : Chart k m) (a : Plan Q.ξ q) :=
  (samples Q a).prod (volume : Measure (Space m q))

theorem center_norm_bound (k m q : ℕ) (D : ℝ) (hs : (m:ℝ)+q < s)
    (U : ℝ≥0∞) (hU : U ≠ ∞) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Q : Chart k m) (a : Plan Q.ξ q) (B : ℝ) (j : ℕ),
      a.CenterBound D U → Q.Valid j s B M → Q.ξ univ ≤ ENNReal.ofReal M →
      MemLp (pull (src Q q)) 2 (jointLaw Q a) ∧ lpNorm (pull (src Q q)) 2 (jointLaw Q a) ≤ K := by
  obtain ⟨K,hK,h⟩ := center_square_bound k m q D hs U hU hM
  refine ⟨Real.sqrt K.toReal,Real.sqrt_nonneg _,?_⟩
  intro Q a B j ha hv hξ
  have hm := measurable_pull (measurable_src Q q)
  have hsq : eLpNorm (pull (src Q q)) 2 (jointLaw Q a) ^ 2 ≤ K := by
    rw [jointLaw,joint_square _ _ hm]
    exact h Q a B j ha hv hξ
  have hne := ne_top_of_le_ne_top hK hsq
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (lt_top_iff_ne_top.mpr
    ((ENNReal.pow_ne_top_iff.mp hne).resolve_right (by decide))),?_⟩
  rw [← toReal_eLpNorm]
  apply Real.le_sqrt_of_sq_le
  rw [← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono hK hsq

/-- A measurable frequency envelope on intermediate projections. We will use
the summed majorants of the individual bands in the localization estimate. -/
structure Majorant (Q : Chart k m) (a : Plan Q.ξ q) (f : Envelope k m q) : Prop where
  measurable : Measurable (Function.uncurry f)
  dominates : ∀ᵐ t ∂a.law, src Q q (center t) ≤ᵐ[volume] f (center t)
  square : MemLp (pull f) 2 (jointLaw Q a)

theorem trivialMajorant (hg : MemLp (pull (src Q q)) 2 (jointLaw Q a)) :
    Majorant Q a (src Q q) :=
  ⟨measurable_src Q q,ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ le_rfl,hg⟩

def clipped (Q : Chart k m) (H : ℝ) (f : Envelope k m q) (t : Params k m q) :=
  CapTransfer.capped t.2.2 H (src Q q (center t)) (f (center t))

def output (Q : Chart k m) (H : ℝ) (f : Envelope k m q) (t : Params k m q) :=
  (clipped Q H f t).map Prod.fst

def extra (t : Params k m q) (x : Z k m) := Matrix.toEuclideanLin t.2.1 x.1

theorem clipped_measurable (Q : Chart k m) (H : ℝ) {f : Envelope k m q}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun t ↦ clipped Q H f t univ) := by
  simp only [clipped,CapTransfer.capped_univ]
  have h := CapQuotient.measurable_cap H (measurable_src Q q) hf
  exact (h.ennreal_ofReal.lintegral_prod_right' (ν := (volume : Measure (Space m q)))).comp
    measurable_center

theorem CenterBound.clipped_bounds {f : Envelope k m q} (ha : a.CenterBound D U)
    (hv : Q.Valid j s B M) (hM : 0 ≤ M) (hs : (m:ℝ)+q < s) (hH : 0 < H)
    (hf : Majorant Q a f) :
    ∀ᵐ t ∂a.law, clipped Q H f t ≤ projectedSource Q (direction t) (extra t) ∧
      clipped Q H f t ≤ ENNReal.ofReal H • (volume.prod volume).restrict
        ((fun x ↦ (PA (direction t) x, extra t x)) '' Q.K) := by
  filter_upwards [ha.density hv hM hs,hf.dominates] with t ht hle
  have h0 : 0 ≤ᵐ[volume] src Q q (center t) := ae_of_all _ (src_nonneg _ _)
  exact ⟨CapTransfer.capped_le_projectedSource ht.1 hH h0 hle t.2.2,
    CapTransfer.capped_le_restrict ht.1 hH h0 hle t.2.2 hv⟩

theorem CenterBound.loss {f : Envelope k m q} (ha : a.CenterBound D U)
    (hv : Q.Valid j s B M) (hM : 0 ≤ M) (hs : (m:ℝ)+q < s) (hH : 0 < H)
    (hg : MemLp (pull (src Q q)) 2 (jointLaw Q a)) (hf : Majorant Q a f) :
    (∫ w, (Q.avg univ).toReal - (clipped Q H f w.1 univ).toReal ∂samples Q a) ≤
      lpNorm (pull (src Q q)) 2 (jointLaw Q a) * lpNorm (pull f) 2 (jointLaw Q a) / H := by
  have hrep := a.ae_samples (ha.density hv hM hs)
  have hle : pull (src Q q) ≤ᵐ[jointLaw Q a] pull f := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le
      (measurable_pull (measurable_src Q q)) (measurable_pull hf.measurable))).mpr
    exact a.ae_samples hf.dominates
  have h := CapTransfer.averaged_loss (Q := Q) (ρ := samples Q a)
    (a := fun w ↦ w.1.1) (c := fun w ↦ w.1.2.1) (fun w ↦ w.1.2.2)
    (G := pull (src Q q)) (H := pull f) (hrep.mono fun w hw ↦ hw.1)
    hH hg hf.square (ae_of_all _ fun w ↦ src_nonneg _ _ _) hle
  simpa only [CapTransfer.projectedSource_univ,clipped,pull,jointLaw] using! h.2.2

end Plan
end FlagShear

end NullSections
