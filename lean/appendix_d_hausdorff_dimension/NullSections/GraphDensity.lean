-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.GraphPlan
public import NullSections.ProjectFlag

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory

namespace FlagShear
variable {k m q j : ℕ} {s B M : ℝ} {Q : Chart k m}
attribute [local instance] matrixLaw_isFinite

def centerLaw (k m q : ℕ) (D : ℝ) := (matrixLaw k m D).prod (matrixLaw k q D)

instance (D : ℝ) : IsFiniteMeasure (centerLaw k m q D) := by
  unfold centerLaw
  infer_instance

/-- Center marginal of the enlarged box law. -/
theorem boxLaw_center (D : ℝ) :
    (boxLaw k m q D).map center =
      matrixLaw q m 1 univ • ((matrixLaw k m D).prod (matrixLaw k q 1)) := by
  ext T hT
  rw [Measure.map_apply measurable_center hT,boxLaw,Measure.prod_apply (measurable_center hT),
    smul_apply,smul_eq_mul,Measure.prod_apply hT,
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine lintegral_congr fun A ↦ ?_
  change ((matrixLaw k q 1).prod (matrixLaw q m 1)) (Prod.fst ⁻¹' (Prod.mk A ⁻¹' T)) = _
  rw [← Measure.map_apply measurable_fst (measurable_prodMk_left hT),Measure.map_fst_prod,
    smul_apply,smul_eq_mul]

theorem ordinary_center_le (hQ : Q.ξ = matrixLaw k m B) (hB : 0 < B) (hq : 1 ≤ q) :
    (ordinary Q.ξ q).law.map center ≤ matrixLaw q m 1 univ • centerLaw k m q (B+q) := by
  have h := Measure.map_mono (ordinary_le (q := q) hQ) measurable_center
  rw [boxLaw_center] at h
  refine h.trans ?_
  have hD : 1 ≤ B+(q:ℝ) := by linarith [show (1:ℝ) ≤ q by exact_mod_cast hq]
  refine Measure.le_iff.mpr fun T _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (Measure.prod_mono le_rfl (matrixLaw_mono hD) T) _

namespace Plan

/-- A domination hypothesis on the projection parameter only. No density
assumption on the final choice of direction is used here. -/
def CenterBound {ξ : Measure (Mat k m)} (a : Plan ξ q) (D : ℝ) (U : ℝ≥0∞) : Prop :=
  a.law.map center ≤ U • centerLaw k m q D

variable {a : Plan Q.ξ q} {D : ℝ} {U : ℝ≥0∞}

theorem CenterBound.ae {p : Centers k m q → Prop} (h : a.CenterBound D U)
    (hp : ∀ᵐ t ∂centerLaw k m q D, p t) :
    ∀ᵐ t ∂a.law, p (center t) :=
  ae_of_ae_map measurable_center.aemeasurable
    ((Measure.absolutelyContinuous_of_le_smul h).ae_le hp)

theorem CenterBound.lintegral_le (h : a.CenterBound D U)
    {f : Centers k m q → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f (center t) ∂a.law) ≤ U * ∫⁻ w, f w ∂centerLaw k m q D := by
  rw [← lintegral_map hf measurable_center]
  refine (lintegral_mono' h (le_refl f)).trans_eq ?_
  rw [lintegral_smul_measure,smul_eq_mul]

theorem sample_lintegral_le (a : Plan Q.ξ q) (hv : Q.Valid j s B M)
    {f : Params k m q → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w.1 ∂samples Q a) ≤ ENNReal.ofReal M * ∫⁻ t, f t ∂a.law := by
  rw [lintegral_samples a (f := fun w ↦ f w.1) (hf.comp measurable_fst),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [a.ae_direction hv.bounded] with t ht
  rw [lintegral_const,mul_comm]
  exact mul_le_mul_left ht _

theorem CenterBound.sample_lintegral_le (h : a.CenterBound D U) (hv : Q.Valid j s B M)
    {f : Centers k m q → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f (center w.1) ∂samples Q a) ≤ ENNReal.ofReal M * U * ∫⁻ t, f t ∂centerLaw k m q D := by
  rw [mul_assoc]
  exact (a.sample_lintegral_le hv (f := fun t ↦ f (center t)) (hf.comp measurable_center)).trans
    (mul_le_mul_right (h.lintegral_le hf) _)

/-- The same formula applies on the uncut chart and on every record.
Both the norm and the first marginal are computed with the restricted average. -/
theorem CenterBound.density (h : a.CenterBound D U) (hv : Q.Valid j s B M)
    (hM : 0 ≤ M) (hs : (m:ℝ)+q < s) :
    ∀ᵐ t ∂a.law,
      Q.avg.map (intermediate t.1 t.2.1) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (projectFlagDensity Q.avg (center t) x)) ∧
      MemLp (projectFlagDensity Q.avg (center t)) 2 volume := by
  obtain ⟨_,_,_,_,hp⟩ := projectFlag_L2 (m := m) (q := q) k D (s := s) (by push_cast; exact hs)
  exact h.ae (hp Q.avg _ (mul_nonneg hM ENNReal.toReal_nonneg) (hv.avg_growth hM)).1

/-- Uniform integrated source square for all charts with the same mass
bounds. The constants are independent of support diameter and restriction. -/
theorem center_square_bound (k m q : ℕ) (D : ℝ) (hs : (m:ℝ)+q < s)
    (U : ℝ≥0∞) (hU : U ≠ ∞) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (Q : Chart k m) (a : Plan Q.ξ q) (B : ℝ) (j : ℕ),
      a.CenterBound D U → Q.Valid j s B M → Q.ξ univ ≤ ENNReal.ofReal M →
      (∫⁻ w, eLpNorm (projectFlagDensity Q.avg (center w.1)) 2 volume ^ 2
        ∂samples Q a) ≤ K := by
  obtain ⟨X,Y,hX,hY,hp⟩ := projectFlag_L2 (m := m) (q := q) k D (s := s) (by push_cast; exact hs)
  let T := ENNReal.ofReal M
  have hT : T ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨T * U * (X * (T*T)^2 + Y * (T*T) * (T*T)),by finiteness,?_⟩
  intro Q a B j h hv hξ
  have hm : Q.avg univ ≤ T*T := by
    rw [Q.avg_apply MeasurableSet.univ]
    exact (lintegral_mono_ae hv.bounded).trans (by rw [lintegral_const]; exact mul_le_mul_right hξ _)
  have hg : ENNReal.ofReal (M*(Q.ξ univ).toReal) ≤ T*T := by
    rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact mul_le_mul_right hξ _
  refine (h.sample_lintegral_le hv (measurable_projectFlagDensity_sq Q.avg)).trans ?_
  apply mul_le_mul_right
  refine (hp Q.avg _ (mul_nonneg hM ENNReal.toReal_nonneg) (hv.avg_growth hM)).2.trans ?_
  exact add_le_add (mul_le_mul_right (pow_le_pow_left hm 2) _)
    (mul_le_mul' (mul_le_mul_right hg _) hm)

end Plan
end FlagShear

end NullSections
