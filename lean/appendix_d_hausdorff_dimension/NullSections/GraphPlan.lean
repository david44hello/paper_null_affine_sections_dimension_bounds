-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.FlagShear
public import NullSections.WeakResolution

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections


open ProbabilityTheory

namespace FlagShear

variable {k m q j : ℕ} {s z θ B M : ℝ} {Q : Chart k m}
attribute [local instance] matrixLaw_isFinite

/-- A distribution on triples (A₀,C,U) whose graph matrices have the original law. -/
structure Plan (ξ : Measure (Mat k m)) (q : ℕ) where
  law : Measure (Params k m q)
  finite : IsFiniteMeasure law
  marginal : law.map direction = ξ

attribute [instance] Plan.finite

abbrev Centers (k m q : ℕ) := Mat k m × Mat k q
def center (a : Params k m q) : Centers k m q := (a.1,a.2.1)

theorem measurable_center : Measurable (center (k := k) (m := m) (q := q)) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

def boxLaw (k m q : ℕ) (B : ℝ) : Measure (Params k m q) :=
  (matrixLaw k m B).prod ((matrixLaw k q 1).prod (matrixLaw q m 1))

instance (B : ℝ) : IsFiniteMeasure (boxLaw k m q B) := by
  unfold boxLaw
  infer_instance

def auxLaw (k m q : ℕ) := (matrixLaw k q (1/2)).prod (matrixLaw q m (1/2))

instance : IsProbabilityMeasure (auxLaw k m q) := by
  constructor
  rw [auxLaw,← univ_prod_univ,Measure.prod_prod,matrixLaw_univ,matrixLaw_univ]
  norm_num

def shift (a : Params k m q) : Params k m q := (a.1-a.2.2*a.2.1,a.2)

private local instance paramsBorel : BorelSpace (Params k m q) :=
  inferInstanceAs (BorelSpace ((Fin m → Fin k → ℝ) × (Fin q → Fin k → ℝ) × (Fin m → Fin q → ℝ)))

theorem measurable_shift : Measurable (shift (k := k) (m := m) (q := q)) :=
  continuous_shear.measurable

/-- The two auxiliary half-unit boxes have volume one. -/
def ordinary (ξ : Measure (Mat k m)) [IsFiniteMeasure ξ] (q : ℕ) : Plan ξ q where
  law := (ξ.prod (auxLaw k m q)).map shift
  finite := by infer_instance
  marginal := by
    rw [Measure.map_map measurable_direction measurable_shift]
    have he : (direction (k := k) (m := m) (q := q)) ∘ shift = Prod.fst := by
      funext a
      simp only [Function.comp_apply,direction,shift,sub_add_cancel]
    rw [he]
    simp

theorem matrixLaw_mono {B' : ℝ} (hb : B ≤ B') :
    matrixLaw k m B ≤ matrixLaw k m B' :=
  Measure.restrict_mono_set _ (fun _ ha i l ↦ (ha i l).trans hb)

theorem shift_box_le (B : ℝ) :
    (boxLaw k m q B).map shift ≤ boxLaw k m q (B+q) := by
  refine Measure.le_iff.mpr fun T hT ↦ ?_
  let f := T.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hT
  rw [← setLIntegral_one T, ← setLIntegral_one T, ← lintegral_indicator hT,
    ← lintegral_indicator hT, lintegral_map hf measurable_shift]
  change (∫⁻ a, f (shift a) ∂boxLaw k m q B) ≤ ∫⁻ a, f a ∂boxLaw k m q (B+q)
  have he (D : ℝ) (g : Params k m q → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ a, g a ∂boxLaw k m q D) = ∫⁻ A, ∫⁻ C, ∫⁻ U, g (A,C,U)
       ∂matrixLaw q m 1 ∂matrixLaw k q 1 ∂matrixLaw k m D := by
    rw [boxLaw, lintegral_prod _ hg.aemeasurable]
    exact lintegral_congr fun A ↦ lintegral_prod _ (hg.comp measurable_prodMk_left).aemeasurable
  rw [he B (fun a ↦ f (shift a)) (hf.comp measurable_shift), he _ _ hf]
  exact lintegral_le B hf

theorem ordinary_le (hQ : Q.ξ = matrixLaw k m B) :
    (ordinary Q.ξ q).law ≤ boxLaw k m q (B+q) := by
  refine le_trans ?_ (shift_box_le B)
  apply Measure.le_iff.mpr
  intro T hT
  change ((Q.ξ.prod (auxLaw k m q)).map shift) T ≤ _
  rw [hQ, Measure.map_apply measurable_shift hT, Measure.map_apply measurable_shift hT]
  have h : (1:ℝ)/2 ≤ 1 := by norm_num
  exact Measure.prod_mono le_rfl (Measure.prod_mono (matrixLaw_mono h) (matrixLaw_mono h)) _

namespace Plan
variable (a : Plan Q.ξ q)

def samples (Q : Chart k m) (a : Plan Q.ξ q) : Measure (Params k m q × Z k m) :=
  a.law ⊗ₘ (Q.σ.comap direction measurable_direction)

instance : IsFiniteMeasure (samples Q a) := by
  unfold samples
  infer_instance

def point (w : Params k m q × Z k m) : Sample k m := (direction w.1,w.2)

theorem measurable_point : Measurable (point (k := k) (m := m) (q := q)) :=
  (measurable_direction.comp measurable_fst).prodMk measurable_snd

theorem lintegral_samples {f : Params k m q × Z k m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w ∂samples Q a) = ∫⁻ t, ∫⁻ x, f (t,x) ∂Q.σ (direction t) ∂a.law := by
  rw [samples, Measure.lintegral_compProd hf]
  simp only [Kernel.comap_apply]

theorem sample_marginal : (samples Q a).map point = Q.joint := by
  ext T hT
  rw [Measure.map_apply measurable_point hT, samples,
    Measure.compProd_apply (measurable_point hT),Chart.joint,jointSpatialMeasure_apply _ _ hT]
  have hg : Measurable (fun A ↦ Q.σ A (Prod.mk A ⁻¹' T)) :=
    Kernel.measurable_kernel_prodMk_left hT
  have he := lintegral_map (μ := a.law) hg measurable_direction
  rw [a.marginal] at he
  rw [he]
  refine lintegral_congr fun t ↦ ?_
  rw [Kernel.comap_apply]
  rfl

theorem ae_samples {p : Params k m q → Prop} (hp : ∀ᵐ t ∂a.law, p t) :
    ∀ᵐ w ∂samples Q a, p w.1 := by
  obtain ⟨T,hsub,hT,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hnot : ∀ᵐ t ∂a.law, t ∉ T := measure_eq_zero_iff_ae_notMem.mp hzero
  filter_upwards [Measure.ae_compProd_of_ae_fst (Q.σ.comap direction measurable_direction)
    hT.compl hnot] with w hw
  exact of_not_not fun hn ↦ hw (hsub hn)

theorem ae_direction {p : Mat k m → Prop} (hp : ∀ᵐ t ∂Q.ξ, p t) :
    ∀ᵐ t ∂a.law, p (direction t) := by
  rw [← a.marginal] at hp
  exact ae_of_ae_map measurable_direction.aemeasurable hp

set_option maxHeartbeats 800000 in
/-- Integrate the actual output tests, preserving their individual masses. -/
theorem lintegral_tests {f : Params k m q × E m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f (w.1, PA (direction w.1) w.2) ∂samples Q a) =
      ∫⁻ t, ∫⁻ u, f (t,u) ∂Q.out (direction t) ∂a.law := by
  have h : Measurable (fun w : Params k m q × Z k m ↦ (w.1,PA (direction w.1) w.2)) :=
    measurable_fst.prodMk (continuous_PA.measurable.comp
      ((measurable_direction.comp measurable_fst).prodMk measurable_snd))
  rw [a.lintegral_samples (f := fun w ↦ f (w.1, PA (direction w.1) w.2)) (hf.comp h)]
  refine lintegral_congr fun t ↦ ?_
  have hA : Measurable (PA (direction t)) :=
    (continuous_PA.comp (continuous_const.prodMk continuous_id)).measurable
  have ht : Measurable (fun x ↦ f (t,x)) := hf.comp measurable_prodMk_left
  change (∫⁻ x, f (t,PA (direction t) x) ∂Q.σ (direction t)) =
    ∫⁻ u, f (t,u) ∂(Q.σ (direction t)).map (PA (direction t))
  rw [lintegral_map ht hA]

end Plan
end FlagShear

end NullSections
