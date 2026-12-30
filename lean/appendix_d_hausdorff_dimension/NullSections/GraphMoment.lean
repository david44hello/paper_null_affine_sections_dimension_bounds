-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import NullSections.Cells
public import NullSections.GraphEnergy
public import NullSections.LineSupport

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NullSections

variable {k m h q j : ℕ}

theorem LineSupport.map_unflag_flagCoords (μ : Measure (E m × E q)) :
    (μ.map flagCoords).map (LineSupport.unflag m q) = μ := by
  rw [Measure.map_map (LineSupport.unflag m q).continuous.measurable
    continuous_flagCoords.measurable]
  have he : (LineSupport.unflag m q) ∘ flagCoords = id :=
    funext LineSupport.unflag_flagCoords
  rw [he, Measure.map_id]

/-- Stacking the two blocks and undoing flag coordinates recovers the line chart. -/
theorem LineSupport.projected_stack (ν : Measure (E m × E (h+1)))
    (V : Mat h m) (c : Mat h 1) :
    LineSupport.projected ν (SplitLines.stack V c) = ν.map (SplitLines.chart V c) := by
  unfold LineSupport.projected
  rw [SplitLines.map_project_stack]
  exact LineSupport.map_unflag_flagCoords _

namespace FlagShear

theorem continuous_project_joint :
    Continuous (fun p : Mat q m × (E m × E q) ↦ project p.1 p.2) :=
  (continuous_PA (k := q) (m := m)).comp
    (continuous_fst.prodMk (continuous_swap.comp continuous_snd))

namespace Plan

attribute [local instance] matrixLaw_isFinite

/-! ### Change of law for a fixed source -/

theorem measurable_bandSize_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {P : X → Y → E m}
    (hP : Measurable (Function.uncurry P)) (n : ℕ) :
    Measurable (fun x ↦ bandSize (ν.map (P x)) n) := by
  apply measurable_bandSize (ν := fun x ↦ ν.map (P x))
  simpa only [withDensity_one] using
    (measurable_charFun_withDensity ν (g := fun _ : X ↦ (1 : Y → ℝ≥0∞))
      measurable_const (fun _ _ ↦ ENNReal.one_lt_top) hP)

/-- Joint measurability before integrating out the last direction. -/
theorem measurable_projected_bandSize (ν : Measure (E m × E (h+1))) [IsFiniteMeasure ν]
    (n : ℕ) :
    Measurable (fun p : Mat h (m+1) × Mat 1 m ↦
      bandSize ((LineSupport.projected ν p.1).map (project p.2)) n) := by
  let P (p : Mat h (m+1) × Mat 1 m) (x : E (m+1) × E h) :=
    project p.2 (LineSupport.unflag m 1 (project p.1 x))
  have hP : Measurable (Function.uncurry P) :=
    (continuous_project_joint (m := m) (q := 1)).measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk
        ((LineSupport.unflag m 1).continuous.measurable.comp
          ((continuous_project_joint (m := m+1) (q := h)).measurable.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  have he (p : Mat h (m+1) × Mat 1 m) :
      (LineSupport.projected ν p.1).map (project p.2) =
        (ν.map SplitLines.regroup).map (P p) := by
    change (((ν.map SplitLines.regroup).map (project p.1)).map
      (LineSupport.unflag m 1)).map (project p.2) = _
    rw [Measure.map_map (continuous_project p.2).measurable
      (LineSupport.unflag m 1).continuous.measurable,
      Measure.map_map ((continuous_project p.2).comp
        (LineSupport.unflag m 1).continuous).measurable (continuous_project p.1).measurable]
    rfl
  simp_rw [he]
  exact measurable_bandSize_map _ hP n

/-- Split off a line and average the remaining graph over the radius-two box. -/
theorem lintegral_bandSize_project_le (ν : Measure (E m × E (h+1))) [IsFiniteMeasure ν]
    (n : ℕ) :
    (∫⁻ U, ENNReal.ofReal (bandSize (ν.map (project U)) n) ∂matrixLaw (h+1) m 1) ≤
      ∫⁻ W, ∫⁻ v, ENNReal.ofReal
        (bandSize ((LineSupport.projected ν W).map (project v)) n)
        ∂matrixLaw 1 m 1 ∂matrixLaw h (m+1) 2 := by
  have hf := (measurable_bandSize_map ν (P := project)
    continuous_project_joint.measurable n).ennreal_ofReal
  have hg := (measurable_projected_bandSize ν n).ennreal_ofReal.lintegral_prod_right'
    (ν := matrixLaw 1 m 1)
  refine (SplitLines.lintegral_le hf).trans ?_
  refine le_trans ?_ (SplitLines.lintegral_stack_le hg)
  refine lintegral_mono fun V ↦ lintegral_mono fun c ↦ lintegral_mono fun v ↦ ?_
  rw [LineSupport.projected_stack, SplitLines.map_project]

/-! ### Transfer from the sampled graph -/

variable {s B D M H : ℝ} {Q : Chart k m}

theorem measurable_clippedCenter (Q : Chart k m) (H : ℝ) {f : Envelope k m q}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (clippedCenter Q H f) :=
  measurable_withDensity (μ := volume)
    (f := fun p y ↦ ENNReal.ofReal (CapQuotient.cap H (src Q q p) (f p) y))
    (measurable_cappedDensity Q H hf)

/-- The sampled band supremum is controlled by the iterated graph and line
average of the clipped center. The factor M bounds the mass of the sample fiber. -/
theorem sample_lintegral_bandSize_le {a : Plan Q.ξ (h+1)} {f : Envelope k m (h+1)}
    (ha : a.law ≤ boxLaw k m (h+1) D) (hD : 1 ≤ D) (hv : Q.Valid j s B M)
    (hf : Measurable (Function.uncurry f))
    (hfinite : ∀ᵐ p ∂centerLaw k m (h+1) D, IsFiniteMeasure (clippedCenter Q H f p))
    (n : ℕ) :
    (∫⁻ w, ENNReal.ofReal (bandSize (output Q H f w.1) n) ∂samples Q a) ≤
      ENNReal.ofReal M * ∫⁻ p, ∫⁻ W, ∫⁻ v, ENNReal.ofReal
        (bandSize ((LineSupport.projected (clippedCenter Q H f p) W).map (project v)) n)
        ∂matrixLaw 1 m 1 ∂matrixLaw h (m+1) 2 ∂centerLaw k m (h+1) D := by
  have hg := (measurable_bandSize (measurable_output_charFun Q H hf) n).ennreal_ofReal
  refine (a.sample_lintegral_le hv hg).trans (mul_le_mul_right ?_ _)
  refine (lintegral_mono' ha le_rfl).trans ((box_integral_le hg hD).trans ?_)
  apply lintegral_mono_ae
  filter_upwards [hfinite] with p hp
  have : IsFiniteMeasure (clippedCenter Q H f p) := hp
  simp only [output_eq, center, Prod.mk.eta]
  exact lintegral_bandSize_project_le _ n

/-! ### Support of the clipped center -/

variable {f : Envelope k m q} {R : ℝ}

/-- Differentiation recovers the absolutely continuous part, even at centers
where the projection has a singular part. -/
private theorem densityFin_le (ν : Measure (E m)) [IsFiniteMeasure ν] :
    volume.withDensity (fun x ↦ ENNReal.ofReal (flagDensityFin ν x)) ≤ ν := by
  refine le_trans (withDensity_mono ?_) (Measure.withDensity_rnDeriv_le ν volume)
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume] with x hx
  have ht : Tendsto side atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_side, Eventually.of_forall side_pos⟩
  have hl : Tendsto (fun n ↦ flagBallRatio ν (side n) x) atTop
      (𝓝 (ν.rnDeriv volume x)) := hx.comp ht
  rw [flagDensityFin, hl.liminf_eq]
  exact ENNReal.ofReal_toReal_le

/-- A nonnegative envelope only decreases the source density. This comparison
holds pointwise in the center and needs no assumption on the growth exponent. -/
theorem clippedCenter_le_projectFlag (Q : Chart k m) (hH : 0 < H)
    (hf : ∀ p y, 0 ≤ f p y) (p : Centers k m q) :
    clippedCenter Q H f p ≤ Q.avg.map (projectFlag p.1 p.2) := by
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (src Q q p x))
  have he : μ.map flagCoords = volume.withDensity
      (fun y ↦ ENNReal.ofReal (flagDensityFin (flagLaw Q.avg p) y)) := by
    ext S hS
    rw [Measure.map_apply continuous_flagCoords.measurable hS, withDensity_apply _ hS,
      withDensity_apply _ (continuous_flagCoords.measurable hS)]
    exact volume_flagCoords.setLIntegral_comp_preimage hS
      (measurable_flagDensityFin (flagLaw Q.avg p)).ennreal_ofReal
  have hle := Measure.map_mono (he.le.trans (densityFin_le (flagLaw Q.avg p)))
    (LineSupport.unflag m q).continuous.measurable
  rw [flagLaw, LineSupport.map_unflag_flagCoords, LineSupport.map_unflag_flagCoords] at hle
  refine le_trans (withDensity_mono ?_) hle
  refine ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal ?_
  exact (le_abs_self _).trans ((CapQuotient.abs_cap_le hH (hf p x)).trans_eq
    (abs_of_nonneg (src_nonneg Q p x)))

theorem clippedCenter_finite (Q : Chart k m) (hH : 0 < H)
    (hf : ∀ p y, 0 ≤ f p y) (p : Centers k m q) :
    IsFiniteMeasure (clippedCenter Q H f p) :=
  isFiniteMeasure_of_le _ (clippedCenter_le_projectFlag Q hH hf p)

theorem ae_clippedCenter_mem (hv : Q.Valid j s B M) (hH : 0 < H)
    (hf : ∀ p y, 0 ≤ f p y) (p : Centers k m q) :
    ∀ᵐ y ∂clippedCenter Q H f p, y ∈ projectFlag p.1 p.2 '' Q.K := by
  have hc := continuous_projectFlag p.1 p.2
  refine ae_mono (clippedCenter_le_projectFlag Q hH hf p) ?_
  refine (ae_map_iff (p := fun y ↦ y ∈ projectFlag p.1 p.2 '' Q.K)
    hc.measurable.aemeasurable (hv.compact.image hc).measurableSet).mpr ?_
  exact (ae_iff.mpr hv.avg_on_K : ∀ᵐ x ∂Q.avg, x ∈ Q.K).mono fun _ hx ↦
    mem_image_of_mem _ hx

/-- With a dominating envelope the cap also bounds the Lebesgue density. -/
theorem clippedCenter_le_volume (hH : 0 < H) {p : Centers k m q}
    (hle : src Q q p ≤ᵐ[volume] f p) :
    clippedCenter Q H f p ≤ ENNReal.ofReal H • volume := by
  rw [← withDensity_const]
  refine withDensity_mono ?_
  filter_upwards [hle] with y hy
  exact ENNReal.ofReal_le_ofReal ((CapQuotient.cap_bounds hH
    (src_nonneg Q p y) hy).2.trans (min_le_right _ _))

/-- Radius in concatenated Euclidean coordinates for sources in a product ball. -/
def centerRadius (k m q : ℕ) (D R : ℝ) : ℝ :=
  R + Real.sqrt (m+q : ℕ) * (k * D * R)

theorem le_centerRadius (k m q : ℕ) (hD : 0 ≤ D) (hR : 0 ≤ R) :
    R ≤ centerRadius k m q D R :=
  le_add_of_nonneg_right (by positivity)

theorem norm_projectFlag_le (hD : 0 ≤ D) {p : Centers k m q}
    (hp : flagMatrix p ∈ matBox k (m+q) D) {x : Z k m} (hx : x ∈ Metric.closedBall 0 R) :
    ‖flagCoords (projectFlag p.1 p.2 x)‖ ≤ centerRadius k m q D R := by
  have hxr : ‖x‖ ≤ R := by simpa using hx
  have hR := (norm_nonneg x).trans hxr
  have hz : ‖flagCoords (x.2, (0 : E q))‖ ≤ R := by
    apply le_of_sq_le_sq _ hR
    rw [flagCoords_norm_sq]
    simpa using pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le x).trans hxr) 2
  change ‖(flagCoords ∘ projectFlag p.1 p.2) x‖ ≤ _
  rw [← PA_flagLift p]
  refine (norm_sub_le _ _).trans (add_le_add hz ?_)
  change ‖Matrix.toEuclideanLin (flagMatrix p) x.1‖ ≤ Real.sqrt (m+q : ℕ) * (k * D * R)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ : Fin (m+q), (k * D * R) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      change ‖∑ l : Fin k, flagMatrix p i l * x.1 l‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin k, D * R := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (hp i l) ((PiLp.norm_apply_le x.1 l).trans
            ((norm_fst_le x).trans hxr)) (norm_nonneg _) hD
        _ = _ := by simp [mul_assoc]
    _ = _ := by simp

theorem ae_clippedCenter_norm_le (hv : Q.Valid j s B M) (hK : Q.K ⊆ Metric.closedBall 0 R)
    (hD : 0 ≤ D) (hH : 0 < H) (hf : ∀ p y, 0 ≤ f p y) :
    ∀ᵐ p ∂centerLaw k m q D, ∀ᵐ y ∂clippedCenter Q H f p,
      ‖flagCoords y‖ ≤ centerRadius k m q D R := by
  have hbox : ∀ᵐ p ∂centerLaw k m q D, flagMatrix p ∈ matBox k (m+q) D :=
    (flagMatrix_law D).quasiMeasurePreserving.ae (ae_iff.mpr (matrixLaw_compl_matBox _ _ _))
  filter_upwards [hbox] with p hp
  filter_upwards [ae_clippedCenter_mem hv hH hf p] with y hy
  obtain ⟨x,hx,rfl⟩ := hy
  exact norm_projectFlag_le hD hp (hK hx)

theorem CenterBound.clippedCenter_norm_le {a : Plan Q.ξ q} {U : ℝ≥0∞}
    (ha : a.CenterBound D U) (hv : Q.Valid j s B M) (hK : Q.K ⊆ Metric.closedBall 0 R)
    (hD : 0 ≤ D) (hH : 0 < H) (hf : ∀ p y, 0 ≤ f p y) :
    ∀ᵐ t ∂a.law, ∀ᵐ y ∂clippedCenter Q H f (center t),
      ‖flagCoords y‖ ≤ centerRadius k m q D R :=
  ha.ae (ae_clippedCenter_norm_le hv hK hD hH hf)

end Plan
end FlagShear

end NullSections
